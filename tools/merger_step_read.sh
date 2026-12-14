#!/usr/bin/env bash
# The fast poller samples both API budgets. The worker spends one GraphQL
# point only on a current grant for its installation token and selected slot.
step_read_budget() {
  local now=$1 remaining=$2 limit=$3 reset=$4 used=$5 token="" grant="$ROOT/step-read-until"
  [[ -r "$ROOT/base/.github/merger-step-reads" ]] || return 0
  if [[ -s ${OMA_TOKEN_FILE:-} ]]; then token=$(stat -c %i "$OMA_TOKEN_FILE" 2>/dev/null) || token=""; fi
  if ! [[ $token =~ ^[1-9][0-9]*$ && $remaining =~ ^[1-9][0-9]*$ && $limit =~ ^[1-9][0-9]*$ &&
          $reset =~ ^[1-9][0-9]{9}$ && $used =~ ^(0|[1-9][0-9]*)$ ]] ||
      (( remaining + used != limit || limit < 5000 || 4 * remaining < 3 * limit || reset <= now )); then
    # Rate-limit responses can alternate between buckets. Keep a low reading
    # in force beyond the next few polls, even if another bucket is healthy.
    STEP_READ_PAUSE=$((now + 75)); rm -f -- "$grant"; return 0
  fi
  (( now >= ${STEP_READ_PAUSE:-0} )) || return 0
  local until=$((now + 40))
  (( reset >= until )) || until=$reset
  printf '%s %s\n' "$until" "$token" > "$grant.tmp" && mv -- "$grant.tmp" "$grant"
}

step_read_mode() {
  local slot=$1 mode limit expiry extra until token live now=${EPOCHSECONDS:-$(date -u +%s)}
  local policy="$ROOT/base/.github/${2:-merger-step-reads}"
  [[ ! -e "$ROOT/budget_low" && -s ${OMA_TOKEN_FILE:-} && -r "$ROOT/step-read-until" &&
      -r "$policy" ]] || return 1
  read -r mode limit expiry extra < "$policy" || return 1
  [[ ( $mode == use || $mode == shadow ) && -z $extra && $slot =~ ^[1-9][0-9]*$ &&
     $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( slot <= limit && now < expiry )) || return 1
  read -r until token extra < "$ROOT/step-read-until" || return 1
  [[ -z $extra && $until =~ ^[1-9][0-9]{9}$ && $token =~ ^[1-9][0-9]*$ ]] &&
      (( now < until && until <= now + 40 )) || return 1
  live=$(stat -c %i "$OMA_TOKEN_FILE" 2>/dev/null) && [[ $live == "$token" ]] || return 1
  printf '%s\n' "$mode"
}

verified_workflow_step() {
  local id=$1 head=$2 title=$3 url="https://github.com/$REPO/actions/runs/$1" response
  [[ $id =~ ^[1-9][0-9]*$ && $head =~ ^[0-9a-f]{40}$ && $title =~ ^check-proof\ \#[1-9][0-9]*$ ]] || return 1
  local query='query($url:URI!){resource(url:$url){__typename ... on WorkflowRun {
    databaseId url runAttempt event displayTitle file{path} workflow{resourcePath}
    checkSuite{status conclusion app{slug} repository{nameWithOwner} commit{oid}
      checkRuns(first:4){totalCount pageInfo{hasNextPage} nodes{name status conclusion
        steps(first:40){totalCount pageInfo{hasNextPage} nodes{name status conclusion}}}}}
  }}}'
  # Use the same authenticated gh function as the ordinary jobs lookup.
  response=$(timeout -k 1 6 bash -c 'gh "$@"' _ api graphql -f query="$query" -f url="$url" 2>/dev/null) || return 1
  jq -e --arg id "$id" --arg head "$head" --arg title "$title" --arg repo "$REPO" --arg url "$url" '
    def complete: .pageInfo.hasNextPage == false and (.nodes | type) == "array" and .totalCount == (.nodes | length);
    (.errors // [] | length) == 0 and (.data.resource |
      .__typename == "WorkflowRun" and (.databaseId | tostring) == $id and .url == $url and
      .runAttempt == 1 and .event == "pull_request" and .displayTitle == $title and
      .file.path == ".github/workflows/check-proof.yml" and .workflow.resourcePath == ("/" + $repo + "/actions/workflows/check-proof.yml") and
      (.checkSuite | .status == "COMPLETED" and .conclusion == "SUCCESS" and .app.slug == "github-actions" and
        .repository.nameWithOwner == $repo and .commit.oid == $head and (.checkRuns | complete and
          all(.nodes[]; .steps | complete) and any(.nodes[]; .name == "check" and .status == "COMPLETED" and
            .conclusion == "SUCCESS" and any(.steps.nodes[]; .name == "Fail unless accepted" and
              .status == "COMPLETED" and .conclusion == "SUCCESS")))))' <<< "$response" >/dev/null 2>&1
}

# A failed Git advertisement should not make dozens of workers download an
# identical main. Ask GitHub for the exact ref at lint time, never from the
# earlier PR response. This is not a grant to merge or to skip trusted lint.
verified_lint_main() {
  local ROOT=${GITHUB_WORKSPACE:-} slot=${PWD##*/work_} response origin
  [[ -n $ROOT && $REPO =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ &&
     $(step_read_mode "$slot" merger-pr-reads) == use ]] || return 1
  origin=$(git -C base remote get-url origin) || return 1
  [[ $origin == "https://github.com/$REPO" || $origin == "https://github.com/$REPO.git" ]] || return 1
  local query='query($owner:String!,$repo:String!){repository(owner:$owner,name:$repo){
    nameWithOwner ref(qualifiedName:"refs/heads/main"){name prefix target{__typename oid}}}}'
  response=$(timeout -k 1 4 bash -c 'gh "$@"' _ api graphql -f query="$query" -f owner="${REPO%/*}" \
    -f repo="${REPO#*/}" 2>/dev/null) || return 1
  jq -ers --arg repo "$REPO" '
    select(length == 1) | .[0] | select((.errors // []) == []) | .data.repository |
    select(.nameWithOwner == $repo) | .ref |
    select(.prefix == "refs/heads/" and .name == "main" and .target.__typename == "Commit") |
    .target.oid | select(type == "string" and length == 40 and test("^[0-9a-f]{40}$") and . != ("0"*40)) |
    . + "\trefs/heads/main"' <<< "$response"
}

# Independent read for a timed-out pull ref. This grants no permission to
# push. The ordinary group must still read refs/pull/<n>/head before use.
verified_unread_head() {
  local ROOT=${GITHUB_WORKSPACE:-} slot=${PWD##*/work_} response origin
  [[ -n $ROOT && $slot =~ ^([1-9]|1[0-6])$ && ${GH_HOST:-github.com} == github.com &&
     ${PR:-} =~ ^[1-9][0-9]{0,8}$ && ${HEAD_SHA:-} =~ ^[0-9a-f]{40}$ &&
     $HEAD_SHA != 0000000000000000000000000000000000000000 &&
     ${REPO:-} =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ &&
     $(step_read_mode "$slot" merger-pr-reads) == use ]] || return 1
  origin=$(git -C base remote get-url origin) || return 1
  [[ $origin == "https://github.com/$REPO" || $origin == "https://github.com/$REPO.git" ]] || return 1
  local query='query($owner:String!,$repo:String!,$number:Int!){repository(owner:$owner,name:$repo){
    nameWithOwner pullRequest(number:$number){number state baseRefName headRefOid isDraft url
      headRefName headRef{name target{__typename oid}}}}}'
  response=$(GH_HOST=github.com timeout -k 1 4 bash -c 'gh "$@"' _ api graphql -f query="$query" \
    -f owner="${REPO%/*}" -f repo="${REPO#*/}" -F number="$PR" 2>/dev/null) || return 1
  jq -es --arg repo "$REPO" --arg pr "$PR" --arg head "$HEAD_SHA" '
    select(length == 1) | .[0] | select((has("errors") | not) or .errors == []) |
    .data.repository | select(.nameWithOwner == $repo) | .pullRequest |
    .number == ($pr|tonumber) and .state == "OPEN" and .baseRefName == "main" and
    .isDraft == false and .url == ("https://github.com/" + $repo + "/pull/" + $pr) and
    .headRefOid == $head and (.headRefName | type == "string" and length > 0) and
    .headRef.name == .headRefName and .headRef.target.__typename == "Commit" and
    .headRef.target.oid == $head' <<< "$response" >/dev/null 2>&1 || return 1
  [[ $(step_read_mode "$slot" merger-pr-reads) == use ]]
}
