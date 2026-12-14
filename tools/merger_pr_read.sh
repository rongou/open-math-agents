# Read a current, open submission without asking GitHub to calculate its mergeability.
# Only an accepted artifact can use the projected fields. Rejections keep their
# ordinary metadata, including the changed file count used by their Git reader.
# Reuse the acceptance-step poller's short-lived budget grant. Removing its
# setting also stops these reads when the last grant expires.
read_review_pr_rest() { gh api "repos/$REPO/pulls/$PR" > pr.json; }

read_current_review_pr() {
  local slot=${PWD##*/work_} ROOT=$GITHUB_WORKSPACE mode response read_rest=${1:-read_review_pr_rest}
  local hint query params="" projection="" changes=""
  local -a variables=()
  REVIEW_TREE="" REVIEW_PENDING=""
  # The untrusted artifact can suggest one lookup, never select the reviewed
  # file. The actual path comes from the normal diff after the PR read.
  if ! mode=$(step_read_mode "$slot" merger-pr-reads) ||
      ! hint=$(jq -res '
        select(length == 1 and .[0].verdict == "accepted") | .[0] |
        if (.problem | type == "string" and test("^[A-Za-z0-9_][A-Za-z0-9_.-]{0,239}$")) then
          (if .kind == "statement" then "statements/" elif .kind == "reduction" then "reductions/" else "proofs/" end)
          + .problem + ".lean"
        elif .problem == null then "-" else "invalid" end' artifact/verdict.json 2>/dev/null) ||
      ! [[ $PR =~ ^[1-9][0-9]*$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ && $REPO =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]]; then
    "$read_rest"
    return
  fi

  # Minimal accepted verdicts have no problem ID. Reuse an exact-head
  # pending-index hint for the existing query only. The live diff, immutable
  # tree and verified bytes still decide whether projected_addition can run.
  if [[ $hint == - && $mode == use && ${MERGER_REVIEW_PATCH:-1} == 1 &&
        $slot =~ ^([1-9]|1[0-6])$ && -f $ROOT/base/.github/pending-incremental &&
        -s $ROOT/pending-index-v1.sqlite && -r base/tools/review_patch.py ]]; then
    hint=$(timeout -k 1 1 python3 -I base/tools/review_patch.py --hint \
      "$ROOT/pending-index-v1.sqlite" "$REPO" "$PR" "$HEAD_SHA" 2>/dev/null) || hint=-
    if [[ $(step_read_mode "$slot" merger-pr-reads) != use ]]; then "$read_rest"; return; fi
  fi
  # Accepted workflow-step verdicts can lack a path. In the same small
  # cohort, ask for a candidate diff now and wait for an actual transport
  # failure before requesting any bytes. Shadow and invalid hints stay out.
  if [[ $mode == use && ${MERGER_REVIEW_PATCH:-1} == 1 && -r base/tools/review_patch.py &&
        $hint =~ ^(proofs|statements|reductions)/[A-Za-z0-9_][A-Za-z0-9_.-]{0,239}\.lean$ ]]; then
    params=',$head:GitObjectID!,$path:String!'
    projection='object(oid:$head){... on Commit{oid file(path:$path){path oid type mode size}}}'
    # Limit the larger projection to the first 16 granted slots. Only a
    # failed Git fetch may use this instead of requesting a test merge.
    if [[ $slot =~ ^([1-9]|1[0-6])$ ]]; then
      changes='changedFiles files(first:2){totalCount pageInfo{hasNextPage} nodes{path changeType additions deletions}}'
      projection='object(oid:$head){... on Commit{oid file(path:$path){path oid type mode size object{... on Blob{oid byteSize isBinary isTruncated text}}}}}'
    fi
    variables=(-f head="$HEAD_SHA" -f path="$hint")
  elif [[ $mode == use && $hint == - && ${MERGER_REVIEW_PATCH:-1} == 1 &&
          $slot =~ ^([1-9]|1[0-6])$ && -r base/tools/review_patch.py ]]; then
    changes='changedFiles files(first:2){totalCount pageInfo{hasNextPage} nodes{path changeType additions deletions}}'
  fi
  query='query($owner:String!,$repo:String!,$number:Int!'"$params"'){
    repository(owner:$owner,name:$repo){nameWithOwner pullRequest(number:$number){
      number state baseRefName headRefOid isDraft title body url createdAt '"$changes"'
      author{__typename login} labels(first:50){totalCount nodes{name} pageInfo{hasNextPage}}
    }'"$projection"'}}'
  if response=$(timeout -k 1 4 bash -c 'gh "$@"' _ api graphql -f query="$query" -f owner="${REPO%/*}" \
        -f repo="${REPO#*/}" -F number="$PR" "${variables[@]}" 2>/dev/null) &&
      jq -ces --arg repo "$REPO" --arg number "$PR" --arg head "$HEAD_SHA" '
        select(length == 1) | .[0] | select((.errors // []) == []) | .data.repository | select(.nameWithOwner == $repo) |
        .pullRequest | select((.number | tostring) == $number and
          .url == ("https://github.com/" + $repo + "/pull/" + $number) and .state == "OPEN" and
          .baseRefName == "main" and .headRefOid == $head and .isDraft == false and
          (.title | type) == "string" and (.body | type) == "string" and
          (.createdAt | type) == "string" and (.createdAt | test("^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$")) and
          .author.__typename == "User" and (.author.login | type) == "string" and (.author.login | length) > 0 and
          .labels.pageInfo.hasNextPage == false and (.labels.nodes | type) == "array" and
          .labels.totalCount == (.labels.nodes | length) and all(.labels.nodes[]; (.name | type) == "string")) |
        {number, state:"open", base:{ref:.baseRefName}, head:{sha:.headRefOid}, draft:.isDraft, title, body,
         created_at:.createdAt, html_url:.url, user:{login:.author.login}, labels:(.labels.nodes | sort_by(.name)),
         merged:false, merged_at:null}
      ' <<< "$response" > pr-query.json; then
    if [[ $mode == use ]]; then
      mv -- pr-query.json pr.json || return 1
      if [[ -n $projection ]]; then REVIEW_TREE=$response
      elif [[ -n $changes ]]; then REVIEW_PENDING=$response
      fi
      tick prquery
      return 0
    fi
    # Shadow always reads the ordinary PR. Only compare the fields consumed
    # by the accepted worker, its file order, and the two credit writers.
    "$read_rest" || return 1
    if jq -e --slurpfile candidate pr-query.json '
        {number,state,base:{ref:.base.ref},head:{sha:.head.sha},draft,title,body:(.body // ""),
         created_at,html_url,user:{login:.user.login},labels:(.labels | map({name}) | sort_by(.name)),merged,merged_at}
        == $candidate[0]' pr.json >/dev/null 2>&1; then
      tick prmatch
    else
      tick prdifferent
      echo "$(date -u +%H:%M:%S) review metadata: shadow differs for #$PR at $HEAD_SHA" >> "$ROOT/merger_out.txt" || :
    fi
    return 0
  fi
  tick prfallback
  "$read_rest"
}

# No alternate authority for a decision. A match here must still pass
# review_patch.py --projection, including the tree entry and the blob hash.
read_unhinted_addition() {
  local ROOT=$GITHUB_WORKSPACE slot=${PWD##*/work_} key second origin response
  [[ -n ${REVIEW_PENDING:-} && ${GH_HOST:-github.com} == github.com &&
     $slot =~ ^([1-9]|1[0-6])$ && ${MERGER_REVIEW_PATCH:-1} == 1 ]] || return 1
  key=$(python3 -I base/tools/review_patch.py --addition-key "$REPO" "$PR" "$HEAD_SHA" <<< "$REVIEW_PENDING") || return 1
  origin=$(git -C base remote get-url origin) || return 1
  [[ $origin == "https://github.com/$REPO" || $origin == "https://github.com/$REPO.git" ]] || return 1
  local query='query($owner:String!,$repo:String!,$number:Int!,$head:GitObjectID!,$path:String!){
    repository(owner:$owner,name:$repo){nameWithOwner
      pullRequest(number:$number){number state baseRefName headRefOid isDraft url changedFiles
        files(first:2){totalCount pageInfo{hasNextPage} nodes{path changeType additions deletions}}}
      object(oid:$head){... on Commit{oid file(path:$path){path oid type mode size
        object{... on Blob{oid byteSize isBinary isTruncated text}}}}}
    }}'
  [[ $(step_read_mode "$slot" merger-pr-reads) == use ]] || return 1
  response=$(GH_HOST=github.com timeout -k 1 4 bash -c 'gh "$@"' _ api graphql -f query="$query" \
    -f owner="${REPO%/*}" -f repo="${REPO#*/}" -F number="$PR" -f head="$HEAD_SHA" -f path="${key% *}" 2>/dev/null) || return 1
  second=$(python3 -I base/tools/review_patch.py --addition-key "$REPO" "$PR" "$HEAD_SHA" <<< "$response") || return 1
  [[ $second == "$key" && $(step_read_mode "$slot" merger-pr-reads) == use ]] || return 1
  printf '%s' "$response"
}
