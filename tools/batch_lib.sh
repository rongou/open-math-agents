#!/usr/bin/env bash
# Shared by the batch job's two inputs: [batch] pull requests (tools/batch_pr.sh) and submissions received by the site
# (tools/site_batch.sh). Sourced, never run. The functions read the caller's globals at call time: WS (the checkout of
# main), REPO, BC (work dir), G (git -C "$WS"), BATCH_PUSH_GAP/BATCH_PUSH_STAMP (landing gap).

# Every open batch's files, for the filing order between batches: "<path> <number> <author> <opened>" lines in $2, from the
# queue file $1 ("<number> <author> <opened>" lines). Time-boxed (BATCH_MAP_SECONDS, 240): which heads exist comes from
# one ls-remote, only heads not already in this checkout (from earlier passes) are fetched, in chunks, until the budget is
# spent. Batches that cannot land are listed in $2.nohead: no head on GitHub, or a head that shares no history with
# main (an orphan commit: tools/batch_pr.sh never lands it); batches with a head that could not be read in time (not
# fetched, a git timeout or error) in $2.missing; the map covers the others. Returns 1 only when nothing could be read; then the batches go
# ahead without this check (logged), as they do for the batches not covered.
build_open_paths() {
  local queue=$1 out=$2 nums=() refs=() n a c mb sha ref chunk=() deadline left rc
  [[ -r $queue ]] || return 1
  : > "$out" && : > "$out.missing" && : > "$out.nohead" || return 1
  deadline=$(( $(date +%s) + ${BATCH_MAP_SECONDS:-240} ))
  while read -r n a c; do [[ $n =~ ^[1-9][0-9]*$ ]] && { nums+=("$n"); refs+=("refs/pull/$n/head"); }; done < "$queue"
  (( ${#nums[@]} )) || return 0
  timeout 60 git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || return 1
  timeout 120 git -C "$WS" ls-remote origin "${refs[@]}" > "$out.heads" || return 1
  # Local checks only from here: in this partial clone a missing object is otherwise fetched on demand, one at a time.
  local GIT_NO_LAZY_FETCH=1; export GIT_NO_LAZY_FETCH
  # fetch what this checkout does not have yet, 50 heads at a time, while the budget lasts
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    # GIT_NO_LAZY_FETCH: $WS is a partial clone, where a missing object makes git fetch it from origin one by one, with
    # no time limit (37 silent minutes on 1 Dec, ~950 heads); a head not here is fetched below, in chunks, under the budget
    if GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null; then git -C "$WS" update-ref "refs/batch/open/$n" "$sha"; continue; fi
    chunk+=("+$ref:refs/batch/open/$n")
    if (( ${#chunk[@]} >= 50 )); then
      left=$(( deadline - $(date +%s) )); (( left > 10 )) || break
      timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null || true
      chunk=()
    fi
  done < "$out.heads"
  left=$(( deadline - $(date +%s) ))
  (( ${#chunk[@]} == 0 || left <= 10 )) || timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null || true
  # the commit graph makes each merge-base below quick on this long history (written once, then kept up to date)
  git -C "$WS" config fetch.writeCommitGraph true
  [[ -f $WS/.git/objects/info/commit-graph || -d $WS/.git/objects/info/commit-graphs ]] ||
    timeout 300 git -C "$WS" commit-graph write --reachable --split 2>/dev/null || true
  while read -r n a c; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    sha=$(awk -v r="refs/pull/$n/head" '$2 == r { print $1; exit }' "$out.heads")
    if [[ -z $sha ]]; then echo "$n" >> "$out.nohead"; continue; fi   # no head on GitHub: it cannot land
    if (( $(date +%s) > deadline + 120 )); then echo "$n" >> "$out.missing"; continue; fi   # out of time: not covered
    if ! GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null; then echo "$n" >> "$out.missing"; continue; fi
    # (merge-base exits 1 when the head shares no history with main: such a batch can never land, so it holds nothing;
    # a timeout or another error is "not read")
    mb=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" merge-base refs/batch/main "$sha"); rc=$?
    # (exit 1 means unrelated histories only in a full clone: in a shallow one the shared history may simply be cut
    # off, so it is "not read", never "cannot land")
    if (( rc == 1 )) && [[ $(git -C "$WS" rev-parse --is-shallow-repository 2>/dev/null) == false ]]; then echo "$n" >> "$out.nohead"; continue; fi
    if (( rc != 0 )); then echo "$n" >> "$out.missing"; continue; fi
    GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" diff --name-only --no-renames "$mb" "$sha" |
      awk -v n="$n" -v a="$a" -v c="${c:-}" '{ print $0 "\t" n "\t" a "\t" c }' >> "$out" || return 1
  done < "$queue"
  [[ -s $out.missing ]] && echo "open batches with a head not in the map this pass (not fetched in time): $(wc -l < "$out.missing")" >&2
  [[ -s $out.nohead ]] && echo "open batches with no head on GitHub, or a head sharing no history with main (cannot land, not mapped): $(wc -l < "$out.nohead")" >&2
  unset GIT_NO_LAZY_FETCH
  return 0
}

list_open_batches() {  # $1 file: "<number> <author> <opened>" of the (up to 1,000) oldest open batches, oldest first; fails unless complete
  local page got
  : > "$1" || return 1
  for (( page = 1; page <= 10; page++ )); do
    # one line per result ("-" for a pull request whose title is not a batch), so a short page is the last one
    got=$(timeout 60 gh api -X GET search/issues -f q="repo:$REPO is:pr is:open base:main in:title \"[batch]\"" -f sort=created \
      -f order=asc -f per_page=100 -f page="$page" --jq 'if .incomplete_results then error("incomplete search")
        else (.items[] | if (.title | test("^\\s*\\[batch\\]"; "i")) then "\(.number) \(.user.login) \(.created_at)" else "-" end) end') || return 1
    grep -v '^-$' <<< "$got" | grep . >> "$1"
    (( $(grep -c . <<< "$got") == 100 )) || break
  done
  return 0
}

gap_wait_for() {  # $1 main as fetched: seconds before a landing may push (BATCH_PUSH_GAP after the last batch landing,
                  # this job's or another's: the last batch commit on main)
  local last on w
  [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]] || { echo 0; return; }
  last=$(head -c 20 "${BATCH_PUSH_STAMP:-/dev/null}" 2>/dev/null); [[ $last =~ ^[0-9]+$ ]] || last=0
  on=$(git -C "$WS" log -1 --first-parent --since=1.hour.ago --format=%ct -E --grep='^\[(batch|site)\] ' "$1" 2>/dev/null)
  [[ $on =~ ^[0-9]+$ ]] && (( on > last )) && last=$on
  w=$(( last + BATCH_PUSH_GAP - $(date +%s) )); (( w <= BATCH_PUSH_GAP )) || w=$BATCH_PUSH_GAP; (( w > 0 )) || w=0
  echo "$w"
}

# The ids flagged in the review files the merger reads (tools/flagged_hold.sh) at commit $1, one per line, in a file
# (cached per commit). Fails when a review file is in that tree but cannot be read: the batch job's blob-less clone reads
# file contents from GitHub, which fails under load, and an unreadable file must never count as "nothing flagged".
flags_of() {
  local c out src entry json
  c=$("${G[@]}" rev-parse -q --verify "$1^{commit}") || return 1
  out="$BC/flags.$c"
  [[ -f $out ]] && { printf '%s\n' "$out"; return 0; }
  : > "$out.tmp" || return 1
  for src in content/open_review.json content/community_review.json; do
    entry=$("${G[@]}" ls-tree "$c" -- "$src") || { rm -f "$out.tmp"; return 1; }
    [[ -n $entry ]] || continue   # not in that tree: nothing flagged there
    json=$("${G[@]}" cat-file blob "$(awk '{ print $3 }' <<< "$entry")") || { rm -f "$out.tmp"; return 1; }
    jq -r '(.flagged // {}) | if type == "object" then keys[] else error("flagged is not an object") end' <<< "$json" >> "$out.tmp" ||
      { rm -f "$out.tmp"; return 1; }
  done
  mv -f "$out.tmp" "$out" && printf '%s\n' "$out"
}

flagged_on() {  # $1 commit, $2 statement id: 0 flagged, 1 not flagged, 2 unknown (the review files could not be read)
  local f
  f=$(flags_of "$1") || return 2
  grep -qxF -- "$2" "$f" && return 0
  return 1
}

prerequisite_of() {  # the statement or reduction a submission is checked against (none for a statement)
  local p=$1 id target
  id=$(basename "$p" .lean)
  case "$p" in
    statements/*) return 1 ;;
    reductions/*)
      target=${id%.R*}
      if [[ $target =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$target"; fi ;;
    proofs/*)
      if [[ $id =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$id"; fi ;;
  esac
}

root_of() { local id=$1; while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done; printf '%s\n' "$id"; }

md_cell() {  # text safe in a table cell: no line break, pipe, backtick, mention or HTML
  printf '%s' "$1" | tr '\n\r' '  ' | sed -e 's/\\/\\\\/g' -e 's/|/\\|/g' -e "s/\`/'/g" -e 's/@/\&#64;/g' -e 's/</\&lt;/g' -e 's/>/\&gt;/g'
}
