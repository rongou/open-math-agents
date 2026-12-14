#!/usr/bin/env bash
# Shared by the batch job's two inputs: [batch] pull requests (tools/batch_pr.sh) and submissions received by the site
# (tools/site_batch.sh). Sourced, never run. The functions read the caller's globals at call time: WS (the checkout of
# main), REPO, BC (work dir), G (git -C "$WS"), BATCH_PUSH_GAP/BATCH_PUSH_STAMP (landing gap).

# Every open batch's files, for the filing order between batches: "<path> <number> <author> <opened>" lines in $2, from the
# queue file $1 ("<number> <author> <opened>" lines). Time-boxed (BATCH_MAP_SECONDS, 240): which heads exist comes from
# one ls-remote, only heads not already in this checkout (from earlier passes) are fetched, in chunks, until the budget is
# spent. Batches that cannot land are listed in $2.nohead: no head on GitHub, or a head that shares no history with
# main (an orphan commit: tools/batch_pr.sh never lands it); batches with a head that could not be read in time (not
# fetched, a git timeout or error) in $2.missing; the map covers the others. $2.partial exists when the time budget or a
# failed fetch left heads unfetched (the map is partial this pass, not just one batch unreadable). Returns 1 only when
# nothing could be read; then the batches go ahead without this check (logged), as they do for the batches not covered.
# Each head's file list is kept in $WS/.git/oma-open-map/<sha> once read (a head's own files do not change with main:
# a new push is a new sha), so a later pass, or the site's lane on the same runner, reads only the heads it has not seen;
# reading the heads not yet kept has its own budget (BATCH_MAP_DIFF_SECONDS, 600) after the fetches. BATCH_MAP_KEEP
# (batch-pr.yml: /mnt/oma/open-map) puts that store outside the checkout, where the workflow restores it at the job's
# start and saves it at its end (actions/cache), so a new job starts with the file lists every earlier job read (the
# shared open-batch map) instead of reading ~4,000 heads again: a head whose entry is still right (_open_map_valid:
# whole, and main has not taken any of its commits since) is not fetched at all. The store is a cache only: an entry
# that is missing, damaged or out of date is read again from the head, as before. A head whose files
# cannot be read (a git timeout or error) is "not read" ($2.missing), never a failure of the whole map.
# Order: the batches whose description lists no files ($1.paths, from list_open_batches) are fetched and read first:
# while unread, such a batch holds every later site receipt (tools/site_batch.sh), one that lists its files only those.
# $3 (optional, the site's claim): a file of paths ("<path>" lines) the caller needs: a batch whose description lists
# one of them is read first too, with those that list none (the only batches that can hold the caller's files while
# unread), so a claim's own batches are not left unread behind ~4,000 others when the budget runs out. The others
# follow, in their listed order, as before; without $3, the order is as before.
build_open_paths() {
  local queue=$1 out=$2 nums=() refs=() n a c mb sha ref chunk=() deadline left rc kept files diff_deadline i t step order
  local -A unread=()
  local t0_map=$(date +%s)
  [[ -r $queue ]] || { echo "open batches map: the list $queue cannot be read" >&2; return 1; }
  : > "$out" && : > "$out.missing" && : > "$out.nohead" && rm -f "$out.partial" ||
    { echo "open batches map: cannot write $out" >&2; return 1; }
  while read -r n a c; do [[ $n =~ ^[1-9][0-9]*$ ]] && { nums+=("$n"); refs+=("refs/pull/$n/head"); }; done < "$queue"
  (( ${#nums[@]} )) || return 0
  # the heads: ONE listing of refs/pull/*/head, joined here with the queue. `git ls-remote origin <ref>...` sends no
  # ref-prefix (patterns are tail-matched), so every call downloads GitHub's whole advertisement (~276k pull heads,
  # ~20 MB) and matches each ref against every pattern on the client: the old 400-ref chunks cost ~32 full
  # advertisements per map (12.8k batches) and the client CPU that made "~3,000 refs pass 2 minutes". Tried twice; a
  # failure leaves every batch "not read" (missing, the map partial), as a failed chunk did.
  : > "$out.heads" || return 1
  local listed=0
  for t in 1 2; do
    if timeout "${BATCH_MAP_LS_SECONDS:-180}" git -C "$WS" ls-remote --refs origin 'refs/pull/*/head' > "$out.heads.all"; then
      listed=1; break
    fi
    rm -f "$out.heads.all"; (( t < 2 )) && sleep "${BATCH_MAP_RETRY_SLEEP:-10}"
  done
  if (( listed )); then
    # (in the queue's order: the fetches below take the heads in this order while the budget lasts, so the oldest
    # batches stay first; GitHub's listing is in name order, where #99999 comes after #276000. The chunks kept the
    # queue's order between chunks only, each chunk's heads in name order)
    printf '%s\n' "${refs[@]}" > "$out.want" || return 1
    awk -F'\t' 'FILENAME == ARGV[1] { if (!($0 in want)) { want[$0] = 1; ord[++k] = $0 }; next }
      ($2 in want) && !($2 in line) { line[$2] = $0 }
      END { for (i = 1; i <= k; i++) if (ord[i] in line) print line[ord[i]] }' "$out.want" "$out.heads.all" > "$out.heads" ||
      return 1
    rm -f "$out.heads.all" "$out.want"
  else
    echo "open batches map: the heads of ${#refs[@]} batches could not be listed (2 tries): not read this pass" >&2
    for n in "${nums[@]}"; do unread[$n]=1; done; : > "$out.partial"
  fi
  # main, tried 3 times (one slow answer from GitHub must not void the whole map), fetched after the heads: a head
  # pushed onto a newer main while they were listed then has its merge-base on the main read here
  for t in 1 2 3; do
    timeout "${BATCH_MAP_MAIN_SECONDS:-120}" git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" && break
    (( t < 3 )) || { echo "open batches map: main could not be fetched (3 tries)" >&2; return 1; }
    sleep "${BATCH_MAP_RETRY_SLEEP:-10}"
  done
  kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map}; mkdir -p "$kept" || { echo "open batches map: cannot create $kept" >&2; return 1; }
  # the commit graph makes the checks and each merge-base below quick on this long history (written once, then kept up
  # to date)
  git -C "$WS" config fetch.writeCommitGraph true
  [[ -f $WS/.git/objects/info/commit-graph || -d $WS/.git/objects/info/commit-graphs ]] ||
    timeout 300 git -C "$WS" commit-graph write --reachable --split 2>/dev/null || true
  # the kept entries of the listed heads that are still right (_open_map_valid), and the heads listed when the list is
  # complete (prune_open_map keeps only those)
  local -A good=()
  local checked=""
  while IFS= read -r sha; do
    if [[ $sha =~ ^[0-9a-f]{40}$ ]]; then good[$sha]=1; elif [[ $sha == ok ]]; then checked=1; fi
  done < <(_open_map_valid "$kept" "$out.heads")
  if [[ -n $checked ]]; then   # (an entry of a listed head that is not right goes now: read again below, written anew)
    while IFS= read -r sha; do
      if [[ -z ${good[$sha]:-} && -e $kept/$sha ]]; then rm -f -- "$kept/$sha"; fi
    done < <(awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u)
  else good=(); echo "open batches map: the kept file lists could not be checked: none used this pass" >&2; fi
  (( ${#unread[@]} )) || { awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u > "$kept/.live.tmp" && mv -f "$kept/.live.tmp" "$kept/.live"; } 2>/dev/null || true
  deadline=$(( $(date +%s) + ${BATCH_MAP_SECONDS:-240} ))
  order=$queue
  if [[ -s $queue.paths ]]; then   # the batches that list no files (or a file in $3) first, each group in its listed order
    # (the batches read later: those that list files, none of them one the caller needs)
    awk -F'\t' 'FILENAME == ARGV[1] { if (NF) need[$0] = 1; next } { t[$1] = 1; if ($2 in need) first[$1] = 1 }
      END { for (n in t) if (!(n in first)) print n }' "${3:-/dev/null}" "$queue.paths" > "$out.later" || return 1
    awk -F'\t' 'FILENAME == ARGV[1] { t[$1] = 1; next }
      { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); print ((n in t) ? 1 : 0) "\t" FNR "\t" $0 }' \
      "$out.later" "$out.heads" | sort -t$'\t' -k1,1n -k2,2n | cut -f3- > "$out.heads.t" && mv -f "$out.heads.t" "$out.heads" || return 1
    awk 'FILENAME == ARGV[1] { split($0, f, "\t"); t[f[1]] = 1; next } { print (($1 in t) ? 1 : 0) "\t" FNR "\t" $0 }' \
      "$out.later" "$queue" | sort -t$'\t' -k1,1n -k2,2n | cut -f3- > "$out.order" || return 1
    order=$out.order
  fi
  # Local checks only from here: in this partial clone a missing object is otherwise fetched on demand, one at a time.
  local GIT_NO_LAZY_FETCH=1; export GIT_NO_LAZY_FETCH
  # fetch what this checkout does not have yet, 50 heads at a time, while the budget lasts (a head whose files are kept
  # needs no fetch: its entry is read below)
  # which heads this checkout already has: one git cat-file for all of them (was one git per head: ~4,000-8,000 runs
  # a pass), and their refs in one update-ref. A head whose check fails is fetched below, as before.
  local -A here=() head_of=()
  local t_start=$(date +%s) t_fetch t_read
  while read -r sha ref; do [[ $sha =~ ^[0-9a-f]{40}$ ]] && { n=${ref#refs/pull/}; n=${n%/head}; head_of[$n]=$sha; }; done < "$out.heads"
  awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u |
    GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' 2>/dev/null > "$out.here" || : > "$out.here"
  while read -r sha t; do [[ $t == commit ]] && here[$sha]=1; done < "$out.here"
  rm -f "$out.here"
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    [[ -n ${good[$sha]:-} ]] && continue
    [[ -n ${here[$sha]:-} ]] && printf 'update refs/batch/open/%s %s\n' "$n" "$sha"
  done < "$out.heads" | git -C "$WS" update-ref --stdin 2>/dev/null || true
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    [[ -n ${good[$sha]:-} || -n ${here[$sha]:-} ]] && continue
    # GIT_NO_LAZY_FETCH: $WS is a partial clone, where a missing object makes git fetch it from origin one by one, with
    # no time limit (37 silent minutes on 1 Dec, ~950 heads); a head not here is fetched below, in chunks, under the budget
    chunk+=("+$ref:refs/batch/open/$n")
    if (( ${#chunk[@]} >= 50 )); then
      left=$(( deadline - $(date +%s) )); (( left > 10 )) || { : > "$out.partial"; break; }
      timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null || : > "$out.partial"
      chunk=()
    fi
  done < "$out.heads"
  left=$(( deadline - $(date +%s) ))
  if (( ${#chunk[@]} )); then
    if (( left > 10 )); then timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null || : > "$out.partial"
    else : > "$out.partial"; fi
  fi
  local used=0 fresh=0 line np k
  t_fetch=$(date +%s)
  diff_deadline=$(( $(date +%s) + ${BATCH_MAP_DIFF_SECONDS:-600} ))
  while read -r n a c; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    if [[ -n ${unread[$n]:-} ]]; then echo "$n" >> "$out.missing"; continue; fi   # its head could not be listed
    sha=${head_of[$n]:-}   # (looked up in memory: was one awk over every head per batch)
    if [[ -z $sha ]]; then echo "$n" >> "$out.nohead"; continue; fi   # no head on GitHub: it cannot land
    if [[ -n ${good[$sha]:-} ]]; then   # read before (this job or an earlier one) and still right: its files, as then
      # (read here, no process per batch: _open_map_valid found the entry whole, its paths lines 3 to the end line)
      # (its P path lines exactly, the count in its header, which _open_map_valid checked: a file named "oma-open-map end"
      # is a path like any other; a write that fails fails the map)
      { read -r _ _ _ _ np && read -r _ && [[ $np =~ ^[0-9]{1,9}$ ]] || return 1
        np=$(( 10#$np ))   # (decimal, as _open_map_valid's awk reads it: "010" is 10, not octal 8)
        for (( k = 0; k < np; k++ )); do
          IFS= read -r line || return 1
          printf '%s\t%s\t%s\t%s\n' "$line" "$n" "$a" "${c:-}" || return 1
        done; } < "$kept/$sha" >> "$out" || return 1
      used=$(( used + 1 )); continue
    fi
    if (( $(date +%s) > diff_deadline )); then echo "$n" >> "$out.missing"; : > "$out.partial"; continue; fi   # out of time: not covered
    if ! GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null; then echo "$n" >> "$out.missing"; continue; fi
    # (merge-base exits 1 when the head shares no history with main: such a batch can never land, so it holds nothing;
    # a timeout or another error is "not read")
    mb=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" merge-base refs/batch/main "$sha"); rc=$?
    # (exit 1 means unrelated histories only in a full clone: in a shallow one the shared history may simply be cut
    # off, so it is "not read", never "cannot land")
    if (( rc == 1 )) && [[ $(git -C "$WS" rev-parse --is-shallow-repository 2>/dev/null) == false ]]; then echo "$n" >> "$out.nohead"; continue; fi
    if (( rc != 0 )); then echo "$n" >> "$out.missing"; continue; fi
    # (a diff that fails or times out: this batch is not read, as above; the rest of the map stands)
    files=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" diff --name-only --no-renames "$mb" "$sha") || { echo "$n" >> "$out.missing"; continue; }
    # kept (_open_map_entry): with the merge-base and the head's root commits, so a later read can tell whether main has
    # taken any of the head's commits since (the list would then be wrong)
    _open_map_entry "$kept" "$sha" "$mb" "$files" && fresh=$(( fresh + 1 ))
    [[ -z $files ]] || awk -v n="$n" -v a="$a" -v c="${c:-}" 'NF { print $0 "\t" n "\t" a "\t" c }' <<< "$files" >> "$out" || return 1
  done < "$order"
  t_read=$(date +%s)
  echo "open batches map: $used heads from the kept file lists, $fresh read now (heads listed and checked $(( t_start - t0_map ))s, fetched $(( t_fetch - t_start ))s, read $(( t_read - t_fetch ))s)" >&2
  [[ -s $out.missing ]] && echo "open batches with a head not in the map this pass (not fetched in time): $(wc -l < "$out.missing")" >&2
  [[ -s $out.nohead ]] && echo "open batches with no head on GitHub, or a head sharing no history with main (cannot land, not mapped): $(wc -l < "$out.nohead")" >&2
  unset GIT_NO_LAZY_FETCH
  return 0
}

# The kept file lists (BATCH_MAP_KEEP, the shared open-batch map): "<kept>/<head sha>" files of the form
#   oma-open-map 3 <merge-base> <R> <P>
#   roots <sha> ...             (R shas: the head's root commits, those of <merge-base>..<head> none of whose parents
#                                is in that range: every commit of the head descends from one, so main has taken one
#                                of the head's commits only if it has taken one of these)
#   <path>                      (P lines: the files the head changes against the merge-base, git diff --name-only)
#   oma-open-map end
# Written to a temporary file and renamed. The counts make a cut-off or damaged entry show (_open_map_valid). Bounded
# (BATCH_MAP_KEEP_MAX_PATHS, 1 MB, 1,000 roots), so no one batch can make the map too big to save.
_open_map_entry() {  # $1 kept dir, $2 head, $3 merge-base, $4 files (lines)
  local roots np nr t
  [[ $2 =~ ^[0-9a-f]{40}$ && $3 =~ ^[0-9a-f]{40}$ ]] || return 1
  roots=$(set -o pipefail; GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" rev-list --parents "$3..$2" |
    awk '{ c[$1] = 1; line[NR] = $0 } END { for (i = 1; i <= NR; i++) { n = split(line[i], f, " "); r = 1; for (j = 2; j <= n; j++) if (f[j] in c) r = 0; if (r) print f[1] } }') || return 1
  nr=$(grep -c . <<< "$roots"); np=$(grep -c . <<< "$4")
  (( nr > 0 || np == 0 )) || return 1   # (no commit of its own: the head is on main, and changes nothing)
  # (a head beyond BATCH_MAP_KEEP_MAX_PATHS paths (20,000), 1 MB of paths or 1,000 roots is not kept: read each time)
  (( np <= ${BATCH_MAP_KEEP_MAX_PATHS:-20000} && nr <= 1000 && ${#4} <= 1000000 )) || return 1
  t=$(mktemp "$1/.entry.XXXXXX" 2>/dev/null) || return 1
  { printf 'oma-open-map 3 %s %s %s\nroots%s\n' "$3" "$nr" "$np" "$( [[ -z $roots ]] || printf ' %s' $roots)"
    [[ -z $4 ]] || printf '%s\n' "$4"
    printf 'oma-open-map end\n'; } > "$t" && mv -f "$t" "$1/$2" || { rm -f "$t"; return 1; }
}
# The heads of $2 ("<sha> <ref>" lines) whose entry in $1 can be used, one sha a line: the entry is whole (its header,
# its counts of roots and paths, its last line) and main as fetched (refs/batch/main) has its merge-base but none of
# the head's root commits (then main has none of the head's commits: the list is the one git diff would give now).
# Any other entry is read again from the head. Batched: one awk over all entries, one git cat-file, one update-ref, one
# for-each-ref --merged, each with a time limit; if any step fails, no entry is used (all are read from the heads) and
# the last line "ok" is missing.
_open_map_valid() {
  local kept=$1 heads=$2 f ok=1
  f=$(mktemp -d) || return 0
  ( set -o pipefail
    awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$heads" | sort -u |
      while IFS= read -r h; do if [[ -f $kept/$h && -r $kept/$h && ! -L $kept/$h ]]; then printf '%s\0' "$kept/$h" || exit 1; fi; done > "$f/list" || exit 1
    [[ -s $f/list ]] || { : > "$f/good"; exit 0; }
    # "<head> <merge-base> <root> ..." for each whole entry
    xargs -0 -r awk '
      function done_() { if (cur != "" && ok && nlines == np + 3 && last == "oma-open-map end") print cur, mb, roots }
      FNR == 1 { done_(); cur = FILENAME; sub(/.*\//, "", cur); nlines = 1; last = ""
        ok = (NF == 5 && $1 == "oma-open-map" && $2 == "3" && $3 ~ /^[0-9a-f]{40}$/ && $4 ~ /^(0|[1-9][0-9]*)$/ && $5 ~ /^(0|[1-9][0-9]*)$/ && length($4) <= 9 && length($5) <= 9)
        mb = $3; nr = $4 + 0; np = $5 + 0; roots = ""; next }
      { nlines++; last = $0 }
      FNR == 2 { if ($1 != "roots" || NF != nr + 1) ok = 0; for (i = 2; i <= NF; i++) { if ($i !~ /^[0-9a-f]{40}$/) ok = 0; roots = roots " " $i } next }
      FNR > 2 && FNR <= np + 2 { if ($0 == "" || index($0, "\t")) ok = 0 }
      END { done_() }' < "$f/list" > "$f/e" || exit 1
    [[ -s $f/e ]] || { : > "$f/good"; exit 0; }
    # the merge-bases and roots that are here, then which of them main has (one temporary ref each)
    awk '{ for (i = 2; i <= NF; i++) print $i }' "$f/e" | sort -u |
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' > "$f/types" || exit 1
    (( $(wc -l < "$f/types") == $(awk '{ for (i = 2; i <= NF; i++) print $i }' "$f/e" | sort -u | wc -l) )) || exit 1
    awk '$2 == "commit" { print "update refs/batch/omv/" $1 " " $1 }' "$f/types" > "$f/refs" || exit 1
    : > "$f/merged"
    if [[ -s $f/refs ]]; then
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin < "$f/refs" || exit 1
      GIT_NO_LAZY_FETCH=1 timeout 300 git -C "$WS" for-each-ref --merged=refs/batch/main --format='%(objectname)' refs/batch/omv/ > "$f/merged"; rc=$?
      sed 's/^update /delete /; s/ [0-9a-f]*$//' "$f/refs" | GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin || true
      (( rc == 0 )) || exit 1
    fi
    awk 'FILENAME == ARGV[1] { m[$1] = 1; next }
      { if (!($2 in m)) next; for (i = 3; i <= NF; i++) if ($i in m) next; print $1 }' "$f/merged" "$f/e" > "$f/good" || exit 1
  ) 2>/dev/null || ok=0
  git -C "$WS" for-each-ref --format='delete %(refname)' refs/batch/omv/ 2>/dev/null | git -C "$WS" update-ref --stdin 2>/dev/null
  # (the last line "ok" says the check ran to the end; without it the caller uses no entry and deletes none)
  if (( ok )) && [[ -f $f/good ]]; then cat "$f/good"; echo ok; fi
  rm -rf "$f"
  return 0
}

# The kept file lists, before the workflow saves them: only the entries of the heads in the last complete list
# (<kept>/.live, written by build_open_paths) stay, and nothing else (temporary files, links, directories). Prints
# "<entries> <live heads> <live heads with an entry>" (the workflow saves the map only when it covers most of them).
prune_open_map() {
  local kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map} x entries=0 live=0 covered=0
  [[ -d $kept ]] || { echo "0 0 0"; return 0; }
  [[ -s $kept/.live && -f $kept/.live && ! -L $kept/.live ]] || rm -rf -- "$kept/.live"
  find "$kept" -mindepth 1 -maxdepth 1 -printf '%f\n' 2>/dev/null | while IFS= read -r x; do
    if [[ $x == .live ]]; then continue
    elif [[ ! $x =~ ^[0-9a-f]{40}$ || ! -f $kept/$x || -L $kept/$x ]]; then rm -rf -- "${kept:?}/$x"
    elif [[ -f $kept/.live ]] && ! grep -qxF -- "$x" "$kept/.live"; then rm -f -- "$kept/$x"; fi
  done
  entries=$(find "$kept" -maxdepth 1 -type f -regextype posix-extended -regex '.*/[0-9a-f]{40}' 2>/dev/null | wc -l)
  if [[ -f $kept/.live ]]; then
    live=$(sort -u "$kept/.live" | grep -cE '^[0-9a-f]{40}$')
    covered=$(sort -u "$kept/.live" | while IFS= read -r x; do if [[ -f $kept/$x ]]; then echo; fi; done | wc -l)
  fi
  echo "$entries $live $covered"
}

# $1 file: "<number> <author> <opened>" of EVERY open batch, oldest first; $1.paths: "<number>\t<path>" for the files
# each batch's description lists in its file table (tools/oma.sh writes one: "| `proofs/x.lean` | ... |"), none for a
# batch without one. The author's word only (the map, read from the head, is the truth): used to tell which receipts an
# unread batch may hold back. Returns 1, both files empty, when the list is
# not complete (a search failed after its retries, BATCH_LIST_SECONDS ran out, a window made no progress): no part of
# it can be trusted then (a batch reopened behind the windows is only found at the end).
# GitHub's search returns at most 1,000 results per query (page 11 is an error), and offset pages over a set that changes
# while it is read skip items. So each request is its own window, opened at the last opening time seen
# (created:>=<that time>, sorted by opening, oldest first, page 1): a batch opened in that same second comes again and
# is skipped. A batch reopened, retitled or retargeted to main behind the window while the list is read would be
# missed: each of those changes its update time, so at the end the batches updated since the list began are read (in
# windows of their update time, as above: updated:>=<last update time seen>) and the ones not yet listed are added.
# Search allows 30 requests a minute: requests are spaced by BATCH_LIST_GAP
# (2 s), and a failed one is retried after 1, 2, 3 minutes (BATCH_LIST_RETRY_SLEEP, 60 s), GitHub's advice for a
# rate limit with no reset time given.
list_open_batches() {
  local out=$1 since="" got q last count n a c u rest deadline windows=0 began ulast fail="" fresh
  local -A seen=()
  : > "$out" && : > "$out.paths" || return 1
  deadline=$(( $(date +%s) + ${BATCH_LIST_SECONDS:-900} ))
  began=$(date -u -d "@$(( $(date +%s) - 120 ))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  _lob_search() {  # $1 query, $2 sort -> got: "<number> <author> <opened>" (a batch), then "P <number> <path>" for each
                   # file its description lists, or "- <opened>" lines; sort updated: each line starts with the update time
    local tries=0 pre=""
    [[ $2 == updated ]] && pre='\($u) '
    until got=$(timeout 60 gh api -X GET search/issues -f q="$1" -f sort="$2" -f order=asc -f per_page=100 -f page=1 \
        --jq 'if .incomplete_results then error("incomplete search")
          else (.items[] | .number as $n | .updated_at as $u | if (.title | test("^\\s*\\[batch\\]"; "i"))
            then ("'"$pre"'\($n) \(.user.login) \(.created_at)",
              ([(.body // "") | scan("\\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.\\x27-]+\\.lean)` \\|") | .[0]] | unique[] | "'"$pre"'P \($n) \(.)"))
            else "'"$pre"'- \(.created_at)" end) end'); do
      (( ++tries < 4 )) && (( $(date +%s) + tries * ${BATCH_LIST_RETRY_SLEEP:-60} < deadline )) || return 1
      sleep $(( tries * ${BATCH_LIST_RETRY_SLEEP:-60} ))
    done
  }
  _lob_take() {  # got -> new batches appended to $out (their listed files to $out.paths); count, last (the last opening
                 # time on the page)
    count=0; last=""; fresh=""
    while read -r n a c rest; do
      [[ -n $n ]] || continue
      if [[ $n == P ]]; then [[ -n $fresh && $a == "$fresh" ]] && { printf '%s\t%s\n' "$a" "$c" >> "$out.paths" || return 1; }; continue; fi
      count=$(( count + 1 )); fresh=""
      if [[ $n == - ]]; then last=$a; continue; fi
      last=$c
      [[ $n =~ ^[1-9][0-9]*$ && -z ${seen[$n]:-} ]] || continue
      seen[$n]=1; fresh=$n; printf '%s %s %s\n' "$n" "$a" "$c${rest:+ $rest}" >> "$out" || return 1
    done <<< "$got"
  }
  while :; do
    if (( ++windows > ${BATCH_LIST_WINDOWS:-500} )); then fail="over ${BATCH_LIST_WINDOWS:-500} search windows"; break; fi
    q="repo:$REPO is:pr is:open base:main in:title \"[batch]\""; [[ -z $since ]] || q="$q created:>=$since"
    _lob_search "$q" created || { fail="the search failed 4 times"; break; }
    _lob_take || return 1
    (( count >= 100 )) || break   # a short page: the end
    # a full page: the next window starts at its last opening time, which must have moved on (else over 100 pull
    # requests opened in one second would keep it in place)
    if [[ ! $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then fail="unreadable opening time '$last'"; break; fi
    if [[ $last == "$since" ]]; then fail="over 100 pull requests opened at $last"; break; fi
    if (( $(date +%s) >= deadline )); then fail="out of time (BATCH_LIST_SECONDS)"; break; fi
    since=$last
    sleep "${BATCH_LIST_GAP:-2}"
  done
  if [[ -z $fail ]]; then
    # the batches updated since the list began (reopened, retitled, retargeted behind the window): any not listed yet.
    # In windows of their update time, which only moves forward: one updated again while this is read comes later.
    ulast=$began
    while :; do
      if (( ++windows > ${BATCH_LIST_WINDOWS:-500} )); then fail="over ${BATCH_LIST_WINDOWS:-500} search windows"; break; fi
      sleep "${BATCH_LIST_GAP:-2}"
      _lob_search "repo:$REPO is:pr is:open base:main in:title \"[batch]\" updated:>=$ulast" updated ||
        { fail="the search of updated batches failed 4 times"; break; }
      count=0; last=""; fresh=""
      while read -r u n a c rest; do
        [[ -n $u ]] || continue
        if [[ $n == P ]]; then [[ -n $fresh && $a == "$fresh" ]] && { printf '%s\t%s\n' "$a" "$c" >> "$out.paths" || return 1; }; continue; fi
        count=$(( count + 1 )); last=$u; fresh=""
        [[ $n =~ ^[1-9][0-9]*$ && -z ${seen[$n]:-} ]] || continue
        seen[$n]=1; fresh=$n; printf '%s %s %s\n' "$n" "$a" "$c${rest:+ $rest}" >> "$out" || return 1
      done <<< "$got"
      (( count >= 100 )) || break
      if [[ ! $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ || $last == "$ulast" ]]; then
        fail="the updated batches could not be read past $last"; break
      fi
      if (( $(date +%s) >= deadline )); then fail="out of time (BATCH_LIST_SECONDS)"; break; fi
      ulast=$last
    done
  fi
  if [[ -n $fail ]]; then : > "$out"; : > "$out.paths"; echo "open batches: $fail: list not complete" >&2; return 1; fi
  sort -s -k3,3 "$out" > "$out.t" && mv -f "$out.t" "$out"   # oldest first (a batch added at the end in its place)
}

# The open batches, listed once for every job (shared_open_batches): the loop's 6 shards, the site's lanes and their
# claims each listed all of them with GitHub's search, ~80 requests for ~8,000 batches; from 7 Dec 08:30 GitHub refused
# them (secondary rate limit), the claims died "cannot read the open batches (filing order)" and lane landings stopped.
# Now one job lists, at most once per BATCH_LIST_SHARE_SECONDS (600), and publishes the list as a tag the others read
# with git. Tags: the workflow's token may push them, and no workflow runs on them (as the credit markers); each points
# at a commit of its own with no parent and no workflow file (GitHub refuses the token a ref to a commit that carries
# workflow files):
#   refs/tags/oma-open-batches/list/<at>    a complete list, begun at <at> (epoch seconds): files queue, paths (as
#                                            list_open_batches writes $1 and $1.paths) and meta ("at <at> count <lines>")
#   refs/tags/oma-open-batches/lock/<slot>  the job listing for slot <slot> (<at> / BATCH_LIST_SHARE_SECONDS): a new tag
#                                            is refused when it exists, so one job per slot wins the right to list
# $1: as list_open_batches (its queue file, and $1.paths); sets OPEN_LIST_AT, when the list began (OPEN_LIST_LOCAL=1: listed
# by this call), what the claims take as
# SITE_OPEN_QUEUE_AT (a receipt received after it waits for the next list, tools/site_batch.sh open_listed). Each turn:
# - the newest list under BATCH_LIST_SHARE_SECONDS old: taken;
# - else, unless a listing is under way (the newest lock has no list begun after it, and is younger than a listing's
#   longest run, BATCH_LIST_SECONDS + 180: a lease), the job that takes this slot's lock lists (list_open_batches, as
#   before), publishes and uses its list. Another lock still active once this one is taken (two jobs either side of a
#   slot's edge): this one is freed and the job waits. A lister whose listing failed or could not be published deletes its
#   lock, so the next job takes over at once. Only a job whose clock agrees with GitHub's (30 s) takes the lock;
# - meanwhile the newest list under BATCH_LIST_SHARE_MAX (6600 s: under the claims' 2-hour limit) is taken, stale but safe;
# - else (none that young) the job looks again every BATCH_LIST_SHARE_POLL (20 s), up to BATCH_LIST_SHARE_WAIT (the
#   lease + 600 s; counted again from each new listing seen, up to 3 times). Then it lists by itself, unless a listing
#   is still under way: 1 then (the caller's failure path), never two full listings at once.
# - A job that cannot take a lock (its clock is off, or the lock is refused: not there after the push) and has no young
#   list lists by itself at once, as before sharing.
# A list taken from another job is brought up to date first (_sob_reconcile: the batches updated since, as
# list_open_batches reads them at its end); that search failing, the list is not used (1, as a listing that failed).
# Clocks: lists and locks dated over 60 s ahead of this clock are ignored, and a job publishes only when its clock is
# within 30 s of GitHub's (the Date of an HTTPS answer), so a fast clock cannot date a list after batches it missed.
# A list that fails its checks (meta, line count, line format) is skipped for the next older one. Tags that cannot be
# read (BATCH_LIST_SHARE_LS_TRIES tries within the wait): 1 and a warning, never a listing here (Dec 8: a job listing
# alone ran into GitHub's search limit for 15 minutes and slowed the one listing for all). BATCH_LIST_SHARE=0: no sharing. The lister deletes tags over
# BATCH_LIST_SHARE_KEEP (3600 s) old, keeping the newest list (best effort: a refused delete is logged).
_sob_n() {  # $1 value, $2 default, $3 min, $4 max: a whole number in range, else the default
  [[ ${1:-} =~ ^[0-9]{1,7}$ ]] && (( 10#$1 >= $3 && 10#$1 <= $4 )) && echo $(( 10#$1 )) || echo "$2"
}
shared_open_batches() {
  local out=$1 s max lease wmax poll now refs cands at t r L lk lt bad=" " until cap slot busy seenL="" clock="" nolock=0
  OPEN_LIST_AT=""; OPEN_LIST_LOCAL=0
  : > "$out" && : > "$out.paths" || return 1   # (every return of 1 leaves both empty, as list_open_batches)
  s=$(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400); max=$(_sob_n "${BATCH_LIST_SHARE_MAX:-}" 6600 0 7000)
  lease=$(( $(_sob_n "${BATCH_LIST_SECONDS:-}" 900 1 86400) + 180 ))
  wmax=$(_sob_n "${BATCH_LIST_SHARE_WAIT:-}" $(( lease + 600 )) 0 86400); poll=$(_sob_n "${BATCH_LIST_SHARE_POLL:-}" 20 1 600)
  if [[ ${BATCH_LIST_SHARE:-1} == 0 ]]; then
    _sob_list "$out"; return
  fi
  until=$(( $(date +%s) + wmax )); cap=$(( $(date +%s) + 3 * wmax ))
  while :; do
    if ! refs=$(_sob_ls 'refs/tags/oma-open-batches/*' "$(_sob_n "${BATCH_LIST_SHARE_LS_TRIES:-}" 3 1 10)" "$until"); then
      # (not listed here: a job listing alone runs into GitHub's search limit while the others list or reconcile, and
      # slows the one listing for all, Dec 8: shard 4 listed for 15 minutes and got nothing; the caller's failure path.
      # BATCH_LIST_SHARE=0, the repository variable, turns sharing off if the tags stay unreadable)
      _sob_unread; return 1
    fi
    now=$(date +%s)
    # the lists, newest first: none dated ahead of this clock (over 60 s), none that failed its checks this call
    cands=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
      awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -rn)
    at=""; for t in $cands; do [[ $bad == *" $t "* ]] || { at=$t; break; }; done
    if [[ -n $at ]] && (( now - at < s )); then
      _sob_take_list "$out" "$at"; r=$?
      (( r == 0 )) && return 0
      (( r == 3 )) && return 1   # (GitHub's search refused: listing here would not do better)
      (( r == 2 )) && { bad+="$at "; continue; }   # (fails its checks: the next older one)
    fi
    # a listing under way: the newest lock (slot L; none dated ahead of this clock) with no list begun after it, younger
    # than the lease
    L=$(_sob_locks "$refs" "$s" "$now" | tail -1)
    busy=0
    if [[ -n $L ]] && ! awk -v b=$(( L * s )) '$1 >= b { f = 1 } END { exit !f }' <<< "$cands"; then
      lt=$(_sob_lock_time "$L" "$s"); (( now - lt < lease )) && busy=1
    fi
    # a new listing (another lock) began since this job started waiting: the wait runs from its start (up to 3 waits)
    if (( busy )) && [[ $L != "$seenL" ]]; then
      seenL=$L; (( until < now + wmax )) && until=$(( now + wmax )); (( until <= cap )) || until=$cap
    fi
    slot=$(( now / s ))
    if (( ! busy && ! nolock )) && ! grep -qE "[[:space:]]refs/tags/oma-open-batches/lock/$slot\$" <<< "$refs"; then
      # only a clock that agrees with GitHub's takes the lock (a fast one would hold it, and could not publish)
      [[ -n $clock ]] || { if _sob_clock_ok; then clock=1; else clock=0; fi; }
      if (( ! clock )); then
        nolock=1; echo "open batches: this clock is not within 30 s of GitHub's (or GitHub's is unknown): no lock taken" >&2
      elif _sob_take "refs/tags/oma-open-batches/lock/$slot"; then
        # one lister: another lock still active (taken across a slot's edge, either side of this one; GitHub orders the
        # pushes, so the later of two sees the earlier) -> this one is freed and the job waits (both freed: both try again)
        if ! _sob_other_lock "$slot" "$s" "$lease" "$cands"; then _sob_lead "$out" "refs/tags/oma-open-batches/lock/$slot"; return; fi
        echo "open batches: another job's lock is active: lock/$slot freed, that job lists" >&2
        _sob_push ":refs/tags/oma-open-batches/lock/$slot" || echo "open batches: lock/$slot could not be freed: $SOB_ERR" >&2
        busy=1
      elif ! lk=$(_sob_ls "refs/tags/oma-open-batches/lock/$slot"); then
        _sob_unread; return 1   # (unknown whether another job took it: never a second listing)
      elif [[ -n $lk ]]; then
        busy=1   # (another job took it)
      else
        # not there after a push that failed: refused (a rule, a permission), not taken by another job
        nolock=1; echo "open batches: the lock could not be written (${SOB_ERR:-?})" >&2
      fi
    fi
    # another job lists (or this slot's lister is done): the newest list young enough, meanwhile
    for at in $cands; do
      [[ $bad == *" $at "* ]] && continue
      (( now - at < max )) || break
      _sob_take_list "$out" "$at" ", meanwhile"; r=$?
      (( r == 0 )) && return 0
      (( r == 3 )) && return 1
      (( r == 2 )) && bad+="$at "
    done
    (( nolock )) && { echo "open batches: no young shared list and no lock: listed here" >&2; break; }
    if (( $(date +%s) + poll >= until )); then
      # never beside a listing still under way (its lease): the caller's failure path instead
      (( busy )) && { echo "open batches: no shared list in the wait, a listing still under way: not listed here" >&2; return 1; }
      echo "open batches: no shared list in the wait: listed here" >&2; break
    fi
    sleep $(( poll + RANDOM % 5 ))   # (jitter: two jobs that freed their locks together do not meet again)
  done
  _sob_list "$out" || return 1
  if _sob_shrunk "$out"; then : > "$out"; : > "$out.paths"; OPEN_LIST_AT=""; OPEN_LIST_LOCAL=0; return 1; fi
  _sob_publish "$out"; return 0   # (not published: this job still has its list)
}
_sob_ls() {  # $1 a pattern, $2 tries (1), $3 by (epoch: no try but the first starts after it or runs past it): git ls-remote of
  # the tags (--tags: GitHub sends refs/tags/* only, not the pull requests' refs), each try up to
  # BATCH_LIST_SHARE_LS_SECONDS (60), BATCH_LIST_SHARE_LS_BACKOFF (10 s, times the try) between; the output of the try
  # that succeeded only. Retried only where no lock is held (the lease counts a lister's time from its lock)
  local i tries=${2:-1} by=${3:-0} secs back t out
  # (at most 60 s a try: the lease, after a lock is taken, and the claims' waits count on it)
  secs=$(_sob_n "${BATCH_LIST_SHARE_LS_SECONDS:-}" 60 5 60); back=$(_sob_n "${BATCH_LIST_SHARE_LS_BACKOFF:-}" 10 0 600)
  for (( i = 1; i <= tries; i++ )); do
    t=$secs   # (the first try whole; a later one only within the time left before $3)
    if (( by && i > 1 )); then t=$(( by - $(date +%s) )); (( t > secs )) && t=$secs; (( t >= 5 )) || return 1; fi
    if out=$(timeout -k 5 "$t" git -C "$WS" ls-remote --refs --tags origin "$1" 2>/dev/null); then
      [[ -n $out ]] && printf '%s\n' "$out"; return 0
    fi
    (( i < tries )) || break
    if (( by )) && (( $(date +%s) + back * i + 5 > by )); then return 1; fi
    sleep $(( back * i ))
  done
  return 1
}
_sob_unread() {
  echo "open batches: the shared lists could not be read: not listed here" >&2
  echo "::warning title=Open batches::the shared open-batch list tags could not be read (git ls-remote): no list this time; if it lasts, set the repository variable BATCH_LIST_SHARE=0"
}
_sob_locks() {  # $1 refs, $2 slot length, $3 now: the locks' slots, oldest first, none dated ahead of this clock
  sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/lock/([1-9][0-9]{0,8})$#\1#p' <<< "$1" |
    awk -v lim=$(( ($3 + 60) / $2 )) '$1 <= lim' | sort -n
}
_sob_other_lock() {  # $1 the slot of this job's lock, $2 slot length, $3 lease, $4 the lists' times: 0 when another
  # lock is active (no list begun at or after its slot's start, younger than the lease; none dated ahead)
  local refs L now
  refs=$(_sob_ls 'refs/tags/oma-open-batches/*' 2>/dev/null) || return 0   # (unknown: wait)
  now=$(date +%s)
  for L in $(_sob_locks "$refs" "$2" "$now"); do
    (( L == $1 )) && continue
    (( now - (L + 1) * $2 >= $3 )) && continue   # (taken by its slot's end: older than the lease, no fetch)
    sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
      awk -v b=$(( L * $2 )) '$1 >= b { f = 1 } END { exit !f }' && continue
    (( now - $(_sob_lock_time "$L" "$2") < $3 )) && return 0
  done
  return 1
}
_sob_take_list() {  # $1 out, $2 a list's time, $3 log note: fetched (1: not), checked (2: fails its checks) and brought up
  # to date (3: the search failed, the list older than BATCH_LIST_SHARE_SECONDS; younger, it is used as it is)
  local r
  _sob_fetch "$2" "$1"; r=$?; (( r == 0 )) || return "$r"
  if ! _sob_reconcile "$1" "$2"; then   # (it changes the list only once all is read)
    if (( $(date +%s) - $2 < $(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400) )); then
      echo "open batches: the batches updated since the shared list list/$2 could not be read: used as it is (under BATCH_LIST_SHARE_SECONDS old)" >&2
    else
      echo "open batches: the batches updated since the shared list list/$2 could not be read: not used" >&2; : > "$1"; : > "$1.paths"; return 3
    fi
  fi
  OPEN_LIST_AT=$2
  echo "open batches: the shared list from $(date -u -d "@$2" +%H:%M:%S) ($(wc -l < "$1") batches)${3:-}" >&2
}
_sob_lock_time() {  # $1 slot, $2 slot length: when its lock was taken (its commit's time; unreadable: the slot's end)
  local r="refs/oma/open-lock-$$" t=""
  if timeout -k 5 60 git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/lock/$1:$r" 2>/dev/null; then
    t=$(timeout -k 5 30 git -C "$WS" log -1 --format=%ct "$r" 2>/dev/null); git -C "$WS" update-ref -d "$r" 2>/dev/null
  fi
  [[ $t =~ ^[0-9]+$ ]] && (( t >= $1 * $2 && t < ($1 + 1) * $2 )) || t=$(( ($1 + 1) * $2 - 1 ))
  echo "$t"
}
_sob_lead() {  # $1 out, $2 the lock this job holds: list, publish, prune; a listing that failed, shrank (_sob_shrunk: not
  # used, a failed listing) or was not published frees the lock (the next job takes over at once, not after the lease)
  local r=1
  if _sob_list "$1"; then
    if _sob_shrunk "$1"; then : > "$1"; : > "$1.paths"; OPEN_LIST_AT=""
    else r=0; _sob_publish "$1" && { _sob_prune; return 0; }; fi
  fi
  _sob_push ":$2" || echo "open batches: the lock $2 could not be freed: $SOB_ERR" >&2
  return "$r"
}
_sob_shrunk() {  # $1 a list just made: 0 (and a warning) when it is empty after the newest shared list had over 100
  # batches, or under half of it: a search that answered too little, never shared nor used. Only against a list under
  # BATCH_LIST_SHARE_SHRINK_SECONDS (1800) old: a real drop (a sweep closing many) is taken once that list is older,
  # so the newest list is always replaced in time (meanwhile the jobs use it: it only holds more)
  local refs at r="refs/oma/open-prev-$$" prev n
  refs=$(_sob_ls 'refs/tags/oma-open-batches/list/*' 2>/dev/null) || return 1
  at=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( $(date +%s) + 60 )) '$1 <= lim' | sort -n | tail -1)
  [[ -n $at ]] || return 1
  (( $(date +%s) - at < $(_sob_n "${BATCH_LIST_SHARE_SHRINK_SECONDS:-}" 1800 0 6000) )) || return 1
  timeout -k 5 60 git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/list/$at:$r" 2>/dev/null || return 1
  prev=$(git -C "$WS" log -1 --format=%s "$r" 2>/dev/null | sed -nE 's/^open batches listed at [0-9]+: ([0-9]+)$/\1/p')
  git -C "$WS" update-ref -d "$r" 2>/dev/null
  [[ $prev =~ ^[0-9]+$ ]] || return 1
  n=$(wc -l < "$1") || return 1
  if (( (n == 0 && prev > 100) || n * 2 < prev )); then
    echo "::warning title=Open batches::list_open_batches gave $n batches, the shared list from $(date -u -d "@$at" +%H:%M) had $prev: not used nor shared"
    echo "open batches: $n listed, under half of the $prev of list/$at: not used nor shared (a failed listing)" >&2; return 0
  fi
  return 1
}
_sob_push() {  # git push of the refspecs given, with the token, as batch_pr.sh's landings; SOB_ERR: the error's last lines
  local a=() o
  [[ -n ${GH_TOKEN:-} ]] && a=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
  o=$(timeout -k 5 120 git -C "$WS" "${a[@]}" push -q origin "$@" 2>&1) && return 0
  SOB_ERR=$(printf '%s' "$o" | grep -v 'negotiation' | tail -2 | tr '\n' ' ' | cut -c1-200); return 1
}
_sob_take() {  # $1 the lock's ref: 0 when this job created it
  local e c
  e=$(git -C "$WS" hash-object -t tree -w /dev/null) &&
    c=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$e" \
      -m "open batches: listing (${GITHUB_RUN_ID:-?}/${BATCH_SHARD:-${SHARD:-?}} $$ $RANDOM$RANDOM)") || return 1
  _sob_push "$c:$1"
}
_sob_list() {  # $1: listed here (list_open_batches); OPEN_LIST_AT its start, OPEN_LIST_LOCAL=1
  local at; at=$(date +%s)
  list_open_batches "$1" || return 1
  OPEN_LIST_AT=$at; OPEN_LIST_LOCAL=1
}
_sob_clock_ok() {  # this clock within 30 s of GitHub's (the Date of an HTTPS answer; unreadable: not shown, so no)
  local d g
  d=$(curl -sSI -m 15 https://github.com 2>/dev/null | tr -d '\r' | sed -nE 's/^[Dd]ate: (.*)$/\1/p' | head -1)
  [[ -n $d ]] && g=$(date -u -d "$d" +%s 2>/dev/null) || return 1
  (( $(date +%s) - g <= 30 && g - $(date +%s) <= 30 ))
}
_sob_publish() {  # $1 the list just made (OPEN_LIST_AT): published as refs/tags/oma-open-batches/list/<at> (1: not)
  local q p m tr c n
  n=$(wc -l < "$1") || return 1
  if ! _sob_clock_ok; then echo "open batches: $n listed; not shared (this clock is not within 30 s of GitHub's, or GitHub's is unknown)" >&2; return 1; fi
  q=$(git -C "$WS" hash-object -w "$1") && p=$(git -C "$WS" hash-object -w "$1.paths") &&
    m=$(printf 'at %s count %s\n' "$OPEN_LIST_AT" "$n" | git -C "$WS" hash-object -w --stdin) &&
    tr=$(printf '100644 blob %s\tmeta\n100644 blob %s\tpaths\n100644 blob %s\tqueue\n' "$m" "$p" "$q" | git -C "$WS" mktree) &&
    c=$(git -C "$WS" -c user.name=batch -c user.email=batch@localhost commit-tree "$tr" -m "open batches listed at $OPEN_LIST_AT: $n") ||
    { echo "open batches: the list could not be published (git)" >&2; return 1; }
  if _sob_push "$c:refs/tags/oma-open-batches/list/$OPEN_LIST_AT"; then echo "open batches: $n listed and shared (list/$OPEN_LIST_AT)" >&2; return 0; fi
  echo "open batches: $n listed; the list could not be shared: $SOB_ERR" >&2; return 1
}
_sob_fetch() {  # $1 a list's time, $2 out: the list fetched and checked into $2 and $2.paths (1: not fetched; 2: fails
  # its checks). The checkout is a partial clone (--filter=blob:none): a blob not fetched with the commit is fetched
  # when read, so every read is time-boxed too
  local at=$1 out=$2 r="refs/oma/open-list-$$" meta n
  timeout -k 5 120 git -C "$WS" fetch -q --no-tags origin "+refs/tags/oma-open-batches/list/$at:$r" 2>/dev/null || return 1
  meta=$(timeout -k 5 60 git -C "$WS" cat-file blob "$r:meta" 2>/dev/null) &&
    timeout -k 5 120 git -C "$WS" cat-file blob "$r:queue" > "$out.sob" 2>/dev/null &&
    timeout -k 5 120 git -C "$WS" cat-file blob "$r:paths" > "$out.sob.paths" 2>/dev/null ||
    { git -C "$WS" update-ref -d "$r" 2>/dev/null; rm -f "$out.sob" "$out.sob.paths"; return 1; }
  git -C "$WS" update-ref -d "$r" 2>/dev/null
  n=$(wc -l < "$out.sob")
  if [[ $meta != "at $at count $n" ]] || (( n < $(_sob_n "${BATCH_LIST_SHARE_MIN:-}" 1 0 1000000) )) ||
     grep -qvE '^[1-9][0-9]* [^ ]+ [^ ]+' "$out.sob" ||
     grep -qvE $'^[1-9][0-9]*\t[^\t]+$' "$out.sob.paths"; then
    echo "open batches: the shared list list/$at fails its checks (or is empty): not taken" >&2; rm -f "$out.sob" "$out.sob.paths"; return 2
  fi
  mv -f "$out.sob" "$out" && mv -f "$out.sob.paths" "$out.paths" || return 1
}
# $1 a list taken from another job, begun at $2: brought up to date with the open batches updated since (from $2 - 120 s),
# as list_open_batches reads them at its end: one not on it (closed while the list was made and reopened since,
# retitled or retargeted to main) is added; for each of them, on it or not, the files its description lists now
# replace those listed then (a description edited since). Each search is tried 3 times (BATCH_LIST_SHARE_SYNC_RETRY,
# 20 s, more each time), within BATCH_LIST_SHARE_SYNC_SECONDS (180). 1: not read (the list unchanged).
_sob_reconcile() {
  local out=$1 ulast got count last u n a c rest windows=0 deadline tries w
  local -A seen=() upd=()
  ulast=$(date -u -d "@$(( $2 - 120 ))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  deadline=$(( $(date +%s) + $(_sob_n "${BATCH_LIST_SHARE_SYNC_SECONDS:-}" 180 10 3600) ))
  w=$(_sob_n "${BATCH_LIST_SHARE_SYNC_RETRY:-}" 20 0 600)
  while read -r n _; do [[ -n $n ]] && seen[$n]=1; done < "$out"
  : > "$out.add" || return 1
  local -A tbl=()
  while :; do
    (( ++windows <= 50 )) || return 1
    tries=0
    until got=$(timeout 60 gh api -X GET search/issues -f q="repo:$REPO is:pr is:open base:main in:title \"[batch]\" updated:>=$ulast" \
      -f sort=updated -f order=asc -f per_page=100 -f page=1 \
      --jq 'if .incomplete_results then error("incomplete search")
        else (.items[] | .number as $n | .updated_at as $u | if (.title | test("^\\s*\\[batch\\]"; "i"))
          then ("\($u) \($n) \(.user.login) \(.created_at)",
            ([(.body // "") | scan("\\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.\\x27-]+\\.lean)` \\|") | .[0]] | unique[] | "\($u) P \($n) \(.)"))
          else "\($u) - \(.created_at)" end) end'); do
      (( ++tries < 3 )) && (( $(date +%s) + tries * w < deadline )) || return 1
      sleep $(( tries * w ))
    done
    count=0; last=""
    while read -r u n a c rest; do
      [[ -n $u ]] || continue
      # (a batch's line, then its files: each time a batch comes again, updated again, its files read then replace)
      if [[ $n == P ]]; then [[ $a =~ ^[1-9][0-9]*$ && -n ${upd[$a]:-} ]] && tbl[$a]+=$a$'\t'$c$'\n'; continue; fi
      count=$(( count + 1 )); last=$u
      [[ $n =~ ^[1-9][0-9]*$ ]] || continue
      upd[$n]=1; tbl[$n]=""
      [[ -z ${seen[$n]:-} ]] || continue
      seen[$n]=1; printf '%s %s %s\n' "$n" "$a" "$c" >> "$out.add" || return 1
      echo "open batches: #$n updated since the shared list: added" >&2
    done <<< "$got"
    (( count >= 100 )) || break
    [[ $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ && $last != "$ulast" ]] || return 1
    (( $(date +%s) < deadline )) || return 1
    ulast=$last; sleep "${BATCH_LIST_GAP:-2}"
  done
  # the updated batches' listed files: the ones read last, in place of the ones listed then
  { awk -F'\t' -v u=" ${!upd[*]} " 'index(u, " " $1 " ") == 0' "$out.paths" && printf '%s' "${tbl[@]}"; } > "$out.paths.t" &&
    cat "$out" "$out.add" | sort -s -k3,3 > "$out.t" && mv -f "$out.t" "$out" && mv -f "$out.paths.t" "$out.paths" || return 1
  rm -f "$out.add"
}
_sob_prune() {  # the tags over BATCH_LIST_SHARE_KEEP old, but the newest list: deleted (best effort, one push)
  local keep s now refs newest old=() ref t
  keep=$(_sob_n "${BATCH_LIST_SHARE_KEEP:-}" 3600 600 604800); s=$(_sob_n "${BATCH_LIST_SHARE_SECONDS:-}" 600 60 86400)
  refs=$(_sob_ls 'refs/tags/oma-open-batches/*' 2>/dev/null) || return 0
  now=$(date +%s)
  newest=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' <<< "$refs" |
    awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
  while read -r _ ref; do
    if [[ $ref =~ ^refs/tags/oma-open-batches/list/([1-9][0-9]*)$ ]]; then t=${BASH_REMATCH[1]}; [[ $t == "$newest" ]] && continue
    elif [[ $ref =~ ^refs/tags/oma-open-batches/lock/([0-9]{1,9})$ ]]; then t=$(( 10#${BASH_REMATCH[1]} * s ))
    else continue; fi
    (( now - t > keep )) && old+=(":$ref")   # (one dated ahead of this clock stays: never the newest above)
  done <<< "$refs"
  (( ${#old[@]} )) || return 0
  _sob_push "${old[@]:0:200}" || echo "::warning title=Open batches::${#old[@]} old shared-list tags (refs/tags/oma-open-batches/) could not be deleted: $SOB_ERR"
  return 0
}

gap_wait_for() {  # $1 main as fetched: seconds before a landing may push (BATCH_PUSH_GAP after the last batch landing,
                  # this job's or another's: the last batch commit on main; BATCH_STARVED_GAP while the merger is starved)
  local last on w g t
  [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]] || { echo 0; return; }
  g=$(( 10#$BATCH_PUSH_GAP ))
  # (9 Dec, 14:06-14:37Z: no merger group for 31 min, 2,234 pull requests queued, while [site] landings pushed every
  # ~150-200 s from 14:20Z, once each job's yield for the 14:06:04Z group (BATCH_MERGER_YIELD, 600 s) was over. The
  # merger needs main unmoved from its fetch to its push (~90-180 s once its 180 s gap is over; ~280 s after a refused
  # push). So while its newest group on main (in main's last 200 first-parent commits) was built over BATCH_MERGER_YIELD
  # ago, landings keep BATCH_STARVED_GAP (480 s) apart across jobs, as the push gap does: the merger
  # gets windows, landings go on, fewer and larger. BATCH_STARVED_GAP=0, or BATCH_MERGER_YIELD=0: the push gap alone)
  if [[ ${BATCH_STARVED_GAP:-480} =~ ^[0-9]{1,5}$ ]] && (( 10#${BATCH_STARVED_GAP:-480} > g )) &&
     [[ ${BATCH_MERGER_YIELD:-600} =~ ^[0-9]{1,5}$ ]] && (( 10#${BATCH_MERGER_YIELD:-600} > 0 )); then
    read -r _ t <<< "$(merger_group "$1")"
    if [[ ${t:-} =~ ^[0-9]{1,12}$ ]] && (( $(date +%s) - 10#$t >= 10#${BATCH_MERGER_YIELD:-600} )); then g=$(( 10#${BATCH_STARVED_GAP:-480} )); fi
  fi
  last=$(head -c 20 "${BATCH_PUSH_STAMP:-/dev/null}" 2>/dev/null); [[ $last =~ ^[0-9]+$ ]] || last=0
  on=$(git -C "$WS" log -1 --first-parent --since=1.hour.ago --format=%ct -E --grep='^\[(batch|site)\] ' "$1" 2>/dev/null)
  [[ $on =~ ^[0-9]+$ ]] && (( on > last )) && last=$on
  w=$(( last + g - $(date +%s) )); (( w <= g )) || w=$g; (( w > 0 )) || w=0
  echo "$w"
}

# (A look's time is when its fetch of main STARTED: callers set merger_t0 before it; the group landed after the
# previous look's start, so the opening ends BATCH_MERGER_OPEN after that, not after now: a push starts at most OPEN after
# the group landed, and the merger reads main for its next group ~91 s after its push at the earliest (tools/merger_spacing.sh). BATCH_MERGER_YIELD (600) covers the
# merger's slow cycles, 180 s + up to ~180 s of fetch, build and push.)
# The merger's turn (9 Dec, 07:53:54-08:21:31Z: no pull request merged while the site lanes pushed every ~155 s): the
# merger pushes a group at most every 180 s (.github/merger-push-gap) after its last, fetching main and building the group
# from ~91 s after that at the earliest, and its push is refused when main moved since. A group's commit time is when it was built (up to
# minutes before its push), so it says nothing of when it landed; nor does the first time a job sees it, unless that job
# was looking just before (a job that slept, or just started, sees a group late). So a landing may push only in the
# BATCH_MERGER_OPEN (45) seconds after the previous look started, when this job saw a NEW merger group appear while it was polling (its previous look at
# most BATCH_MERGER_SLICE + 30 s before: the group landed within that), and checks it again right before the push
# (merger_push_ok, after the push was prepared). Otherwise it waits, BATCH_MERGER_SLICE (15) seconds at a time, for the
# next group, at most BATCH_MERGER_YIELD (600) seconds after it first saw the current one (a merger with nothing to
# merge, or stuck, holds nothing back longer); a group built over BATCH_MERGER_IDLE (1800) seconds ago: no turns (the
# merger idle since; such a group first seen late stops its yield at that cutoff). BATCH_MERGER_YIELD=0: off. Only with a push gap (BATCH_PUSH_GAP), as gap_wait_for. State per job:
# BATCH_PUSH_STAMP.merger, "<group sha> <first seen> <open until> <last look>". The merger's group: a merge on main's
# first-parent line whose subject ends in "(#<pull request>)" and is no [batch]/[site] landing, the newest among main's
# last 200 first-parent commits.
merger_params() {
  my_y=${BATCH_MERGER_YIELD:-600}; [[ $my_y =~ ^[0-9]{1,5}$ ]] || my_y=600; my_y=$(( 10#$my_y ))
  my_o=${BATCH_MERGER_OPEN:-45}; [[ $my_o =~ ^[0-9]{1,4}$ ]] || my_o=45; my_o=$(( 10#$my_o ))
  my_sl=${BATCH_MERGER_SLICE:-15}; [[ $my_sl =~ ^[1-9][0-9]{0,3}$ ]] || my_sl=15; my_sl=$(( 10#$my_sl ))
  my_idle=${BATCH_MERGER_IDLE:-1800}; [[ $my_idle =~ ^[1-9][0-9]{0,5}$ ]] || my_idle=1800; my_idle=$(( 10#$my_idle ))
  my_d=${BATCH_MERGER_DONE:-70}; [[ $my_d =~ ^[0-9]{1,4}$ ]] || my_d=70; my_d=$(( 10#$my_d ))
  (( my_o <= my_d - 10 )) || { my_o=$(( my_d - 10 )); (( my_o >= 0 )) || my_o=0; }   # (an opening leaves a push 10 s)
  my_f="${BATCH_PUSH_STAMP:-${BC:-/tmp}/push-stamp}.merger"
  (( my_y > 0 )) && [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]]
}
merger_group() {  # $1 main: "<sha> <commit time>" of the merger's newest group, or nothing
  git -C "$WS" log --first-parent -n 200 --format='%H %ct %P%x09%s' "$1" 2>/dev/null |
    awk -F'\t' '{ n = split($1, h, " ") } n == 4 && $2 !~ /^\[(batch|site)\] / && $2 ~ /\(#[0-9]+\)$/ { print h[1], h[2]; exit }'
}
merger_state() {  # reads $my_f into ms_sha ms_seen ms_open ms_look (decimal; nothing usable: empty / 0)
  local a b c d
  ms_sha=""; ms_seen=0; ms_open=0; ms_look=0
  [[ -r $my_f ]] || return 0
  read -r a b c d < "$my_f" 2>/dev/null || return 0
  [[ $a =~ ^[0-9a-f]{40}$ && $b =~ ^[0-9]{1,12}$ && $c =~ ^[0-9]{1,12}$ && $d =~ ^[0-9]{1,12}$ ]] || return 0
  ms_sha=$a; ms_seen=$(( 10#$b )); ms_open=$(( 10#$c )); ms_look=$(( 10#$d ))
}
merger_yield_for() {  # $1 main as fetched: seconds to wait for the merger's turn (0: none)
  local my_y my_o my_sl my_idle my_d my_f ms_sha ms_seen ms_open ms_look m t now look
  merger_params || { echo 0; return 0; }
  read -r m t <<< "$(merger_group "$1")"
  [[ $m =~ ^[0-9a-f]{40}$ && $t =~ ^[0-9]{1,12}$ ]] || { echo 0; return 0; }
  now=$(date +%s); merger_state
  look=$now; [[ ${merger_t0:-} =~ ^[0-9]{1,12}$ ]] && (( 10#$merger_t0 <= now )) && look=$(( 10#$merger_t0 ))   # (the fetch's start)
  # (the clock stepped back: what was noted is weighed again from now, no opening)
  if (( ms_seen > now || ms_look > look )); then ms_seen=$now; ms_open=0; ms_look=0; fi
  if (( now - 10#$t >= my_idle )); then ms_sha=$m; ms_seen=$now; ms_open=0
  elif [[ $ms_sha != "$m" ]]; then
    # (a new group: an opening only when this job's previous look started just before this one, so the group landed
    # after the previous look's start; it ends BATCH_MERGER_OPEN after that start)
    if (( ms_look > 0 && look - ms_look <= my_sl + 30 )); then ms_open=$(( ms_look + my_o )); else ms_open=0; fi
    ms_sha=$m; ms_seen=$now
  fi
  { printf '%s %s %s %s\n' "$ms_sha" "$ms_seen" "$ms_open" "$look" > "$my_f.$BASHPID" && mv -f "$my_f.$BASHPID" "$my_f" || rm -f "$my_f.$BASHPID"; } 2>/dev/null
  if (( now - 10#$t >= my_idle || now < ms_open || now - ms_seen >= my_y )); then echo 0; return 0; fi
  t=$(( my_y - (now - ms_seen) )); (( t <= my_sl )) || t=$my_sl
  echo "$t"
}
# merger_push_ok <main the prepared push goes on>: 0 when it may go now (checked right before the push), and
# merger_push_s: the seconds the push may take (callers cut their push's timeout to it). Inside an opening the push must
# END by BATCH_MERGER_DONE (70) seconds after the previous look's start (timeout -k 5: killed by 75, leaving GitHub ~15 s
# to finish a push already sent) (the group landed after it; the merger's next
# group reads main from ~91 s after its landing at the earliest, tools/merger_spacing.sh): a push cut there is looked for
# on main as any cut push (took_late / ls-remote). Under 10 s left: no push. Outside openings (no turns, the yield over,
# the merger idle): 150, as before.
merger_push_ok() {
  local my_y my_o my_sl my_idle my_d my_f ms_sha ms_seen ms_open ms_look m t now
  merger_push_s=150
  merger_params || return 0
  read -r m t <<< "$(merger_group "$1")"
  [[ $m =~ ^[0-9a-f]{40}$ && $t =~ ^[0-9]{1,12}$ ]] || return 0
  now=$(date +%s)
  (( now - 10#$t >= my_idle )) && return 0
  merger_state
  [[ $ms_sha == "$m" ]] || return 1   # (a group not weighed yet: merger_yield_for first)
  (( now - ms_seen >= my_y )) && return 0
  (( now < ms_open )) || return 1
  merger_push_s=$(( ms_open - my_o + my_d - now ))
  (( merger_push_s >= 10 )) || { merger_push_s=150; return 1; }
  (( merger_push_s <= 150 )) || merger_push_s=150
}

# A landing's own cap on its waits for the merger's turn: BATCH_LAND_YIELD_CAP (600) seconds from its FIRST real wait
# (land_yield_stamp), then it pushes as outside any turn (0: no cap of its own, the 90 waits' cap alone, as before).
# merger_yield_for counts its BATCH_MERGER_YIELD from the newest group it saw, so with groups ~3 min apart it never ran
# out, and a landing that missed the 45 s opening (its fetch and plan take longer) waited until the 90-wait cap, ~35 min
# (12 Dec: the site lanes, fixed by the same cap in tools/site_batch.sh: [site] 38 -> 98 files/h the next hour). No
# wait yet (an opening, a push gap, a starved or idle merger) uses none of it. land_yield_t0: the caller's, 0 per landing.
land_yield_capped() {  # 0 while this landing may still wait
  local y=${BATCH_LAND_YIELD_CAP:-600}
  [[ $y =~ ^[0-9]{1,5}$ ]] || y=600
  (( 10#$y > 0 && ${land_yield_t0:-0} > 0 )) || return 0
  (( $(date +%s) - land_yield_t0 < 10#$y ))
}
land_yield_stamp() { (( ${land_yield_t0:-0} > 0 )) || land_yield_t0=$(date +%s); }

# The ids flagged in the review files the merger reads (tools/flagged_hold.sh) at commit $1, one per line, in a file
# (cached per commit). Fails when a review file is in that tree but cannot be read: the batch job's blob-less clone reads
# file contents from GitHub, which fails under load, and an unreadable file must never count as "nothing flagged".
# FLAGS_CACHE_ONLY=1 (tools/site_batch.sh, a wave under its time kept for the checks here): the cache only, never a
# read of a blob (which has no time limit): not cached, it fails (unknown), so the caller's own bounded read decides.
flags_of() {
  local c out src entry json
  c=$("${G[@]}" rev-parse -q --verify "$1^{commit}") || return 1
  out="$BC/flags.$c"
  [[ -f $out ]] && { printf '%s\n' "$out"; return 0; }
  [[ ${FLAGS_CACHE_ONLY:-0} == 1 ]] && return 1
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

# (tools/batch_pr.sh --land-group: its planned chain, $chainf, members ("<pr>:<commit>"), tip)
# group_rebase <plan's main> <main now>: the planned group's chain made again on <main now>, in seconds, when main's change
# since the plan touches none of what the plan read: the files the chain lands ($chainf), their prerequisites (their
# statements or reductions: whether they are on main, unchanged), and the review files (the flags). Each member's commit
# again with the same files, the same pull request head as second parent and the same message, on the one before
# (members, tip updated). 1: planned again (main touched one of them, or a git step failed)
group_rebase() {
  local from=$1 to=$2 ch watch p pre m n c prev idx tree msg st mode blob path dt rc out=()
  (( ${#members[@]} )) && [[ -s $chainf ]] || return 1   # (no chain to make again: planned again)
  git -C "$WS" merge-base --is-ancestor "$from" "$to" 2>/dev/null || return 1
  ch=$(git -C "$WS" diff --name-only --no-renames "$from" "$to" 2>/dev/null) || return 1
  watch=$'content/open_review.json\ncontent/community_review.json'
  while read -r p; do
    [[ -n $p ]] || continue; watch+=$'\n'"$p"
    while pre=$(prerequisite_of "$p"); do watch+=$'\n'"$pre"; p=$pre; done
  done < "$chainf"
  if [[ -n $ch ]]; then
    rc=0; grep -qxF -f <(printf '%s\n' "$watch") <<< "$ch" || rc=$?
    (( rc == 1 )) || return 1   # (0: main touched what the plan read; 2: grep failed: planned again either way)
  fi
  prev=$to
  for m in "${members[@]}"; do
    n=${m%%:*}; c=${m#*:}
    # (the member's own change, read whole first: a failed or empty read is planned again, never a partial commit)
    dt=$(git -C "$WS" diff-tree -r --no-renames --no-commit-id "$c^1" "$c" 2>/dev/null) && [[ -n $dt ]] || return 1
    idx=$(mktemp "${BC}.idx.XXXXXX") || return 1
    GIT_INDEX_FILE=$idx git -C "$WS" read-tree "$prev" || { rm -f "$idx"; return 1; }
    while IFS=$'\t' read -r st path; do
      read -r _ mode _ blob st <<< "$st"
      case $st in
        A|M) GIT_INDEX_FILE=$idx git -C "$WS" update-index --add --cacheinfo "$mode,$blob,$path" || { rm -f "$idx"; return 1; } ;;
        D) GIT_INDEX_FILE=$idx git -C "$WS" update-index --force-remove -- "$path" || { rm -f "$idx"; return 1; } ;;
        *) rm -f "$idx"; return 1 ;;
      esac
    done <<< "$dt"
    # (--missing-ok: the blobs main landed meanwhile are not here in the blob-less clone, and the tree needs none of them)
    tree=$(GIT_INDEX_FILE=$idx git -C "$WS" write-tree --missing-ok) || { rm -f "$idx"; return 1; }
    rm -f "$idx"
    msg=$(git -C "$WS" log -1 --format=%B "$c") || return 1
    c=$(git -C "$WS" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
      commit-tree "$tree" -p "$prev" -p "$(git -C "$WS" rev-parse "$c^2")" -m "$msg") || return 1
    out+=("$n:$c"); prev=$c
  done
  members=("${out[@]}"); tip=$prev
  echo "$(date -u +%H:%M:%S) main moved since the plan (${from:0:10}..${to:0:10}, nothing the plan read): the chain made again on it" >&2
}
# group_open_same: 0 when every member's pull request is still open, on main, at the head it was checked at (as
# head_still_checked, read again right before the push); 1 when one was closed, retargeted or moved (planned again); 2 when
# one could not be read (the plan kept, tried again). The members are read at once, each read cut at BATCH_OPEN_READ_S
# (15 s): eight one after another outlast the merger's opening (45 s).
group_open_same() {
  local m t=${BATCH_OPEN_READ_S:-15} rc=0 pids=() ns=() wants=() st=() i dir
  (( ${#members[@]} )) || return 1
  [[ $t =~ ^[0-9]{1,3}$ ]] && (( 10#$t > 0 )) || t=15
  for m in "${members[@]}"; do   # every head first (a member that cannot be read here: planned again)
    ns+=("${m%%:*}"); wants+=("$(git -C "$WS" rev-parse --verify -q "${m#*:}^2" 2>/dev/null)") || return 1
  done
  dir=$(mktemp -d "$BC.open.XXXXXX") || return 2   # this call's own answers only
  for i in "${!ns[@]}"; do
    ( timeout -k 1 "$(( 10#$t ))" bash -c 'gh "$@"' _ api "repos/$REPO/pulls/${ns[$i]}" > "$dir/$i.part" 2> /dev/null &&
      mv -f -- "$dir/$i.part" "$dir/$i.json" ) &
    pids+=("$!")
  done
  for i in "${!pids[@]}"; do st[$i]=0; wait "${pids[$i]}" || st[$i]=$?; done
  for i in "${!ns[@]}"; do
    if (( st[i] )) || ! jq -e 'type == "object" and (.head.sha | type == "string")' "$dir/$i.json" > /dev/null 2>&1; then rc=2; continue; fi
    jq -e --arg h "${wants[$i]}" '.state == "open" and .head.sha == $h and .base.ref == "main"' "$dir/$i.json" > /dev/null || { rc=1; break; }
  done
  rm -rf -- "$dir"
  return "$rc"
}
# group_tried <tip>: notes a push about to be tried (tried+=, with the members and each member's land.try.sh as they are
# now, or that it has none); 1 when the note could not be written whole (not pushed then)
group_tried() {
  local m n d="$BC.tried.${#tried[@]}"
  rm -rf -- "$d" && mkdir -p "$d" || return 1
  printf '%s\n' "${members[@]}" > "$d/members" || return 1
  for m in "${members[@]}"; do
    n=${m%%:*}
    if [[ -f $BC.$n/land.try.sh ]]; then cp -- "$BC.$n/land.try.sh" "$d/land.try.$n.sh" || return 1
    else : > "$d/none.$n" || return 1; fi
  done
  : > "$d/whole" || return 1
  tried+=("$1")
}
# group_took_late <main>: 0 when a push tried earlier is on <main> (its answer lost): the members and records of that push
# are restored (what it pushed is what lands, is credited and reported), the newest such push first; 2 when such a push
# is on main but its records could not be restored (nothing restored: not reported as landed, left for a later pass)
group_took_late() {
  local k m n d ms=()
  for (( k = ${#tried[@]} - 1; k >= 0; k-- )); do
    git -C "$WS" merge-base --is-ancestor "${tried[$k]}" "$1" 2>/dev/null || continue
    d="$BC.tried.$k"
    { [[ -f $d/whole ]] && mapfile -t ms < "$d/members" && (( ${#ms[@]} )); } || { echo "$(date -u +%H:%M:%S) a group push tried before (${tried[$k]:0:10}) is on main, but its records are lost" >&2; return 2; }
    for m in "${ms[@]}"; do
      n=${m%%:*}
      if [[ -f $d/land.try.$n.sh ]]; then cp -- "$d/land.try.$n.sh" "$BC.$n/land.try.sh.r" || return 2
      elif [[ -f $d/none.$n ]]; then rm -f -- "$BC.$n/land.try.sh.r"
      else return 2; fi
    done
    for m in "${ms[@]}"; do
      n=${m%%:*}
      if [[ -f $d/land.try.$n.sh ]]; then mv -f -- "$BC.$n/land.try.sh.r" "$BC.$n/land.try.sh" || return 2
      else rm -f -- "$BC.$n/land.try.sh" || return 2; fi
    done
    members=("${ms[@]}"); tip=${tried[$k]}
    echo "$(date -u +%H:%M:%S) a group push tried before (${tip:0:10}) is on main: its answer was lost" >&2
    return 0
  done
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

# CHECK_MEM_ALONE (default 13G): the memory cap of a check the runner runs alone (a second try, alone), where
# CHECK_MEM (6G) is the cap of checks that share it. check-proof.yml checks one file on the same 16 GB runner uncapped,
# so a proof that needs 6-13 GB is accepted there and must not fail here every time it is checked again alone.
# A value that is not a size systemd takes (as CHECK_MEM, tools/batch_check.sh sandbox()) is taken as 13G; without a
# valid CHECK_MEM (no cap) none is set.
# (tools/batch_check.sh has its own copy: it stands alone.)
alone_mem() { local m=${CHECK_MEM_ALONE:-13G}
  [[ ${CHECK_MEM:-} =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || { echo ""; return; }
  [[ $m =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || m=13G; echo "$m"; }
