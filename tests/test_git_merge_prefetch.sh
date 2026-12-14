#!/usr/bin/env bash
# Exercise the ordinary writer against a real local origin. Only the clock,
# transport latency, and private spool location are replaced.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
fixture=$(cd "$fixture" && pwd -P)
trap 'rm -rf -- "$fixture"' EXIT
export REAL_GIT=$(command -v git) REAL_DATE=$(command -v date)
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=t@example.test GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=t@example.test
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE OMA_ORDER_MODE OMA_WRITER_PG_URL
export REMOTE="$fixture/origin.git"
git init -q --bare -b main "$REMOTE"
git init -q -b main "$fixture/seed"
cd "$fixture/seed"
mkdir -p proofs
echo base > proofs/base.lean
git add .; git commit -qm base
first=$(git rev-parse HEAD)
git push -q "$REMOTE" main
for i in 1 2 3 4 5 6 7 8; do
  git checkout -q --detach "$first"
  echo "proof $i" > "proofs/p$i.lean"
  git add .; git commit -qm "proof $i"
  heads[$i]=$(git rev-parse HEAD)
  git update-ref "refs/oma/req/$i" "${heads[i]}"
  git push -q "$REMOTE" "HEAD:refs/pull/$i/head"
done
git checkout -q main
echo simultaneous > proofs/concurrent.lean
git add .; git commit -qm concurrent
git push -q "$REMOTE" HEAD:refs/heads/concurrent
export CONCURRENT=$(git rev-parse HEAD) OTHER_HEAD=${heads[4]}
mkdir "$fixture/bin"
cat > "$fixture/bin/psql" <<'SH'
#!/bin/sh
touch "$STATE/psql-called"
exit 1
SH
cat > "$fixture/bin/date" <<'SH'
#!/bin/sh
t=$(cat "$STATE/clock")
case "$*" in
  +%s) echo "$t" ;;
  +%s%N) echo "${t}000000000" ;;
  +%s.%N) echo "${t}.000000000" ;;
  *) exec "$REAL_DATE" "$@" ;;
esac
SH
cat > "$fixture/bin/sleep" <<'SH'
#!/bin/sh
now=$(($(cat "$STATE/clock") + $1))
echo "$now" > "$STATE/clock"
delay=28
[ "$CASE" != shared-outgrows-filter ] || delay=78
if [ "$now" -ge "$((DUE - delay))" ] && [ -d "$STATE/wave" ]; then
  mv "$STATE"/wave/* "$STATE/oma-merge-spool/req/" && rmdir "$STATE/wave" || exit 1
fi
if [ "$CASE" = shared-race ] && [ -f "$STATE/prefetched-off-lock" ] && [ ! -f "$STATE/next-turn" ]; then
  (
    exec 6> "$STATE/oma-git-merge-main.lock"
    flock -n 6 || exit 1
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/heads/main "$CONCURRENT" &&
      "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/pull/2/head "$OTHER_HEAD" || exit 1
    echo "$now" > "$STATE/oma-last-group-push"
    echo $((now + 180)) > "$STATE/next-turn"
  ) || exit 1
fi
if [ "$now" -ge "$DUE" ] && [ -f "$STATE/late" ]; then
  if [ "$CASE" = shared-prefix-row ] && [ ! -f "$STATE/changed-row" ]; then
    # Same request name with a different commit message invalidates the prefix.
    mv "$STATE/changed-request" "$STATE/oma-merge-spool/req/1900000001000000004.4.1"
    touch "$STATE/changed-row"
  fi
  if [ "$CASE" = changed ] || [ "$CASE" = shared-prefix-moved ]; then
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/heads/main "$CONCURRENT" &&
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/pull/2/head "$OTHER_HEAD" &&
    "$REAL_GIT" --git-dir="$REMOTE" update-ref -d refs/pull/3/head || exit 1
  fi
  if [ "$CASE" = shared-prefix-pool-moved ]; then
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/pull/1/head "$OTHER_HEAD" || exit 1
  fi
  if [ "$CASE" = shared-prefix-late ]; then
    mv "$STATE/late" "$STATE/oma-merge-spool/req/1900000002000000006.6.1"
  fi
  case "$CASE" in late|late-unavailable|changed) mv "$STATE/late" "$STATE/oma-merge-spool/req/1900000001000000004.4.1" ;; esac
fi
SH
cat > "$fixture/bin/git" <<'SH'
#!/bin/sh
now=$(cat "$STATE/clock")
case " $* " in
  *" --no-lazy-fetch cat-file --batch-check="*)
    if [ "$CASE" = shared-slot-probe-fail ] && [ ! -e "$STATE/probe-failed" ]; then
      touch "$STATE/probe-failed"
      exit 1
    fi ;;
  *" fetch "*"file://"*"/gm-objects."*)
    echo "local-batch" >> "$STATE/events"
    case "$CASE" in shared-slot-fail|shared-slot-mixed-fail) exit 1 ;; esac ;;
  *" fetch "*" origin refs/pull/1/head ")
    echo "single-head" >> "$STATE/events" ;;
  *" --no-lazy-fetch ls-tree "*proofs/p1.lean" ")
    if [ "$CASE" = shared-prefix-pool-incomplete ]; then exit 1; fi ;;
  *" fetch "*" origin refs/pull/2/head ")
    echo "remote-only-2" >> "$STATE/events" ;;
  *" fetch "*" origin refs/pull/2/head refs/pull/3/head "*)
    echo "remote-heads" >> "$STATE/events" ;;
  *" fetch "*":refs/oma/paced-growth/"*)
    echo "growth $now" >> "$STATE/events"
    case "$*" in *refs/heads/main*|*refs/pull/[123]/head*) exit 1 ;; esac
    if [ "$CASE" = growth-fallback ]; then exit 1; fi
    echo $((now + 10)) > "$STATE/clock" ;;
  *" fetch "*" origin refs/pull/4/head ")
    if [ "$CASE" = late-unavailable ]; then
      echo "unavailable $now" >> "$STATE/events"
      exit 1
    fi ;;
  *" fetch "*":refs/oma/paced/"*|*" fetch "*"refs/heads/main:refs/oma/main"*)
    echo "fetch $now" >> "$STATE/events"
    case "$CASE" in shared-salvage-*)
      if [ "$now" -ge "$DUE" ]; then exit 1; fi ;;
    esac
    case "$CASE" in shared-live-*)
      if [ "$now" -ge "$DUE" ] && { [ ! -e "$STATE/read-failed" ] || [ "$CASE" = shared-live-blocked ]; }; then
        touch "$STATE/read-failed"
        echo "failed-live-fetch" >> "$STATE/events"
        exit 1
      fi ;;
    esac
    case "$CASE" in shared*)
      if [ "$now" -lt "$DUE" ]; then
        (
          exec 5> "$STATE/oma-merge-spool/ordinary-leader.lock" 6> "$STATE/oma-git-merge-main.lock"
          if flock -n 5; then exit 1; fi
          flock -n 6 && touch "$STATE/prefetched-off-lock"
        ) || exit 1
      fi ;;
    esac
    case "$CASE" in shared-slot-*) [ "$now" -ge "$DUE" ] || exit 1 ;; esac
    if { [ "$CASE" = cold ] && [ "$now" -lt "$DUE" ]; } ||
       { [ "$CASE" = unreadable ] && [ "$now" -ge "$DUE" ]; }; then exit 1; fi
    echo $((now + 60)) > "$STATE/clock" ;;
  *" ls-remote --refs "*)
    echo "read $now" >> "$STATE/events"
    echo $((now + 3)) > "$STATE/clock"
    case "$CASE" in
      read-fallback|unreadable|shared-live-blocked|shared-salvage-*) exit 1 ;;
      shared-live-retry) [ -e "$STATE/read-failed" ] || exit 1 ;;
    esac ;;
  *" push "*)
    echo "push $now" >> "$STATE/events"
    if [ "$CASE" = push-race ] && [ ! -e "$STATE/raced" ]; then
      "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/heads/main "$CONCURRENT" || exit 1
      touch "$STATE/raced"
    fi
    echo $((now + 50)) > "$STATE/clock" ;;
esac
exec "$REAL_GIT" "$@"
SH
chmod +x "$fixture"/bin/*
export DUE=1900000180
request() {
  printf '%s\t%s\tproofs/p%s.lean\tnew\t%s\t%s\t%s\n' "$1" "${heads[$1]}" "$1" "$$" \
    "$(printf 'proof %s' "$1" | base64 -w0)" "${2:-$fixture/seed/.git}"
}
for CASE in steady late late-unavailable changed cold read-fallback unreadable push-race shared shared-race growth shared-growth growth-fallback shared-prefix shared-prefix-late shared-prefix-moved shared-prefix-row shared-prefix-pool shared-prefix-pool-moved shared-prefix-pool-mismatch shared-prefix-pool-expired shared-prefix-pool-draft shared-prefix-pool-local shared-prefix-pool-incomplete shared-alt shared-alt-moved shared-outgrows-filter shared-live-retry shared-live-blocked shared-clean-turn shared-small-turn shared-salvage-oldest shared-salvage-stale shared-salvage-missing shared-salvage-reserved shared-slot-batch shared-slot-stale shared-slot-fail shared-slot-missing shared-slot-mixed-fail shared-slot-few shared-slot-probe-fail; do
  export CASE STATE="$fixture/$CASE"
  work="$STATE/work_1"; q="$STATE/oma-merge-spool"
  mkdir -p "$work" "$q/req" "$q/res"
  git --git-dir="$REMOTE" update-ref refs/heads/main "$first"
  for i in 2 3; do
    git --git-dir="$REMOTE" update-ref "refs/pull/$i/head" "${heads[i]}"
    request "$i" > "$q/req/190000000100000000$i.$i.1"
  done
  git --git-dir="$REMOTE" update-ref refs/pull/1/head "${heads[1]}"
  if [[ $CASE == shared-slot-* ]]; then
    for i in 2 3 4 5; do
      git init -q "$work/base_$i"
      git -C "$work/base_$i" fetch -q --depth=1 "file://$REMOTE" "refs/pull/$i/head:refs/oma/req/$i"
      request "$i" "$work/base_$i/.git" > "$q/req/190000000100000000$i.$i.1"
    done
    case "$CASE" in
      shared-slot-stale)
        git -C "$work/base_2" fetch -q --depth=1 "file://$REMOTE" "+refs/pull/3/head:refs/oma/req/2" ;;
      shared-slot-missing|shared-slot-mixed-fail|shared-slot-few)
        git -C "$work/base_2" update-ref -d refs/oma/req/2
        if [[ $CASE == shared-slot-few ]]; then git -C "$work/base_4" update-ref -d refs/oma/req/4; fi ;;
    esac
  fi
  if [[ $CASE == shared-salvage-* ]]; then
    for i in 4 5 6; do request "$i" > "$q/req/190000000100000000$i.$i.1"; done
  fi
  if [[ $CASE == shared-prefix* ]]; then
    for i in 4 5; do request "$i" > "$q/req/190000000100000000$i.$i.1"; done
    request 4 | awk -F'\t' -v OFS='\t' -v title="$(printf 'new title' | base64 -w0)" '{$6=title; print}' > "$STATE/changed-request"
  fi
  if [[ $CASE == shared-outgrows-filter ]]; then
    request 4 > "$q/req/1900000001000000004.4.1"
    mkdir "$STATE/wave"
    for i in 5 6 7 8; do request "$i" > "$STATE/wave/190000000100000000$i.$i.1"; done
  fi
  if [[ $CASE == *growth* ]]; then
    mkdir "$STATE/wave"
    for i in 4 5 6; do request "$i" > "$STATE/wave/190000000100000000$i.$i.1"; done
  fi
  if [[ $CASE == late-unavailable ]]; then request 4 - > "$STATE/late"; else request 4 > "$STATE/late"; fi
  if [[ $CASE == shared-prefix-late ]]; then request 6 > "$STATE/late"; fi
  git clone -q --depth=1 --single-branch "file://$REMOTE" "$work/base"
  mkdir -p "$work/base/tools" "$work/base/.github"
  cp "$root"/tools/{merger_spacing.sh,verify_writer_head.py,prooflen.py} "$work/base/tools/"
  if [[ $CASE == shared-prefix* || $CASE == shared-slot-* ]]; then
    cp "$root/tools/group_commits.py" "$work/base/tools/"
    echo 'use 54 2000000000' > "$work/base/.github/merger-group-build"
  elif [[ $CASE == shared-outgrows-filter ]]; then
    echo 'use-small 4 2000000000' > "$work/base/.github/merger-filtered-groups"
  elif [[ $CASE == shared-salvage-* ]]; then
    # Model an unavailable full advertisement, using real origin refs for the
    # oldest three. Require the same live response shape as the Git helper.
    cat > "$work/base/tools/verify_writer_head.py" <<'PYTHON'
import os
import subprocess
import sys

refs = ["refs/heads/main", *(f"refs/pull/{n}/head" for n in (1, 2, 3))]
if sys.argv[1:] != ["--group", *refs]:
    sys.exit(1)
with open(os.environ["STATE"] + "/prefix-probes", "a") as out:
    print("prefix", file=out)
for ref in refs:
    source = ref
    if ref == "refs/pull/2/head":
        if os.environ["CASE"] == "shared-salvage-missing":
            continue
        if os.environ["CASE"] == "shared-salvage-stale":
            source = "refs/pull/4/head"
    oid = subprocess.check_output([os.environ["REAL_GIT"], "--git-dir", os.environ["REMOTE"],
                                   "rev-parse", "--verify", source], text=True).strip()
    print(oid, ref, sep="\t")
PYTHON
  elif [[ $CASE == shared-alt* ]]; then
    # Keep a two-parent test merge at the origin after the pull head disappears.
    merge=$(git -C "$fixture/seed" -c user.name=test -c user.email=t@t commit-tree \
      "$(git -C "$fixture/seed" rev-parse "${heads[1]}^{tree}")" -p "$first" -p "${heads[1]}" -m test)
    git --git-dir="$REMOTE" update-ref -d refs/pull/1/merge
    git -C "$fixture/seed" push -q "$REMOTE" "$merge:refs/pull/1/merge"
    git --git-dir="$REMOTE" update-ref -d refs/pull/1/head
    echo 'use 54 2000000000' > "$work/base/.github/merger-head-reads"
    # Model GitHub's independent live reply. The Python tests cover its inputs.
    cat > "$work/base/tools/verify_writer_head.py" <<'PYTHON'
from pathlib import Path
import os, sys
if sys.argv[1:] != ["--alternate", "1"]:
    sys.exit(1)
state = Path(os.environ["STATE"])
if (state / "alt-confirmed").exists() and os.environ["CASE"] == "shared-alt-moved":
    sys.exit(1)
with (state / "alt-confirmed").open("a") as out:
    out.write("checked\n")
print(os.environ["HEAD_SHA"] + "\trefs/pull/1/head")
PYTHON
  fi
  echo 180 > "$work/base/.github/merger-push-gap"
  sed 's|/tmp/oma-|"$STATE"/oma-|g' "$root/tools/git_merge.sh" > "$work/writer.sh"
  echo 1900000000 > "$STATE/clock"; cp "$STATE/clock" "$STATE/oma-last-group-push"
  rc=0
  (cd "$work" || exit 1
   if [[ $CASE == shared* ]]; then
     export OMA_WRITER_SPACING=1 GITHUB_WORKSPACE="$work" OMA_WRITER_CLOCK="$STATE/oma-last-group-push"
     if [[ $CASE == shared-prefix-pool* ]]; then
       export OMA_ORDER_MODE=use OMA_WRITER_READY=yes
       mv base "$STATE/base_1"
       ln -s "$STATE/base_1" base
       echo 'use 16 2000000000' > base/.github/merger-group-fetch
       echo 'use 1600000000' > base/.github/merger-writer-receipts
       echo "proof 1" > checked.lean
       case "$CASE" in
         *-expired) echo 'use 16 1600000000' > base/.github/merger-group-fetch ;;
         *-draft) export OMA_WRITER_READY=no ;;
         *-mismatch) echo "unrelated bytes" > checked.lean ;;
       esac
       cp checked.lean base/proofs/p1.lean
       if [[ $CASE == *-local ]]; then echo "changed" > checked.lean; fi
     fi
     if [[ $CASE == shared-clean-turn || $CASE == shared-small-turn ]]; then
       # The preceding 50-second ordinary push ended at 1900000000.
       echo '1899999950 1900000000' > "$OMA_WRITER_CLOCK.ordinary"
       # The early turn needs a full wave (MERGER_EARLY_MIN_GROUP, default 36); this fixture's group is small.
       [[ $CASE == shared-small-turn ]] || export MERGER_EARLY_MIN_GROUP=1
     elif [[ $CASE != shared-salvage-* || $CASE == shared-salvage-reserved ]]; then
       echo "$((DUE + 14))" > "$work/writer-next-push"
     fi
   fi
   PATH="$fixture/bin:$PATH" REPO=fixture/repo PR=1 HEAD_SHA=${heads[1]} \
    FPATH=proofs/p1.lean MODE=new TITLE=one bash writer.sh) > "$STATE/out" 2> "$STATE/log" || rc=$?
  [[ ! -e "$STATE/psql-called" ]] || { echo "ordinary merger called psql in $CASE" >&2; exit 1; }
  if [[ $CASE == shared-live-* ]]; then
    expected=1; [[ $CASE != shared-live-blocked ]] || expected=2
    [[ $(grep -c '^failed-live-fetch$' "$STATE/events") == "$expected" ]]
  fi
  if [[ $CASE == unreadable || $CASE == shared-live-blocked || $CASE == shared-salvage-stale ||
        $CASE == shared-salvage-missing || $CASE == shared-salvage-reserved ]]; then
    [[ $rc == 3 && $(git --git-dir="$REMOTE" rev-parse main) == "$first" ]]
    if grep -q '^push ' "$STATE/events"; then exit 1; fi
    case "$CASE" in
      shared-salvage-reserved) [[ ! -e $STATE/prefix-probes ]] ;;
      shared-salvage-*) [[ -s $STATE/prefix-probes ]] ;;
    esac
    continue
  fi
  case "$CASE" in
    shared-prefix-pool-moved|shared-prefix-pool-mismatch|shared-prefix-pool-incomplete)
      [[ $rc == 3 && ! -s $STATE/out ]]
      rc=0 ;;
  esac
  if [[ $CASE == shared-alt-moved ]]; then [[ $rc == 3 ]]; rc=0; fi
  if (( rc )); then cat "$STATE/log" >&2; exit "$rc"; fi
  expected_pushes=1
  [[ $CASE != push-race ]] || expected_pushes=2
  [[ $(grep -c '^push ' "$STATE/events") == "$expected_pushes" ]]
  push_at=$(awk '$1=="push" {print $2; exit}' "$STATE/events")
  if [[ $CASE == shared-clean-turn ]]; then
    (( push_at >= DUE - 50 && push_at < DUE ))
    grep -Fq "ordinary-early=$((DUE-push_at))s" "$STATE/log"
    read -r started ended < "$STATE/oma-last-group-push.ordinary"
    [[ $started == "$push_at" && $ended == "$((push_at + 50))" && $(cat "$STATE/oma-last-group-push") == "$ended" ]]
  else
    (( push_at >= DUE ))
    if [[ $CASE == shared-small-turn ]]; then
      # no early turn for a small group, but its one prefetch is kept, and its heads are read live again
      # at the plain turn before the push (a head prefetched ~140 s earlier may have moved)
      if grep -Eq 'ordinary-early=[1-9]' "$STATE/log"; then exit 1; fi
      [[ $(grep -c '^fetch ' "$STATE/events") == 1 ]] && grep -q prefetched "$STATE/log"
      (( push_at <= DUE + 10 ))
      [[ $(awk -v d="$DUE" '$1 == "read" && $2 >= d' "$STATE/events" | wc -l) -ge 1 ]]
    fi
  fi
  if [[ $CASE == shared-prefix* ]]; then
    base=$first; accepted=(1 2 3 4 5)
    case "$CASE" in
      shared-prefix|shared-prefix-late)
        grep -q 'prebuilt=5' "$STATE/log"
        [[ $CASE != shared-prefix-late ]] || accepted+=(6) ;;
      shared-prefix-moved)
        base=$CONCURRENT; accepted=(1 4 5)
        if grep -Eq 'prebuilt=[1-9]' "$STATE/log"; then exit 1; fi ;;
      shared-prefix-pool)
        grep -q 'pooled=1 prebuilt=5' "$STATE/log"
        if grep -q '^single-head' "$STATE/events"; then exit 1; fi ;;
      shared-prefix-pool-expired|shared-prefix-pool-draft|shared-prefix-pool-local)
        grep -q '^single-head' "$STATE/events"
        if grep -q 'pooled=' "$STATE/log"; then exit 1; fi ;;
      shared-prefix-pool-moved|shared-prefix-pool-mismatch|shared-prefix-pool-incomplete)
        accepted=(2 3 4 5)
        if grep -Eq 'pooled=|prebuilt=[1-9]' "$STATE/log" || grep -q '^single-head' "$STATE/events"; then exit 1; fi ;;
      shared-prefix-row)
        [[ $(git --git-dir="$REMOTE" log -1 --format=%s main~1) == 'new title' ]]
        if grep -Eq 'prebuilt=[1-9]' "$STATE/log"; then exit 1; fi ;;
    esac
  elif [[ $CASE == shared-slot-* ]]; then
    base=$first; accepted=(1 2 3 4 5)
    case "$CASE" in
      shared-slot-batch|shared-slot-probe-fail)
        if [[ $CASE == shared-slot-probe-fail ]]; then [[ -e "$STATE/probe-failed" ]]; fi
        grep -qx local-batch "$STATE/events"
        grep -q 'slot-batch=4' "$STATE/log"
        if grep -q '^remote-' "$STATE/events"; then exit 1; fi ;;
      shared-slot-stale|shared-slot-missing)
        grep -qx local-batch "$STATE/events"
        grep -q 'slot-batch=3' "$STATE/log"
        grep -qx remote-only-2 "$STATE/events"
        if grep -qx remote-heads "$STATE/events"; then exit 1; fi ;;
      shared-slot-few)
        grep -qx remote-heads "$STATE/events"
        if grep -qx local-batch "$STATE/events"; then exit 1; fi ;;
      shared-slot-fail|shared-slot-mixed-fail)
        grep -qx local-batch "$STATE/events"
        grep -qx remote-heads "$STATE/events"
        if grep -qx remote-only-2 "$STATE/events"; then exit 1; fi ;;
    esac
    [[ ! -e $work/base/.git/objects/info/alternates ]]
    for relay in "$work"/gm-objects.*; do [[ ! -e $relay ]]; done
  elif [[ $CASE == shared-salvage-oldest ]]; then
    base=$first; accepted=(1 2 3)
    [[ $(wc -l < "$STATE/prefix-probes") -eq 1 ]]
    grep -Fq 'verified-prefix=3/6' "$STATE/log"
    for i in 4 5 6; do
      r="190000000100000000$i.$i.1"
      [[ -e $q/req/$r && -e $q/req/.rq.$r && ! -e $q/res/$r ]]
    done
  elif [[ $CASE == shared-outgrows-filter ]]; then
    base=$first; accepted=(1 2 3 4 5 6 7 8)
    [[ $(grep -c '^fetch ' "$STATE/events") == 1 ]]
    # Two live ref checks fit inside ten seconds of the reserved turn.
    (( push_at <= DUE + 14 + 10 ))
  elif [[ $CASE == shared-alt* ]]; then
    base=$first; accepted=(1 2 3)
    case "$CASE" in
    shared-prefix-pool-moved|shared-prefix-pool-mismatch|shared-prefix-pool-incomplete)
      [[ $rc == 3 && ! -s $STATE/out ]]
      rc=0 ;;
  esac
  if [[ $CASE == shared-alt-moved ]]; then accepted=(2 3)
    else [[ $(wc -l < "$STATE/alt-confirmed") -ge 2 ]]; grep -q 'alt=1' "$STATE/log"; fi
  elif [[ $CASE == changed ]]; then
    base=$CONCURRENT; accepted=(1 4)
    for i in 2 3; do grep -qx $'DEFER\t-' "$q/res/190000000100000000$i.$i.1"; done
    grep -q 'prefetch-delta' "$STATE/log"
  elif [[ $CASE == late ]]; then
    base=$first; accepted=(1 2 3 4)
    [[ $(grep -c '^fetch ' "$STATE/events") == 1 ]]
    grep -q 'prefetch-delta' "$STATE/log"
  elif [[ $CASE == late-unavailable ]]; then
    base=$first; accepted=(1 2 3)
    [[ $(grep -c '^unavailable ' "$STATE/events") == 1 ]]
    grep -qx $'ALONE\t-' "$q/res/1900000001000000004.4.1"
  elif [[ $CASE == push-race ]]; then
    base=$CONCURRENT; accepted=(1 2 3)
  elif [[ $CASE == shared-race ]]; then
    base=$CONCURRENT; accepted=(1 3)
    grep -qx $'DEFER\t-' "$q/res/1900000001000000002.2.1"
    (( push_at >= $(cat "$STATE/next-turn") ))
  elif [[ $CASE == *growth* ]]; then
    base=$first; accepted=(1 2 3 4 5 6)
    [[ $(grep -c '^growth ' "$STATE/events") == 1 ]]
    growth_at=$(awk '$1=="growth" {print $2}' "$STATE/events")
    (( growth_at < DUE ))
    if [[ $CASE == growth-fallback ]]; then grep -q 'prefetch-delta' "$STATE/log"
    else grep -q 'prefetched' "$STATE/log"; fi
  else
    base=$first; accepted=(1 2 3)
  fi
  for ((i=${#accepted[@]}-1; i>=0; i--)); do
    pr=${accepted[i]}; previous=$(( ${#accepted[@]} - 1 - i )); tip="main~$previous"
    [[ $(git --git-dir="$REMOTE" rev-parse "$tip^2") == "${heads[pr]}" ]]
    [[ $(git --git-dir="$REMOTE" diff --name-only "$tip^1" "$tip") == "proofs/p$pr.lean" ]]
  done
  if [[ $CASE == shared* ]]; then
    [[ -f $STATE/prefetched-off-lock ]]
    [[ $CASE == shared-clean-turn || $CASE == shared-small-turn || $CASE == shared-salvage-oldest ]] || (( push_at >= DUE + 14 ))
  fi
  [[ $(git --git-dir="$REMOTE" rev-parse "main~${#accepted[@]}") == "$base" ]]
  case "$CASE" in
    steady) [[ $(grep -c '^fetch ' "$STATE/events") == 1 && $push_at == $((DUE + 3)) ]]; grep -q 'prefetched' "$STATE/log" ;;
    cold) grep -q 'prefetch-delta' "$STATE/log" ;;
    read-fallback) grep -q 'refetched' "$STATE/log" ;;
  esac
done
echo "ordinary group prefetch passed"
