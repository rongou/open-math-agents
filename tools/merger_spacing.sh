# The merger's ordinary and dedicated paths share this clock and main lock.
# Record a conservative deadline before transport in case the caller is killed.
# Only a plain ordinary group can use another plain group's start time.
# Dedicated ownership, a pending turn or a live/unknown control keeps the
# full post-transport interval. Other callers always use the shared clock.
ordinary_group_clock_enabled() {
  local now=$1 control="$GITHUB_WORKSPACE/base/.github/merger-dedicated-writer" mode slots expiry width extra
  [[ ${OMA_ORDINARY_GROUP_TURN:-} == 1 && ${OMA_WRITER_RECONCILING:-} != 1 &&
     ! -e $GITHUB_WORKSPACE/writer-block-main && ! -e $GITHUB_WORKSPACE/writer-has-claims &&
     ! -e $GITHUB_WORKSPACE/writer-next-push && ! -e $GITHUB_WORKSPACE/writer-publisher-ready ]] || return 1
  [[ -e $control ]] || return 0
  read -r mode slots expiry width extra < "$control" && [[ $mode == use && -z $extra && $slots =~ ^[1-9][0-9]?$ &&
      ( -z $width || $width == 32 || $width == 48 || $width == 64 ) && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( now >= expiry ))
}

writer_gap_remaining() {
  local now=$1 last gap due started ended extra clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  read -r last < "$clock" || return 1
  # Review slots and the publisher may have older private checkouts.
  gap=$(tr -cd '0-9' 2>/dev/null < "$GITHUB_WORKSPACE/base/.github/merger-push-gap") || gap=
  gap=${gap:-${OMA_PUSH_GAP:-60}}
  [[ $last =~ ^[0-9]+$ && $gap =~ ^[0-9]+$ ]] || return 1
  gap=$((10#$gap))
  due=$((last + (gap > 91 ? gap : 91)))
  if [[ -f $clock.ordinary ]] && ordinary_group_clock_enabled "$now" &&
      read -r started ended extra < "$clock.ordinary" &&
      [[ -z $extra && $started =~ ^[1-9][0-9]{9}$ && $ended == "$last" ]] &&
      (( started <= last && last <= now && last - started <= $(merger_push_kill) )); then
    due=$((started + gap))
    (( due >= last + 91 )) || due=$((last + 91))
  fi
  echo "$((due - now))"
}

# The merger's push time limit in seconds (MERGER_PUSH_KILL: 60-300, default 150; 90 before 12 Dec): writer_transport's
# kill, git_merge.sh's own push timeout, and how long a push may take and still start the next turn's clock.
merger_push_kill() {
  local k=${MERGER_PUSH_KILL:-150}
  [[ $k =~ ^[1-9][0-9]{1,2}$ ]] && (( k >= 60 && k <= 300 )) || k=150
  echo "$k"
}

writer_pacing_ready() {
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || return 0
  local now turn remaining
  [[ ${OMA_WRITER_RECONCILING:-} == 1 || ! -e $GITHUB_WORKSPACE/writer-block-main ]] || return 1
  now=$(date +%s) || return 1
  if [[ ${OMA_WRITER_RECONCILING:-} != 1 && -f $GITHUB_WORKSPACE/writer-next-push ]]; then
    read -r turn < "$GITHUB_WORKSPACE/writer-next-push" || return 1
    [[ $turn =~ ^[0-9]+$ ]] && (( now >= turn )) || return 1
  fi
  remaining=$(writer_gap_remaining "$now") && (( remaining <= 0 ))
}

writer_transport() {
  if [[ ${OMA_WRITER_SPACING:-} != 1 ]]; then "$@"; return; fi
  local rc=0 now ended
  writer_pacing_ready || return 75
  local clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  local before= ord_started= ord_ended= ord_extra=
  read -r before 2>/dev/null < "$clock" || before=
  if [[ -e $clock.ordinary ]]; then
    read -r ord_started ord_ended ord_extra 2>/dev/null < "$clock.ordinary" || ord_started=
    rm -f "$clock.ordinary" || return 75
  fi
  [[ -z $ord_extra && $ord_started =~ ^[0-9]+$ && $ord_ended =~ ^[0-9]+$ ]] || ord_started= ord_ended=
  now=$(date +%s) || return 75
  # The push's time limit (MERGER_PUSH_KILL, 150 s; 90 before 12 Dec) and the quiet time stamped while it runs (10 s more).
  # 12 Dec 17:22-17:42Z: group pushes took 84 s and 94 s against the 90 s kill, and a push cut there that landed late, or
  # under a lane's push, sent its whole group back to review (git_merge.sh shared_push_landed: 37 at 17:40:15Z).
  local kill; kill=$(merger_push_kill)
  # Remember the previous end (and the previous ordinary start record) so a
  # caller that sees a definite client-side refusal (writer_clock_restore)
  # can give back the window it never used.
  if [[ $before =~ ^[0-9]+$ ]]; then
    printf '%s %s%s\n' "$before" "$((now + kill + 10))" "${ord_started:+ $ord_started $ord_ended}" > "$clock.before" || :
  else rm -f "$clock.before"; fi
  printf '%s\n' "$((now + kill + 10))" > "$clock" || return 75
  timeout -k 3 "$kill" "$@" || rc=$?
  # API 5xx responses can be ambiguous. Keep the conservative deadline on
  # failure, including if the shell is interrupted while transport is open.
  (( rc == 0 )) || return "$rc"
  rm -f "$clock.before"
  ended=$(date +%s) && printf '%s\n' "$ended" > "$clock" || return 75
  if ordinary_group_clock_enabled "$ended"; then
    # The end stamp is still authoritative for old workers and the dedicated
    # publisher. A missing or stale optional record can only delay a turn.
    printf '%s %s\n' "$now" "$ended" > "$clock.ordinary.tmp" &&
      mv -f "$clock.ordinary.tmp" "$clock.ordinary" || :
  fi
  return 0
}

# Undo the conservative stamp of the last writer_transport, only after the
# caller (still holding the main lock) saw git refuse the push itself:
# "[rejected] ... (non-fast-forward)" or "(fetch first)". git decided that
# from the advertised main before sending anything, so main did not move and
# no spacing is owed for this attempt. Holding the clock here cost >= 280 s
# per collision (now+100 plus the gap) and pushed waiting reviews past their
# deadline (request_can_wait), which then all failed as DEFER (9 Dec).
# Returns 1, leaving the clock alone, when the stamp is not the one we wrote.
writer_clock_restore() {
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || return 0
  local clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push} before stamp started ended extra current
  read -r before stamp started ended extra 2>/dev/null < "$clock.before" || return 1
  read -r current 2>/dev/null < "$clock" || return 1
  [[ -z $extra && $before =~ ^[0-9]+$ && $stamp =~ ^[0-9]+$ && $current == "$stamp" ]] || return 1
  [[ -z $started || ( $started =~ ^[0-9]+$ && $ended =~ ^[0-9]+$ ) ]] || return 1
  # The ordinary start record goes back first: with only the end restored, an
  # ordinary turn would wait up to 90 s more than it did before the attempt.
  if [[ -n $started ]]; then
    printf '%s %s\n' "$started" "$ended" > "$clock.ordinary.tmp" && mv -f "$clock.ordinary.tmp" "$clock.ordinary" || return 1
  fi
  printf '%s\n' "$before" > "$clock.tmp" && mv -f "$clock.tmp" "$clock" || return 1
  rm -f "$clock.before"
}

# git's own refusal of a push against a moved main (nothing was sent).
push_refused_clean() {
  [[ $1 == *"[rejected]"*"(non-fast-forward)"* || $1 == *"[rejected]"*"(fetch first)"* ]]
}

# GitHub's refusal at the ref update itself: the pack went up, but main was no
# longer at the old value the push named, because another writer (a [site] or
# [batch] push) moved it meanwhile: "[remote rejected] main -> main (cannot lock
# ref 'refs/heads/main': is at X but expected Y)" or "(incorrect old value
# provided)". Main did not move for this push either (12 Dec: site-land 04:27Z).
push_refused_lock_race() {
  [[ $1 == *"[remote rejected]"* && ( $1 == *"cannot lock ref"*"but expected"* || $1 == *"incorrect old value"* ) ]]
}

writer_api_merge() (
  if [[ ${OMA_WRITER_SPACING:-} != 1 ]]; then gh "$@"; return; fi
  # No other transport can start while an API merge is outstanding.
  exec 8> /tmp/oma-git-merge-main.lock
  flock -w 2 8 || return 75
  export -f gh 2>/dev/null || true
  writer_transport bash -c 'gh "$@"' _ "$@"
)
