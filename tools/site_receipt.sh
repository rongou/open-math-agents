# Site submissions, step 3 (sourced by tools/verdict_one.sh; trusted code, never pull request content): before an
# accepted pull request takes its merge turn, it yields to an earlier receipt of the site (a file submitted on
# lefttosolve.com, queued or claimed by the batch job, not landed or rejected yet) on the same path: the site received
# that file first, so it goes first. Held, never rejected: once the receipt lands, the file is on main and the pull
# request is rejected at its next turn like any duplicate; once the receipt is rejected, the pull request proceeds.
#
# Switch: .github/merger-site-yield on main ("on" or "on <unix time>" until then; anything else, or no file, is off),
# read at every verdict from the merger's shared checkout of main, so it is turned on and rolled back by a commit to
# main, without a workflow edit or a new merger job. Off: the site is never asked and nothing changes.
#
# Reads (public, GET):
#   $OMA_SITE/api/queue                     {"enabled": bool, "live": bool, "counts": ...}: the live switch
#                                           (KV submit:live:v1). Read at most every OMA_SITE_LIVE_TTL seconds (300);
#                                           the last answer is kept as the last known state.
#   $OMA_SITE/api/queue?view=earliest&paths=<path>,<path>,...   (up to 200 paths, no author)
#                                           {"enabled": true, "earliest": {"<path>": {"seq", "handle", "receivedAt",
#                                           "other": {"seq", "handle", "receivedAt"}}}}: per path, the earliest receipt
#                                           still queued or claimed and ("other", when there is one) the earliest from
#                                           a handle other than that one's; path missing: none. So one answer serves
#                                           every author: a pull request never waits for its author's own submission
#                                           (its author's receipt first: the "other" one counts). {"enabled": false}:
#                                           none. It answers enabled: true whenever its submissions database is bound,
#                                           whatever the live switch: hence the first read.
#   $OMA_SITE/api/queue?view=earliest&paths=<path>&by=<author>
#                                           the older form (the site leaves out <author>'s receipts), used only when
#                                           the site refuses the one above (HTTP 400: a site from before it).
# Rate: the merger's slots share one read. A slot that needs paths puts them in the shared directory's want/ and the
# first to take its lock asks for every wanted path at once (200 at most, in a URL of at most 8000 bytes); each answer
# is kept per path. A kept answer serves for OMA_SITE_RECEIPT_TTL seconds (600) a pull request opened at least a minute
# before it was read (every receipt received before such a pull request was in it), and only when it lets the pull
# request go (none, or later): a hold is always decided on a fresh read. Only an answer that says the site is live
# ("live": true) is kept; an answer from a site not live serves the read that got it and is not kept. Send
# OMA_SITE_MERGER_KEY (a repository secret) as X-OMA-Merger, the header the site's per-IP rate limiting rule exempts
# (docs/site-submissions.md). An HTTP 429 is not retried at once: the answer is unknown, the pull request is held
# (switch on or not known) and asked again soon, not after a long wait. And it is shared: a 429 to the receipts read
# (or one that still failed with a 5xx after its retries) writes <dir>/busy, a time OMA_SITE_BUSY_SECONDS (60) ahead
# or as far as the answer's Retry-After asks (at most 600 s); until then no slot asks the site (a slot that was waiting
# for the lock checks it once it has the lock), the live switch included, and every check answers as for a 429. So
# any number of slots make one request per busy spell. A failed read of the live switch writes nothing: it never stops
# the receipts read.
# Yield only while the live switch is on: with it off, queued receipts are not claimed or landed (they would hold
# a pull request for nothing), so the site is not asked about receipts at all. "Off" counts only from a read within
# OMA_SITE_LIVE_TTL; past that, when the switch cannot be read again, it is not known (the receipts read, which says
# "live" too, decides). The last state read is also kept with the merger's saved state (done/sitelive.on or .off), so
# a new merger run knows a site last seen live as live.
# Fail closed, always: with the yield switch on, a pull request goes on only on an answer that positively says so (no
# earlier receipt, a later one, or a site that says it is not live or has no submissions: "enabled": false). Anything
# else holds it: a 429 or a busy site (asked again soon), and any other failure (no HTTP answer, a timeout, a 4xx or
# 5xx, a 404, an unparsable answer): while the switch is (last known) on it is a failed check (asked again later, with
# the growing wait), while it is not known "busy" (asked again soon). A site that is not there, or not yet in use, is
# recognised by the operator's yield switch being off (above), never by a failure to reach it.
# An author that cannot hold a receipt (a GitHub App "x[bot]", no login: anything outside the site's HANDLE_RE) is asked
# for with a handle no GitHub account can have, so no receipt is left out and none can be its own; a path outside the
# site's PATH_RE cannot have a receipt at all and is not asked about.

SITE_YIELD_NO_AUTHOR="no-author-"   # matches HANDLE_RE; GitHub logins never end with "-": no receipt has this handle

# site_yield_on <control file>: succeeds when the switch is on (now).
site_yield_on() {
  local mode="" until="" extra=""
  [[ -r $1 ]] || return 1
  read -r mode until extra < "$1" 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == on && -z $extra ]] || return 1
  [[ -z $until ]] && return 0
  [[ $until =~ ^[1-9][0-9]{9}$ ]] && (( ${EPOCHSECONDS:-$(date -u +%s)} < until ))
}

site_yield_dir() {  # the cache directory shared by the merger's slots, or nothing
  local d="${OMA_SITE_YIELD_DIR:-${GITHUB_WORKSPACE:+$GITHUB_WORKSPACE/siteyield}}"
  [[ -n $d ]] && mkdir -p -- "$d" 2>/dev/null && printf '%s\n' "$d"
}

site_yield_put() {  # $1 file, $2 line: replaced whole (slots read it concurrently)
  printf '%s\n' "$2" > "$1.$$" 2>/dev/null && mv -f -- "$1.$$" "$1" 2>/dev/null || { rm -f -- "$1.$$" 2>/dev/null; true; }
}

# site_yield_get <url> <body file> [<headers file>]: one read, with two retries on 5xx/408/curl errors (never on a 429:
# asking again at once is what the limit is against). Prints the HTTP code (000 when curl failed every time).
site_yield_get() {
  local tries=0 code rc key=() hdr=()
  [[ -n ${OMA_SITE_MERGER_KEY:-} ]] && key=(-H "X-OMA-Merger: $OMA_SITE_MERGER_KEY")
  [[ -n ${3:-} ]] && hdr=(-D "$3")
  while (( tries < 3 )); do
    (( tries++ > 0 )) && sleep "${OMA_SITE_RECEIPT_RETRY_SLEEP:-2}"
    : > "$2"; [[ -z ${3:-} ]] || : > "$3"; rc=0
    code=$(curl -sS --max-time "${OMA_SITE_RECEIPT_TIMEOUT:-20}" --max-filesize 1000000 -H 'Accept: application/json' "${key[@]}" \
      "${hdr[@]}" -o "$2" -w '%{http_code}' "$1" 2>/dev/null) || rc=$?
    if (( rc != 0 )); then code=000; continue; fi
    [[ $code =~ ^(5[0-9][0-9]|408)$ ]] || break
  done
  printf '%s\n' "${code:-000}"
}

# site_yield_busy <dir>: succeeds (printing the time) while <dir>/busy holds a time still ahead: the site answered 429
# (or kept failing) and is not to be asked until then.
site_yield_busy() {
  local until="" now
  [[ -n ${1:-} && -r $1/busy ]] && read -r until < "$1/busy" 2>/dev/null || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $until =~ ^[1-9][0-9]{9}$ ]] && (( until > now && until <= now + 600 )) && printf '%s\n' "$until"
}

# site_yield_busy_set <dir> [<headers file>]: the site is busy for OMA_SITE_BUSY_SECONDS (60), or as long as the
# answer's Retry-After asks (seconds or an HTTP date; at most 600), never shortening a later time already written.
site_yield_busy_set() {
  local dir=$1 now secs="${OMA_SITE_BUSY_SECONDS:-60}" ra="" t until old=""
  [[ -n $dir ]] || return 0
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $secs =~ ^[0-9]{1,3}$ ]] || secs=60
  if [[ -n ${2:-} && -r $2 ]]; then
    ra=$(tr -d '\r' < "$2" | awk 'tolower($1) == "retry-after:" { $1 = ""; sub(/^ +/, ""); v = $0 } END { print v }')
    if [[ $ra =~ ^[0-9]{1,6}$ ]]; then (( 10#$ra > secs )) && secs=$(( 10#$ra ))
    elif [[ -n $ra ]] && t=$(date -u -d "$ra" +%s 2>/dev/null) && (( t - now > secs )); then secs=$(( t - now ))
    fi
  fi
  (( secs <= 600 )) || secs=600
  until=$(( now + secs ))
  old=$(site_yield_busy "$dir") && (( old >= until )) && return 0
  site_yield_put "$dir/busy" "$until"
}

# site_live_state: prints "on" or "off" (read within OMA_SITE_LIVE_TTL seconds, 300, now or before), else, when it
# cannot be read now (it failed, or the site is busy and not asked), "on" when it was last known on (in this run, or
# in an earlier one: the marker sitelive.on in the merger's saved done/) and "unknown" otherwise (never read, or last
# known off: off is never assumed from an old read). A failure writes nothing shared.
site_live_state() {
  local dir="" file="" marks="" now at state body code t ttl="${OMA_SITE_LIVE_TTL:-300}" site="${OMA_SITE:-https://lefttosolve.com}"
  [[ $ttl =~ ^[0-9]{1,5}$ ]] || ttl=300
  now=${EPOCHSECONDS:-$(date -u +%s)}
  dir=$(site_yield_dir) && file="$dir/live"
  if [[ -n $file && -r $file ]] && read -r at state < "$file" 2>/dev/null &&
     [[ $at =~ ^[1-9][0-9]{9}$ && $state =~ ^(on|off)$ ]]; then
    if (( at <= now && now - at < ttl )); then echo "$state"; return 0; fi
  else
    state=unknown
    # (this run has not read it: the last state an earlier merger run read, kept with its saved state)
    marks=$(site_yield_marks) && [[ -e $marks/sitelive.on ]] && state=on
  fi
  [[ $state == on ]] || state=unknown   # (an old "off" is not known now)
  # (the site busy, after a 429: not asked; "on" if last known on, else not known)
  if [[ -n $dir ]] && t=$(site_yield_busy "$dir"); then echo "$state"; return 0; fi
  body=$(mktemp "${TMPDIR:-/tmp}/site-live.XXXXXX") || { echo "$state"; return 0; }
  code=$(site_yield_get "${site%/}/api/queue" "$body")
  local fresh=""
  if [[ $code == 200 ]]; then
    fresh=$(jq -r 'if type == "object" and (.enabled | type) == "boolean" then
                     (if .enabled == false then "off" elif .live == true then "on" elif .live == false then "off" else empty end)
                   else empty end' "$body" 2>/dev/null) || fresh=""
  fi
  rm -f -- "$body"
  if [[ $fresh =~ ^(on|off)$ ]]; then
    [[ -n $file ]] && site_yield_put "$file" "$now $fresh"
    if marks=$(site_yield_marks) && mkdir -p -- "$marks" 2>/dev/null; then   # (for the next merger run)
      touch -- "$marks/sitelive.$fresh" 2>/dev/null && rm -f -- "$marks/sitelive.$([[ $fresh == on ]] && echo off || echo on)"
    fi
    echo "$fresh"; return 0
  fi
  echo "site receipt: live switch not read (HTTP $code), last known: $state" >&2
  echo "$state"   # on (last known, whatever its age) or unknown
}

# site_receipt_parse <body file> <path> <created_at of the pull request> [<author>]: prints "none", "later <seq>
# <receivedAt>" (a receipt the pull request goes before: received at or after it was opened; a tie goes to the pull
# request) or "earlier <seq> <receivedAt>" (the pull request yields). With <author>: a receipt of that handle is the
# pull request's own, its "other" counts instead. Exit 3 on anything that does not parse. The answer's format lives here
# only.
site_receipt_parse() {
  python3 -I - "$1" "$2" "$3" "${4:-}" <<'PY'
import json, re, sys
from datetime import datetime, timezone
body, path, created, author = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4].lower()
def when(s):
    if not isinstance(s, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,9})?(Z|[+-]\d{2}:\d{2})", s):
        raise ValueError(s)
    m = re.fullmatch(r"(.*?)(\.\d+)?(Z|[+-]\d{2}:\d{2})", s)
    frac = (m.group(2) or ".0")[:7]              # microseconds at most
    return datetime.fromisoformat(m.group(1) + frac + ("+00:00" if m.group(3) == "Z" else m.group(3))).astimezone(timezone.utc)
try:
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", created):
        raise ValueError("created_at")
    opened = when(created)
    with open(body, encoding="utf-8") as f:
        d = json.load(f)
    if not isinstance(d, dict) or not isinstance(d.get("enabled"), bool):
        raise ValueError("enabled")
    if d["enabled"] is False:
        print("none"); sys.exit(0)
    earliest = d.get("earliest")
    if not isinstance(earliest, dict):
        raise ValueError("earliest")
    r = earliest.get(path)
    if r is None:
        print("none"); sys.exit(0)
    if not isinstance(r, dict):
        raise ValueError("receipt")
    if author:
        handle = r.get("handle")
        if not isinstance(handle, str) or not handle:
            raise ValueError("handle")
        if handle.lower() == author:   # the author's own: the earliest from anyone else, if any
            r = r.get("other")
            if r is None:
                print("none"); sys.exit(0)
            if not isinstance(r, dict) or not isinstance(r.get("handle"), str) or r["handle"].lower() == author:
                raise ValueError("other")
    seq = r.get("seq")
    if isinstance(seq, bool) or not isinstance(seq, int) or seq <= 0:
        raise ValueError("seq")
    received = when(r.get("receivedAt"))
    print(("earlier" if received < opened else "later"), seq, r["receivedAt"])
except Exception as e:
    print(f"unparsable answer: {type(e).__name__} {str(e)[:80]}", file=sys.stderr)
    sys.exit(3)
PY
}

site_receipt_key() {  # $1 path: a file name for it
  local key=""
  if command -v sha256sum >/dev/null 2>&1; then
    read -r key _ < <(printf '%s' "$1" | sha256sum) || key=""
  elif command -v shasum >/dev/null 2>&1; then
    read -r key _ < <(printf '%s' "$1" | shasum -a 256) || key=""
  fi
  [[ $key =~ ^[0-9a-f]{64}$ ]] && printf '%s\n' "$key"
}

# site_receipt_fetch <dir> <path>: one read of the earliest receipts for <path> and every other path wanted in <dir>
# (want/, up to 200 in all and a URL of at most 8000 bytes), each answer kept as <dir>/rcpt.<key> ("<epoch> <path>",
# with " once" after it when the answer is not to be kept, then the answer for that path alone). Under <dir>'s lock: a
# slot that waited for it finds its path read already (no longer wanted), or the site busy. Exit 0 (read), 2 (HTTP
# 429, or the site busy after one: not asked), 4 (HTTP 400: the site is older than the many-paths form), 1 (anything
# else; "HTTP <code>" on stderr).
site_receipt_fetch() {
  local dir=$1 path=$2 site="${OMA_SITE:-https://lefttosolve.com}" key t0 rc until
  key=$(site_receipt_key "$path") || return 1
  if until=$(site_yield_busy "$dir"); then echo "HTTP 429 (the site is busy until $until: not asked)" >&2; return 2; fi
  mkdir -p -- "$dir/want" 2>/dev/null || return 1
  site_yield_put "$dir/want/$key" "$path"
  t0=${EPOCHSECONDS:-$(date -u +%s)}
  ( flock -w 90 9 || exit 1
    local at p now f w paths=() q="" u base body code
    if [[ ! -e $dir/want/$key && -r $dir/rcpt.$key ]] && read -r at p _ < "$dir/rcpt.$key" 2>/dev/null &&
       [[ $at =~ ^[1-9][0-9]{9}$ && $p == "$path" ]] && (( at >= t0 - 5 )); then
      exit 0   # read by another slot meanwhile (it answers a wanted path, then drops it from want/)
    fi
    # the slot that held the lock got a 429 (or kept failing): not asked again until the time it wrote
    if until=$(site_yield_busy "$dir"); then echo "HTTP 429 (the site is busy until $until: not asked)" >&2; exit 2; fi
    now=${EPOCHSECONDS:-$(date -u +%s)}
    base="${site%/}/api/queue?view=earliest&paths="
    paths=("$path"); q=$(jq -rn --arg v "$path" '$v|@uri')
    for w in "$dir"/want/*; do
      [[ -f $w && ${w##*/} != "$key" ]] || continue
      (( ${#paths[@]} < 200 )) || break
      if (( now - $(stat -c %Y -- "$w" 2>/dev/null || echo 0) > 300 )); then rm -f -- "$w"; continue; fi   # nobody waits
      read -r p < "$w" 2>/dev/null || continue
      [[ $p =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ ]] || { rm -f -- "$w"; continue; }
      u=$(jq -rn --arg v "$p" '$v|@uri')
      (( ${#base} + ${#q} + 1 + ${#u} <= 8000 )) || break   # (the rest stay wanted: the next read takes them)
      paths+=("$p"); q+=",$u"
    done
    body=$(mktemp "${TMPDIR:-/tmp}/site-receipt.XXXXXX") || exit 1
    code=$(site_yield_get "$base$q" "$body" "$body.h")
    [[ ! $code =~ ^(429|5[0-9][0-9])$ ]] || site_yield_busy_set "$dir" "$body.h"
    rm -f -- "$body.h"
    case "$code" in
      200) python3 -I - "$body" "$dir" "$now" "${paths[@]}" <<'PY' || { rm -f -- "$body"; echo "HTTP 200, unparsable answer" >&2; exit 1; }
import hashlib, json, os, sys
body, d, now, paths = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
with open(body, encoding="utf-8") as f:
    a = json.load(f)
if not isinstance(a, dict) or not isinstance(a.get("enabled"), bool):
    sys.exit(3)
e = a.get("earliest") if a["enabled"] else {}
if not isinstance(e, dict):
    sys.exit(3)
# kept (for later pull requests) only when the site says it is live: an answer from a site not live, or from one
# that does not say, serves this read only
once = "" if a["enabled"] and a.get("live") is True else " once"
for p in paths:   # each path's answer alone, in the answer's own format (site_receipt_parse reads it)
    one = {"enabled": a["enabled"], "earliest": ({p: e[p]} if p in e else {})}
    k = hashlib.sha256(p.encode()).hexdigest()
    tmp = os.path.join(d, f".rcpt.{k}.{os.getpid()}")
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(f"{now} {p}{once}\n{json.dumps(one)}\n")
    os.replace(tmp, os.path.join(d, f"rcpt.{k}"))
    try: os.unlink(os.path.join(d, "want", k))
    except FileNotFoundError: pass
PY
           ;;
      429) rm -f -- "$body"; echo "HTTP 429" >&2; exit 2 ;;
      400) rm -f -- "$body"; echo "HTTP 400" >&2; exit 4 ;;
      *) rm -f -- "$body"; echo "HTTP $code" >&2; exit 1 ;;
    esac
    rm -f -- "$body"
  ) 9> "$dir/batch.lock"
}

# site_receipt_decide <kept answer file> <path> <created> <author>: site_receipt_parse on the answer it keeps
site_receipt_decide() {
  local body rc=0
  body=$(mktemp "${TMPDIR:-/tmp}/site-receipt.XXXXXX") || return 1
  tail -n +2 "$1" > "$body" 2>/dev/null && site_receipt_parse "$body" "$2" "$3" "$4" 2>/dev/null || rc=1
  rm -f -- "$body"; return "$rc"
}

# site_receipt_cached <dir> <path> <author> <created> <max age>: the kept answer's decision for this pull request when
# it may serve (a live site's answer, read at most <max age> seconds ago, at least a minute after the pull request was
# opened, and the decision lets it go: none or later); fails otherwise.
site_receipt_cached() {
  local f at p once now out opened
  f="$1/rcpt.$(site_receipt_key "$2")" && [[ -r $f ]] || return 1
  { read -r at p once && IFS= read -r _; } < "$f" 2>/dev/null || return 1
  [[ $at =~ ^[1-9][0-9]{9}$ && $p == "$2" && -z $once ]] || return 1   # (" once": not kept)
  now=${EPOCHSECONDS:-$(date -u +%s)}
  (( at <= now && now - at < $5 )) || return 1
  opened=$(date -u -d "$4" +%s 2>/dev/null) && (( opened + 60 <= at )) || return 1
  out=$(site_receipt_decide "$f" "$2" "$4" "$3") || return 1
  [[ $out == none || $out == later\ * ]] || return 1
  printf '%s\n' "$out"
}

# site_receipt_check <path> <author> <created_at>: prints "none", "later <seq> <receivedAt>" or
# "earlier <seq> <receivedAt>" and succeeds; fails (the reason on stderr) when the site's answer cannot be trusted
# and its live switch is on or not known: the caller holds the pull request. Exit 2: the site answered 429 (or a 5xx
# while the switch is not known), or is busy after one (unknown: asked again soon), 1: any other failure while on.
site_receipt_check() {
  local path=$1 author=$2 created=$3 site="${OMA_SITE:-https://lefttosolve.com}" by live url body code out dir tmpdir="" rc
  local ttl="${OMA_SITE_RECEIPT_TTL:-600}" why f
  [[ $ttl =~ ^[0-9]{1,5}$ ]] || ttl=600
  # what the site accepts (lib/submitcore.ts PATH_RE): any other path has no receipt
  if ! [[ $path =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ ]]; then echo none; return 0; fi
  by=$author
  [[ $by =~ ^[A-Za-z0-9][A-Za-z0-9-]{0,38}$ ]] || by=$SITE_YIELD_NO_AUTHOR   # HANDLE_RE: a bot holds no receipt
  live=$(site_live_state)
  if [[ $live == off ]]; then echo none; return 0; fi
  dir=$(site_yield_dir) || { tmpdir=$(mktemp -d "${TMPDIR:-/tmp}/site-receipt.XXXXXX") && dir=$tmpdir; } || return 1
  if out=$(site_receipt_cached "$dir" "$path" "$by" "$created" "$ttl"); then
    [[ -z $tmpdir ]] || rm -rf -- "$tmpdir"
    printf '%s\n' "$out"; return 0
  fi
  why=""; rc=0
  site_receipt_fetch "$dir" "$path" 2> "$dir/.why.$$" || rc=$?
  why=$(head -c 200 "$dir/.why.$$" 2>/dev/null); rm -f -- "$dir/.why.$$"
  out=""
  if (( rc == 0 )); then
    f="$dir/rcpt.$(site_receipt_key "$path")"
    out=$(site_receipt_decide "$f" "$path" "$created" "$by") || { out=""; why="unparsable answer"; }
  elif (( rc == 4 )); then   # a site from before the many-paths form: the older one, for this author
    url="${site%/}/api/queue?view=earliest&paths=$(jq -rn --arg v "$path" '$v|@uri')&by=$(jq -rn --arg v "$by" '$v|@uri')"
    body=$(mktemp "${TMPDIR:-/tmp}/site-receipt.XXXXXX") || { [[ -z $tmpdir ]] || rm -rf -- "$tmpdir"; return 1; }
    code=$(site_yield_get "$url" "$body" "$body.h")
    [[ ! $code =~ ^(429|5[0-9][0-9])$ ]] || site_yield_busy_set "$dir" "$body.h"
    rm -f -- "$body.h"
    why="HTTP $code"
    case "$code" in
      200) out=$(site_receipt_parse "$body" "$path" "$created" 2>/dev/null) || { out=""; why="unparsable answer"; } ;;
      429) rc=2 ;;
    esac
    rm -f -- "$body"
  fi
  [[ -z $tmpdir ]] || rm -rf -- "$tmpdir"
  if [[ -z $out ]]; then
    [[ ${why:-} == "HTTP 429" ]] && rc=2
    if [[ $live == on ]]; then
      echo "site receipt: no trusted answer for $path (${why:-no answer}), live switch on" >&2
      (( rc == 2 )) && return 2
      return 1
    fi
    # not known: whatever the failure (no answer, a timeout, a 4xx or 5xx, nonsense, busy): held, asked again soon.
    # A site not in use is the yield switch off, never a failure to read it.
    echo "site receipt: no trusted answer for $path (${why:-no answer}), live switch not known: held" >&2
    return 2
  fi
  printf '%s\n' "$out"
}

# site_receipt_comment_once <pr> <message>: the pull request's one waiting comment. The once-marker
# (siteyield.<pr> in OMA_SITE_YIELD_MARKS, default the merger's done/, saved with its state) comes first: an
# interruption after it loses the comment, never doubles it. No marker directory: no comment. The comment gate is
# shared with the rejections; a closed gate leaves the comment for a later turn.
site_yield_marks() {  # the merger's marker directory, saved with its state (done/), or nothing
  local m="${OMA_SITE_YIELD_MARKS:-${GITHUB_WORKSPACE:+$GITHUB_WORKSPACE/done}}"
  [[ -n $m ]] && printf '%s\n' "$m"
}
site_receipt_comment_once() {  # [$3: the marker's name, siteyield by default]
  local marks pr=$1 mark=${3:-siteyield}
  marks=$(site_yield_marks) || marks=""
  [[ -n $marks && $pr =~ ^[1-9][0-9]*$ && $mark =~ ^[a-z]+$ ]] || return 0
  [[ -e $marks/$mark.$pr ]] && return 0
  comment_gate || { echo "site receipt: waiting comment deferred (gate)"; return 0; }
  mkdir -p -- "$marks" && touch -- "$marks/$mark.$pr" || return 0
  comment "$2" || echo "site receipt: waiting comment refused"
  return 0
}
