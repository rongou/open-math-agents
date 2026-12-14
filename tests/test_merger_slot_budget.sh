#!/usr/bin/env bash
# review_slot_budget (tools/merger_workers.sh): with sparse slot copies the disk holds more review slots than the
# full-copy estimate; sparse slots count at their measured size + 25%, others at a full copy, existing slots' space
# is theirs, 3 GB + three refreshing copies stay free, never above MAX_TRIAL_SLOTS; off or unreadable: no answer.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT
source "$repo/tools/merger_workers.sh"
B="$ROOT/base"; mkdir -p "$B/proofs" "$B/.github"
NOW=$(date -u +%s); policy="$B/.github/merger-sparse-slots"
# du is stubbed: base 1400 MB of which proofs 600 MB, existing slots as given in SLOT_MB
du() {
  local arg last="${!#}"
  if [[ $last == "$B" ]]; then
    for arg in "$@"; do [[ $arg == "--exclude=$B/proofs" ]] && { printf '800\t%s\n' "$B"; return; }; done
    printf '1400\t%s\n' "$B"; return
  fi
  printf '%s\t%s\n' "${SLOT_MB[${last##*_}]:-0}" "$last"
}
declare -A SLOT_MB=()
MAX_TRIAL_SLOTS=56
echo "use 54 $(( NOW + 3600 ))" > "$policy"
# fresh runner, 51,450 MB free, full copy 1,420 MB: (800+20)*5/4 = 1,025 MB per sparse slot
# avail = 51450 - 3072 - 3*1420 = 44118 -> 43 slots (the full-copy estimate gave 34)
[[ $(review_slot_budget "$B" 51450 1420) == 43 ]]
# slots beyond the sparse limit cost a full copy: limit 10 -> 10 sparse (10,250) + 23 full (32,660) = 42,910 -> 33
echo "use 10 $(( NOW + 3600 ))" > "$policy"; [[ $(review_slot_budget "$B" 51450 1420) == 33 ]]
echo "use 54 $(( NOW + 3600 ))" > "$policy"
# existing slots' space counts as theirs (restart on a busy runner): 40 slots of 1,000 MB, 10,000 MB free
for s in $(seq 1 40); do mkdir -p "$ROOT/base_$s"; SLOT_MB[$s]=1000; done
# avail = 10000 + 40000 - 3072 - 4260 = 42668 -> 41
[[ $(review_slot_budget "$B" 10000 1420) == 41 ]]
rm -rf "$ROOT"/base_*; SLOT_MB=()
# never above MAX_TRIAL_SLOTS
[[ $(review_slot_budget "$B" 500000 1420) == 56 ]]
MAX_TRIAL_SLOTS=48; [[ $(review_slot_budget "$B" 500000 1420) == 48 ]]; MAX_TRIAL_SLOTS=56
# too little room: no answer (the full-copy estimate applies)
! review_slot_budget "$B" 7000 1420
# off, expired, malformed, unreadable sizes: no answer
rm "$policy"; ! review_slot_budget "$B" 51450 1420
echo "use 54 $(( NOW - 1 ))" > "$policy"; ! review_slot_budget "$B" 51450 1420
echo "use 54 $(( NOW + 3600 )) x" > "$policy"; ! review_slot_budget "$B" 51450 1420
echo "use 54 $(( NOW + 3600 ))" > "$policy"
! review_slot_budget "$B" unknown 1420
! review_slot_budget "$B" 51450 800     # a "sparse" copy no smaller than a full one
echo "slot budget: sparse sizes, mixed slots, existing slots, ceiling and fallbacks passed."

# A cold checkout with a real, immutable 10 MiB pack. A full copy costs 100
# MiB and a sparse copy 24 MiB before the normal per-slot growth allowance.
du() { printf '24\t%s\n' "${!#}"; }
mkdir -p "$B/.git/objects/pack"
pack=pack-1111111111111111111111111111111111111111.pack
dd if=/dev/urandom of="$B/.git/objects/pack/$pack" bs=1048576 count=10 status=none
shares="$B/.github/merger-pack-slots"
[[ $(review_slot_budget "$B" 5452 100) == 37 ]]
echo "use 48 $(( NOW + 3600 ))" > "$shares"
[[ $(review_slot_budget "$B" 5452 100) == 37 ]]
echo "use 48 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_linkable_pack_mib "$B") == 10 ]]
[[ $(review_slot_budget "$B" 5452 100) == 46 ]]
echo "use 42 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_slot_budget "$B" 5452 100) == 42 ]]
ln() { return 1; }
[[ $(review_slot_budget "$B" 5452 100) == 37 ]]
unset -f ln
! review_slot_budget "$B" 3200 100
rm "$shares"
# Even after the trial expires, six old links must never be counted as six
# additional reclaimable packs on a warm restart.
for s in {1..6}; do
  mkdir -p "$ROOT/base_$s/.git/objects/pack"
  ln "$B/.git/objects/pack/$pack" "$ROOT/base_$s/.git/objects/pack/$pack"
done
[[ $(review_slot_budget "$B" 4300 100) == 18 ]]
echo "slot budget: observed links, independent limits, reserve, failed links and warm restart passed."

# Cold runner at production scale. Price 1920 MiB of sparse data, of
# which 960 is immutable. 960 private + 256 growth costs 1216 vs 1440.
rm -rf "$ROOT"/base_*
du() { printf '1900\t%s\n' "${!#}"; }
review_linkable_pack_mib() { echo 960; }
echo "use 54 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_slot_budget "$B" 83194 5557) == 51 ]]
# Exactly 50 prices must fit after the three full copies, 3 GiB and retired pack.
boundary=$(( 3072 + 3 * 5557 + 960 + 50 * 1216 ))
[[ $(review_slot_budget "$B" "$boundary" 5557) == 50 ]]
[[ $(review_slot_budget "$B" "$(( boundary - 1 ))" 5557) == 49 ]]
# A larger private tree still gets the full 25 percent growth allowance.
review_linkable_pack_mib() { echo 640; }
[[ $(review_slot_budget "$B" 83194 5557) == 39 ]]
# Inconsistent du and pack measurements cannot authorize extra slots.
review_linkable_pack_mib() { echo 2300; }
[[ $(review_slot_budget "$B" 83194 5557) == 26 ]]
review_linkable_pack_mib() { return 1; }
[[ $(review_slot_budget "$B" 83194 5557) == 26 ]]
echo "slot budget: shared pack growth, cold reserve boundary and link failure passed."
