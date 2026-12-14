import OMAReductions.R_oeis_a065075_R1

/-!
The entries below select witnesses for the finite coverage criterion of the
parent reduction. At digit sum `m`, the entry is the amount to subtract from
`m / 9` to obtain the prefix length. Each row starts 20 digit sums after
the previous one, beginning at 101. Zero marks a multiple of three.
-/

open private OMA.R_oeis_a065075_R1.coverageCheck from OMAReductions.R_oeis_a065075_R1

namespace A065075Certificates

private def offsets : Array (Array ℕ) := #[
  #[1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
  #[1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
  #[0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1],
  #[1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
  #[2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 1, 1],
  #[0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  #[1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0],
  #[1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
  #[0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2],
  #[1, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 0],
  #[1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1],
  #[0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 1, 2, 0, 1, 1, 0, 1],
  #[1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0],
  #[2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 2],
  #[0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1],
  #[1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0],
  #[1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1],
  #[0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2],
  #[2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0],
  #[1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 1, 0, 1, 1],
  #[0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1],
  #[1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0],
  #[2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2],
  #[0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1],
  #[1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0],
  #[1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1],
  #[0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0],
  #[2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1],
  #[0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1],
  #[1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0],
  #[2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2],
  #[0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1],
  #[1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0],
  #[1, 1, 0, 2, 2, 0, 1, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1],
  #[0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 1, 2, 0, 1, 1, 0, 2, 2, 0],
  #[1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2],
  #[0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1],
  #[1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0],
  #[2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2],
  #[0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1],
  #[1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0],
  #[1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1],
  #[0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0],
  #[1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1],
  #[0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 2, 0, 1],
  #[1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0],
  #[2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2],
  #[0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1],
  #[1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0],
  #[1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1],
  #[0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0],
  #[1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 1],
  #[0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1],
  #[1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0],
  #[2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2],
  #[0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1],
  #[1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0],
  #[1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1],
  #[0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0],
  #[2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 2, 1],
  #[0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1],
  #[1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0],
  #[2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2],
  #[0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2],
  #[2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 3, 0, 1, 1, 0],
  #[1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1],
  #[0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0],
  #[2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2],
  #[0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 1],
  #[1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0],
  #[2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2],
  #[0, 2, 2, 0, 1, 2, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2],
  #[2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0],
  #[1, 1, 0, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1],
  #[0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0],
  #[2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2],
  #[0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1],
  #[1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0],
  #[2, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2],
  #[0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2],
  #[2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0],
  #[1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1],
  #[0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 2],
  #[2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0],
  #[2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2],
  #[0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1],
  #[1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0],
  #[2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2]
]

private def prefixLength (m : ℕ) : ℕ :=
  let i := m - 101
  m / 9 - (offsets[i / 20]?.getD #[])[i % 20]?.getD 0

private def verified (m : ℕ) : Bool :=
  m % 3 == 0 || OMA.R_oeis_a065075_R1.coverageCheck m (prefixLength m) 262

private def block (j : ℕ) : Bool :=
  (List.range 5).all (fun i => verified (101 + 5 * j + i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_00 : (k : ℕ) → k < 20 → block (0 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_01 : (k : ℕ) → k < 20 → block (20 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_02 : (k : ℕ) → k < 20 → block (40 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_03 : (k : ℕ) → k < 20 → block (60 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_04 : (k : ℕ) → k < 20 → block (80 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_05 : (k : ℕ) → k < 20 → block (100 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_06 : (k : ℕ) → k < 20 → block (120 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_07 : (k : ℕ) → k < 20 → block (140 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_08 : (k : ℕ) → k < 20 → block (160 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_09 : (k : ℕ) → k < 20 → block (180 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_10 : (k : ℕ) → k < 20 → block (200 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_11 : (k : ℕ) → k < 20 → block (220 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_12 : (k : ℕ) → k < 20 → block (240 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_13 : (k : ℕ) → k < 20 → block (260 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_14 : (k : ℕ) → k < 20 → block (280 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_15 : (k : ℕ) → k < 20 → block (300 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_16 : (k : ℕ) → k < 20 → block (320 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_17 : (k : ℕ) → k < 20 → block (340 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem group_18 : (k : ℕ) → k < 20 → block (360 + k) = true
  | 0, _ => by as_aux_lemma => decide +kernel
  | 1, _ => by as_aux_lemma => decide +kernel
  | 2, _ => by as_aux_lemma => decide +kernel
  | 3, _ => by as_aux_lemma => decide +kernel
  | 4, _ => by as_aux_lemma => decide +kernel
  | 5, _ => by as_aux_lemma => decide +kernel
  | 6, _ => by as_aux_lemma => decide +kernel
  | 7, _ => by as_aux_lemma => decide +kernel
  | 8, _ => by as_aux_lemma => decide +kernel
  | 9, _ => by as_aux_lemma => decide +kernel
  | 10, _ => by as_aux_lemma => decide +kernel
  | 11, _ => by as_aux_lemma => decide +kernel
  | 12, _ => by as_aux_lemma => decide +kernel
  | 13, _ => by as_aux_lemma => decide +kernel
  | 14, _ => by as_aux_lemma => decide +kernel
  | 15, _ => by as_aux_lemma => decide +kernel
  | 16, _ => by as_aux_lemma => decide +kernel
  | 17, _ => by as_aux_lemma => decide +kernel
  | 18, _ => by as_aux_lemma => decide +kernel
  | 19, _ => by as_aux_lemma => decide +kernel
  | k + 20, hk => by omega

private theorem allGroups : (g : ℕ) → g < 19 → (k : ℕ) → k < 20 → block (20 * g + k) = true
  | 0, _ => group_00
  | 1, _ => group_01
  | 2, _ => group_02
  | 3, _ => group_03
  | 4, _ => group_04
  | 5, _ => group_05
  | 6, _ => group_06
  | 7, _ => group_07
  | 8, _ => group_08
  | 9, _ => group_09
  | 10, _ => group_10
  | 11, _ => group_11
  | 12, _ => group_12
  | 13, _ => group_13
  | 14, _ => group_14
  | 15, _ => group_15
  | 16, _ => group_16
  | 17, _ => group_17
  | 18, _ => group_18
  | g + 19, hg => by omega

theorem covered (m : Fin 2001) (hm : 100 < m.val) (hr : m.val % 3 ≠ 0) :
    ∃ h : Fin 223, ∃ f : Fin 263, OMA.R_oeis_a065075_R1.coverageCheck m.val h.val f.val = true := by
  let j := (m.val - 101) / 5
  let i := (m.val - 101) % 5
  have hj : j < 380 := by dsimp [j]; omega
  have hi : i ∈ List.range 5 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hm' : 101 + 5 * j + i = m.val := by dsimp [j, i]; omega
  have hblock := allGroups (j / 20) (by omega) (j % 20) (Nat.mod_lt _ (by decide))
  rw [show 20 * (j / 20) + j % 20 = j by omega] at hblock
  have checked := (List.all_eq_true.mp hblock) i hi
  change verified (101 + 5 * j + i) = true at checked
  rw [hm'] at checked
  simp only [verified, beq_eq_false_iff_ne.mpr hr, Bool.false_or] at checked
  have bound : prefixLength m.val < 223 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (by omega : m.val / 9 < 223)
  exact ⟨⟨prefixLength m.val, bound⟩, ⟨262, by decide⟩, checked⟩

end A065075Certificates

theorem OMA.solution : OMA.R_oeis_a065075_R1.H1 := A065075Certificates.covered
