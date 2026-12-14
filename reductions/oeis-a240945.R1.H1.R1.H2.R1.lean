import OMAReductions.R_oeis_a240945_R1_H1_R1

/-!
# Split the upper half-period into two certificate blocks

The residue classes modulo `500` and the ten nonzero terminal digits are preserved
exactly.  Each child now handles `125000000` consecutive exponent residues rather
than the original `250000000`; no case of the parent hypothesis is discarded.
-/

namespace OMA.R_oeis_a240945_R1_H1_R1_H2_R1

private def classes : List ℕ :=
  [4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34,
   35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64,
   65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88,
   89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118,
   122, 123, 124, 125, 126, 127]

private def NonzeroSuffix (k : ℕ) : Prop := ∀ i : ℕ, i < 10 →
  (9 ^ (k % 500000000) % 10 ^ 10) / 10 ^ i % 10 ≠ 0

/-- The third quarter of the full period. -/
def H1 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ classes →
    250000000 ≤ k % 500000000 → k % 500000000 < 375000000 →
    NonzeroSuffix k → 0 ∈ Nat.digits 10 (9 ^ k)

/-- The fourth quarter of the full period. -/
def H2 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ classes →
    375000000 ≤ k % 500000000 →
    NonzeroSuffix k → 0 ∈ Nat.digits 10 (9 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a240945_R1_H1_R1.H2 := by
  intro hlo hhi k hk hm hb hn
  by_cases h : k % 500000000 < 375000000
  · exact hlo k hk hm hb h hn
  · exact hhi k hk hm (by omega) hn

end OMA.R_oeis_a240945_R1_H1_R1_H2_R1
