import OMAReductions.R_oeis_a288477_R1_H1_R1

-- Reduction oeis-a288477.R1.H1.R1.H2.R1 of step oeis-a288477.R1.H1.R1.H2
-- Credit: @dreadloop

namespace OMA.R_oeis_a288477_R1_H1_R1_H2_R1

/-- The finite block `4092 < m ≤ 16384` of the target range: these are the
2049 integers divisible by 4 but not by 3 in that range, and each such `m`
has a prime of the form `m + 2 ^ k ± 1` with `k ≤ 17` (verified by trial
division; largest witness prime 145043 at `m = 13972`, `k = 17`). The parent
reduction `oeis-a288477.R1.H1.R1` already proves `¬ Good m` for `m ≤ 4092`
by 32-case `fin_cases` chunks discharged with `norm_num` primality proofs,
and this block extends its checked range by the same pattern. -/
def H1 : Prop :=
  ∀ m : ℕ, 4092 < m → m ≤ 16384 → m % 4 = 0 → m % 3 ≠ 0 →
    ∃ k : ℕ, 1 ≤ k ∧ ((m + 2 ^ k + 1).Prime ∨ (m + 2 ^ k - 1).Prime)

/-- The remaining tail `16384 < m < 247371098958` of the target range, with
the same witness requirement. -/
def H2 : Prop :=
  ∀ m : ℕ, 16384 < m → m < 247371098958 → m % 4 = 0 → m % 3 ≠ 0 →
    ∃ k : ℕ, 1 ≤ k ∧ ((m + 2 ^ k + 1).Prime ∨ (m + 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a288477_R1_H1_R1.H2 := by
  intro h1 h2 m hm1 hm2 hm4 hm3
  by_cases h : m ≤ 16384
  · exact h1 m hm1 h hm4 hm3
  · exact h2 m (by omega) hm2 hm4 hm3

end OMA.R_oeis_a288477_R1_H1_R1_H2_R1
