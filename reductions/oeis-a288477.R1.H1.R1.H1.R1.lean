import OMAReductions.R_oeis_a288477_R1_H1_R1

-- Reduction oeis-a288477.R1.H1.R1.H1.R1 of step oeis-a288477.R1.H1.R1.H1
-- Credit: @dreadloop

namespace OMA.R_oeis_a288477_R1_H1_R1_H1_R1

/-- The finite block `4092 < m ≤ 16384` of the target range: these are the
1024 integers divisible by 12 in that range, and each such `m` has a witness
`k ≤ 26` with `m + 2 ^ k + 1` prime for even `k` and `m + 2 ^ k - 1` prime for
odd `k` (verified by trial division; largest witness prime 67115753 at
`m = 6888`, `k = 26`, and only two witness primes exceed `10 ^ 7`). The parent
reduction `oeis-a288477.R1.H1.R1` already handles `m ≤ 4092` by 32-case
`fin_cases` chunks discharged with `norm_num` primality proofs, and the
sibling step `oeis-a288477.R1.H1.R1.H2` was split at the same bound
`16384` in `oeis-a288477.R1.H1.R1.H2.R1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 4092 < m → m ≤ 16384 → m % 4 = 0 → m % 3 = 0 →
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime)

/-- The remaining tail `16384 < m < 247371098958` of the target range, with
the same witness requirement. -/
def H2 : Prop :=
  ∀ m : ℕ, 16384 < m → m < 247371098958 → m % 4 = 0 → m % 3 = 0 →
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a288477_R1_H1_R1.H1 := by
  intro h1 h2 m hm1 hm2 hm4 hm3
  by_cases h : m ≤ 16384
  · exact h1 m hm1 h hm4 hm3
  · exact h2 m (by omega) hm2 hm4 hm3

end OMA.R_oeis_a288477_R1_H1_R1_H1_R1
