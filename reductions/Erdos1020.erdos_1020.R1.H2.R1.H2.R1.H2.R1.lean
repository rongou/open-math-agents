import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1
import Mathlib

/-!
Splits the strict middle range for uniformities `r ≥ 4` of the Erdős Matching Conjecture into:
- `H1`: Rank 4 (`r = 4`),
- `H2`: Higher uniformities (`r ≥ 5`).
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1

/-- The strict middle range for quadruple systems (`r = 4`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → 4 * k < n → n < (2 * k - 1) * 4 - k + 1 →
    Erdos1020.f n 4 k ≤ max ((4 * k - 1).choose 4) (n.choose 4 - (n - k + 1).choose 4)

/-- The strict middle range for uniformity at least five (`r ≥ 5`). -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ n k : ℕ, 3 ≤ k → r * k < n → n < (2 * k - 1) * r - k + 1 →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1.H2 := by
  intro h4 h5 r hr n k hk hnk hupper
  by_cases hr4 : r = 4
  · subst r
    exact h4 n k hk hnk hupper
  · exact h5 r (by omega) n k hk hnk hupper

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1
