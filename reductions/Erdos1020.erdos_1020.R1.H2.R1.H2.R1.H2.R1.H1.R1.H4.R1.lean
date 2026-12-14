import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Splits `r = 4, k ≥ 6` (`R1.H2.R1.H2.R1.H2.R1.H1.R1.H4`) into `k = 6` (`s = 5`) and `k ≥ 7` (`s ≥ 6`).
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-- Strict middle range for `(r = 4, k = 6)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 24 < n → n < 39 →
    Erdos1020.f n 4 6 ≤ max ((23 : ℕ).choose 4) (n.choose 4 - (n - 5).choose 4)

/-- Strict middle range for `(r = 4, k ≥ 7)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 7 ≤ k → 4 * k < n → n < (2 * k - 1) * 4 - k + 1 →
    Erdos1020.f n 4 k ≤ max ((4 * k - 1).choose 4) (n.choose 4 - (n - k + 1).choose 4)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 n k hk hnk hupper
  by_cases hk6 : k = 6
  · subst k; rw [show n - 6 + 1 = n - 5 by omega]; exact h1 n (by omega) (by omega)
  · exact h2 n k (by omega) hnk hupper

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
