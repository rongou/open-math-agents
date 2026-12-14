import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Splits the `r ≥ 5` strict middle range (`H2`) into:
- `H1`: `(r = 5, k = 3)` (`s = 2`),
- `H2`: remaining `(r ≥ 5, k ≥ 3)` with `¬(r = 5 ∧ k = 3)`.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Strict middle range for `(r = 5, k = 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n < 23 →
    Erdos1020.f n 5 3 ≤ max ((14 : ℕ).choose 5) (n.choose 5 - (n - 2).choose 5)

/-- Remaining strict middle range for `r ≥ 5, k ≥ 3` excluding `(r = 5, k = 3)`. -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ n k : ℕ, 3 ≤ k → ¬ (r = 5 ∧ k = 3) →
    r * k < n → n < (2 * k - 1) * r - k + 1 →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hr n k hk hnk hupper
  by_cases h53 : r = 5 ∧ k = 3
  · rcases h53 with ⟨rfl, rfl⟩
    rw [show n - 3 + 1 = n - 2 by omega]
    exact h1 n (by omega) (by omega)
  · exact h2 r hr n k hk h53 hnk hupper

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1
