import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Splits the strict middle range for quadruple systems (`r = 4`, `k ≥ 3`) into:
- `H1`: `k = 3` (`s = 2`),
- `H2`: `k = 4` (`s = 3`),
- `H3`: `k = 5` (`s = 4`),
- `H4`: `k ≥ 6` (`s ≥ 5`).
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Strict middle range for `(r = 4, k = 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n < 18 →
    Erdos1020.f n 4 3 ≤ max ((11 : ℕ).choose 4) (n.choose 4 - (n - 2).choose 4)

/-- Strict middle range for `(r = 4, k = 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → n < 25 →
    Erdos1020.f n 4 4 ≤ max ((15 : ℕ).choose 4) (n.choose 4 - (n - 3).choose 4)

/-- Strict middle range for `(r = 4, k = 5)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 20 < n → n < 32 →
    Erdos1020.f n 4 5 ≤ max ((19 : ℕ).choose 4) (n.choose 4 - (n - 4).choose 4)

/-- Strict middle range for `(r = 4, k ≥ 6)`. -/
def H4 : Prop :=
  ∀ n k : ℕ, 6 ≤ k → 4 * k < n → n < (2 * k - 1) * 4 - k + 1 →
    Erdos1020.f n 4 k ≤ max ((4 * k - 1).choose 4) (n.choose 4 - (n - k + 1).choose 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n k hk hnk hupper
  by_cases hk3 : k = 3
  · subst k; rw [show n - 3 + 1 = n - 2 by omega]; exact h1 n (by omega) (by omega)
  · by_cases hk4 : k = 4
    · subst k; rw [show n - 4 + 1 = n - 3 by omega]; exact h2 n (by omega) (by omega)
    · by_cases hk5 : k = 5
      · subst k; rw [show n - 5 + 1 = n - 4 by omega]; exact h3 n (by omega) (by omega)
      · exact h4 n k (by omega) hnk hupper

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1
