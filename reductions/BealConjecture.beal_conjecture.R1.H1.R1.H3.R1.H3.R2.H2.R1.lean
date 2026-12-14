import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2
import Mathlib

/-! Isolate the two unit values of the right-hand base. -/
-- Source: reductions/BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3.R2.lean

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1

/-- Catalan-type degenerate case, independent of `p`. -/
def H1 : Prop :=
  ∀ X Y : ℤ, X ≠ 0 → Y ≠ 0 → (30 : ℤ) ∣ X →
    (X ^ 5 + Y ^ 3 = 1 ∨ X ^ 5 + Y ^ 3 = -1) → False

/-- Nondegenerate case `Z ≠ ±1`, enriched with `30 ∣ X` and `Y` odd. -/
def H2 : Prop :=
  ∀ p : ℕ, ∀ X Y Z : ℤ, p.Prime → 113 ≤ p →
    X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p →
    (5 : ℤ) ∣ X → (3125 : ℤ) ∣ X ^ 5 → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    ¬ (3 : ℤ) ∣ Y → ¬ (3 : ℤ) ∣ Z → Z % 2 = 1 →
    (29 : ℤ) ∣ X * Y → ((11 : ℤ) ∣ Y ∨ (19 : ℤ) ∣ X) →
    (Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21) →
    (6 : ℤ) ∣ X → Z ≠ 1 → Z ≠ -1 → (30 : ℤ) ∣ X → Y % 2 = 1 → False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2.H2 := by
  intro h1 h2 p X Y Z hp hp113 hX0 hY0 hZ0 hXY hXZ hYZ heq h5X h3125 hn5Y hn5Z
    hn3Y hn3Z hZodd h29 h1119 hY4 h6X
  have h30 : (30 : ℤ) ∣ X := by omega
  by_cases hZ1 : Z = 1
  · subst Z
    exact h1 X Y hX0 hY0 h30 (Or.inl (by rw [heq, one_pow]))
  by_cases hZm : Z = -1
  · subst Z
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    exact h1 X Y hX0 hY0 h30 (Or.inr (by rw [heq, hodd.neg_one_pow]))
  have hYodd : Y % 2 = 1 := by
    by_contra hne
    have h2Y : (2 : ℤ) ∣ Y := by omega
    have h2X : (2 : ℤ) ∣ X := by omega
    have h2Zp : (2 : ℤ) ∣ Z ^ p := by
      rw [← heq]
      exact dvd_add (dvd_pow h2X (by norm_num)) (dvd_pow h2Y (by norm_num))
    have h2Z : (2 : ℤ) ∣ Z := Int.prime_two.dvd_of_dvd_pow h2Zp
    omega
  exact h2 p X Y Z hp hp113 hX0 hY0 hZ0 hXY hXZ hYZ heq h5X h3125 hn5Y hn5Z
    hn3Y hn3Z hZodd h29 h1119 hY4 h6X hZ1 hZm h30 hYodd

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1
