import Mathlib
/-! # Relation between coefficients of expansions
https://mathoverflow.net/questions/306041
-/
namespace OMA.S_mo_306041
abbrev L (F : Type*) [Field F] := LaurentSeries F
noncomputable def t (F : Type*) [Field F] : L F := HahnSeries.single 1 1
noncomputable def arg {F : Type*} [Field F] (a b c d : F) : L F :=
  (HahnSeries.single 0 a * t F + HahnSeries.single 0 b) / (HahnSeries.single 0 c * t F + HahnSeries.single 0 d)
abbrev V (F : Type*) (n : ℕ) := Fin (n+1) → F
noncomputable def ev {F : Type*} [Field F] {n : ℕ} (x : L F) (p : V F n) := ∑ i, p i • x ^ (i:ℕ)
theorem main : ∀ (F : Type*) [Field F] (a b c d : F), a*d-b*c ≠ 0 → ∀ (A B : L F) (n : ℕ),
  let x := t F
  let y := arg a b c d
  (∃ p q : V F n, ev x q ≠ 0 ∧ ev y q ≠ 0 ∧ A = ev x p / ev x q ∧ B = ev y p / ev y q) ↔
  ∀ m : ℕ, ∃ p q : V F n, ev x q ≠ 0 ∧ ev y q ≠ 0 ∧ ∀ j : ℤ, j.natAbs ≤ m →
    (ev x p - A * ev x q).coeff j = 0 ∧ (ev y p - B * ev y q).coeff j = 0 := by sorry
end OMA.S_mo_306041
