import Mathlib

/-!
# A specific case of the p-center problem
Source: https://mathoverflow.net/questions/195664
Existence of an optimal p-point set for the stated attained-maximum objective.
-/
namespace OMA.S_mo_195664
abbrev Vec (m : ℕ) := Fin m → ℝ
def simplex {m} (x : Vec m) := (∀ i, 0 < x i) ∧ ∑ i, x i = 1
def D {m} (x y : Vec m) := ∑ i, |x i - y i|
def cell {m} (S : Finset (Vec m)) (u v : Vec m) := simplex v ∧ ∀ z ∈ S, z ≠ u → D v u < D v z
def covers {m} (S : Finset (Vec m)) (u : Vec m) (T : Finset (Vec m)) (r : ℝ) := ∀ v, cell S u v → ∃ w ∈ T, D v w ≤ r

theorem main : ∀ (m : ℕ), 0 < m → ∀ (S : Finset (Vec m)), (∀ x ∈ S, simplex x) → ∀ u ∈ S, ∀ p : ℕ, 0 < p → ∃ (T : Finset (Vec m)) (r : ℝ), T.card = p ∧ (∀ w ∈ T, cell S u w) ∧ covers S u T r ∧ (∃ v, cell S u v ∧ ∀ w ∈ T, r ≤ D v w) ∧ (∀ (U : Finset (Vec m)) (s : ℝ), U.card = p → (∀ w ∈ U, cell S u w) → covers S u U s → r ≤ s) := by
  sorry
end OMA.S_mo_195664
