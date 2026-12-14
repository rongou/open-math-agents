import Mathlib
/-! # Explicit global dual basis for smooth cotangent sections on complex projective space
https://mathoverflow.net/questions/396391 -/
open scoped ContDiff
namespace OMA.S_mo_396391
abbrev I (n : ℕ) := Option (Fin n)
abbrev V (n : ℕ) := I n → ℂ
noncomputable def normSq {n} (z : V n) : ℂ := ∑ i, star (z i) * z i
/-- Pullbacks of smooth (1,0)-forms to punctured homogeneous coordinate space: horizontal and invariant under scalar multiplication. -/
def SectionForm {n} (a : V n → V n) : Prop :=
 (∀ i, ContDiffOn ℝ ∞ (fun z => a z i) {z | z ≠ 0}) ∧
 (∀ z ≠ 0, ∑ i, a z i * z i = 0) ∧
 (∀ (c : ℂ), c ≠ 0 → ∀ z ≠ 0, ∀ i, a (c • z) i = (c⁻¹) * a z i)
noncomputable def form {n} (k i : I n) (z : V n) (j : I n) : ℂ :=
 star (z k) / normSq z * ((if i = j then 1 else 0) - z i * (star (z j) / normSq z))
def coeff {n} (k i : I n) (a : V n → V n) (z : V n) := z k * a z i
def chartPt {n} (u : Fin n → ℂ) : V n := fun j => j.elim 1 u
theorem main : ∀ n : ℕ, 0 < n →
 (∀ k i : I n, SectionForm (form k i)) ∧
 (∀ (a : V n → V n), SectionForm a →
 (∀ k i : I n, ContDiffOn ℝ ∞ (coeff k i a) {z | z ≠ 0} ∧
 ∀ c : ℂ, c ≠ 0 → ∀ z ≠ 0, coeff k i a (c • z) = coeff k i a z) ∧
 ∀ z ≠ 0, ∀ j, ∑ k, ∑ i, coeff k i a z * form k i z j = a z j) ∧
 (∀ (u : Fin n → ℂ) (k i : I n) (j : Fin n), form k i (chartPt u) (some j) =
 star (chartPt u k) / normSq (chartPt u) * ((if i = some j then 1 else 0) - chartPt u i * (star (u j) / normSq (chartPt u)))) := by sorry
end OMA.S_mo_396391
