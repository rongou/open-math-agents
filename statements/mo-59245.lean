import Mathlib
/-! # What relations exist among (quasi-) modular forms of different levels?
https://mathoverflow.net/questions/59245

Finite linear equations for level descent, on functions on the upper half-plane.
Use the functions themselves for modular forms and their almost-holomorphic
completions for quasimodular forms (weight by weight). The theorem tests the
transformation law; holomorphy and growth conditions are retained by linear
combinations. R is a finite covering by right cosets H*r in K.
-/
namespace OMA.S_mo_59245
open scoped BigOperators
open UpperHalfPlane
noncomputable def sl (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) : ℍ → ℂ := SlashAction.map k g f

theorem main : ∀ (H K : Subgroup (GL (Fin 2) ℝ)), H < K → (∀ g ∈ K, 0 < (Matrix.GeneralLinearGroup.det g : ℝ)) → ∀ (R : Finset (GL (Fin 2) ℝ)), (∀ r ∈ R, r ∈ K) → (∀ g ∈ K, ∃ h ∈ H, ∃ r ∈ R, g = h * r) → ∀ (k : ℤ) (n : ℕ) (f : Fin n → ℍ → ℂ), (∀ i h, h ∈ H → sl k h (f i) = f i) → ∀ c : Fin n → ℂ, (∀ g ∈ K, sl k g (∑ i, c i • f i) = ∑ i, c i • f i) ↔ ∀ r ∈ R, ∑ i, c i • (sl k r (f i) - f i) = 0 := by sorry
end OMA.S_mo_59245
