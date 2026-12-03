import Mathlib

/-! # Is curvature of the canonical line bundle always (1,1)?
https://mathoverflow.net/questions/468184

Use global coordinates on R⁴, standard symplectic form dx₀∧dx₁+dx₂∧dx₃,
diagonal metric gᵢᵢ=hᵢ² and the orthonormal frame Eᵢ=∂ᵢ/hᵢ. J takes E₀ to
E₁ and E₂ to E₃. Reciprocal scales give compatibility. -/
namespace OMA.S_mo_468184
open scoped ContDiff
abbrev V := Fin 4 → ℝ
noncomputable def pd (f : V → ℝ) (i : Fin 4) (x : V) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0
/-- Koszul formula for ⟨∇_{∂k} Eᵢ,Eⱼ⟩ for distinct i,j. -/
noncomputable def spin (h : Fin 4 → V → ℝ) (i j k : Fin 4) (x : V) : ℝ :=
  (if k = j then pd (h j) i x / h i x else 0) -
  (if k = i then pd (h i) j x / h j x else 0)
/-- Imaginary connection coefficient on the canonical determinant cotangent
line: minus the unitary trace of the J-projected Levi-Civita connection. -/
noncomputable def A (h : Fin 4 → V → ℝ) (k : Fin 4) (x : V) : ℝ :=
  -(spin h 0 1 k x + spin h 2 3 k x)
/-- Imaginary curvature dA evaluated on Eᵢ,Eⱼ. -/
noncomputable def F (h : Fin 4 → V → ℝ) (i j : Fin 4) (x : V) : ℝ :=
  (pd (A h j) i x - pd (A h i) j x) / (h i x * h j x)
/-- Necessary consequence of universal type (1,1): invariance on E₀,E₂. -/
theorem main : ∀ (h : Fin 4 → V → ℝ), (∀ i, ContDiff ℝ ∞ (h i)) →
    (∀ i x, 0 < h i x) → (∀ x, h 0 x * h 1 x = 1 ∧ h 2 x * h 3 x = 1) →
    ∀ x, F h 0 2 x = F h 1 3 x := by sorry
end OMA.S_mo_468184
