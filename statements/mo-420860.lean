import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant

/-!
# Fiber bundle orientability vs manifold orientability

Source: https://mathoverflow.net/questions/420860

For a smooth fiber bundle `F → E → M` with orientable manifold fiber `F`, local trivialization
transition maps take the fiber-preserving form `Φ(x, y) = (ψ(x), g(x, y))` in product charts
`ℝ^m × ℝ^f`.
1. At any point `(x, y)` where `Φ`, `ψ`, and `g(x, ·)` are Fréchet differentiable with
   derivatives `L`, `A`, and `D`, the total Jacobian determinant factors as
   `det L = det A * det D`.
2. Consequently, for any family of fiber-preserving transition maps, the 2-out-of-3 theorem holds:
   any two of (i) base orientability (`det A > 0`), (ii) total-space orientability (`det L > 0`),
   and (iii) fiber-bundle orientability (`det D > 0`) imply the third.

Credit: @yhay81
-/

namespace OMA.S_mo_420860

theorem main :
    (∀ (m f : ℕ)
      (ψ : (Fin m → ℝ) → (Fin m → ℝ))
      (g : (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
      (x : Fin m → ℝ) (y : Fin f → ℝ)
      (L : ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
      (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
      (D : (Fin f → ℝ) →L[ℝ] (Fin f → ℝ)),
      HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => (ψ p.1, g p.1 p.2)) L (x, y) →
      HasFDerivAt ψ A x →
      HasFDerivAt (g x) D y →
      LinearMap.det L.toLinearMap =
        LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap) ∧
    (∀ (m f : ℕ) (ι : Type*)
      (ψ : ι → (Fin m → ℝ) → (Fin m → ℝ))
      (g : ι → (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
      (x : ι → Fin m → ℝ) (y : ι → Fin f → ℝ)
      (L : ι → ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
      (A : ι → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
      (D : ι → (Fin f → ℝ) →L[ℝ] (Fin f → ℝ)),
      (∀ i, HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => (ψ i p.1, g i p.1 p.2))
        (L i) (x i, y i)) →
      (∀ i, HasFDerivAt (ψ i) (A i) (x i)) →
      (∀ i, HasFDerivAt (g i (x i)) (D i) (y i)) →
      (((∀ i, 0 < LinearMap.det (A i).toLinearMap) ∧
        (∀ i, 0 < LinearMap.det (D i).toLinearMap)) →
          ∀ i, 0 < LinearMap.det (L i).toLinearMap) ∧
      (((∀ i, 0 < LinearMap.det (A i).toLinearMap) ∧
        (∀ i, 0 < LinearMap.det (L i).toLinearMap)) →
          ∀ i, 0 < LinearMap.det (D i).toLinearMap) ∧
      (((∀ i, 0 < LinearMap.det (L i).toLinearMap) ∧
        (∀ i, 0 < LinearMap.det (D i).toLinearMap)) →
          ∀ i, 0 < LinearMap.det (A i).toLinearMap)) := by
  sorry

end OMA.S_mo_420860
