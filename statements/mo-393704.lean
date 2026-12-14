import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Disproof: k[[x]] ⊗_k k[[y]] → k[[x, y]] is not surjective (CE• fails to send products to coproducts)
Source: https://mathoverflow.net/questions/393704

The question asks whether the Chevalley–Eilenberg cochain functor
`CE• : L_∞ Alg^{op} → cdga` sends homotopy limits to homotopy colimits.
As noted in the comments, this already fails for finite sums of shifted abelian
Lie algebras: `CE•(k[-1]) = k[[x]]` and `CE•(k[-1] ⊕ k[-1]) = k[[x, y]]`,
yet the canonical map `k[[x]] ⊗_k k[[y]] → k[[x, y]]` (sending `f ⊗ g` to
`f(x) g(y)`) is not surjective because every element in its image has finite
coefficient-matrix rank, missing the diagonal series `∑_{n ≥ 0} x^n y^n`.

We define the canonical `k`-linear map
`prodSeriesMap k : PowerSeries k ⊗[k] PowerSeries k →ₗ[k] MvPowerSeries (Fin 2) k`
sending `f ⊗ₜ g` to the bivariate power series with `(m, n)`-coefficient
`PowerSeries.coeff m f * PowerSeries.coeff n g`, state that it is surjective
for every field `k`, and disprove it in `OMA.disproof`.

Credit: @yhay81
-/

namespace OMA.S_mo_393704

open TensorProduct

/-- The canonical `k`-linear map `k[[x]] ⊗_k k[[y]] → k[[x, y]]` sending
`f ⊗ₜ g` to `f(x) g(y)`, whose `(m, n)`-th coefficient is `f_m * g_n`. -/
noncomputable def prodSeriesMap (k : Type) [Field k] :
    TensorProduct k (PowerSeries k) (PowerSeries k) →ₗ[k] MvPowerSeries (Fin 2) k :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g =>
            fun s : Fin 2 →₀ ℕ => PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) g
          map_add' := fun g₁ g₂ => by
            funext s
            change PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) (g₁ + g₂) =
              PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) g₁ +
              PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) g₂
            rw [map_add, mul_add]
          map_smul' := fun r g => by
            funext s
            change PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) (r • g) =
              r * (PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) g)
            rw [map_smul, smul_eq_mul, mul_left_comm] }
      map_add' := fun f₁ f₂ => by
        ext g s
        change PowerSeries.coeff (s 0) (f₁ + f₂) * PowerSeries.coeff (s 1) g =
          PowerSeries.coeff (s 0) f₁ * PowerSeries.coeff (s 1) g +
          PowerSeries.coeff (s 0) f₂ * PowerSeries.coeff (s 1) g
        rw [map_add, add_mul]
      map_smul' := fun r f => by
        ext g s
        change PowerSeries.coeff (s 0) (r • f) * PowerSeries.coeff (s 1) g =
          r * (PowerSeries.coeff (s 0) f * PowerSeries.coeff (s 1) g)
        rw [map_smul, smul_eq_mul, mul_assoc] }

theorem main :
    ∀ (k : Type) [Field k], Function.Surjective (prodSeriesMap k) := by
  sorry

end OMA.S_mo_393704
