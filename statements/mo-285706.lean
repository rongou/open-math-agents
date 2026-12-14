import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Problem `mo-285706`: Concavification of Orlicz function

Source: https://mathoverflow.net/questions/285706

In the Handbook of the Geometry of Banach Spaces, Vol. 1, p. 855, Johnson and Schechtman state
(citing Bretagnolle and Dacunha-Castelle) that for a nondegenerate Orlicz function `M` and
`1 ≤ p`, the following are equivalent:
1. The unit vector basis of the Orlicz sequence space `ℓ_M` is `p`-convex and `2`-concave;
2. `u ↦ M(u^{1/p})` is equivalent near `0` to a convex function on `[0, ∞)` vanishing at `0`,
   and `u ↦ M(u^{1/2})` is equivalent near `0` to a concave function on `[0, ∞)` vanishing at `0`.

We formalize this exact equivalence for finitely supported sequences in `ℓ_M` equipped with the
Luxemburg norm.
-/

open Filter Set

namespace OMA.S_mo_285706

/-- A nondegenerate Orlicz function `M : ℝ → ℝ`: even, convex, nonnegative, vanishing at `0`,
strictly positive on `(0, ∞)`, and tending to `+∞` at `+∞`. -/
structure IsOrliczFunction (M : ℝ → ℝ) : Prop where
  even : ∀ t : ℝ, M (-t) = M t
  convex : ConvexOn ℝ univ M
  zero : M 0 = 0
  nonneg : ∀ t : ℝ, 0 ≤ M t
  pos : ∀ t : ℝ, 0 < t → 0 < M t
  tendsto_atTop : Tendsto M atTop atTop

/-- The Luxemburg norm on finitely supported sequences `x : Fin n → ℝ` in the Orlicz sequence
space `ℓ_M`: `‖x‖_M = inf { ρ > 0 : ∑_k M(|x_k| / ρ) ≤ 1 }`. -/
noncomputable def luxemburgNorm (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1 }

/-- The unit vector basis of `ℓ_M` is `p`-convex if there is a constant `C > 0` such that
`‖(∑_j |x_j|^p)^{1/p}‖_M ≤ C (∑_j ‖x_j‖_M^p)^{1/p}` for all finite families of finitely
supported sequences `x_1, ..., x_m`. -/
def IsPConvex (M : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ),
    luxemburgNorm M (fun k => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)) ≤
      C * (∑ j : Fin m, (luxemburgNorm M (x j)) ^ p) ^ (1 / p)

/-- The unit vector basis of `ℓ_M` is `q`-concave if there is a constant `C > 0` such that
`(∑_j ‖x_j‖_M^q)^{1/q} ≤ C ‖(∑_j |x_j|^q)^{1/q}‖_M` for all finite families of finitely
supported sequences `x_1, ..., x_m`. -/
def IsQConcave (M : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ),
    (∑ j : Fin m, (luxemburgNorm M (x j)) ^ q) ^ (1 / q) ≤
      C * luxemburgNorm M (fun k => (∑ j : Fin m, |x j k| ^ q) ^ (1 / q))

/-- Two functions `f, g : ℝ → ℝ` are equivalent near `0` on `[0, ∞)` if there exist `A ≥ 1` and
`u₀ > 0` such that `A⁻¹ g(u) ≤ f(u) ≤ A g(u)` for all `u ∈ [0, u₀]`. -/
def EquivNearZero (f g : ℝ → ℝ) : Prop :=
  ∃ (A u₀ : ℝ), 1 ≤ A ∧ 0 < u₀ ∧
    ∀ u ∈ Icc (0 : ℝ) u₀, A⁻¹ * g u ≤ f u ∧ f u ≤ A * g u

/-- Bretagnolle–Dacunha-Castelle / Johnson–Schechtman characterization: for any Orlicz function
`M` and `1 ≤ p`, the unit vector basis of `ℓ_M` is `p`-convex and `2`-concave if and only if
`u ↦ M(u^{1/p})` is equivalent near `0` to a nonnegative convex function on `[0, ∞)` vanishing at
`0` and `u ↦ M(u^{1/2})` is equivalent near `0` to a nonnegative concave function on `[0, ∞)`
vanishing at `0`. -/
theorem main :
    ∀ (M : ℝ → ℝ) (p : ℝ),
      IsOrliczFunction M → 1 ≤ p →
      ((IsPConvex M p ∧ IsQConcave M 2) ↔
       ((∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ φ u) ∧
           EquivNearZero (fun u => M (u ^ (1 / p))) φ) ∧
        (∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧
           EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ))) := by
  sorry

end OMA.S_mo_285706
