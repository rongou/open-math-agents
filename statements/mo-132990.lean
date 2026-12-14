import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Retarded Green's function and strong-coupling rescaling for nonlinear Klein-Gordon ODEs

Source: https://mathoverflow.net/questions/132990
Credit: @yhay81

The question considers the nonlinear Klein-Gordon equation `∂_t² φ + λ φ³ = δ(t)`
(`λ > 0`), its leading linear ODE `∂_t² G + λ G = δ(t)`, and the strong-coupling
time rescaling `τ = √λ t`.

We formalize both exact properties:
1. Retarded Green's function: for `λ > 0`, `G(t) = (sin(√λ t) / √λ) 1_{t ≥ 0}`
   satisfies `G(0) = 0`, `G'' + λ G = 0` on both `(0, ∞)` and `(-∞, 0)`, and the
   unit derivative jump `G'(0⁺) = 1`, `G'(0⁻) = 0` (so `G'' + λ G = δ(t)`).
2. Strong-coupling rescaling: for `φ(t) = ψ(√λ t)` (`λ > 0`), the chain rule gives
   `φ'(t) = √λ ψ'(√λ t)`, `φ''(t) = λ ψ''(√λ t)`, and
   `φ''(t) + λ φ(t)³ = λ (ψ''(√λ t) + ψ(√λ t)³)`.
-/

namespace OMA.S_mo_132990

open Filter

/-- Retarded Green's function `G(t) = (sin(√λ t) / √λ) 1_{t ≥ 0}` for `G'' + λ G = δ(t)`
and strong-coupling rescaling `τ = √λ t` for `φ'' + λ φ³`. -/
theorem main :
    (∀ lam : ℝ, 0 < lam →
      let G : ℝ → ℝ := fun t => if 0 ≤ t then Real.sin (Real.sqrt lam * t) / Real.sqrt lam else 0
      let G' : ℝ → ℝ := fun t => if 0 ≤ t then Real.cos (Real.sqrt lam * t) else 0
      G 0 = 0 ∧
      (∀ t : ℝ, 0 < t → HasDerivAt G (G' t) t ∧ HasDerivAt G' (-lam * G t) t) ∧
      (∀ t : ℝ, t < 0 → HasDerivAt G (G' t) t ∧ HasDerivAt G' (-lam * G t) t) ∧
      Tendsto G' (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto G' (nhdsWithin 0 (Set.Iio 0)) (nhds 0)) ∧
    (∀ (lam t : ℝ) (ψ ψ' ψ'' : ℝ → ℝ),
      0 < lam →
      HasDerivAt ψ (ψ' (Real.sqrt lam * t)) (Real.sqrt lam * t) →
      HasDerivAt ψ' (ψ'' (Real.sqrt lam * t)) (Real.sqrt lam * t) →
      HasDerivAt (fun s => ψ (Real.sqrt lam * s)) (Real.sqrt lam * ψ' (Real.sqrt lam * t)) t ∧
      HasDerivAt (fun s => Real.sqrt lam * ψ' (Real.sqrt lam * s))
        (lam * ψ'' (Real.sqrt lam * t)) t ∧
      lam * ψ'' (Real.sqrt lam * t) + lam * (ψ (Real.sqrt lam * t)) ^ 3 =
        lam * (ψ'' (Real.sqrt lam * t) + (ψ (Real.sqrt lam * t)) ^ 3)) := by
  sorry

end OMA.S_mo_132990
