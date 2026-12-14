import Mathlib
/-! # Fokker–Planck equation for very degenerate diffusion processes
https://mathoverflow.net/questions/409364
-/
namespace OMA.S_mo_409364
open MeasureTheory Set ProbabilityTheory
noncomputable def gen (a b : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s x : ℝ) : ℝ :=
  if 0 < x then b s x * deriv f x + a s x ^ 2 / 2 * deriv (deriv f) x else 0
noncomputable def law (α : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (α s) • Measure.dirac 0 + (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (p s x))
/-- The integrated weak forward equation in the martingale formulation of the diffusion. -/
theorem main : ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ m) (X : ℝ → Ω → ℝ) (a b p : ℝ → ℝ → ℝ) (α : ℝ → ℝ),
    Continuous (Function.uncurry a) → Continuous (Function.uncurry b) →
    (∀ s ≥ 0, ∀ x, a s x ∈ Icc 1 2 ∧ 0 ≤ b s x) →
    (∀ s ≥ 0, Measurable (X s)) → (∀ s ≥ 0, Measurable (p s)) →
    (∀ s ≥ 0, ∀ x > 0, 0 ≤ p s x) → (∀ s ≥ 0, 0 ≤ α s) → α 0 = 0 →
    (∀ s ≥ 0, P.map (X s) = law α p s) →
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => f (X t ω) - ∫ s in Ioc 0 t, gen a b f s (X s ω)) F P) →
    ∀ (t : ℝ), 0 ≤ t → ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    Integrable (fun z : ℝ × Ω => gen a b f z.1 (X z.1 z.2)) ((volume.restrict (Ioc 0 t)).prod P) →
    α t * f 0 + (∫ x in Ioi 0, p t x * f x) - (∫ x in Ioi 0, p 0 x * f x) =
      ∫ s in Ioc 0 t, ∫ x in Ioi 0, p s x * (b s x * deriv f x + a s x ^ 2 / 2 * deriv (deriv f) x) := by sorry
end OMA.S_mo_409364
