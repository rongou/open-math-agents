import Mathlib
/-! # A question in Sobolev spaces involving time
https://mathoverflow.net/questions/373166

Use normalized Dirichlet sine coefficients on Ω=(0,π). The energy norm squared is
Σ n² |aₙ|² and the dual energy norm squared is Σ n⁻² |aₙ|² (n starts at one).
These separable sequence spaces have coordinate-generated Borel sigma algebras.
Testing the Bochner identity coordinatewise is equivalent since coordinates separate points.
-/
namespace OMA.S_mo_373166
open MeasureTheory Set
noncomputable def energy (dual : Bool) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if dual then (a k / (k+1 : ℕ))^2 else (((k+1 : ℕ) : ℝ) * a k)^2
noncomputable def timeLp (p : ℕ) (dual : Bool) (a : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, AEStronglyMeasurable (fun t => a t k) (volume.restrict (Ioo 0 1))) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), Summable (energy dual (a t))) ∧
  IntegrableOn (fun t => (Real.sqrt (∑' k, energy dual (a t) k))^p) (Ioo 0 1)
theorem main : ∀ u v : ℝ → ℕ → ℝ, timeLp 2 false u → timeLp 2 true v →
  (∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
    ∀ k, (∫ t in (0:ℝ)..1, u t k * deriv φ t) = -(∫ t in (0:ℝ)..1, v t k * φ t)) →
  timeLp 1 false v := by sorry
end OMA.S_mo_373166
