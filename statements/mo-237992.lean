import Mathlib
/-! # Does the link of a hypersurface singularity determine its analytic type?
https://mathoverflow.net/questions/237992

Counterexample: a reduced ordinary quadruple point and its complex conjugate.
-/
namespace OMA.S_mo_237992
abbrev P := ℂ × ℂ
noncomputable def f (a : ℂ) (p : P) := p.1 * p.2 * (p.2-p.1) * (p.2-a*p.1)
def S (r : ℝ) := {p : P | Complex.normSq p.1 + Complex.normSq p.2 = r^2}
noncomputable def a : ℂ := 2 + 2 * Complex.I
def EquivGerm (a b : ℂ) := ∃ F G : P → P, F 0 = 0 ∧ G 0 = 0 ∧ AnalyticAt ℂ F 0 ∧ AnalyticAt ℂ G 0 ∧ (∀ᶠ x in nhds 0, G (F x) = x) ∧ (∀ᶠ x in nhds 0, F (G x) = x) ∧ ∀ᶠ x in nhds 0, f a x = 0 ↔ f b (F x) = 0
theorem main : (∀ r : ℝ, 0 < r → ∃ H : ℝ → P → P, Continuous (Function.uncurry H) ∧ H 0 = id ∧ (∀ t, Function.Bijective (H t) ∧ ∀ p, H t p ∈ S r ↔ p ∈ S r) ∧ ∀ p, f (star a) (H 1 p) = 0 ↔ f a p = 0) ∧ ¬ EquivGerm a (star a) := by sorry
end OMA.S_mo_237992
