import Mathlib
/-! # Topologies on diffeomorphisms groups
https://mathoverflow.net/questions/458292

Counterexample manifold: the countable disjoint union of circles. Compact supports
fit in finite unions of components, and the proposed convergence is tested on
those components with all derivatives.
-/
namespace OMA.S_mo_458292
open Set Filter Topology
open scoped ContDiff
noncomputable section
abbrev M := ℕ × Circle
def coord (f : M → M) (i : ℕ) (x : ℝ) : ℂ := (f (i, Circle.exp x)).2
structure G extends M ≃ M where
  cont : Continuous toFun
  icont : Continuous invFun
  sm : ∀ i, ContDiff ℝ ∞ (coord toFun i)
  ism : ∀ i, ContDiff ℝ ∞ (coord invFun i)
  supp : ∃ N : ℕ, ∀ p : M, N ≤ p.1 → toFun p = p

def Conv (f : ℕ → G) (g : G) : Prop :=
  ∃ N : ℕ, (∀ p : M, N ≤ p.1 → g.toFun p = p) ∧
    (∀ n (p : M), N ≤ p.1 → (f n).toFun p = p) ∧
    (∀ᶠ n in atTop, ∀ p : M, ((f n).toFun p).1 = ((g.toFun p).1)) ∧
    ∀ i k : ℕ, TendstoUniformlyOn (fun n => iteratedDeriv k (coord (f n).toFun i))
      (iteratedDeriv k (coord g.toFun i)) atTop (Icc 0 (2 * Real.pi))

theorem main : ∃ t : TopologicalSpace G, @PolishSpace G t ∧
    ∀ f g, Tendsto f atTop (@nhds G t g) ↔ Conv f g := by sorry
end
end OMA.S_mo_458292
