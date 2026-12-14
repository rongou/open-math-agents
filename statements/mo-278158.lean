import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Two semistable limit cycles of a quadratic planar vector field

MathOverflow question 278158
https://mathoverflow.net/questions/278158/two-semi-stable-limit-cycles-with-disjoint-interior
Credit: @deepqntm
-/

namespace OMA.S_mo_278158

open Filter Set
open scoped Topology

private abbrev Plane := ℝ × ℝ

private noncomputable def quadraticField (a : Fin 6 → Plane) (x : Plane) : Plane :=
  a 0 + x.1 • a 1 + x.2 • a 2 + x.1 ^ 2 • a 3 + (x.1 * x.2) • a 4 + x.2 ^ 2 • a 5

/-- For a simple closed orbit, this is its bounded complementary component. -/
private def enclosedRegion (C : Set Plane) : Set Plane :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

/-- Solutions starting sufficiently near the orbit on this side stay near it
and approach it in forward time. -/
private def AttractsFrom (V : Plane → Plane) (C side : Set Plane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ side, Metric.infDist x C < δ →
      ∃ solution : ℝ → Plane, solution 0 = x ∧
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt solution (V (solution t)) (Ici 0) t ∧
          Metric.infDist (solution t) C < ε) ∧
        Tendsto (fun t => Metric.infDist (solution t) C) atTop (𝓝 0)

/-- A regular simple periodic orbit attracts from one side and repels from
the other. Repulsion is attraction for the reversed vector field. -/
private def IsSemistableCycle (V : Plane → Plane) (γ : ℝ → Plane) : Prop :=
  let C := range γ
  let inside := enclosedRegion C
  let outside := (C ∪ inside)ᶜ
  let reverse := fun x => -V x
  (∃ period : ℝ, 0 < period ∧ Function.Periodic γ period ∧ InjOn γ (Ico 0 period)) ∧
    (∀ t, HasDerivAt γ (V (γ t)) t ∧ V (γ t) ≠ 0) ∧
    ((AttractsFrom V C inside ∧ AttractsFrom reverse C outside) ∨
      (AttractsFrom V C outside ∧ AttractsFrom reverse C inside))

/-- Does a planar polynomial vector field of degree two admit two semistable
limit cycles with disjoint bounded interiors? Such an example would also
supply the single semistable cycle asked for in the first part of the post. -/
theorem main :
    ∃ (a : Fin 6 → Plane) (γ₁ γ₂ : ℝ → Plane),
      (a 3 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0) ∧
      IsSemistableCycle (quadraticField a) γ₁ ∧ IsSemistableCycle (quadraticField a) γ₂ ∧
      Disjoint (range γ₁) (range γ₂) ∧
      Disjoint (enclosedRegion (range γ₁)) (enclosedRegion (range γ₂)) := by
  sorry

end OMA.S_mo_278158
