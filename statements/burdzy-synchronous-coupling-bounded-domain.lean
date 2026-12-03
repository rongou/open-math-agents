import Mathlib

/-!
# A nonconvergent synchronous coupling in a bounded planar domain

Source: https://sites.math.washington.edu/~burdzy/open_mathjax.php, Problem 5(i).

The coupling uses a common planar Brownian driver and two Skorokhod
reflection equations. The Stieltjes measures are supported on the
respective boundary hitting times.
-/

namespace OMA.S_burdzy_synchronous_coupling_bounded_domain

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def HasSmoothInwardNormal (D : Set Plane) (normal : Plane → Plane) : Prop :=
  Measurable normal ∧ ∀ x ∈ frontier D, ‖normal x‖ = 1 ∧
    ∃ (U : Set Plane) (g : Plane → ℝ) (c : ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ⊤ g U ∧
      (∀ y ∈ U, y ∈ D ↔ 0 < g y) ∧ g x = 0 ∧ 0 < c ∧
      ∀ v, fderiv ℝ g x v = c * ⟪normal x, v⟫

def Reflects (D : Set Plane) (normal : Plane → Plane) (x₀ : Plane)
    (B X : ℝ≥0 → Plane) (L : StieltjesFunction ℝ) : Prop :=
  Continuous X ∧ Continuous L ∧ L 0 = 0 ∧
    (∀ t, X t ∈ closure D) ∧
    L.measure {s : ℝ | 0 ≤ s ∧ X s.toNNReal ∈ D} = 0 ∧
    ∀ t, X t = x₀ + B t +
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), normal (X s.toNNReal) ∂L.measure

theorem main :
    ∃ (D : Set Plane) (normal : Plane → Plane) (x₀ y₀ : Plane),
      IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      HasSmoothInwardNormal D normal ∧ x₀ ∈ closure D ∧ y₀ ∈ closure D ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧
        ∃ (B X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → StieltjesFunction ℝ),
          (∀ i : Fin 2, IsBrownianReal (fun t ω => B t ω i) μ) ∧
          IndepFun (fun ω t => B t ω 0) (fun ω t => B t ω 1) μ ∧
          (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
          (∀ᵐ ω ∂μ,
            Reflects D normal x₀ (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
            Reflects D normal y₀ (fun t => B t ω) (fun t => Y t ω) (Ly ω)) ∧
          0 < μ {ω | ¬ Tendsto (fun t => dist (X t ω) (Y t ω)) atTop (𝓝 0)} := by
  sorry

end OMA.S_burdzy_synchronous_coupling_bounded_domain
