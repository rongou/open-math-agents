import Mathlib

/-!
# Is it possible to approximate a compact set of the plane by compact sets with smooth boundary?

Source: https://mathoverflow.net/questions/75600
Credit: @bufoproover

Let K be a connected compact subset of the complex plane whose boundary is a
simple closed piecewise C¹ curve. Let A(K) consist of the complex-valued
functions holomorphic on the complement of K in the Riemann sphere and
continuous up to the boundary of K. This means the entire complement, not
just its unbounded component. Holomorphy at infinity is tested in the
reciprocal coordinate, and values in the interior of K are immaterial.

The source invokes the Riemann mapping theorem for the approximation without
the integral condition. Can one choose a decreasing sequence of compact sets
Kₙ with intersection K, each with an analytic simple closed boundary, such
that the integral of g(z) dz around the boundary of Kₙ tends to its integral
around the boundary of K for every g in A(K), with the same sequence for all g?

The sequence is indexed by the natural numbers starting at zero, and
decreasing means Kₙ₊₁ ⊆ Kₙ. No set is required to contain the region enclosed
by its boundary. A simple closed curve is parametrized by a continuous
1-periodic map injective on [0, 1). Piecewise C¹ means C¹ on each closed
subinterval of a finite subdivision of [0, 1]. An analytic boundary admits a
real-analytic parametrization with nowhere vanishing derivative. Each contour
is traversed once counterclockwise, as specified by the integral of
1/(z - a) being 2πi for some point a off the contour.
-/

namespace OMA.S_mo_75600

open Filter MeasureTheory
open scoped Topology

def JordanBoundary (K : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Function.Periodic γ 1 ∧
    Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = frontier K

def PiecewiseC1 (γ : ℝ → ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ i : Fin m, ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ))

def RegularAnalytic (γ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0

noncomputable def contourIntegral (γ : ℝ → ℂ) (hγ : Continuous γ)
    (g : ℂ → ℂ) : ℂ :=
  let p : Path (γ 0) (γ 1) :=
    { toFun := fun t => γ (t : ℝ)
      continuous_toFun := hγ.comp continuous_subtype_val
      source' := rfl
      target' := rfl }
  curveIntegral (fun z : ℂ => g z • ContinuousLinearMap.id ℂ ℂ) p

def PositiveOrientation (K : Set ℂ) (γ : ℝ → ℂ)
    (hγ : JordanBoundary K γ) : Prop :=
  ∃ a : ℂ, a ∉ frontier K ∧
    contourIntegral γ hγ.1 (fun z => (z - a)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I

def A (K : Set ℂ) : Set (ℂ → ℂ) := by
  classical
  exact {g | DifferentiableOn ℂ g Kᶜ ∧ ContinuousOn g (Kᶜ ∪ frontier K) ∧
    ∃ a : ℂ, DifferentiableAt ℂ (fun w : ℂ => if w = 0 then a else g w⁻¹) 0}

theorem main :
    ∀ K : Set ℂ, IsCompact K → IsConnected K →
      (∃ γ : ℝ → ℂ, JordanBoundary K γ ∧ PiecewiseC1 γ) →
      ∃ (Ks : ℕ → Set ℂ) (γ : ℝ → ℂ) (δ : ℕ → ℝ → ℂ)
        (hγ : JordanBoundary K γ)
        (hδ : ∀ n, JordanBoundary (Ks n) (δ n)),
        PiecewiseC1 γ ∧ PositiveOrientation K γ hγ ∧
        Antitone Ks ∧ (⋂ n, Ks n) = K ∧
        (∀ n, IsCompact (Ks n) ∧ RegularAnalytic (δ n) ∧
          PositiveOrientation (Ks n) (δ n) (hδ n)) ∧
        ∀ g ∈ A K,
          Tendsto (fun n => contourIntegral (δ n) (hδ n).1 g) atTop
            (𝓝 (contourIntegral γ hγ.1 g)) := by
  sorry

end OMA.S_mo_75600
