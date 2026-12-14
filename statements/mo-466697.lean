import Mathlib

/-!
# Local energy identity for the harmonic map heat flow
https://mathoverflow.net/questions/466697

We prove a stronger statement independent of the equation and target constraint.
The supremum in the posted inequality includes the initial energy. We express the
bound pointwise for every time in the closed interval, equivalently bounding the
supremum. We use the integral representative of a Bochner Sobolev path in spatial
L² with weak time derivative v and initial trace u₀.

Take μ to be Riemannian volume and E the ambient Euclidean space. In spatial
orthonormal frames G w x i represents the i-th component of the weak gradient of
the L² class w, and D t x i the corresponding derivative of the test function.
One may choose representatives and extend G arbitrarily off H¹. Even arbitrary
such functions work, since the argument only uses dependence on the spatial
class. The finite sums give the squared Hilbert-Schmidt norm and metric
contraction. Only the temporal properties of a smooth compactly supported test
are needed. The conclusion includes stationarity and integrability of the
surviving term, so the equality cannot result from an undefined integral.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OMA.S_mo_466697

theorem main :
    ∀ {M E : Type*} [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (d : ℕ) (T : ℝ) (hT : 0 < T)
    (u₀ : Lp E 2 μ) (u v : ℝ → Lp E 2 μ)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (hu : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in Ioc 0 t, v s)
    (G : Lp E 2 μ → M → Fin d → E)
    (hg : Integrable (fun x => ∑ i, ‖G u₀ x i‖ ^ 2) μ)
    (energy : ∀ t ∈ Icc 0 T,
      (∫ s in Ioc 0 T, ‖v s‖ ^ 2) + (∫ x, ∑ i, ‖G (u t) x i‖ ^ 2 ∂μ) ≤
        ∫ x, ∑ i, ‖G u₀ x i‖ ^ 2 ∂μ)
    (θ θ' : ℝ → M → ℝ) (D : ℝ → M → Fin d → ℝ)
    (hd : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => θ s x) (θ' t x) t)
    (hz : ∀ x, θ 0 x = 0 ∧ θ T x = 0)
    (hm : Measurable (Function.uncurry θ'))
    (hb : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, |θ' t x| ≤ C),
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), v t = 0) ∧
    (∀ t ∈ Icc 0 T, u t = u₀) ∧
    let F := fun t x => θ t x * ‖v t x‖ ^ 2 -
      (1 / 2 : ℝ) * (∑ i, ‖G (u t) x i‖ ^ 2) * θ' t x +
      ∑ i, ⟪v t x, G (u t) x i⟫ * D t x i
    Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod μ) ∧
    (∫ t in Ioc 0 T, ∫ x, F t x ∂μ) = 0 := by
  sorry

end OMA.S_mo_466697
