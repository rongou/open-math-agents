import Mathlib

namespace OMA.S_mo_246900

open Filter
open scoped Topology

/-- The local ring of real analytic germs at a point of real coordinate space. -/
def analyticGermSubring {n : ℕ} (x : Fin n → ℝ) : Subring (Germ (𝓝 x) ℝ) where
  carrier := {g | ∃ f : (Fin n → ℝ) → ℝ, AnalyticAt ℝ f x ∧ (f : Germ (𝓝 x) ℝ) = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun y => f y + g y, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun y => f y * g y, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun y => -f y, hf.neg, rfl⟩

/-- Pullback of analytic germs by composition. -/
def analyticPullback {n m : ℕ} {x : Fin n → ℝ} {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : AnalyticAt ℝ f x) : analyticGermSubring (f x) →+* analyticGermSubring x where
  toFun g := ⟨g.val.compTendsto f hf.continuousAt.tendsto, by
    obtain ⟨h, hh, h_eq⟩ := g.property
    exact ⟨h ∘ f, hh.comp hf, by rw [← h_eq, Germ.coe_compTendsto]⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' g h := by
    apply Subtype.ext
    change (g.val + h.val).compTendsto f hf.continuousAt.tendsto =
      g.val.compTendsto f hf.continuousAt.tendsto + h.val.compTendsto f hf.continuousAt.tendsto
    exact Germ.inductionOn₂ g.val h.val (fun _ _ => rfl)
  map_mul' g h := by
    apply Subtype.ext
    change (g.val * h.val).compTendsto f hf.continuousAt.tendsto =
      g.val.compTendsto f hf.continuousAt.tendsto * h.val.compTendsto f hf.continuousAt.tendsto
    exact Germ.inductionOn₂ g.val h.val (fun _ _ => rfl)

/-- A polynomial map given by its coordinate polynomials. -/
noncomputable def polynomialMap {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => MvPolynomial.eval x (p j)

/-- The map on local analytic rings induced by a polynomial map. -/
noncomputable def polynomialPullback {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : analyticGermSubring (polynomialMap p x) →+* analyticGermSubring x := by
  apply analyticPullback
  apply AnalyticAt.pi
  intro j
  change AnalyticAt ℝ (fun y => MvPolynomial.eval y (p j)) x
  induction p j using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using
      (analyticAt_const (𝕜 := ℝ) (x := x) (v := c))
  | add q r hq hr =>
    simp only [MvPolynomial.eval_add]
    exact hq.add hr
  | mul_X q i hq =>
    have hi : AnalyticAt ℝ (fun y : Fin n → ℝ => y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hq.mul hi

/-- The generic Jacobian rank on arbitrarily small neighborhoods of the point. -/
noncomputable def genericJacobianRank {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℕ :=
  Filter.limsup (fun y =>
    (Matrix.of (fun j i => MvPolynomial.eval y (MvPolynomial.pderiv i (p j)))).rank) (𝓝 x)

/--
MathOverflow question by HCH, https://mathoverflow.net/questions/246900.

Every real polynomial map is Gabrielov regular at every source point. Its generic
Jacobian rank near that point equals the Krull dimension of the target analytic
local ring modulo the kernel of pullback.

The question takes the source and target to be ℝⁿ and ℝᵐ. These are real tuples
indexed by Fin n and Fin m for arbitrary natural dimensions, with one real
multivariate polynomial per output coordinate. The phrase at all x ∈ X gives
the quantifier over all source points.
The analytic local ring in the question is represented by the germs with an
analytic representative, and the induced morphism is composition. The dimension
in the definition of r₃ is Krull dimension.

For the rank of the Jacobian at a generic point nearby x, the Jacobian entries
are the evaluated partial derivatives and the rank is the neighborhood limsup.
The maximal rank occurs on a dense open set, since a nonzero maximal minor is
a polynomial and its zero set has empty interior. This makes the limsup agree
with the generic rank at every source point. The equality r₁ = r₃ is the
question's defining criterion for regularity.

Controls at the origin used exact rational Jacobian ranks at t = 0, 1/10,
−1/100, and 1/1000. The largest sampled ranks for the constant map, t ↦ t²,
t ↦ (t², t³), and (u, v) ↦ (u, uv) along u = v = t were 0, 1, 1, and 2,
respectively. These agree with the analytic quotient dimensions. The constant
map has image ring ℝ, the square induces an injective pullback, the cusp image
ring is finite over the one-variable analytic germ ring in t², and the last
map has open image pieces arbitrarily close to the target origin, giving
injective pullback.
-/
theorem main :
    ∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ),
      (genericJacobianRank p x : WithBot ℕ∞) =
        ringKrullDim
          (analyticGermSubring (polynomialMap p x) ⧸ RingHom.ker (polynomialPullback p x)) := by
  sorry

end OMA.S_mo_246900
