import Mathlib

/-!
# An embedded surface with uniformly continuous normal and no regular boundary chart

Brian Seguin asks if an oriented embedded C¹ surface whose closure is a C⁰ surface with boundary
must be C¹ up to that boundary when the boundary curve is C¹ and the unit normal is uniformly
continuous. Here C⁰ means a topologically embedded surface with boundary, and C¹ at the boundary
means a regularly embedded manifold with boundary in the ambient three-space.

The global parametrization below embeds the **closed** upper half-plane homeomorphically and
properly. Its open half-plane restriction is a smooth injective immersion and its boundary
is the graph of a C¹ function on the horizontal real axis. The normal has Euclidean length one,
is orthogonal to every interior derivative and is uniformly continuous in ambient distance,
even on the closure. The product metric on ℂ × ℝ and the Euclidean metric are bi-Lipschitz
equivalent. The displayed dot product is the usual Euclidean scalar product.

Any ambient C¹ boundary chart straightening the surface to a coordinate half-plane would
in particular satisfy BoundaryFlattening after translating its boundary value to zero.
The conclusion excludes even this weaker differentiability condition.

Original question: https://mathoverflow.net/questions/464387
-/
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
namespace OMA.S_mo_464387

abbrev Space := ℂ × ℝ
def upper : Set ℂ := {z | 0 ≤ z.im}

def interiorSet : Set ℂ := {z | 0 < z.im}

def dot (u v : Space) : ℝ := (conj u.1 * v.1).re + u.2*v.2

/-- A differentiable ambient change of coordinates with invertible derivative
which sends the surface germ into the coordinate half-plane at its edge. -/
def BoundaryFlattening (S : Set Space) (p : Space) : Prop :=
  ∃ (f : Space → Space) (L : Space ≃L[ℝ] Space),
    HasFDerivAt f (L : Space →L[ℝ] Space) p ∧ f p = 0 ∧
    ∀ᶠ x in 𝓝[S] p, (f x).2 = 0 ∧ 0 ≤ (f x).1.im

theorem main :
  ∃ (P : ℂ → Space) (b : ℝ → ℝ) (N : (P '' upper) → Space),
    P 0 = 0 ∧ ContDiff ℝ ∞ P ∧
    Topology.IsClosedEmbedding (fun z : upper ↦ P z.val) ∧
    closure (P '' interiorSet) = P '' upper ∧
    (∀ z ∈ interiorSet, Function.Injective (fderiv ℝ P z)) ∧
    ContDiff ℝ 1 b ∧
    P '' {z : ℂ | z.im = 0} = range (fun x : ℝ ↦ ((x:ℂ), b x)) ∧
    UniformContinuous N ∧
    (∀ x, dot (N x) (N x) = 1 ∧ 0 < (N x).2) ∧
    (∀ (z : ℂ) (hz : z ∈ interiorSet) (v : ℂ),
      dot (N ⟨P z, z, (show z ∈ upper from (show 0 < z.im from hz).le), rfl⟩) (fderiv ℝ P z v) = 0) ∧
    ¬ BoundaryFlattening (P '' upper) 0 := by
  sorry

end OMA.S_mo_464387
