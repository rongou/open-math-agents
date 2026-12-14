import Mathlib

/-!
# Characterization of contact vector fields

Source: https://mathoverflow.net/questions/442432, asked by Seba.
Credit: @evnsnclr

If the Lie bracket of a smooth vector field K with every global smooth
section of H is a smooth section of H, then the flow of K preserves H.

The opening sentence takes M to be a smooth manifold, using the usual
finite-dimensional, Hausdorff, second-countable convention without boundary.
Its tangent subbundle H is represented by fiber subspaces with smooth local
frames of fixed size. The sentence defining Γ(H) is implemented by smooth
tangent sections whose values belong to H in every fiber. The definition of
contact by flow preservation is expressed as equality of the image of each
fiber under the time map differential with the target fiber.
At each time and initial point where the flow exists, it can be used on
an open product of an initial-point neighborhood and a time interval
containing zero and that time. The curves have their specified initial
values at time zero and velocity K. This includes the global flow of a
complete field, the case singled out for the first attempt in the question.

Ben McKay's comment points to the local-frame ODE argument for the
cotangent analogue in the hint for Exercise 8.18 of Introduction to
Exterior Differential Systems (https://arxiv.org/abs/1706.09697).
https://mathoverflow.net/posts/comments/1141884

Not stated here: the direction from contact to bracket closure, which
Seba says is clear, and the intermediate calculation for the pushforward,
which is part of the attempted proof.

Controls checked with exact rational arithmetic in the plane for the
horizontal line subbundle. Horizontal translations kept the sampled
vectors horizontal and had zero brackets with constant sections. A
vertical shear sent a sampled horizontal vector out of the subbundle
and had a nonhorizontal bracket with its constant section. For the
incomplete field K(x,y) = (x²,0), the differential of its flow and the
brackets with sampled constant sections kept vectors horizontal at
sampled times in the interval of existence.
-/

namespace OMA.S_mo_442432

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def IsSmoothTangentSubbundle (H : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    Prop :=
  ∃ rank : ℕ, ∀ x : M, ∃ (U : Set M)
    (frame : Fin rank → (y : M) → TangentSpace 𝓘(ℝ, E) y),
    IsOpen U ∧ x ∈ U ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y : M => (⟨y, frame i y⟩ : TangentBundle 𝓘(ℝ, E) M)) U) ∧
    ∀ y ∈ U,
      LinearIndependent ℝ (fun i => frame i y) ∧
      Submodule.span ℝ (range (fun i => frame i y)) = H y

def IsSmoothSection (H : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (V : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
    (fun x : M => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ ∀ x, V x ∈ H x

def IsFlowOn (K : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (J : Set ℝ) (U : Set M) (φ : ℝ × M → M) : Prop :=
  IsOpen J ∧ OrdConnected J ∧ 0 ∈ J ∧ IsOpen U ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ φ (J ×ˢ U) ∧
  ∀ x ∈ U, φ (0, x) = x ∧
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (fun t => φ (t, x)) K J

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
      (H : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)),
    IsSmoothTangentSubbundle H →
    ∀ K : (x : M) → TangentSpace 𝓘(ℝ, E) x,
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x : M => (⟨x, K x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
    (∀ V : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsSmoothSection H V → IsSmoothSection H (VectorField.mlieBracket 𝓘(ℝ, E) K V)) →
    ∀ (J : Set ℝ) (U : Set M) (φ : ℝ × M → M), IsFlowOn K J U φ →
      ∀ t ∈ J, ∀ x ∈ U,
        (H x).map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => φ (t, y)) x).toLinearMap =
          H (φ (t, x)) := by
  sorry

end OMA.S_mo_442432
