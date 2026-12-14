import Mathlib

/-!
# Uniqueness of normal microbundle of a smooth embedding

Source: https://mathoverflow.net/questions/417225
Asker: UVIR
Credit: @evnsnclr

Question A asks whether any two topological tubular embeddings of the normal disk
bundle of a smooth submanifold are isotopic through open embeddings fixing the
zero section pointwise.

The sentence introducing Question A gives a smooth manifold and a smooth
submanifold. We use ordinary finite-dimensional, Hausdorff, second-countable
smooth manifolds without boundary and represent the submanifold by its smooth
embedding. The normal bundle of that embedding is the fiberwise quotient of
the pulled-back ambient tangent bundle by the derivative image, with the
quotient topology on the total space.

The source calls for an open embedding of a disk bundle, so the disks are
open. Any continuous fiber norm can specify the common open unit disk bundle,
with a variable radius absorbed into the norm. The final sentence of A
compares the corresponding open embeddings. UVIR's clarification at
https://mathoverflow.net/questions/417225#comment1070770_417225 explicitly
takes the embeddings as the data and asks for an isotopy of such embeddings.
Thus both endpoints use the same parametrized disk bundle, and the isotopy
is a jointly continuous family over the closed unit interval. The projection
to the base, composed with the inverse of a tubular embedding on its open
image, is the retraction described in the first paragraph.

Not stated here: Question B asks for the separate finite-group equivariant
version.

Controls: The constant family checks the case of identical endpoints. In the
product example with base the punctured complex plane and ambient the base
times the complex plane, the identity and the map sending (x,z) to
((1 + ‖z‖^2)x, (x/‖x‖)z) both fix the zero section and give open embeddings of
the unit disk bundle. They induce different retractions on the common image.
Along x on the unit circle and z = 1/2, the two normal-coordinate loops have
winding numbers 0 and 1. An isotopy fixing the zero section would keep that
coordinate nonzero by injectivity. As a numerical check, summing principal
phase increments at 8 and 32 equally spaced points on the unit circle gave
0 turns for the first loop and 1 turn for the second at both resolutions.
-/

namespace OMA.S_mo_417225

open scoped ContDiff Manifold Topology
open Manifold Topology

section

variable {E F N M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

abbrev NormalFiber (i : N → M) (x : N) :=
  TangentSpace 𝓘(ℝ, F) (i x) ⧸ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i x).toLinearMap.range

abbrev NormalBundle (i : N → M) :=
  Bundle.TotalSpace F (NormalFiber (E := E) (F := F) i)

abbrev PullbackTangent (i : N → M) :=
  Bundle.TotalSpace F (Bundle.Pullback i (fun x : M => TangentSpace 𝓘(ℝ, F) x))

noncomputable def normalQuotient (i : N → M) (p : PullbackTangent (F := F) i) :
    NormalBundle (E := E) (F := F) i :=
  ⟨p.proj, Submodule.Quotient.mk p.2⟩

noncomputable instance (i : N → M) : TopologicalSpace (NormalBundle (E := E) (F := F) i) :=
  TopologicalSpace.coinduced (normalQuotient (E := E) (F := F) i)
    (inferInstance : TopologicalSpace (PullbackTangent (F := F) i))

structure FiberNorm (i : N → M) where
  fiber : ∀ x, Seminorm ℝ (NormalFiber (E := E) (F := F) i x)
  separates : ∀ x v, fiber x v = 0 → v = 0
  continuous_norm : Continuous (fun p : NormalBundle (E := E) (F := F) i => fiber p.proj p.2)

abbrev OpenDiskBundle {i : N → M} (n : FiberNorm (E := E) (F := F) i) :=
  {p : NormalBundle (E := E) (F := F) i // n.fiber p.proj p.2 < 1}

noncomputable def diskZero {i : N → M} (n : FiberNorm (E := E) (F := F) i) (x : N) : OpenDiskBundle n :=
  ⟨⟨x, 0⟩, by
    change n.fiber x 0 < 1
    simp⟩

structure TubularEmbedding {i : N → M} (n : FiberNorm (E := E) (F := F) i) where
  toFun : OpenDiskBundle n → M
  openEmbedding : IsOpenEmbedding toFun
  onZero : ∀ x, toFun (diskZero n x) = i x

def Isotopic {i : N → M} {n : FiberNorm (E := E) (F := F) i} (e₀ e₁ : TubularEmbedding n) : Prop :=
  ∃ H : C(Set.Icc (0 : ℝ) 1 × OpenDiskBundle n, M),
    (∀ p, H (0, p) = e₀.toFun p) ∧
    (∀ p, H (1, p) = e₁.toFun p) ∧
    (∀ t, IsOpenEmbedding (fun p => H (t, p))) ∧
    (∀ t x, H (t, diskZero n x) = i x)

theorem main :
    ∀ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
      [T2Space N] [SecondCountableTopology N] [T2Space M] [SecondCountableTopology M]
      [IsManifold 𝓘(ℝ, E) ∞ N] (i : N → M),
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ i →
      ∀ (n : FiberNorm (E := E) (F := F) i) (e₀ e₁ : TubularEmbedding n), Isotopic e₀ e₁ := by
  sorry

end

end OMA.S_mo_417225
