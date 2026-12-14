import Mathlib

/-!
# Isomorphism of cohomology bundles for smooth homotopic fibrations

-/

namespace OMA.S_mo_430678

open AlgebraicTopology CategoryTheory TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev EuclideanModel (d : ℕ) := 𝓘(ℝ, Euclidean d)

/-- A smooth fibration is a surjective smooth map with smooth local product charts. -/
def IsSmoothFibration {m n : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Euclidean m) M] [ChartedSpace (Euclidean n) N]
    (f : C(M, N)) : Prop :=
  ContMDiff (EuclideanModel m) (EuclideanModel n) ∞ f ∧ Function.Surjective f ∧
    ∀ x : N, ∃ (U : Opens N) (_ : x ∈ U) (d : ℕ) (F : Type u)
      (tF : TopologicalSpace F) (cF : ChartedSpace (Euclidean d) F),
      letI := tF
      letI := cF
      IsManifold (EuclideanModel d) ∞ F ∧
        let V : Opens M := ⟨f ⁻¹' (U : Set N), U.isOpen.preimage f.continuous⟩
        ∃ e : Diffeomorph (EuclideanModel m) ((EuclideanModel n).prod (EuclideanModel d))
            V (U × F) ∞, ∀ p : V, (e p).1.val = f p.val

/-- Singular homology with coefficients in a universe lift of the real numbers. -/
noncomputable def realHomology (i : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℝ :=
  (singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj (ModuleCat.of ℝ (ULift.{u} ℝ))

/-- Real singular cohomology, realized as the linear dual of real singular homology. -/
abbrev RealCohomology (i : ℕ) (X : Type u) [TopologicalSpace X] : Type u :=
  Module.Dual ℝ ((realHomology i).obj (TopCat.of X))

noncomputable def cohomologyPullback (i : ℕ) {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) :
    RealCohomology i Y →ₗ[ℝ] RealCohomology i X :=
  ((realHomology i).map (TopCat.ofHom g)).hom.dualMap

abbrev Fiber {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(M, N)) (x : N) := {p : M // f p = x}

abbrev PathPullback {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(M, N)) (γ : C(unitInterval, N)) :=
  {p : unitInterval × M // f p.2 = γ p.1}

def fiberInclusion {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(M, N)) (γ : C(unitInterval, N)) (t : unitInterval) :
    C(Fiber f (γ t), PathPullback f γ) :=
  ⟨fun p => ⟨(t, p.val), p.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- Two endpoint classes correspond under transport if they come from one class
on the pullback of the fibration over the path. -/
def Transports {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (i : ℕ) (f : C(M, N)) (γ : C(unitInterval, N))
    (a : RealCohomology i (Fiber f (γ 0))) (b : RealCohomology i (Fiber f (γ 1))) : Prop :=
  ∃ c : RealCohomology i (PathPullback f γ),
    cohomologyPullback i (fiberInclusion f γ 0) c = a ∧
    cohomologyPullback i (fiberInclusion f γ 1) c = b

/--
MathOverflow question by asv at https://mathoverflow.net/questions/430678.
Do two homotopic smooth fibrations between the same closed smooth manifolds have
isomorphic flat bundles of real fiber cohomology in each degree?

The opening sentence uses closed smooth manifolds, so the domain and base are compact
Hausdorff second-countable smooth manifolds modeled on real Euclidean spaces without
boundary. The second sentence supplies smooth fibrations, taken in the sense of smooth
locally trivial bundles, and explicitly allows continuous homotopy. On a closed
domain, the smooth bundle convention also describes surjective submersions by
Ehresmann's theorem.

The title and the sentence specifying the fibers of the flat bundles refer to the
canonical real cohomology bundles of the fibrations. The degree ranges over the
nonnegative degrees of ordinary singular cohomology. Over the real numbers the
natural evaluation isomorphism realizes this cohomology as the linear dual of real
singular homology. For a bundle pulled back along a path, the endpoint inclusions
are homotopy equivalences. Restricting a cohomology class on the pullback to its two
endpoints therefore gives the graph of canonical parallel transport. A family of
fiberwise linear isomorphisms preserving those graphs represents an isomorphism of
the flat bundles, as asked in the final sentence.

For the homotopic circle coverings given by z ↦ z² and z ↦ −z², an exact
rational-angle check compared the degree-zero transport matrices under the
quarter-turn identification. The matrices agreed for 45 paths, using three
choices for each endpoint and five integer winding offsets. For both covers,
the constant loop gave the identity and one positive turn swapped the two sheets.
-/
theorem main :
    ∀ {m n : ℕ} {M N : Type u}
      [TopologicalSpace M] [TopologicalSpace N]
      [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
      [CompactSpace M] [CompactSpace N]
      [ChartedSpace (Euclidean m) M] [ChartedSpace (Euclidean n) N]
      [IsManifold (EuclideanModel m) ∞ M] [IsManifold (EuclideanModel n) ∞ N]
      (i : ℕ) (f₀ f₁ : C(M, N)),
      IsSmoothFibration (m := m) (n := n) f₀ →
      IsSmoothFibration (m := m) (n := n) f₁ →
      f₀.Homotopic f₁ →
      ∃ e : ∀ x : N, RealCohomology i (Fiber f₀ x) ≃ₗ[ℝ] RealCohomology i (Fiber f₁ x),
        ∀ (γ : C(unitInterval, N)) (a : RealCohomology i (Fiber f₀ (γ 0)))
          (b : RealCohomology i (Fiber f₀ (γ 1))),
          Transports i f₀ γ a b ↔ Transports i f₁ γ (e (γ 0) a) (e (γ 1) b) := by
  sorry

end OMA.S_mo_430678
