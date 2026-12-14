import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Topological and simplicial connectivity

Source: https://mathoverflow.net/questions/497722
Question by Connor (CC BY-SA 4.0).
Formalization: @samuelmichelich (Codex, GPT-6).

In dimension `d = i + 1`, the sphere in the question is the unit sphere in
`ℝ^d` and its filling is the closed unit ball. Dimension zero includes the
empty sphere and one-point ball. Realizations carry the weak topology from
their closed simplices, including for an infinite target complex.

A triangulation consists of an abstract complex and a homeomorphism from its
realization to the specified sphere or ball. Agreement on the boundary means
that the sphere complex is carried onto the whole boundary subcomplex and its
given triangulation agrees pointwise with the ball triangulation there.
-/

namespace OMA.S_mo_497722

universe u

open Set

/-- Barycentric coordinates supported on a face of the complex. -/
def Realization {V : Type u} (K : AbstractSimplicialComplex V) :=
  { x : V → ℝ // ∃ s : K.faces,
      (∀ v ∉ s.val, x v = 0) ∧ (fun v : s.val => x v) ∈ stdSimplex ℝ s.val }

noncomputable def faceInclusion {V : Type u} {K : AbstractSimplicialComplex V}
    (s : K.faces) (x : stdSimplex ℝ s.val) : Realization K := by
  classical
  let p : V → ℝ := fun v => if h : v ∈ s.val then x.val ⟨v, h⟩ else 0
  refine ⟨p, s, ?_, ?_⟩
  · intro v hv
    simp [p, hv]
  · simp [p, x.property]

/-- The weak topology, obtained by taking the final topology of the closed faces. -/
noncomputable instance {V : Type u} (K : AbstractSimplicialComplex V) :
    TopologicalSpace (Realization K) :=
  ⨆ s : K.faces, TopologicalSpace.coinduced (faceInclusion s) inferInstance

/-- The unit Euclidean sphere and ball in coordinates with the product topology. -/
abbrev Sphere (d : ℕ) : Set (Fin d → ℝ) := {x | ∑ j, (x j) ^ 2 = 1}

abbrev Ball (d : ℕ) : Set (Fin d → ℝ) := {x | ∑ j, (x j) ^ 2 ≤ 1}

def boundary {d : ℕ} (x : Sphere d) : Ball d :=
  ⟨x.val, le_of_eq x.property⟩

def IsSimplicial {U V : Type u} (T : AbstractSimplicialComplex U)
    (K : AbstractSimplicialComplex V) (f : U → V) : Prop := by
  classical
  exact ∀ s ∈ T.faces, s.image f ∈ K.faces

/-- Under a vertex embedding, the extra barycentric coordinates are zero. -/
def SameBoundaryPoint {U W : Type u} {T : AbstractSimplicialComplex U}
    {B : AbstractSimplicialComplex W} (e : U ↪ W)
    (x : Realization T) (y : Realization B) : Prop :=
  (∀ v, y.val (e v) = x.val v) ∧ (∀ w ∉ range e, y.val w = 0)

def AgreesOnBoundary {d : ℕ} {U W : Type u} {T : AbstractSimplicialComplex U}
    {B : AbstractSimplicialComplex W} (e : U ↪ W)
    (sphereChart : Realization T ≃ₜ Sphere d) (ballChart : Realization B ≃ₜ Ball d) : Prop :=
  (∀ s ∈ T.faces, s.map e ∈ B.faces) ∧
    (∀ x, ∃ y, SameBoundaryPoint e x y ∧ ballChart y = boundary (sphereChart x)) ∧
    (∀ y, (ballChart y).val ∈ Sphere d → ∃ x : Realization T, SameBoundaryPoint e x y)

def TopologicallyConnected {V : Type u} (K : AbstractSimplicialComplex V) (k : ℤ) : Prop :=
  ∀ (d : ℕ), (d : ℤ) ≤ k + 1 →
    ∀ f : C(Sphere d, Realization K),
      ∃ g : C(Ball d, Realization K), ∀ x, g (boundary x) = f x

def SimpliciallyConnected {V : Type u} (K : AbstractSimplicialComplex V) (k : ℤ) : Prop :=
  ∀ (d : ℕ), (d : ℤ) ≤ k + 1 →
    ∀ (U : Type u) (T : AbstractSimplicialComplex U)
      (sphereChart : Realization T ≃ₜ Sphere d) (f : U → V), IsSimplicial T K f →
      ∃ (W : Type u) (B : AbstractSimplicialComplex W) (ballChart : Realization B ≃ₜ Ball d)
        (e : U ↪ W) (g : W → V),
        AgreesOnBoundary e sphereChart ballChart ∧ IsSimplicial B K g ∧
          ∀ v, g (e v) = f v

theorem main : ∀ (V : Type u) (K : AbstractSimplicialComplex V) (k : ℤ), -1 ≤ k →
    (TopologicallyConnected K k ↔ SimpliciallyConnected K k) := by
  sorry

end OMA.S_mo_497722
