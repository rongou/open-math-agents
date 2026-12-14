import Mathlib

/-!
# The finite-space lifting test and a locally trivial counterexample

Source: https://mathoverflow.net/questions/413215
Credit: @romechenko

The five-point test map detects closed embeddings into completely
normal Hausdorff spaces. The inclusion of two real points is such
an embedding. It does not have the lifting property against the
projection from the discrete two-point space to a point, since a
map from the real line to that discrete space is constant. This
projection is locally trivial with a finite CW fibre.
-/

namespace OMA.S_mo_413215

inductive M
  | a | u | x | v | b

inductive Lambda
  | a | center | b

instance : TopologicalSpace M :=
  TopologicalSpace.generateFrom
    {({M.u} : Set M), {M.v}, {M.a, M.u}, {M.v, M.b}, {M.u, M.x, M.v}}

instance : TopologicalSpace Lambda :=
  TopologicalSpace.generateFrom
    {({Lambda.center} : Set Lambda), {Lambda.a, Lambda.center}, {Lambda.b, Lambda.center}}

def collapse : M → Lambda
  | .a => .a
  | .b => .b
  | _ => .center

def LiftProperty {A B E F : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
    (i : A → B) (p : E → F) : Prop :=
  ∀ (top : A → E) (bottom : B → F), Continuous top → Continuous bottom →
    p ∘ top = bottom ∘ i →
    ∃ lift : B → E, Continuous lift ∧ lift ∘ i = top ∧ p ∘ lift = bottom

inductive TwoPoint
  | zero | one

instance : TopologicalSpace TwoPoint := ⊥

def endInclusion : ↥({0, 1} : Set ℝ) → ℝ := Subtype.val

def projection : TwoPoint → Unit := fun _ => ()

theorem main :
    Continuous collapse ∧
    (∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
      [T2Space A] [T2Space B] [CompletelyNormalSpace B]
      (i : A → B), Continuous i →
      (LiftProperty i collapse ↔ Topology.IsClosedEmbedding i)) ∧
    LiftProperty endInclusion collapse ∧
    ¬ LiftProperty endInclusion projection := by
  sorry

end OMA.S_mo_413215
