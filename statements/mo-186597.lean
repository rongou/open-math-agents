import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_186597

/-!
# Formalization of MO-186597: Dual Notion to Lawvere–Tierney Operators for Geometric Surjections

On a discrete Grothendieck topos `Set^X` (indexed families `F : X → Type`),
geometric embeddings correspond to Lawvere–Tierney operators (nuclei) on the
subobject classifier `Set X`, whereas geometric surjections out of `Set^X`
correspond to exact comonads on `Set^X` (as in Garner's ionads).

We formalize from first principles (with zero custom structures, directly on
`Set X`, `Setoid`, `Quotient`, `Sigma`, and `Equiv`):
1. Classification of Lawvere–Tierney operators on `Set X`:
   `{ j // IsLTOperator j } ≃ Set X`, with `j S = S ∪ (j ∅)` and automatic
   preservation of binary unions.
2. Elementary order-theoretic characterization of the dual notion — interior
   operators (`IsInteriorOp`, deflationary, idempotent, preserving `Set.univ`
   and binary intersections):
   `{ int // IsInteriorOp int } ≃ { O // IsTopology O }`.
3. Exact obstruction to the direct subtopos analogy:
   for any `X` with two distinct points `x₀ ≠ x₁`, the Sierpiński interior
   operator satisfies `IsInteriorOp`, yet fails to preserve binary unions and
   cannot be written as `fun S => S ∩ A` for any `A : Set X` (unlike LT
   operators, which are always of the form `fun S => S ∪ B`).
4. Explicit exact comonad on `Set^X` induced by any interior operator `int`:
   the germ comonad `GermCarrier int F` with counit `germCounit` and
   comultiplication `germComult`, satisfying the three comonad laws (left
   counit, right counit, coassociativity), preserving terminal objects and
   binary products (left exactness), and recovering `int` on subobjects:
   `{ x : X | Nonempty (GermCarrier int (fun y => PLift (y ∈ S)) x) } = int S`.
-/

/-- A Lawvere–Tierney operator (nucleus) on the subobject classifier `Set X` of `Set^X`. -/
def IsLTOperator {X : Type} (j : Set X → Set X) : Prop :=
  (∀ S : Set X, S ⊆ j S) ∧
  (∀ S : Set X, j (j S) = j S) ∧
  (∀ S T : Set X, j (S ∩ T) = j S ∩ j T)

/-- An interior operator (dual Lawvere–Tierney operator) on `Set X`:
    deflationary, idempotent, and preserving finite meets (`Set.univ` and `∩`). -/
def IsInteriorOp {X : Type} (int : Set X → Set X) : Prop :=
  (∀ S : Set X, int S ⊆ S) ∧
  (∀ S : Set X, int (int S) = int S) ∧
  int Set.univ = Set.univ ∧
  (∀ S T : Set X, int (S ∩ T) = int S ∩ int T)

/-- A family of open sets (topology) on `X`. -/
def IsTopology {X : Type} (O : Set (Set X)) : Prop :=
  Set.univ ∈ O ∧
  (∀ U V : Set X, U ∈ O → V ∈ O → U ∩ V ∈ O) ∧
  (∀ F : Set (Set X), (∀ U ∈ F, U ∈ O) → {x : X | ∃ U ∈ F, x ∈ U} ∈ O)

/-- The Sierpiński interior operator determined by a single point `x₀ : X`:
    open sets are `∅`, `{x₀}`, and `Set.univ`. -/
def sierpinskiInt {X : Type} (x₀ : X) (S : Set X) : Set X :=
  {x : X | (∀ y : X, y ∈ S) ∨ (x = x₀ ∧ x₀ ∈ S)}

/-- Representative of a germ of a family `F : X → Type` at `x : X` with respect
    to an interior operator `int`: an `int`-open neighborhood `U` of `x` together
    with a local section on `U`. -/
def GermRep {X : Type} (int : Set X → Set X) (F : X → Type) (x : X) : Type :=
  Σ U : {U : Set X // int U = U ∧ x ∈ U}, ∀ y : X, y ∈ U.1 → F y

/-- Germ equivalence relation at `x : X`: two local sections agree on some
    `int`-open neighborhood of `x` contained in both domains. -/
def germSetoid {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int)
    (F : X → Type) (x : X) : Setoid (GermRep int F x) where
  r p q := ∃ (W : Set X) (_ : int W = W) (_ : x ∈ W) (hWp : W ⊆ p.1.1) (hWq : W ⊆ q.1.1),
    ∀ (y : X) (hy : y ∈ W), p.2 y (hWp hy) = q.2 y (hWq hy)
  iseqv := by
    refine ⟨fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, fun _ h => h, fun _ h => h, fun _ _ => rfl⟩,
      fun ⟨W, hW, hxW, hWp, hWq, heq⟩ => ⟨W, hW, hxW, hWq, hWp, fun y hy => (heq y hy).symm⟩,
      fun ⟨W₁, hW₁, hx₁, hW₁p, hW₁q, heq₁⟩ ⟨W₂, hW₂, hx₂, hW₂q, hW₂r, heq₂⟩ => ?_⟩
    refine ⟨W₁ ∩ W₂, ?_, ⟨hx₁, hx₂⟩, fun _ hy => hW₁p hy.1, fun _ hy => hW₂r hy.2, fun y hy => ?_⟩
    · rw [hint.2.2.2 W₁ W₂, hW₁, hW₂]
    · exact (heq₁ y hy.1).trans (heq₂ y hy.2)

/-- Carrier of the germ comonad `G_int(F)(x)` on `Set^X`. -/
def GermCarrier {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int)
    (F : X → Type) (x : X) : Type :=
  Quotient (germSetoid int hint F x)

/-- Functorial action of the germ comonad on a morphism `α : ∀ x, F x → G x` in `Set^X`. -/
def germMap {X : Type} {int : Set X → Set X} (hint : IsInteriorOp int)
    {F G : X → Type} (α : ∀ x : X, F x → G x) (x : X) :
    GermCarrier int hint F x → GermCarrier int hint G x :=
  Quotient.lift
    (fun p => Quotient.mk (germSetoid int hint G x) ⟨p.1, fun y hy => α y (p.2 y hy)⟩)
    (fun _ _ ⟨W, hW, hxW, hWp, hWq, heq⟩ =>
      Quotient.sound ⟨W, hW, hxW, hWp, hWq, fun y hy => congrArg (α y) (heq y hy)⟩)

/-- Counit `ε_F : G_int(F)(x) → F(x)` of the germ comonad. -/
def germCounit {X : Type} {int : Set X → Set X} (hint : IsInteriorOp int)
    {F : X → Type} (x : X) : GermCarrier int hint F x → F x :=
  Quotient.lift (fun p => p.2 x p.1.2.2)
    (fun _ _ ⟨_, _, hxW, _, _, heq⟩ => heq x hxW)

/-- Comultiplication `δ_F : G_int(F)(x) → G_int(G_int(F))(x)` of the germ comonad. -/
def germComult {X : Type} {int : Set X → Set X} (hint : IsInteriorOp int)
    {F : X → Type} (x : X) :
    GermCarrier int hint F x → GermCarrier int hint (GermCarrier int hint F) x :=
  Quotient.lift
    (fun p => Quotient.mk (germSetoid int hint (GermCarrier int hint F) x)
      ⟨p.1, fun y hy => Quotient.mk (germSetoid int hint F y) ⟨⟨p.1.1, p.1.2.1, hy⟩, p.2⟩⟩)
    (fun _ _ ⟨W, hW, hxW, hWp, hWq, heq⟩ =>
      Quotient.sound ⟨W, hW, hxW, hWp, hWq, fun _ hy =>
        Quotient.sound ⟨W, hW, hy, hWp, hWq, heq⟩⟩)

theorem main :
    (∀ {X : Type},
      Nonempty ({j : Set X → Set X // IsLTOperator j} ≃ Set X) ∧
      (∀ (j : Set X → Set X), IsLTOperator j →
        (∀ S : Set X, j S = S ∪ j ∅) ∧
        (∀ S T : Set X, j (S ∪ T) = j S ∪ j T))) ∧
    (∀ {X : Type},
      Nonempty ({int : Set X → Set X // IsInteriorOp int} ≃
        {O : Set (Set X) // IsTopology O})) ∧
    (∀ {X : Type} (x₀ x₁ : X), x₀ ≠ x₁ →
      IsInteriorOp (sierpinskiInt x₀) ∧
      (∃ S T : Set X,
        sierpinskiInt x₀ (S ∪ T) ≠ sierpinskiInt x₀ S ∪ sierpinskiInt x₀ T) ∧
      (∀ A : Set X, ∃ S : Set X, sierpinskiInt x₀ S ≠ S ∩ A)) ∧
    (∀ {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int),
      (∀ (F : X → Type) (x : X) (g : GermCarrier int hint F x),
        germCounit hint x (germComult hint x g) = g ∧
        germMap hint (germCounit hint) x (germComult hint x g) = g ∧
        germComult hint x (germComult hint x g) =
          germMap hint (germComult hint) x (germComult hint x g)) ∧
      (∀ x : X, Nonempty (GermCarrier int hint (fun _ => Unit) x ≃ Unit)) ∧
      (∀ (F₁ F₂ : X → Type) (x : X),
        Nonempty (GermCarrier int hint (fun y => F₁ y × F₂ y) x ≃
          GermCarrier int hint F₁ x × GermCarrier int hint F₂ x)) ∧
      (∀ S : Set X,
        {x : X | Nonempty (GermCarrier int hint (fun y => PLift (y ∈ S)) x)} = int S)) := by
  sorry

end OMA.S_mo_186597
