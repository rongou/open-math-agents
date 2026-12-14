import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Two-Step Iterations of κ-Knaster Forcings (MathOverflow 507653)

A forcing preorder `P` is `κ`-Knaster if every size-`κ` subset of `P` contains a
size-`κ` pairwise-compatible subset.

For any regular infinite cardinal `κ`, the answer to MathOverflow 507653 is **yes**
(Kunen, *Set Theory*, Lemma V.4.9):
1. For any complete Boolean algebra `B` whose forcing poset `B⁺` is `κ`-Knaster and any
   `B`-valued forcing preorder `Q` forced to be `κ`-Knaster, the two-step iteration
   `B⁺ * Q` is `κ`-Knaster.
2. Moreover, any forcing preorder `P` is `κ`-Knaster if and only if the nonzero elements
   of its regular-open Boolean completion `RO(P)` form a `κ`-Knaster poset.
-/

namespace OMA.S_mo_507653

universe u

open Cardinal Ordinal

/-- Compatibility of two conditions in a forcing preorder: they admit a common extension. -/
def Compat {P : Type u} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- A forcing preorder `P` is `κ`-Knaster if every subset of `P` of cardinality `κ`
contains a pairwise-compatible subset of cardinality `κ`. -/
def IsKappaKnaster (κ : Cardinal.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ X : Set P, #X = κ → ∃ Y ⊆ X, #Y = κ ∧ Y.Pairwise Compat

/-- The forcing poset of nonzero elements of a complete Boolean algebra `B`. -/
abbrev Pos (B : Type u) [CompleteBooleanAlgebra B] : Type u :=
  { b : B // b ≠ ⊥ }

/-- The regular open sets of a forcing preorder `P` (the underlying type of its
Boolean completion `RO(P)`). -/
abbrev RegOpen (P : Type u) [Preorder P] : Type u :=
  { U : Set P // ∀ p : P, p ∈ U ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ U }

/-- A `B`-valued preorder, modeling a `B`-name `Q̇` for a forcing preorder in `V^B`. -/
structure BValuedPreorder (B : Type u) [CompleteBooleanAlgebra B] where
  /-- The type of full `B`-names for conditions in `Q̇`. -/
  Carrier : Type u
  /-- The Boolean truth value `⟦q₁ ≤ q₂⟧ ∈ B`. -/
  leVal : Carrier → Carrier → B
  /-- Reflexivity: `⟦q ≤ q⟧ = ⊤`. -/
  leVal_refl : ∀ q, leVal q q = ⊤
  /-- Transitivity: `⟦q₁ ≤ q₂⟧ ⊓ ⟦q₂ ≤ q₃⟧ ≤ ⟦q₁ ≤ q₃⟧`. -/
  leVal_trans : ∀ q₁ q₂ q₃, leVal q₁ q₂ ⊓ leVal q₂ q₃ ≤ leVal q₁ q₃

/-- The Boolean truth value `⟦q₁ ∥ q₂⟧ = ⋁ r, ⟦r ≤ q₁⟧ ⊓ ⟦r ≤ q₂⟧` that two names are
compatible in the `B`-valued preorder `Q`. -/
def compatVal {B : Type u} [CompleteBooleanAlgebra B] (Q : BValuedPreorder B)
    (q₁ q₂ : Q.Carrier) : B :=
  ⨆ r : Q.Carrier, Q.leVal r q₁ ⊓ Q.leVal r q₂

/-- The two-step iteration `B⁺ * Q̇`, ordered by
`(p', q') ≤ (p, q) ↔ p' ≤ p ∧ p' ≤ ⟦q' ≤ q⟧`. -/
structure TwoStepIter (B : Type u) [CompleteBooleanAlgebra B] (Q : BValuedPreorder B) where
  fst : Pos B
  snd : Q.Carrier

instance {B : Type u} [CompleteBooleanAlgebra B] (Q : BValuedPreorder B) :
    Preorder (TwoStepIter B Q) where
  le x y := x.fst.1 ≤ y.fst.1 ∧ x.fst.1 ≤ Q.leVal x.snd y.snd
  le_refl x := ⟨le_rfl, by rw [Q.leVal_refl]; exact le_top⟩
  le_trans x y z hxy hyz :=
    ⟨hxy.1.trans hyz.1,
      (le_inf hxy.2 (hxy.1.trans hyz.2)).trans (Q.leVal_trans x.snd y.snd z.snd)⟩

/-- The Boolean truth value that a `B`-named subset `b : κ.ord.ToType → B` of `κ` is
unbounded in `κ`: `⋀ γ, ⋁ (α ≥ γ), b α`. -/
def unboundedVal {B : Type u} [CompleteBooleanAlgebra B] (κ : Cardinal.{u})
    (b : κ.ord.ToType → B) : B :=
  ⨅ γ : κ.ord.ToType, ⨆ α : { α : κ.ord.ToType // γ ≤ α }, b α.1

/-- `B` forces that `Q` is `κ`-Knaster: for every `κ`-indexed family of names `q` in `Q`
and every `B`-name `b` for a subset of `κ`, there is a `B`-name `a` for a subset of `b`
that is forced to remain unbounded whenever `b` is unbounded, and whose indexed names in `Q`
are forced to be pairwise compatible. -/
def ForcesKappaKnaster (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) (Q : BValuedPreorder B) : Prop :=
  ∀ (q : κ.ord.ToType → Q.Carrier) (b : κ.ord.ToType → B),
    ∃ a : κ.ord.ToType → B,
      (∀ α, a α ≤ b α) ∧
      unboundedVal κ b ≤ unboundedVal κ a ∧
      ∀ α β, a α ⊓ a β ≤ compatVal Q (q α) (q β)

/-- Main theorem for MathOverflow 507653: for any regular infinite cardinal `κ`,
1. The two-step iteration `B⁺ * Q̇` of a `κ`-Knaster complete Boolean algebra `B` and a
   `B`-valued preorder `Q̇` forced to be `κ`-Knaster is `κ`-Knaster.
2. Any forcing preorder `P` is `κ`-Knaster if and only if the nonzero regular open sets
   of `P` form a `κ`-Knaster poset. -/
theorem main :
    ∀ (κ : Cardinal.{u}), κ.IsRegular →
      (∀ (B : Type u) [CompleteBooleanAlgebra B] (Q : BValuedPreorder B),
        IsKappaKnaster κ (Pos B) → ForcesKappaKnaster B κ Q →
        IsKappaKnaster κ (TwoStepIter B Q)) ∧
      (∀ (P : Type u) [Preorder P],
        IsKappaKnaster κ P ↔ IsKappaKnaster κ { U : RegOpen P // U.1.Nonempty }) := by
  sorry

end OMA.S_mo_507653
