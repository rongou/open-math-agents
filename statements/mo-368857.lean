import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Relation-free elements (free pairs) in a group (mo-368857)

This file formalizes the mathematical theory answering the question on
"relation-free" pairs of elements `(a, b)` in a group `G` (no nonempty reduced
word `W(X, Y)` satisfies `W(a, b) = 1`), including the setting of free products
of finite cyclic groups:

1. **Equivalence of characterizations ("free pair" / free subgroup basis)**:
   A pair `(a, b)` in `G` is relation-free if and only if the evaluation
   homomorphism `FreeGroup Bool →* G` (`true ↦ a`, `false ↦ b`) is injective,
   if and only if `Subgroup.closure {a, b}` is isomorphic to `FreeGroup Bool`
   with `{a, b}` as a free basis.
2. **Basic structural consequences**:
   If `(a, b)` is relation-free, then `a` and `b` have infinite order, do not
   commute, and for every `n ≥ 2` we have `a ∉ Subgroup.closure {a ^ n, b}`
   (hence `⟨a ^ n, b⟩ ⊊ ⟨a, b⟩`).
3. **Klein's Ping-Pong Lemma**:
   A general group-action criterion with a basepoint `x₀ ∉ A ∪ B` certifying
   that `(a, b)` is relation-free.
4. **Obstruction in `C₂ ∗ C₂`**:
   In the free product `C₂ ∗ C₂ ≅ D_∞`, no pair `(a, b)` is relation-free.
5. **Explicit relation-free pair in `C₂ ∗ C₃` containing the product of
   generators**:
   In `C₂ ∗ C₃ ≅ PSL₂(ℤ)`, with generators `x` of `C₂` and `y` of `C₃`, the
   product of generators `a = x * y` and `b = (x * y⁻¹) ^ 6` form a
   relation-free pair.
-/

namespace OMA.S_mo_368857

/-- The evaluation homomorphism `FreeGroup Bool →* G` sending `true ↦ a` and
`false ↦ b`. -/
def evalPair {G : Type*} [Group G] (a b : G) : FreeGroup Bool →* G :=
  FreeGroup.lift (fun i : Bool => if i then a else b)

/-- Two elements `a, b` of a group `G` are relation-free if no nonempty reduced
word `w` in two letters evaluates to `1` in `G`. -/
def IsRelationFree {G : Type*} [Group G] (a b : G) : Prop :=
  ∀ w : List (Bool × Bool), w ≠ [] → FreeGroup.IsReduced w →
    evalPair a b (FreeGroup.mk w) ≠ 1

theorem main :
    -- (1) Equivalence of "relation-free", injective evaluation ("free pair"),
    --     and free subgroup basis for ⟨a, b⟩.
    (∀ (G : Type*) [Group G] (a b : G),
        (IsRelationFree a b ↔ Function.Injective (evalPair a b)) ∧
        (IsRelationFree a b ↔
          ∃ e : FreeGroup Bool ≃* Subgroup.closure ({a, b} : Set G),
            e (FreeGroup.of true) = ⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩ ∧
            e (FreeGroup.of false) =
              ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)⟩)) ∧
    -- (2) Basic consequences: infinite order, non-commutativity, and
    --     ⟨a ^ n, b⟩ ⊊ ⟨a, b⟩ for all n ≥ 2.
    (∀ (G : Type*) [Group G] (a b : G), IsRelationFree a b →
        (∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1 ∧ b ^ n ≠ 1) ∧
        a * b ≠ b * a ∧
        (∀ n : ℕ, 2 ≤ n → a ∉ Subgroup.closure ({a ^ n, b} : Set G))) ∧
    -- (3) Klein's Ping-Pong Lemma.
    (∀ (G X : Type*) [Group G] [MulAction G X] (a b : G) (A B : Set X) (x₀ : X),
        x₀ ∉ A → x₀ ∉ B →
        (∀ n : ℤ, n ≠ 0 → (a ^ n) • x₀ ∈ A ∧ ∀ x ∈ B, (a ^ n) • x ∈ A) →
        (∀ n : ℤ, n ≠ 0 → (b ^ n) • x₀ ∈ B ∧ ∀ x ∈ A, (b ^ n) • x ∈ B) →
        IsRelationFree a b) ∧
    -- (4) Obstruction in C₂ ∗ C₂: no pair is relation-free.
    (∀ a b : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)),
        ¬ IsRelationFree a b) ∧
    -- (5) Explicit relation-free pair in C₂ ∗ C₃ containing the product x * y
    --     of generators of the two cyclic factors.
    (let x : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
        Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
     let y : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
        Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
     IsRelationFree (x * y) ((x * y⁻¹) ^ 6)) := by
  sorry

end OMA.S_mo_368857
