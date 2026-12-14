import Mathlib.ModelTheory.Complexity

namespace OMA.S_mo_414787

open FirstOrder Language

/-!
# First-Order Sentences Preserved under Directed Inverse Limits (mo-414787)

Motivated by MathOverflow 414787 on characterizing first-order theories preserved under
inverse limits (analogous to the Chang-Łoś-Suszko theorem for direct limits):

1. **Preservation of universal sentences:** Every universal first-order sentence
   (`IsUniversal`) is preserved under nonempty directed inverse limits of `L`-structures
   with `L`-homomorphisms.
2. **Failure for existential sentences:** Existential first-order sentences (`IsExistential`)
   are not in general preserved under nonempty directed inverse limits, even when the
   inverse limit itself is nonempty.
-/

/-- An inverse system of `L`-structures over a preorder `I` with `L`-homomorphisms. -/
structure DirectedInverseSystem (L : Language) (I : Type) [Preorder I] where
  /-- The underlying carrier type at each index `i`. -/
  obj : I → Type
  /-- The `L`-structure on `obj i`. -/
  instStruct : ∀ i : I, L.Structure (obj i)
  /-- Transition `L`-homomorphisms from `obj j` to `obj i` for `i ≤ j`. -/
  map : ∀ ⦃i j : I⦄, i ≤ j → L.Hom (obj j) (obj i)
  /-- Transition maps on `i ≤ i` are the identity homomorphism. -/
  map_id : ∀ i : I, map (le_refl i) = Hom.id L (obj i)
  /-- Transition maps compose contravariantly. -/
  map_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k),
    map (hij.trans hjk) = (map hij).comp (map hjk)

/-- Typeclass instance providing the `L`-structure on each object `S.obj i`. -/
instance instStructureObj {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) (i : I) : L.Structure (S.obj i) :=
  S.instStruct i

/-- The inverse limit carrier of a `DirectedInverseSystem`, consisting of compatible families. -/
def InvLimit {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) : Type :=
  { x : ∀ i : I, S.obj i // ∀ ⦃i j : I⦄ (h : i ≤ j), S.map h (x j) = x i }

/-- The canonical `L`-structure on `InvLimit S`. -/
instance instStructureInvLimit {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) : L.Structure (InvLimit S) where
  funMap {n} f v :=
    ⟨fun i => Structure.funMap f (fun k => (v k).1 i), fun i j h => by
      rw [Hom.map_fun]
      congr 1
      ext k
      exact (v k).2 h⟩
  RelMap {n} r v := ∀ i : I, Structure.RelMap r (fun k => (v k).1 i)

/--
Every universal first-order sentence is preserved under nonempty directed inverse limits of
`L`-structures, whereas existential first-order sentences are not in general preserved (even
when the inverse limit is nonempty).
-/
theorem main :
    (∀ (L : Language) (I : Type) [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
      (S : DirectedInverseSystem L I) (φ : L.Sentence),
      φ.IsUniversal → (∀ i : I, (S.obj i) ⊨ φ) → (InvLimit S) ⊨ φ) ∧
    (∃ (L : Language) (I : Type) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (S : DirectedInverseSystem L I) (ψ : L.Sentence),
      ψ.IsExistential ∧ Nonempty (InvLimit S) ∧
      (∀ i : I, (S.obj i) ⊨ ψ) ∧ ¬ ((InvLimit S) ⊨ ψ)) := by
  sorry

end OMA.S_mo_414787
