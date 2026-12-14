import Mathlib.ModelTheory.Definability
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Stable embeddedness and two-cardinal bounds

Source: https://mathoverflow.net/questions/419983
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states the infinite-cardinal question. The predicate Q is assumed
infinite in the models of the theory. This excludes the finite case,
where a bounded finite P can have more elements than Q.
-/

namespace OMA.S_mo_419983

open FirstOrder
open scoped FirstOrder

universe u

/-- The extension of a unary relation symbol in a structure. -/
def extension {L : Language} {M : Type*} [L.Structure M] (P : L.Relations 1) : Set M :=
  {x | Language.Structure.RelMap P (fun _ => x)}

/-- Every ambient-definable trace on a finite power of Q has a definition over Q. -/
def StablyEmbedded {L : Language} {M : Type*} [L.Structure M] (Q : Set M) : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → M)), (Set.univ : Set M).Definable L S →
    Q.Definable L {xs | xs ∈ S ∧ ∀ i, xs i ∈ Q}

/-- Bounding the cardinality of Q bounds the cardinality of P across models of T. -/
def BoundedOver {L : Language.{u, u}} (T : L.Theory) (P Q : L.Relations 1) : Prop :=
  ∀ κ : Cardinal.{u}, ∃ bound : Cardinal.{u},
    ∀ (M : Type u) [L.Structure M] [M ⊨ T],
      Cardinal.mk (extension (L := L) (M := M) Q) ≤ κ →
        Cardinal.mk (extension (L := L) (M := M) P) ≤ bound

theorem main :
    ∀ (L : Language.{u, u}) (T : L.Theory) (P Q : L.Relations 1),
      BoundedOver T P Q →
      (∀ (M : Type u) [L.Structure M] [M ⊨ T],
        Infinite (extension (L := L) (M := M) Q) ∧ StablyEmbedded (L := L) (extension (L := L) (M := M) Q)) →
      ∀ (M : Type u) [L.Structure M] [M ⊨ T],
        Cardinal.mk (extension (L := L) (M := M) P) ≤ Cardinal.mk (extension (L := L) (M := M) Q) := by
  sorry

end OMA.S_mo_419983
