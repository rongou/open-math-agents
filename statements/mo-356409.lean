import Mathlib.ModelTheory.Semantics
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Generalized positive formulas in compact relational structures

Source: https://mathoverflow.net/questions/356409
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states Question 2 over compact Hausdorff structures. In a guarded universal
quantifier the guard is an arbitrary formula in one variable, which is relabeled
to the variable bound by that quantifier. The finite disjunction is evaluated
semantically over all compact structures with closed basic relations.
-/

namespace OMA.S_mo_356409

open FirstOrder

universe u v w

inductive GeneralizedPositive {L : Language.{u, v}} {α : Type w} :
    {n : ℕ} → L.BoundedFormula α n → Prop
  | falsum {n : ℕ} : GeneralizedPositive (⊥ : L.BoundedFormula α n)
  | verum {n : ℕ} : GeneralizedPositive (⊤ : L.BoundedFormula α n)
  | equal {n : ℕ} (a b : L.Term (α ⊕ Fin n)) : GeneralizedPositive (a.bdEqual b)
  | rel {n k : ℕ} (r : L.Relations k) (t : Fin k → L.Term (α ⊕ Fin n)) :
      GeneralizedPositive (r.boundedFormula t)
  | conj {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      GeneralizedPositive φ → GeneralizedPositive ψ → GeneralizedPositive (φ ⊓ ψ)
  | disj {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      GeneralizedPositive φ → GeneralizedPositive ψ → GeneralizedPositive (φ ⊔ ψ)
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} :
      GeneralizedPositive φ → GeneralizedPositive φ.ex
  | guardedAll {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (guard : L.Formula (Fin 1)) :
      GeneralizedPositive φ →
      GeneralizedPositive
        (((Language.BoundedFormula.relabel (fun _ => Sum.inr (Fin.last n)) guard).imp φ).all)

/-- The interpretations of all relation symbols are closed in their product spaces. -/
def HasClosedRelations (L : Language.{u, v}) (M : Type w) [TopologicalSpace M]
    [L.Structure M] : Prop :=
  ∀ (k : ℕ) (r : L.Relations k),
    IsClosed {tuple : Fin k → M | Language.Structure.RelMap r tuple}

theorem main :
    ∀ (L : Language.{u, v}) [L.IsRelational] (n : ℕ) (φ : L.Formula (Fin n)),
      (∀ (M : Type w) [TopologicalSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
        [L.Structure M], HasClosedRelations L M →
          IsClosed {a : Fin n → M | φ.Realize a}) →
      ∃ (k : ℕ) (σ : Fin k → L.Sentence) (ψ : Fin k → L.Formula (Fin n)),
        (∀ i, GeneralizedPositive (ψ i)) ∧
        ∀ (M : Type w) [TopologicalSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
          [L.Structure M], HasClosedRelations L M → ∀ a : Fin n → M,
            φ.Realize a ↔ ∃ i, (σ i).Realize (M := M) ∧ (ψ i).Realize a := by
  sorry

end OMA.S_mo_356409
