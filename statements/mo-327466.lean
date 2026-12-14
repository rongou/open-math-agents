import Mathlib

/-! # Apart from Tarski's study, is there any other source that has been looking at the parallelism of concepts and theorems?
https://mathoverflow.net/questions/327466

The structural explanation formalized here is generation by rules. Proofs freely
apply inference rules to axioms. On the concept side, expressions freely apply
concept-forming operations to primitive concepts; the graphs of the operations
are inference rules. Both give the least rule-closed extension of the generators.
Concepts can be taken in a syntactic algebra or in a semantic algebra; the
specified operations represent the allowed forms of definition.
-/
namespace OMA.S_mo_327466

universe u v

/-- Finite proof trees for a family of finitary inference rule instances. -/
inductive ProofTree {A : Type u} (G : Set A)
    (R : (n : ℕ) → (Fin n → A) → A → Prop) : A → Type u where
  | ax {a : A} : a ∈ G → ProofTree G R a
  | step {n : ℕ} {p : Fin n → A} {a : A} :
      R n p a → (∀ i, ProofTree G R (p i)) → ProofTree G R a

/-- Expressions for definitions by composition of permitted operations. -/
inductive DefExpr {A : Type u} (G : Set A) (Op : Type v) (arity : Op → ℕ) where
  | primitive : G → DefExpr G Op arity
  | apply : (o : Op) → (Fin (arity o) → DefExpr G Op arity) → DefExpr G Op arity

/-- Interpretation of a definition in the algebra of concepts. -/
def DefExpr.value {A : Type u} {G : Set A} {Op : Type v} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) : DefExpr G Op arity → A
  | .primitive a => a.1
  | .apply o e => act o (fun i => (e i).value act)

/-- Rule instances obtained by putting premises into a concept-forming operation. -/
inductive OperationRule {A : Type u} {Op : Type v} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) :
    (n : ℕ) → (Fin n → A) → A → Prop where
  | intro (o : Op) (p : Fin (arity o) → A) : OperationRule act (arity o) p (act o p)

theorem main :
    (∀ {A : Type u} (G : Set A) (R : (n : ℕ) → (Fin n → A) → A → Prop)
      (a : A), Nonempty (ProofTree G R a) ↔
        ∀ C : Set A, G ⊆ C →
          (∀ n p b, R n p b → (∀ i, p i ∈ C) → b ∈ C) → a ∈ C) ∧
    (∀ {A : Type u} (G : Set A) {Op : Type v} {arity : Op → ℕ}
      (act : (o : Op) → (Fin (arity o) → A) → A) (a : A),
        (∃ e : DefExpr G Op arity, e.value act = a) ↔
          Nonempty (ProofTree G (OperationRule act) a)) := by
  sorry

end OMA.S_mo_327466
