import Mathlib.Logic.Basic

namespace OMA.S_mo_152703

/-!
# Formalization of MO-152703: Gentzen-Style Syntactic Cut Elimination for Infinitary Propositional Logic with Takeuti's Simultaneous Cut

Takeuti (1987, Proof Theory, pp. 213-223) considers infinitary sequent calculi with
infinitary connectives and a generalized simultaneous cut rule:

  from  `Γ ⇒ Δ, A α`  for all `α : J`   and   `{A α | α : J}, Θ ⇒ Λ`
  infer `Γ, Θ ⇒ Δ, Λ`,

and deduces cut elimination semantically via soundness and completeness. MO-152703 asks
whether a direct Gentzen-style syntactic cut-elimination argument works for propositional
infinitary logic, avoiding the obstruction of trying to induct on left-ranks across
infinitely many upper-left derivations.

We formalize propositional infinitary logic of arbitrary arity family `Idx : ι → Type`
from first principles (single lightweight Mathlib import, zero axioms) and state:
1. Full equivalence between proofs with Takeuti's simultaneous cut rule (`Proof`) and
   cut-free proofs (`CFProof`).
2. Direct admissibility of Takeuti's simultaneous cut rule on cut-free proofs.
3. Admissibility of the general identity axiom `Γ, A ⇒ Δ, A` from atomic axioms.
4. The subformula property: every proof with simultaneous cuts yields a cut-free proof
   whose principal and active formulas are all subformulas of the end-sequent.
5. Consistency: the empty sequent `∅ ⇒ ∅` is not provable even with simultaneous cuts.
-/

/-- Infinitary propositional formulas over atoms `Atom` and arity family `Idx : ι → Type`. -/
inductive Form (Atom : Type) {ι : Type} (Idx : ι → Type) : Type where
  | atom : Atom → Form Atom Idx
  | neg  : Form Atom Idx → Form Atom Idx
  | conj : (i : ι) → (Idx i → Form Atom Idx) → Form Atom Idx
  | disj : (i : ι) → (Idx i → Form Atom Idx) → Form Atom Idx

/-- Inserting a single formula into a sequent side (represented as a predicate). -/
def seqInsert {α : Type} (a : α) (S : α → Prop) : α → Prop :=
  fun x => x = a ∨ S x

/-- Union of two sequent sides. -/
def seqUnion {α : Type} (S T : α → Prop) : α → Prop :=
  fun x => S x ∨ T x

/-- Image of an indexed family of formulas `{A α | α : J}`. -/
def seqRange {α β : Type} (f : α → β) : β → Prop :=
  fun y => ∃ x : α, y = f x

/-- Cut-free Gentzen sequent calculus for propositional infinitary logic. -/
inductive CFProof (Atom : Type) {ι : Type} (Idx : ι → Type) :
    (Form Atom Idx → Prop) → (Form Atom Idx → Prop) → Prop where
  | ax {Γ Δ : Form Atom Idx → Prop} (p : Atom) :
      Γ (.atom p) → Δ (.atom p) → CFProof Atom Idx Γ Δ
  | negL {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
      Γ (.neg A) → CFProof Atom Idx Γ (seqInsert A Δ) → CFProof Atom Idx Γ Δ
  | negR {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
      Δ (.neg A) → CFProof Atom Idx (seqInsert A Γ) Δ → CFProof Atom Idx Γ Δ
  | conjL {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) :
      Γ (.conj i f) → CFProof Atom Idx (seqInsert (f k) Γ) Δ → CFProof Atom Idx Γ Δ
  | conjR {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) :
      Δ (.conj i f) → (∀ k : Idx i, CFProof Atom Idx Γ (seqInsert (f k) Δ)) →
      CFProof Atom Idx Γ Δ
  | disjL {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) :
      Γ (.disj i f) → (∀ k : Idx i, CFProof Atom Idx (seqInsert (f k) Γ) Δ) →
      CFProof Atom Idx Γ Δ
  | disjR {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) :
      Δ (.disj i f) → CFProof Atom Idx Γ (seqInsert (f k) Δ) → CFProof Atom Idx Γ Δ

/-- Gentzen sequent calculus for propositional infinitary logic with Takeuti's
    simultaneous cut rule (`simCut`). -/
inductive Proof (Atom : Type) {ι : Type} (Idx : ι → Type) :
    (Form Atom Idx → Prop) → (Form Atom Idx → Prop) → Prop where
  | ax {Γ Δ : Form Atom Idx → Prop} (p : Atom) :
      Γ (.atom p) → Δ (.atom p) → Proof Atom Idx Γ Δ
  | negL {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
      Γ (.neg A) → Proof Atom Idx Γ (seqInsert A Δ) → Proof Atom Idx Γ Δ
  | negR {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
      Δ (.neg A) → Proof Atom Idx (seqInsert A Γ) Δ → Proof Atom Idx Γ Δ
  | conjL {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) :
      Γ (.conj i f) → Proof Atom Idx (seqInsert (f k) Γ) Δ → Proof Atom Idx Γ Δ
  | conjR {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) :
      Δ (.conj i f) → (∀ k : Idx i, Proof Atom Idx Γ (seqInsert (f k) Δ)) →
      Proof Atom Idx Γ Δ
  | disjL {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) :
      Γ (.disj i f) → (∀ k : Idx i, Proof Atom Idx (seqInsert (f k) Γ) Δ) →
      Proof Atom Idx Γ Δ
  | disjR {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) :
      Δ (.disj i f) → Proof Atom Idx Γ (seqInsert (f k) Δ) → Proof Atom Idx Γ Δ
  | simCut {Γ Δ Θ Λ : Form Atom Idx → Prop} {J : Type} (A : J → Form Atom Idx) :
      (∀ α : J, Proof Atom Idx Γ (seqInsert (A α) Δ)) →
      Proof Atom Idx (seqUnion (seqRange A) Θ) Λ →
      Proof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ)

/-- Reflexive-transitive subformula relation on infinitary propositional formulas. -/
inductive Subform {Atom : Type} {ι : Type} {Idx : ι → Type} :
    Form Atom Idx → Form Atom Idx → Prop where
  | refl (A : Form Atom Idx) : Subform A A
  | neg {A B : Form Atom Idx} : Subform A B → Subform A (.neg B)
  | conj {A : Form Atom Idx} {i : ι} {f : Idx i → Form Atom Idx} (k : Idx i) :
      Subform A (f k) → Subform A (.conj i f)
  | disj {A : Form Atom Idx} {i : ι} {f : Idx i → Form Atom Idx} (k : Idx i) :
      Subform A (f k) → Subform A (.disj i f)

/-- Cut-free proof whose principal and active formulas all satisfy a predicate `P`. -/
inductive CFProofIn (Atom : Type) {ι : Type} (Idx : ι → Type) (P : Form Atom Idx → Prop) :
    (Form Atom Idx → Prop) → (Form Atom Idx → Prop) → Prop where
  | ax {Γ Δ : Form Atom Idx → Prop} (p : Atom) :
      P (.atom p) → Γ (.atom p) → Δ (.atom p) → CFProofIn Atom Idx P Γ Δ
  | negL {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
      P (.neg A) → P A → Γ (.neg A) →
      CFProofIn Atom Idx P Γ (seqInsert A Δ) → CFProofIn Atom Idx P Γ Δ
  | negR {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
      P (.neg A) → P A → Δ (.neg A) →
      CFProofIn Atom Idx P (seqInsert A Γ) Δ → CFProofIn Atom Idx P Γ Δ
  | conjL {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) :
      P (.conj i f) → P (f k) → Γ (.conj i f) →
      CFProofIn Atom Idx P (seqInsert (f k) Γ) Δ → CFProofIn Atom Idx P Γ Δ
  | conjR {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) :
      P (.conj i f) → (∀ k : Idx i, P (f k)) → Δ (.conj i f) →
      (∀ k : Idx i, CFProofIn Atom Idx P Γ (seqInsert (f k) Δ)) →
      CFProofIn Atom Idx P Γ Δ
  | disjL {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) :
      P (.disj i f) → (∀ k : Idx i, P (f k)) → Γ (.disj i f) →
      (∀ k : Idx i, CFProofIn Atom Idx P (seqInsert (f k) Γ) Δ) →
      CFProofIn Atom Idx P Γ Δ
  | disjR {Γ Δ : Form Atom Idx → Prop} (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) :
      P (.disj i f) → P (f k) → Δ (.disj i f) →
      CFProofIn Atom Idx P Γ (seqInsert (f k) Δ) → CFProofIn Atom Idx P Γ Δ

/-- Gentzen-style syntactic cut elimination for propositional infinitary logic with
    Takeuti's simultaneous cut rule:
    (1) `Proof` and `CFProof` prove the exact same sequents;
    (2) Takeuti's simultaneous cut rule is admissible in `CFProof`;
    (3) the general identity axiom is admissible in `CFProof`;
    (4) every `Proof` reduces to a cut-free proof obeying the subformula property;
    (5) the empty sequent is unprovable. -/
theorem main :
    ∀ (Atom : Type) (ι : Type) (Idx : ι → Type),
      (∀ (Γ Δ : Form Atom Idx → Prop), Proof Atom Idx Γ Δ ↔ CFProof Atom Idx Γ Δ) ∧
      (∀ (Γ Δ Θ Λ : Form Atom Idx → Prop) (J : Type) (A : J → Form Atom Idx),
        (∀ α : J, CFProof Atom Idx Γ (seqInsert (A α) Δ)) →
        CFProof Atom Idx (seqUnion (seqRange A) Θ) Λ →
        CFProof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ)) ∧
      (∀ (Γ Δ : Form Atom Idx → Prop) (A : Form Atom Idx),
        Γ A → Δ A → CFProof Atom Idx Γ Δ) ∧
      (∀ (Γ Δ : Form Atom Idx → Prop),
        Proof Atom Idx Γ Δ →
        CFProofIn Atom Idx (fun B => ∃ A, seqUnion Γ Δ A ∧ Subform B A) Γ Δ) ∧
      ¬ Proof Atom Idx (fun _ => False) (fun _ => False) := by
  sorry

end OMA.S_mo_152703
