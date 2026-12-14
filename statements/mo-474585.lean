import Mathlib

/-!
# Is there a substructure-preservation result for FOL in finite model theory?

Source: https://mathoverflow.net/questions/474585
-- Credit: @max-otc

Claim (the question, stated in the affirmative): there is a computable set `Φ` of
first-order sentences such that
* whenever `φ ∈ Φ` and `𝔄 ⊇ 𝔅` are finite structures, `𝔄 ⊨ φ` implies `𝔅 ⊨ φ`;
* every sentence `φ` satisfying the previous property is equivalent over finite
  structures to some `ψ ∈ Φ`.

The follow-up question (whether, if not, such a `Φ` can at least fail to be
`Π⁰₁`-complete) is not part of this statement.

Conventions:
* The source does not fix a vocabulary. The claim is stated for every finite
  relational vocabulary: `k` relation symbols, where symbol `r` has arity `ar r`.
  Equality is part of the logic.
* Structures are nonempty and finite. `𝔅 ⊆ 𝔄` means induced substructure, expressed
  up to isomorphism by an injective map that preserves and reflects all relations.
* Formulas use de Bruijn indices for variables, with connectives `⊥`, `→` and the
  quantifier `∀`. A sentence is a formula with no free variables.
* A set of sentences is computable if the set of its Gödel numbers (given by
  `Fml.code`) is a computable subset of `ℕ`.
-/

namespace OMA.S_mo_474585

/-- First-order formulas over the relational vocabulary with symbols `Fin k` of arities `ar`.
Variables are de Bruijn indices. -/
inductive Fml (k : ℕ) (ar : Fin k → ℕ) : Type
  | fls : Fml k ar
  | eq (i j : ℕ) : Fml k ar
  | rel (r : Fin k) (v : Fin (ar r) → ℕ) : Fml k ar
  | imp (φ ψ : Fml k ar) : Fml k ar
  | all (φ : Fml k ar) : Fml k ar

variable {k : ℕ} {ar : Fin k → ℕ}

/-- The Gödel number of a formula. -/
def Fml.code : Fml k ar → ℕ
  | .fls => Nat.pair 0 0
  | .eq i j => Nat.pair 1 (Nat.pair i j)
  | .rel r v => Nat.pair 2 (Nat.pair r.val (Encodable.encode (List.ofFn v)))
  | .imp φ ψ => Nat.pair 3 (Nat.pair φ.code ψ.code)
  | .all φ => Nat.pair 4 φ.code

/-- All free variables of the formula have index below `n`. -/
def Fml.FreeBelow : Fml k ar → ℕ → Prop
  | .fls, _ => True
  | .eq i j, n => i < n ∧ j < n
  | .rel _ v, n => ∀ a, v a < n
  | .imp φ ψ, n => φ.FreeBelow n ∧ ψ.FreeBelow n
  | .all φ, n => φ.FreeBelow (n + 1)

/-- A sentence is a formula with no free variables. -/
def Fml.IsSentence (φ : Fml k ar) : Prop := φ.FreeBelow 0

/-- An interpretation of the relation symbols on the carrier `M`. -/
abbrev Interp (ar : Fin k → ℕ) (M : Type) : Type :=
  (r : Fin k) → (Fin (ar r) → M) → Prop

/-- Tarskian satisfaction under a variable assignment. -/
def Fml.Sat {M : Type} (I : Interp ar M) : Fml k ar → (ℕ → M) → Prop
  | .fls, _ => False
  | .eq i j, e => e i = e j
  | .rel r v, e => I r (fun a => e (v a))
  | .imp φ ψ, e => φ.Sat I e → ψ.Sat I e
  | .all φ, e => ∀ x : M, φ.Sat I (fun n => Nat.casesOn n x e)

/-- The structure `(M, I)` models `φ`. For sentences and nonempty `M`, the choice of
assignment is irrelevant. -/
def Fml.Models {M : Type} (I : Interp ar M) (φ : Fml k ar) : Prop :=
  ∀ e : ℕ → M, φ.Sat I e

/-- `φ` is preserved under substructures among finite structures. -/
def Fml.PreservedFin (φ : Fml k ar) : Prop :=
  ∀ (A B : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (I : Interp ar A) (J : Interp ar B) (f : B → A),
    Function.Injective f →
    (∀ (r : Fin k) (v : Fin (ar r) → B), J r v ↔ I r (f ∘ v)) →
    φ.Models I → φ.Models J

/-- `φ` and `ψ` are equivalent over finite structures. -/
def Fml.EquivFin (φ ψ : Fml k ar) : Prop :=
  ∀ (M : Type) [Finite M] [Nonempty M] (I : Interp ar M), φ.Models I ↔ ψ.Models I

theorem main :
    ∀ (k : ℕ) (ar : Fin k → ℕ),
      ∃ Φ : Set (Fml k ar),
        ComputablePred (fun n : ℕ => ∃ φ ∈ Φ, φ.code = n) ∧
        (∀ φ ∈ Φ, φ.IsSentence ∧ φ.PreservedFin) ∧
        (∀ φ : Fml k ar, φ.IsSentence → φ.PreservedFin →
          ∃ ψ ∈ Φ, φ.EquivFin ψ) := by
  sorry

end OMA.S_mo_474585
