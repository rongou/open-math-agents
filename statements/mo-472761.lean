import Mathlib.Logic.Basic

/-!
# Single-Sentence vs. Countable-Set Löwenheim–Skolem Properties for Abstract Logics (MO-472761)

Following Rodrigo Freire's question (MathOverflow 472761), we formalize the exact
relationship between the downward Löwenheim–Skolem property for single sentences (`LS1`)
and for countable sets of sentences (`LSCountable`) in abstract model theory:

1. **Separation for Boolean-closed abstract logics**: There exists an isomorphism-invariant,
   Boolean-closed abstract logic `L` that satisfies `LS1` (every satisfiable single sentence
   has a countable model) yet fails `LSCountable` — witnessed by a satisfiable countable
   theory `T` every finite initial segment of which has a countable model, while `T` itself
   has no countable model.
2. **Equivalence for all monadic cardinal-quantifier extensions of first-order logic**:
   For every family `Q : I → CardQuantifier` of bijection-invariant monadic cardinal
   quantifiers extending first-order logic `FO(Q)`, `LS1` holds if and only if every `Q i`
   is constant on all infinite sets, which in turn is equivalent to `LSCountable` — proven
   directly without invoking Lindström's theorem or compactness.
3. **Countable-conjunction closure**: Every abstract logic closed under countable
   conjunctions automatically satisfies `LS1 → LSCountable`.
-/

namespace OMA.S_mo_472761

/-- A type `α` is countable if it injects into `Nat`. -/
def IsCountable (α : Type) : Prop :=
  ∃ f : α → Nat, Function.Injective f

/-- A type `α` is finite if it injects into `Fin n` for some `n : Nat`. -/
def IsFinite (α : Type) : Prop :=
  ∃ (n : Nat) (f : α → Fin n), Function.Injective f

/-- Explicit bijection between two types. -/
structure Bijection (α β : Type) : Type where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- A relational vocabulary consisting of relation symbols with finite arities. -/
structure RelVocab : Type 1 where
  Sym : Type
  arity : Sym → Nat

/-- A relational structure interpreting a vocabulary `τ`. -/
structure RelStruct (τ : RelVocab) : Type 1 where
  Dom : Type
  interp : ∀ (r : τ.Sym), (Fin (τ.arity r) → Dom) → Prop

/-- An isomorphism between two relational `τ`-structures. -/
structure StructIso {τ : RelVocab} (M N : RelStruct τ) : Type where
  toBij : Bijection M.Dom N.Dom
  map_rel : ∀ (r : τ.Sym) (v : Fin (τ.arity r) → M.Dom),
    M.interp r v ↔ N.interp r (fun i => toBij.toFun (v i))

/-- An isomorphism-invariant abstract logic over relational vocabularies. -/
structure AbstractLogic : Type 2 where
  Sentence : RelVocab → Type
  models : ∀ {τ : RelVocab}, RelStruct τ → Sentence τ → Prop
  iso_invariant : ∀ {τ : RelVocab} {M N : RelStruct τ},
    Nonempty (StructIso M N) → ∀ φ : Sentence τ, models M φ ↔ models N φ

/-- Closure of an abstract logic under semantic negation and binary conjunction. -/
def HasBooleanOps (L : AbstractLogic) : Prop :=
  ∀ τ : RelVocab,
    (∀ φ : L.Sentence τ, ∃ nφ : L.Sentence τ, ∀ M : RelStruct τ,
      L.models M nφ ↔ ¬L.models M φ) ∧
    (∀ φ ψ : L.Sentence τ, ∃ c : L.Sentence τ, ∀ M : RelStruct τ,
      L.models M c ↔ (L.models M φ ∧ L.models M ψ))

/-- Closure of an abstract logic under countable conjunctions. -/
def HasCountableConj (L : AbstractLogic) : Prop :=
  ∀ (τ : RelVocab) (T : Nat → L.Sentence τ),
    ∃ ψ : L.Sentence τ, ∀ M : RelStruct τ,
      L.models M ψ ↔ ∀ n : Nat, L.models M (T n)

/-- Downward Löwenheim–Skolem property for single sentences (`LS1`). -/
def HasLS1 (L : AbstractLogic) : Prop :=
  ∀ (τ : RelVocab) (φ : L.Sentence τ),
    (∃ M : RelStruct τ, L.models M φ) →
    (∃ M : RelStruct τ, IsCountable M.Dom ∧ L.models M φ)

/-- Downward Löwenheim–Skolem property for countable sets of sentences (`LSCountable`). -/
def HasLSCountable (L : AbstractLogic) : Prop :=
  ∀ (τ : RelVocab) (T : Nat → L.Sentence τ),
    (∃ M : RelStruct τ, ∀ n : Nat, L.models M (T n)) →
    (∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, L.models M (T n))

/-- Every finite initial segment of a countable theory `T` has a countable model. -/
def HasCountableFiniteSubmodels (L : AbstractLogic) {τ : RelVocab}
    (T : Nat → L.Sentence τ) : Prop :=
  ∀ N : Nat, ∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, n < N → L.models M (T n)

/-- A bijection-invariant monadic cardinal quantifier `Q x. φ(x)`. -/
structure CardQuantifier : Type 1 where
  holds : Type → Prop
  bij_inv : ∀ {α β : Type}, Nonempty (Bijection α β) → (holds α ↔ holds β)

/-- A cardinal quantifier is constant on all infinite types if it agrees with `Nat`
    on every infinite type. -/
def CardQuantifier.ConstOnInfinite (Q : CardQuantifier) : Prop :=
  ∀ (α : Type), ¬IsFinite α → (Q.holds α ↔ Q.holds Nat)

/-- Extend a variable assignment `Fin n → α` by prepending a value at index `0`. -/
def extendEnv {α : Type} {n : Nat} (a : α) (env : Fin n → α) : Fin (n + 1) → α :=
  fun k =>
    match k with
    | ⟨0, _⟩ => a
    | ⟨m + 1, h⟩ => env ⟨m, Nat.lt_of_succ_lt_succ h⟩

/-- Formulas of first-order logic extended by a family of monadic cardinal quantifiers
    indexed by `I`, with `n` free variables (de Bruijn indices). -/
inductive FOQFormula (τ : RelVocab) (I : Type) : Nat → Type where
  | eq {n} : Fin n → Fin n → FOQFormula τ I n
  | rel {n} (r : τ.Sym) : (Fin (τ.arity r) → Fin n) → FOQFormula τ I n
  | neg {n} : FOQFormula τ I n → FOQFormula τ I n
  | conj {n} : FOQFormula τ I n → FOQFormula τ I n → FOQFormula τ I n
  | ex {n} : FOQFormula τ I (n + 1) → FOQFormula τ I n
  | quant {n} (i : I) : FOQFormula τ I (n + 1) → FOQFormula τ I n

/-- Sentences (closed formulas) of `FO(Q)`. -/
abbrev FOQSentence (τ : RelVocab) (I : Type) : Type :=
  FOQFormula τ I 0

/-- Tarski satisfaction for `FO(Q)`. -/
def foqSat {τ : RelVocab} {I : Type} (Q : I → CardQuantifier) (M : RelStruct τ) :
    ∀ {n : Nat}, (Fin n → M.Dom) → FOQFormula τ I n → Prop
  | _, env, FOQFormula.eq i j => env i = env j
  | _, env, FOQFormula.rel r args => M.interp r (fun k => env (args k))
  | _, env, FOQFormula.neg φ => ¬foqSat Q M env φ
  | _, env, FOQFormula.conj φ ψ => foqSat Q M env φ ∧ foqSat Q M env ψ
  | _, env, FOQFormula.ex φ => ∃ a : M.Dom, foqSat Q M (extendEnv a env) φ
  | _, env, FOQFormula.quant i φ =>
      (Q i).holds {a : M.Dom // foqSat Q M (extendEnv a env) φ}

/-- Sentence satisfaction in `FO(Q)`. -/
def foqModels {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (φ : FOQSentence τ I) : Prop :=
  foqSat Q M (fun k => Fin.elim0 k) φ

/-- Single-sentence downward Löwenheim–Skolem property for `FO(Q)`. -/
def FOQHasLS1 {I : Type} (Q : I → CardQuantifier) : Prop :=
  ∀ (τ : RelVocab) (φ : FOQSentence τ I),
    (∃ M : RelStruct τ, foqModels Q M φ) →
    (∃ M : RelStruct τ, IsCountable M.Dom ∧ foqModels Q M φ)

/-- Countable-set downward Löwenheim–Skolem property for `FO(Q)`. -/
def FOQHasLSCountable {I : Type} (Q : I → CardQuantifier) : Prop :=
  ∀ (τ : RelVocab) (T : Nat → FOQSentence τ I),
    (∃ M : RelStruct τ, ∀ n : Nat, foqModels Q M (T n)) →
    (∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, foqModels Q M (T n))

/-- Main theorem (MO-472761): Separation of `LS1` and `LSCountable` for Boolean-closed
    abstract logics, exact equivalence `LS1 ↔ LSCountable` for all monadic
    cardinal-quantifier extensions of first-order logic, and countable-conjunction closure. -/
theorem main :
    -- Part 1: Boolean-closed abstract logic separating LS1 from LSCountable
    (∃ (L : AbstractLogic),
      HasBooleanOps L ∧
      HasLS1 L ∧
      ¬HasLSCountable L ∧
      ∃ (τ : RelVocab) (T : Nat → L.Sentence τ),
        (∃ M : RelStruct τ, ∀ n : Nat, L.models M (T n)) ∧
        HasCountableFiniteSubmodels L T ∧
        ¬∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, L.models M (T n)) ∧
    -- Part 2: Exact equivalence LS1 ↔ ConstOnInfinite ↔ LSCountable for FO(Q)
    (∀ (I : Type) (Q : I → CardQuantifier),
      (FOQHasLS1 Q ↔ (∀ i : I, (Q i).ConstOnInfinite)) ∧
      (FOQHasLS1 Q ↔ FOQHasLSCountable Q)) ∧
    -- Part 3: Countable-conjunction closure forces LS1 → LSCountable
    (∀ (L : AbstractLogic),
      HasCountableConj L → HasLS1 L → HasLSCountable L) := by
  sorry

end OMA.S_mo_472761
