import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 435160: Enumerating unions of arithmetical sets

Question (MathOverflow 435160): In Simpson's Subsystems of Second-Order Arithmetic (V.4.10),
ATR_0 proves that for any sequence (A_n)_{n in N} of analytic codes, if each A_n is countable
(enumerated by a sequence of reals), then the union over n of A_n is countable. Does this
push down to ACA_0 for sequences of arithmetical codes?

Answer: No. In the minimum omega-model ARITH of ACA_0, there is a uniform parameter-free
arithmetical formula phi(n, X) whose n-th slice A_n is a nonempty singleton {H_n} in ARITH
(hence countable in ARITH for every n), while the union over n of A_n is not countable in
ARITH (because any enumeration in ARITH would arithmetically define an omega-jump hierarchy
and allow diagonalization over all of ARITH). By contrast, the exact same union is countable
in the full omega-model of ACA_0, and in any omega-model of ACA_0 with uniform enumerations
(as available in Sigma^1_1-AC_0 and ATR_0), every countable union of countable arithmetical
sets is countable.
-/

namespace OMA.S_mo_435160

/-- Standard Cantor pairing function on natural numbers. -/
def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- The k-th slice of a subset E of N via Cantor pairing, representing a sequence of reals. -/
def slice (E : Nat → Prop) (k : Nat) : Nat → Prop :=
  fun m => E (cantorPair k m)

/-- Prepending a value to a first-order De Bruijn variable environment. -/
def envCons (x : Nat) (env : Nat → Nat) : Nat → Nat
  | 0 => x
  | n + 1 => env n

/-- Padding a finite tuple of set parameters to an indexed family of sets. -/
def setEnvPad {k : Nat} (P : Fin k → (Nat → Prop)) (s : Nat) : Nat → Prop :=
  if h : s < k then P ⟨s, h⟩ else fun _ => False

/-- Two-set environment placing X at index 0 and parameter P at index 1. -/
def setEnv2 (X P : Nat → Prop) : Nat → (Nat → Prop)
  | 0 => X
  | 1 => P
  | _ => fun _ => False

/-- First-order arithmetic terms in De Bruijn syntax. -/
inductive ArithTerm : Type where
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- Standard evaluation of a first-order arithmetic term in N. -/
def evalTerm : ArithTerm → (Nat → Nat) → Nat
  | ArithTerm.var k, env => env k
  | ArithTerm.zero, _ => 0
  | ArithTerm.succ t, env => evalTerm t env + 1
  | ArithTerm.add t1 t2, env => evalTerm t1 env + evalTerm t2 env
  | ArithTerm.mul t1 t2, env => evalTerm t1 env * evalTerm t2 env

/-- Arithmetical formulas of second-order arithmetic L_2 (no second-order quantifiers). -/
inductive ArithForm : Type where
  | eq : ArithTerm → ArithTerm → ArithForm
  | lt : ArithTerm → ArithTerm → ArithForm
  | mem : Nat → ArithTerm → ArithForm
  | not : ArithForm → ArithForm
  | and : ArithForm → ArithForm → ArithForm
  | or : ArithForm → ArithForm → ArithForm
  | imp : ArithForm → ArithForm → ArithForm
  | ex : ArithForm → ArithForm
  | all : ArithForm → ArithForm

/-- Standard Tarski satisfaction of an arithmetical L_2-formula in an omega-structure. -/
def Holds : ArithForm → (Nat → (Nat → Prop)) → (Nat → Nat) → Prop
  | ArithForm.eq t1 t2, _, env => evalTerm t1 env = evalTerm t2 env
  | ArithForm.lt t1 t2, _, env => evalTerm t1 env < evalTerm t2 env
  | ArithForm.mem s t, sets, env => sets s (evalTerm t env)
  | ArithForm.not φ, sets, env => ¬ Holds φ sets env
  | ArithForm.and φ ψ, sets, env => Holds φ sets env ∧ Holds ψ sets env
  | ArithForm.or φ ψ, sets, env => Holds φ sets env ∨ Holds ψ sets env
  | ArithForm.imp φ ψ, sets, env => Holds φ sets env → Holds ψ sets env
  | ArithForm.ex φ, sets, env => ∃ x : Nat, Holds φ sets (envCons x env)
  | ArithForm.all φ, sets, env => ∀ x : Nat, Holds φ sets (envCons x env)

/-- Bound on set variable indices occurring in an arithmetical formula. -/
def UsesSetBound (k : Nat) : ArithForm → Prop
  | ArithForm.eq _ _ => True
  | ArithForm.lt _ _ => True
  | ArithForm.mem s _ => s < k
  | ArithForm.not φ => UsesSetBound k φ
  | ArithForm.and φ ψ => UsesSetBound k φ ∧ UsesSetBound k ψ
  | ArithForm.or φ ψ => UsesSetBound k φ ∧ UsesSetBound k ψ
  | ArithForm.imp φ ψ => UsesSetBound k φ ∧ UsesSetBound k ψ
  | ArithForm.ex φ => UsesSetBound k φ
  | ArithForm.all φ => UsesSetBound k φ

/-- An omega-model of second-order arithmetic: standard N paired with an extensional family of sets. -/
structure OmegaModel : Type 1 where
  Mem : (Nat → Prop) → Prop
  ext : ∀ X Y : Nat → Prop, (∀ n : Nat, X n ↔ Y n) → Mem X → Mem Y

/-- The full omega-model containing every subset of N. -/
def FullOmegaModel : OmegaModel where
  Mem _ := True
  ext _ _ _ _ := trivial

/-- An omega-model satisfies ACA_0 iff its second-order part is nonempty and closed under
all arithmetical comprehension with parameters from the model. -/
structure IsACA0Model (M : OmegaModel) : Prop where
  nonempty : ∃ X : Nat → Prop, M.Mem X
  arith_comp :
    ∀ (φ : ArithForm) (k : Nat), UsesSetBound k φ →
    ∀ (P : Fin k → (Nat → Prop)), (∀ i : Fin k, M.Mem (P i)) →
    ∀ (env : Nat → Nat),
      M.Mem (fun n => Holds φ (setEnvPad P) (envCons n env))

/-- Simpson's countability predicate inside an omega-model M: there is a single real E in M
whose Cantor slices enumerate all elements of A belonging to M. -/
def IsCountableIn (M : OmegaModel) (A : (Nat → Prop) → Prop) : Prop :=
  ∃ E : Nat → Prop, M.Mem E ∧
    ∀ X : Nat → Prop, M.Mem X → A X →
      ∃ k : Nat, ∀ m : Nat, X m ↔ slice E k m

/-- The n-th arithmetical set of reals coded by an arithmetical formula phi(n, X, P). -/
def ArithCodeSet (φ : ArithForm) (P : Nat → Prop) (n : Nat) : (Nat → Prop) → Prop :=
  fun X => Holds φ (setEnv2 X P) (envCons n (fun _ => 0))

/-- The countable union over n in N of the arithmetical sets coded by (phi, P). -/
def ArithCodeUnion (φ : ArithForm) (P : Nat → Prop) : (Nat → Prop) → Prop :=
  fun X => ∃ n : Nat, ArithCodeSet φ P n X

/-- The countable union principle for sequences of arithmetical codes in an omega-model M. -/
def CountableUnionArithPrinciple (M : OmegaModel) : Prop :=
  ∀ (φ : ArithForm) (P : Nat → Prop),
    UsesSetBound 2 φ → M.Mem P →
    (∀ n : Nat, IsCountableIn M (ArithCodeSet φ P n)) →
    IsCountableIn M (ArithCodeUnion φ P)

/-- Uniform choice of enumerations for a sequence of countable arithmetical sets in M
(a consequence of Sigma^1_1-AC_0 and ATR_0). -/
def HasUniformEnumerations (M : OmegaModel) : Prop :=
  ∀ (φ : ArithForm) (P : Nat → Prop),
    UsesSetBound 2 φ → M.Mem P →
    (∀ n : Nat, IsCountableIn M (ArithCodeSet φ P n)) →
    ∃ U : Nat → Prop, M.Mem U ∧
      ∀ n : Nat, ∀ X : Nat → Prop, M.Mem X → ArithCodeSet φ P n X →
        ∃ k : Nat, ∀ m : Nat, X m ↔ slice (slice U n) k m

/-- Main theorem answering MathOverflow 435160:
1. ACA_0 does NOT prove that a countable union of countable arithmetical sets is countable:
   there is a minimum omega-model M of ACA_0 (ARITH) violating CountableUnionArithPrinciple,
   witnessed by a single parameter-free arithmetical formula phi(n, X) whose every slice A_n
   is a nonempty singleton in M (hence countable in M), yet whose union is not countable in M,
   while the exact same union IS countable in FullOmegaModel.
2. FullOmegaModel is an omega-model of ACA_0.
3. Conversely, in every omega-model of ACA_0 with uniform enumerations, the countable union
   principle for sequences of arithmetical codes holds. -/
theorem main :
    (∃ M : OmegaModel,
      IsACA0Model M ∧
      (∀ N : OmegaModel, IsACA0Model N → ∀ X : Nat → Prop, M.Mem X → N.Mem X) ∧
      ¬ CountableUnionArithPrinciple M ∧
      (∃ φ : ArithForm, UsesSetBound 1 φ ∧
        (∀ n : Nat,
          (∃ X : Nat → Prop, M.Mem X ∧ ArithCodeSet φ (fun _ => False) n X ∧
            ∀ Y : Nat → Prop, M.Mem Y → ArithCodeSet φ (fun _ => False) n Y →
              ∀ m : Nat, Y m ↔ X m) ∧
          IsCountableIn M (ArithCodeSet φ (fun _ => False) n)) ∧
        ¬ IsCountableIn M (ArithCodeUnion φ (fun _ => False)) ∧
        IsCountableIn FullOmegaModel (ArithCodeUnion φ (fun _ => False)))) ∧
    IsACA0Model FullOmegaModel ∧
    (∀ M : OmegaModel, IsACA0Model M → HasUniformEnumerations M → CountableUnionArithPrinciple M) := by
  sorry

end OMA.S_mo_435160
