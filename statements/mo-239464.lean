import Mathlib

/-!
# Turing degree of finding independent formulas

Source: https://mathoverflow.net/questions/239464
Asked by Payam Seraji.
Credit: @evnsnclr

Must every partial selector for independent sentences whose graph is
computably enumerable relative to 0⁽⁴⁾ have graph of degree 0⁽⁵⁾?
The theorem states the necessity claim
from the final question, ruling out a selector of strictly smaller graph degree.

The opening proposition specifies that the theories extend Robinson arithmetic.
Here Q has its seven usual axioms in the language of zero, successor, addition
and multiplication, with the order symbol given its usual explicit definition.
Extension means that the theory entails the axioms of Q. As in §1.1 of the
linked preprint (https://arxiv.org/abs/1506.02790), a defining formula is
interpreted in the standard natural numbers, and the defined theory is the
logical closure of its axioms. Mathlib's semantic consequence expresses
provability in classical first-order logic by completeness. The same section
specifies the numeral-instance criterion for ω-consistency and the hierarchy
with bounded quantifiers of the form x ≤ t, where t is independent of x.
The arithmetical class uses the usual Boolean abbreviations of Mathlib.

The question restricts the input to Σ₄ formulas defining the set of Gödel
numbers of the axioms. The code uses Mathlib's formula encoding with natural
numbers indexing free variables. The input has one available free variable.
The question asks for an independent sentence of arbitrary complexity.
As indicated by the convergence notation and Kjos-Hanssen's answer
(https://mathoverflow.net/a/242865), the selector may be undefined outside the
required inputs. Seraji's comments under that answer specify the graph degree
and the corrected fifth jump. Graphs are coded by
natural-number pairing and compared using total characteristic functions.
The jump uses ordinary program codes run with finite prefixes of the oracle,
the existence of a halting run on some correct prefix giving the usual
universal halting set relative to that oracle.
The final paragraph before the question calls the graph a 0⁽⁴⁾-r.e. set.
Relative enumerability means membership is the halting domain of a program
with oracle access, using the same finite-prefix convention as the jump.

Not stated here: the opening incompleteness proposition and the nonexistence
of a computable selector are background results.

Controls: Lean checked numeral addition and multiplication on 2 and 3,
distinct codes for falsum and verum, and graph queries (3, 7) and (3, 8)
for the constant output 7. Across all 64 Boolean patterns on six candidate
codes, a direct least-output search agreed with the bounded graph-membership
test on all 384 queries, including the empty pattern. The site statement
checker passed.
-/

namespace OMA.S_mo_239464

open FirstOrder

inductive ArithFunction : ℕ → Type
  | zero : ArithFunction 0
  | succ : ArithFunction 1
  | add : ArithFunction 2
  | mul : ArithFunction 2

inductive ArithRelation : ℕ → Type
  | le : ArithRelation 2

def arith : Language where
  Functions := ArithFunction
  Relations := ArithRelation

instance : arith.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, x => Nat.succ (x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .le, x => x 0 ≤ x 1

instance : Encodable (Σ n, arith.Functions n) where
  encode
    | ⟨_, .zero⟩ => 0
    | ⟨_, .succ⟩ => 1
    | ⟨_, .add⟩ => 2
    | ⟨_, .mul⟩ => 3
  decode
    | 0 => some ⟨0, .zero⟩
    | 1 => some ⟨1, .succ⟩
    | 2 => some ⟨2, .add⟩
    | 3 => some ⟨2, .mul⟩
    | _ => none
  encodek := by
    rintro ⟨_, f⟩
    cases f <;> rfl

instance : Encodable (Σ n, arith.Relations n) where
  encode _ := 0
  decode
    | 0 => some ⟨2, .le⟩
    | _ => none
  encodek := by
    rintro ⟨_, r⟩
    cases r
    rfl

def zeroTerm {α : Type} : arith.Term α :=
  .func ArithFunction.zero Fin.elim0

def succTerm {α : Type} (t : arith.Term α) : arith.Term α :=
  .func ArithFunction.succ ![t]

def addTerm {α : Type} (s t : arith.Term α) : arith.Term α :=
  .func ArithFunction.add ![s, t]

def mulTerm {α : Type} (s t : arith.Term α) : arith.Term α :=
  .func ArithFunction.mul ![s, t]

def numeral {α : Type} : ℕ → arith.Term α
  | 0 => zeroTerm
  | n + 1 => succTerm (numeral n)

def leFormula {α : Type} {n : ℕ} (s t : arith.Term (α ⊕ Fin n)) :
    arith.BoundedFormula α n :=
  .rel ArithRelation.le ![s, t]

def robinson : arith.Theory :=
  let x₁ : arith.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  let x₂ : arith.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y₂ : arith.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let x₃ : arith.Term (Empty ⊕ Fin 3) := .var (.inr 0)
  let y₃ : arith.Term (Empty ⊕ Fin 3) := .var (.inr 1)
  let z₃ : arith.Term (Empty ⊕ Fin 3) := .var (.inr 2)
  { ((succTerm x₁).bdEqual zeroTerm).not.alls,
    (((succTerm x₂).bdEqual (succTerm y₂)).imp (x₂.bdEqual y₂)).alls,
    (((x₁.bdEqual zeroTerm).not).imp (x₂.bdEqual (succTerm y₂)).ex).alls,
    ((addTerm x₁ zeroTerm).bdEqual x₁).alls,
    ((addTerm x₂ (succTerm y₂)).bdEqual (succTerm (addTerm x₂ y₂))).alls,
    ((mulTerm x₁ zeroTerm).bdEqual zeroTerm).alls,
    ((mulTerm x₂ (succTerm y₂)).bdEqual (addTerm (mulTerm x₂ y₂) x₂)).alls,
    ((leFormula x₂ y₂).iff ((addTerm z₃ x₃).bdEqual y₃).ex).alls }

def boundGuard {α : Type} {n : ℕ} (t : arith.Term (α ⊕ Fin n)) :
    arith.BoundedFormula α (n + 1) :=
  leFormula (.var (.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc))

/-- The sign is true for Σ and false for Π. Level zero allows only bounded quantifiers. -/
inductive ArithmeticalClass {α : Type} : Bool → ℕ →
    {n : ℕ} → arith.BoundedFormula α n → Prop
  | quantifierFree {sign : Bool} {k n : ℕ} {φ : arith.BoundedFormula α n} :
      φ.IsQF → ArithmeticalClass sign k φ
  | imp {sign : Bool} {k n : ℕ} {φ ψ : arith.BoundedFormula α n} :
      ArithmeticalClass (!sign) k φ → ArithmeticalClass sign k ψ →
      ArithmeticalClass sign k (φ.imp ψ)
  | boundedAll {sign : Bool} {k n : ℕ} {φ : arith.BoundedFormula α (n + 1)}
      (t : arith.Term (α ⊕ Fin n)) :
      ArithmeticalClass sign k φ → ArithmeticalClass sign k ((boundGuard t).imp φ).all
  | boundedEx {sign : Bool} {k n : ℕ} {φ : arith.BoundedFormula α (n + 1)}
      (t : arith.Term (α ⊕ Fin n)) :
      ArithmeticalClass sign k φ → ArithmeticalClass sign k (boundGuard t ⊓ φ).ex
  | promote {sign : Bool} {k n : ℕ} {φ : arith.BoundedFormula α n} :
      ArithmeticalClass (!sign) k φ → ArithmeticalClass sign (k + 1) φ
  | all {k n : ℕ} {φ : arith.BoundedFormula α (n + 1)} :
      ArithmeticalClass false (k + 1) φ → ArithmeticalClass false (k + 1) φ.all
  | ex {k n : ℕ} {φ : arith.BoundedFormula α (n + 1)} :
      ArithmeticalClass true (k + 1) φ → ArithmeticalClass true (k + 1) φ.ex

def formulaCode {α : Type} (index : α → ℕ) (φ : arith.Formula α) : ℕ :=
  Encodable.encode (φ.relabel index).listEncode

abbrev sentenceCode : arith.Sentence → ℕ :=
  formulaCode Empty.elim

abbrev unaryCode : arith.Formula (Fin 1) → ℕ :=
  formulaCode Fin.val

def OmegaConsistent (T : arith.Theory) : Prop :=
  ∀ φ : arith.Formula (Fin 1),
    ¬ ((T ⊨ᵇ (Language.BoundedFormula.relabel
        (Sum.inr : Fin 1 → Empty ⊕ Fin 1) φ).ex) ∧
      ∀ n : ℕ, T ⊨ᵇ (φ.subst (β := Empty) (fun _ => numeral n)).not)

def DefinesAxioms (σ : arith.Formula (Fin 1)) (T : arith.Theory) : Prop :=
  ∀ n : ℕ, σ.Realize (fun _ => n) ↔ ∃ φ ∈ T, sentenceCode φ = n

def Independent (T : arith.Theory) (φ : arith.Sentence) : Prop :=
  ¬ (T ⊨ᵇ φ) ∧ ¬ (T ⊨ᵇ φ.not)

def FindsIndependent (f : ℕ →. ℕ) : Prop :=
  ∀ (σ : arith.Formula (Fin 1)) (T : arith.Theory),
    ArithmeticalClass true 4 σ → DefinesAxioms σ T →
    (∀ ax ∈ robinson, T ⊨ᵇ ax) → OmegaConsistent T →
    ∃ φ : arith.Sentence, Independent T φ ∧ sentenceCode φ ∈ f (unaryCode σ)

def graph (f : ℕ →. ℕ) : Set ℕ :=
  {p | (Nat.unpair p).2 ∈ f (Nat.unpair p).1}

noncomputable def oracleBit (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact if n ∈ A then 1 else 0

/-- A universal relative halting set. Each program receives its index and an encoded
finite initial segment of the oracle. A halting computation can use any finite prefix. -/
def jump (A : Set ℕ) : Set ℕ :=
  {e | ∃ length : ℕ,
    ((Nat.Partrec.Code.ofNatCode e).eval
      (Nat.pair e (Encodable.encode ((List.range length).map (oracleBit A))))).Dom}

def zeroJump : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => jump (zeroJump n)

def SetTuringReducible (A B : Set ℕ) : Prop :=
  TuringReducible (fun n => Part.some (oracleBit A n)) (fun n => Part.some (oracleBit B n))

def SetComputablyEnumerableRelativeTo (A B : Set ℕ) : Prop :=
  ∃ code : Nat.Partrec.Code, ∀ n : ℕ, n ∈ A ↔
    ∃ length : ℕ,
      (code.eval
        (Nat.pair n (Encodable.encode ((List.range length).map (oracleBit B))))).Dom

theorem main :
    ∀ f : ℕ →. ℕ, FindsIndependent f →
      SetComputablyEnumerableRelativeTo (graph f) (zeroJump 4) →
      SetTuringReducible (zeroJump 5) (graph f) := by
  sorry

end OMA.S_mo_239464
