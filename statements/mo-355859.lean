import Mathlib.Data.Fin.Basic

/-!
# Strengthening of Shoenfield's result on the recursive omega-rule

Source: https://mathoverflow.net/questions/355859
Credit: @yhay81

The question asks about completeness of arithmetic with restricted / constructive
omega-rule proof systems, and the accepted Schuette-style answer notes that an
arithmetic sentence (or sequent) is true in the standard model `ℕ` if and only if
it admits a well-founded proof tree in the omega-rule calculus.

We formalize first-order arithmetic terms and formulas in negation normal form
(Tait calculus, indexed by free-variable count `n : ℕ`), their standard semantics
in `ℕ`, and the well-founded omega-rule proof system `OmegaProof` on sentences
(`ArithForm 0`). The main theorem establishes soundness and completeness: a sentence
`φ : ArithForm 0` is provable in the omega-rule system if and only if it holds in `ℕ`.
-/

namespace OMA.S_mo_355859

/-- First-order arithmetic terms with `n` free variables (`0, S, +, *`). -/
inductive ArithTerm : ℕ → Type
  | var {n : ℕ} (i : Fin n) : ArithTerm n
  | zero {n : ℕ} : ArithTerm n
  | succ {n : ℕ} (t : ArithTerm n) : ArithTerm n
  | add {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithTerm n
  | mul {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithTerm n

/-- Closed numeral term representing `k : ℕ`. -/
def numeral {n : ℕ} : ℕ → ArithTerm n
  | 0 => .zero
  | k + 1 => .succ (numeral k)

/-- First-order arithmetic formulas in negation normal form (Tait style) with `n` free variables. -/
inductive ArithForm : ℕ → Type
  | eq {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithForm n
  | neq {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithForm n
  | and {n : ℕ} (φ ψ : ArithForm n) : ArithForm n
  | or {n : ℕ} (φ ψ : ArithForm n) : ArithForm n
  | all {n : ℕ} (φ : ArithForm (n + 1)) : ArithForm n
  | ex {n : ℕ} (φ : ArithForm (n + 1)) : ArithForm n

/-- Variable renaming for arithmetic terms. -/
def renameTerm {m n : ℕ} (f : Fin m → Fin n) : ArithTerm m → ArithTerm n
  | .var i => .var (f i)
  | .zero => .zero
  | .succ t => .succ (renameTerm f t)
  | .add t₁ t₂ => .add (renameTerm f t₁) (renameTerm f t₂)
  | .mul t₁ t₂ => .mul (renameTerm f t₁) (renameTerm f t₂)

/-- Simultaneous substitution for arithmetic terms. -/
def substTerm {m n : ℕ} (σ : Fin m → ArithTerm n) : ArithTerm m → ArithTerm n
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (substTerm σ t)
  | .add t₁ t₂ => .add (substTerm σ t₁) (substTerm σ t₂)
  | .mul t₁ t₂ => .mul (substTerm σ t₁) (substTerm σ t₂)

/-- Lift a substitution under one quantifier binder. -/
def liftSubst {m n : ℕ} (σ : Fin m → ArithTerm n) : Fin (m + 1) → ArithTerm (n + 1) :=
  Fin.cases (.var 0) (fun i => renameTerm Fin.succ (σ i))

/-- Simultaneous substitution for arithmetic formulas. -/
def substForm {m n : ℕ} (σ : Fin m → ArithTerm n) : ArithForm m → ArithForm n
  | .eq t₁ t₂ => .eq (substTerm σ t₁) (substTerm σ t₂)
  | .neq t₁ t₂ => .neq (substTerm σ t₁) (substTerm σ t₂)
  | .and φ ψ => .and (substForm σ φ) (substForm σ ψ)
  | .or φ ψ => .or (substForm σ φ) (substForm σ ψ)
  | .all φ => .all (substForm (liftSubst σ) φ)
  | .ex φ => .ex (substForm (liftSubst σ) φ)

/-- Instantiate the single free variable of `φ : ArithForm 1` with the numeral `k`. -/
def inst0 (k : ℕ) (φ : ArithForm 1) : ArithForm 0 :=
  substForm (fun _ => numeral k) φ

/-- Standard evaluation of arithmetic terms in `ℕ`. -/
def evalTerm {n : ℕ} (env : Fin n → ℕ) : ArithTerm n → ℕ
  | .var i => env i
  | .zero => 0
  | .succ t => evalTerm env t + 1
  | .add t₁ t₂ => evalTerm env t₁ + evalTerm env t₂
  | .mul t₁ t₂ => evalTerm env t₁ * evalTerm env t₂

/-- Standard truth of arithmetic formulas in `ℕ`. -/
def evalForm : {n : ℕ} → (Fin n → ℕ) → ArithForm n → Prop
  | _, env, .eq t₁ t₂ => evalTerm env t₁ = evalTerm env t₂
  | _, env, .neq t₁ t₂ => evalTerm env t₁ ≠ evalTerm env t₂
  | _, env, .and φ ψ => evalForm env φ ∧ evalForm env ψ
  | _, env, .or φ ψ => evalForm env φ ∨ evalForm env ψ
  | _, env, .all φ => ∀ k : ℕ, evalForm (Fin.cases k env) φ
  | _, env, .ex φ => ∃ k : ℕ, evalForm (Fin.cases k env) φ

/-- Well-founded Tait-style omega-rule proof system for arithmetic sentences. -/
inductive OmegaProof : ArithForm 0 → Prop
  | eq_true (t₁ t₂ : ArithTerm 0) :
      evalTerm Fin.elim0 t₁ = evalTerm Fin.elim0 t₂ → OmegaProof (.eq t₁ t₂)
  | neq_true (t₁ t₂ : ArithTerm 0) :
      evalTerm Fin.elim0 t₁ ≠ evalTerm Fin.elim0 t₂ → OmegaProof (.neq t₁ t₂)
  | and_intro {φ ψ : ArithForm 0} :
      OmegaProof φ → OmegaProof ψ → OmegaProof (.and φ ψ)
  | or_left {φ ψ : ArithForm 0} :
      OmegaProof φ → OmegaProof (.or φ ψ)
  | or_right {φ ψ : ArithForm 0} :
      OmegaProof ψ → OmegaProof (.or φ ψ)
  | ex_intro {φ : ArithForm 1} (k : ℕ) :
      OmegaProof (inst0 k φ) → OmegaProof (.ex φ)
  | omega_rule {φ : ArithForm 1} :
      (∀ k : ℕ, OmegaProof (inst0 k φ)) → OmegaProof (.all φ)

theorem main : ∀ φ : ArithForm 0, OmegaProof φ ↔ evalForm Fin.elim0 φ := by
  sorry

end OMA.S_mo_355859
