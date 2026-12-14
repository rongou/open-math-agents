import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Trackability of arithmetic sentences in negation normal form

Source: https://mathoverflow.net/questions/473326, question body ("Define the relation '$f$
tracks $\varphi$' for $f : \omega \to \omega$ and $\varphi$ a sentence in the language of
arithmetic (with no implications or non-atomic negations) by recursion ... Note that a
sentence is trackable iff it is true in $\mathbb{N}$.").

We formalize arithmetic terms and negation-normal-form (NNF) formulas with `k` free variables
indexed by `Fin k`, their standard truth semantics `evalNNF` in `ℕ`, and the exact recursive
tracking relation `Tracks` using `Nat.pair` as the pairing function `⟨n, x⟩`:
- literals (`eq` / `neq`): `f` tracks `φ` iff `φ` holds in `ℕ`;
- conjunction: `fun x => f (2 * x)` tracks `ψ` and `fun x => f (2 * x + 1)` tracks `θ`;
- disjunction: either `f 0 = 0` and `fun x => f (x + 1)` tracks `ψ`, or `f 0 = 1` and
  `fun x => f (x + 1)` tracks `θ`;
- existential: `fun x => f (x + 1)` tracks `ψ` with `f 0` bound to the quantified variable;
- universal: for every `n : ℕ`, `fun x => f (Nat.pair n x)` tracks `ψ` with `n` bound.

We state that a sentence (`ArithNNF 0`) is trackable (`∃ f : ℕ → ℕ, Tracks f Fin.elim0 φ`)
if and only if it is true in `ℕ` (`evalNNF Fin.elim0 φ`).

Credit: @yhay81

Not stated here: the main question's complexity-theoretic spectrum of computable or
Turing-degree-bounded trackers over classical theories such as `PA`.
-/

namespace OMA.S_mo_473326

inductive ArithTerm : ℕ → Type
  | var {k : ℕ} : Fin k → ArithTerm k
  | zero {k : ℕ} : ArithTerm k
  | succ {k : ℕ} : ArithTerm k → ArithTerm k
  | add {k : ℕ} : ArithTerm k → ArithTerm k → ArithTerm k
  | mul {k : ℕ} : ArithTerm k → ArithTerm k → ArithTerm k

def evalTerm {k : ℕ} (ρ : Fin k → ℕ) : ArithTerm k → ℕ
  | .var i => ρ i
  | .zero => 0
  | .succ t => evalTerm ρ t + 1
  | .add s t => evalTerm ρ s + evalTerm ρ t
  | .mul s t => evalTerm ρ s * evalTerm ρ t

inductive ArithNNF : ℕ → Type
  | eq {k : ℕ} : ArithTerm k → ArithTerm k → ArithNNF k
  | neq {k : ℕ} : ArithTerm k → ArithTerm k → ArithNNF k
  | and {k : ℕ} : ArithNNF k → ArithNNF k → ArithNNF k
  | or {k : ℕ} : ArithNNF k → ArithNNF k → ArithNNF k
  | ex {k : ℕ} : ArithNNF (k + 1) → ArithNNF k
  | all {k : ℕ} : ArithNNF (k + 1) → ArithNNF k

def evalNNF : {k : ℕ} → (Fin k → ℕ) → ArithNNF k → Prop
  | _, ρ, .eq s t => evalTerm ρ s = evalTerm ρ t
  | _, ρ, .neq s t => evalTerm ρ s ≠ evalTerm ρ t
  | _, ρ, .and ψ θ => evalNNF ρ ψ ∧ evalNNF ρ θ
  | _, ρ, .or ψ θ => evalNNF ρ ψ ∨ evalNNF ρ θ
  | _, ρ, .ex ψ => ∃ n : ℕ, evalNNF (Fin.cons n ρ) ψ
  | _, ρ, .all ψ => ∀ n : ℕ, evalNNF (Fin.cons n ρ) ψ

def Tracks : {k : ℕ} → (ℕ → ℕ) → (Fin k → ℕ) → ArithNNF k → Prop
  | _, _, ρ, .eq s t => evalTerm ρ s = evalTerm ρ t
  | _, _, ρ, .neq s t => evalTerm ρ s ≠ evalTerm ρ t
  | _, f, ρ, .and ψ θ =>
      Tracks (fun x => f (2 * x)) ρ ψ ∧ Tracks (fun x => f (2 * x + 1)) ρ θ
  | _, f, ρ, .or ψ θ =>
      (f 0 = 0 ∧ Tracks (fun x => f (x + 1)) ρ ψ) ∨
      (f 0 = 1 ∧ Tracks (fun x => f (x + 1)) ρ θ)
  | _, f, ρ, .ex ψ =>
      Tracks (fun x => f (x + 1)) (Fin.cons (f 0) ρ) ψ
  | _, f, ρ, .all ψ =>
      ∀ n : ℕ, Tracks (fun x => f (Nat.pair n x)) (Fin.cons n ρ) ψ

theorem main :
    ∀ φ : ArithNNF 0,
      (∃ f : ℕ → ℕ, Tracks f Fin.elim0 φ) ↔ evalNNF Fin.elim0 φ := by
  sorry

end OMA.S_mo_473326
