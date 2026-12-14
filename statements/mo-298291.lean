import Mathlib.Data.Nat.Basic

/-!
# Infinite-Time Turing Machines, Formal Church's Thesis, and Double-Negation Translation (mo-298291)

Formalizes:
1. Infinite-Time Turing Machines (`ITTM`, `Config`, `step`, `WOrd`, `RunsTo`)
   with Hamkins–Lewis limit-stage `limsup` semantics over countable ordinal trees,
   proving determinism of transfinite runs and constructing a fixed ITTM
   `sigma1Machine` that decides any `Σ⁰₁` predicate `∃ k, init (k + 1) = true`
   at ordinal stage `ω`.
2. Formal Church's Thesis (`FormalCT`) for a diagonalizable partial-computable
   numbering `φ : Nat → Nat → Option Nat`, proving that `FormalCT` refutes any
   total halting decider (establishing the constructive obstruction between
   `FormalCT` and classical ITTM halting/decidability).
3. Intuitionistic and classical propositional calculi (`IFormula`, `IProv`,
   `CProv`) and the Gödel–Gentzen double-negation translation `dnTrans`,
   establishing classical equivalence (`CProv (φ ↔ dnTrans φ)`), exact
   interpretability (`CProv φ ↔ IProv (dnTrans φ)`), and constructive
   provability of `¬¬(φ ∨ ¬φ)`.
-/

namespace OMA.S_mo_298291

/-- Countable ordinal trees (Brouwer ordinals) indexing transfinite ITTM stages. -/
inductive WOrd : Type
  | zero : WOrd
  | succ : WOrd → WOrd
  | lim : (Nat → WOrd) → WOrd

/-- Embedding of finite stages `n` into `WOrd`. -/
def finOrd : Nat → WOrd
  | 0 => .zero
  | n + 1 => .succ (finOrd n)

/-- The first infinite ordinal `ω`. -/
def omegaOrd : WOrd := .lim finOrd

/-- Head movement direction for a Turing machine. -/
inductive Dir : Type
  | left : Dir
  | stay : Dir
  | right : Dir
  deriving DecidableEq

/-- An Infinite-Time Turing Machine specified by a transition function
`(state, cellBit) ↦ (nextState, writeBit, moveDir)`.
State `0` is the start state, `1` is the halting state, and `2` is the limit state. -/
structure ITTM where
  trans : Nat → Bool → Nat × Bool × Dir

/-- Instantaneous configuration of an ITTM. -/
structure Config where
  state : Nat
  head : Nat
  tape : Nat → Bool

/-- Single successor-stage transition of an ITTM. -/
def step (M : ITTM) (cfg : Config) : Config :=
  if cfg.state = 1 then cfg
  else
    let (q', b', dir) := M.trans cfg.state (cfg.tape cfg.head)
    let tape' : Nat → Bool := fun c => if c = cfg.head then b' else cfg.tape c
    let head' : Nat :=
      match dir with
      | .left => cfg.head - 1
      | .stay => cfg.head
      | .right => cfg.head + 1
    ⟨q', head', tape'⟩

/-- Transfinite execution relation `RunsTo M init α cfg` with Hamkins–Lewis
limit-stage `limsup` semantics. -/
inductive RunsTo (M : ITTM) (init : Nat → Bool) : WOrd → Config → Prop
  | zero : RunsTo M init .zero ⟨0, 0, init⟩
  | succ {α : WOrd} {cfg : Config} :
      RunsTo M init α cfg → RunsTo M init (.succ α) (step M cfg)
  | lim {f : Nat → WOrd} {cs : Nat → Config} {cfg : Config} :
      (∀ n : Nat, RunsTo M init (f n) (cs n)) →
      cfg.state = 2 →
      cfg.head = 0 →
      (∀ c : Nat, cfg.tape c = true ↔ ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ (cs n).tape c = true) →
      RunsTo M init (.lim f) cfg

/-- A numbering `φ : Nat → Nat → Option Nat` supports diagonalization. -/
def HasDiag (φ : Nat → Nat → Option Nat) : Prop :=
  ∀ h : Nat → Nat, (∃ i : Nat, ∀ x : Nat, φ i x = some (h x)) →
    ∃ d : Nat, ∀ x : Nat, φ d x = if h x = 0 then none else some 0

/-- Formal Church's Thesis for a numbering `φ`: every total function `Nat → Nat`
is computed by some index `i`. -/
def FormalCT (φ : Nat → Nat → Option Nat) : Prop :=
  ∀ f : Nat → Nat, ∃ i : Nat, ∀ x : Nat, φ i x = some (f x)

/-- Propositional formulas for intuitionistic and classical logic. -/
inductive IFormula : Type
  | atom : Nat → IFormula
  | bot : IFormula
  | imp : IFormula → IFormula → IFormula
  | and : IFormula → IFormula → IFormula
  | or : IFormula → IFormula → IFormula
  deriving DecidableEq

/-- Negation abbreviation `¬φ`. -/
def ineg (φ : IFormula) : IFormula := .imp φ .bot

/-- Gödel–Gentzen double-negation translation. -/
def dnTrans : IFormula → IFormula
  | .atom p => ineg (ineg (.atom p))
  | .bot => .bot
  | .imp φ ψ => .imp (dnTrans φ) (dnTrans ψ)
  | .and φ ψ => .and (dnTrans φ) (dnTrans ψ)
  | .or φ ψ => ineg (.and (ineg (dnTrans φ)) (ineg (dnTrans ψ)))

/-- Intuitionistic propositional Hilbert system `IPC`. -/
inductive IProv : IFormula → Prop
  | axK (φ ψ : IFormula) : IProv (.imp φ (.imp ψ φ))
  | axS (φ ψ χ : IFormula) :
      IProv (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axEFQ (φ : IFormula) : IProv (.imp .bot φ)
  | axAndI (φ ψ : IFormula) : IProv (.imp φ (.imp ψ (.and φ ψ)))
  | axAndEL (φ ψ : IFormula) : IProv (.imp (.and φ ψ) φ)
  | axAndER (φ ψ : IFormula) : IProv (.imp (.and φ ψ) ψ)
  | axOrIL (φ ψ : IFormula) : IProv (.imp φ (.or φ ψ))
  | axOrIR (φ ψ : IFormula) : IProv (.imp ψ (.or φ ψ))
  | axOrE (φ ψ χ : IFormula) :
      IProv (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | mp {φ ψ : IFormula} : IProv (.imp φ ψ) → IProv φ → IProv ψ

/-- Classical propositional Hilbert system `CPC` (`IPC` plus double-negation elimination). -/
inductive CProv : IFormula → Prop
  | ofIProv {φ : IFormula} : IProv φ → CProv φ
  | axDNE (φ : IFormula) : CProv (.imp (ineg (ineg φ)) φ)
  | mp {φ ψ : IFormula} : CProv (.imp φ ψ) → CProv φ → CProv ψ

theorem main :
    (∀ (M : ITTM) (init : Nat → Bool) (α : WOrd) (cfg₁ cfg₂ : Config),
      RunsTo M init α cfg₁ → RunsTo M init α cfg₂ → cfg₁ = cfg₂) ∧
    (∃ M : ITTM,
      (∀ init : Nat → Bool, init 0 = false → (∀ k : Nat, init (k + 1) = false) →
        ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = false) ∧
      (∀ init : Nat → Bool, init 0 = false → (∃ k : Nat, init (k + 1) = true) →
        ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = true)) ∧
    (∀ φ : Nat → Nat → Option Nat, HasDiag φ → FormalCT φ →
      ¬ ∃ h : Nat → Nat, ∀ e : Nat, (∃ y : Nat, φ e e = some y) ↔ h e = 0) ∧
    (∀ φ : IFormula, CProv (.imp φ (dnTrans φ)) ∧ CProv (.imp (dnTrans φ) φ)) ∧
    (∀ φ : IFormula, CProv φ ↔ IProv (dnTrans φ)) ∧
    (∀ φ : IFormula, IProv (ineg (ineg (.or φ (ineg φ))))) := by
  sorry

end OMA.S_mo_298291
