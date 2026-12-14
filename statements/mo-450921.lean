import Mathlib.Computability.PartrecCode

namespace OMA.S_mo_450921

/-- Finite oracle certificate: `t.unpair.1` encodes a bitmask of positive queries
and `t.unpair.2` encodes a bitmask of negative queries, all consistent with `O`. -/
def OracleValid (O : Set ℕ) (t : ℕ) : Prop :=
  (∀ q : ℕ, t.unpair.1.testBit q = true → q ∈ O) ∧
  (∀ q : ℕ, t.unpair.2.testBit q = true → q ∉ O)

/-- A set `B : Set ℕ` is recursively enumerable in oracle `O` (`Σ^{0, O}_1`)
if there is a partial recursive code `c` that halts on `Nat.pair x t` for some
`O`-valid finite oracle certificate `t` if and only if `x ∈ B`. -/
def REIn (O : Set ℕ) (B : Set ℕ) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ x : ℕ,
    x ∈ B ↔ ∃ t : ℕ, OracleValid O t ∧ (c.eval (Nat.pair x t)).Dom

/-- A set `B : Set ℕ` is computable (`Δ^0_1`) if there is a total partial
recursive code returning `0` on `B` and `1` outside `B`. -/
def ComputableSet (B : Set ℕ) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ x : ℕ,
    (x ∈ B → 0 ∈ c.eval x) ∧ (x ∉ B → 1 ∈ c.eval x)

/-- Finite arithmetical hierarchy `Σ^0_n`. -/
def Sigma0Fin : ℕ → Set ℕ → Prop
  | 0, B => ComputableSet B
  | n + 1, B => ∃ A : Set ℕ, Sigma0Fin n Aᶜ ∧ ∀ x : ℕ, x ∈ B ↔ ∃ y : ℕ, Nat.pair x y ∈ A

/-- Turing jump of an oracle `O`: pairs `⟨e, x⟩` such that code `e` halts on `x`
using some `O`-valid finite oracle certificate. -/
def turingJump (O : Set ℕ) : Set ℕ :=
  {p : ℕ | ∃ t : ℕ, OracleValid O t ∧
    ((Nat.Partrec.Code.ofNatCode p.unpair.1).eval (Nat.pair p.unpair.2 t)).Dom}

/-- Finitely iterated Turing jump `∅^{(n)}`. -/
def iterJump : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => turingJump (iterJump n)

/-- Kleene-style ordinal notation trees for computable ordinals `< ω_1^{CK}`. -/
inductive OrdNot : Type
  | zero : OrdNot
  | succ : OrdNot → OrdNot
  | lim : ℕ → (ℕ → OrdNot) → OrdNot

/-- Canonical natural-number encoding of an ordinal notation. -/
def OrdNot.code : OrdNot → ℕ
  | .zero => 0
  | .succ a => Nat.pair 1 a.code
  | .lim e _ => Nat.pair 2 e

/-- Validity of an ordinal notation: every limit node is given by a total
computable sequence of codes of valid ordinal notations. -/
def OrdNot.Valid : OrdNot → Prop
  | .zero => True
  | .succ a => a.Valid
  | .lim e f => ∀ n : ℕ,
      (Nat.Partrec.Code.ofNatCode e).eval n = Part.some (f n).code ∧ (f n).Valid

/-- Embedding of finite ordinals `n : ℕ` into `OrdNot`. -/
def OrdNot.ofNat : ℕ → OrdNot
  | 0 => .zero
  | n + 1 => .succ (OrdNot.ofNat n)

/-- Transfinite Turing jump `∅^{(a)}` along an ordinal notation `a : OrdNot`. -/
def transJump : OrdNot → Set ℕ
  | .zero => ∅
  | .succ a => turingJump (transJump a)
  | .lim _ f => {p : ℕ | p.unpair.2 ∈ transJump (f p.unpair.1)}

/--
Formalization of Post's Theorem and its transfinite extension along computable
ordinal notations (`mo-450921`):

1. **Finite Post's Theorem**: For every `n : ℕ` and `B : Set ℕ`, `B` is in `Σ^0_{n+1}`
   if and only if `B` is recursively enumerable in `∅^{(n)}` (`REIn (iterJump n) B`).
2. **Transfinite Jump Completeness & Finite Compatibility**:
   - `transJump (OrdNot.ofNat n) = iterJump n` for all `n : ℕ`.
   - For every `a : OrdNot`, `turingJump (transJump a)` is `REIn (transJump a)`, and
     a set `B` is `REIn (transJump a)` if and only if `B` is `1`-reducible (via a
     computable function) to `transJump (.succ a)`.
   - There exist valid computable ordinal notations `ωNot` and `ωSqNot` representing
     `ω` and `ω^2` (with `ωSqNot` a limit of `ω · (n + 1)`).
3. **Strictness / Jump Diagonalization at All Levels**:
   For every `a : OrdNot`, `(transJump (.succ a))ᶜ` is `REIn (transJump (.succ a))`
   but not `REIn (transJump a)`. -/
theorem main :
    (∀ (n : ℕ) (B : Set ℕ), Sigma0Fin (n + 1) B ↔ REIn (iterJump n) B) ∧
    (∀ n : ℕ, transJump (OrdNot.ofNat n) = iterJump n) ∧
    (∀ a : OrdNot,
      REIn (transJump a) (turingJump (transJump a)) ∧
      (∀ B : Set ℕ, REIn (transJump a) B ↔
        ∃ f : ℕ → ℕ, Computable f ∧ ∀ x : ℕ, x ∈ B ↔ f x ∈ transJump (.succ a)) ∧
      REIn (transJump (.succ a)) (transJump (.succ a))ᶜ ∧
      ¬ REIn (transJump a) (transJump (.succ a))ᶜ) ∧
    (∃ ωNot ωSqNot : OrdNot,
      ωNot.Valid ∧ ωSqNot.Valid ∧
      (∃ e f, ωNot = OrdNot.lim e f ∧ ∀ n, f n = OrdNot.ofNat n) ∧
      (∃ e g, ωSqNot = OrdNot.lim e g)) := by
  sorry

end OMA.S_mo_450921
