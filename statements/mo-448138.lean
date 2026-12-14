import Mathlib.Computability.PartrecCode

/-!
# Higher-Order Oracle Computation of Reals (mo-448138)

Formalizes order-α oracle Turing machines (via computable ordinal notations
`OrdNot` and transfinite Turing jumps `transJump`), fast Cauchy reals
`FastReal`, and oracle-computable reals `OracleComputableReal`, establishing:
1. Strict hierarchy: for every valid notation `a`, there is a real computable
   with oracle `transJump (.succ a)` that is not computable with oracle
   `transJump a`.
2. Uncountability / diagonalization: there exists a real `r : FastReal` that is
   not `transJump a`-computable for any valid computable ordinal notation `a`.
3. Well-ordering: any collection of reals (modulo `RealEq`) each computable
   from some valid `transJump a` injects into `ℕ` (and hence is well-ordered).
-/

namespace OMA.S_mo_448138

open Nat.Partrec

/-- Bitmask validity of a finite oracle certificate `t = Nat.pair pos neg`
against an oracle `O : Set ℕ`. -/
def OracleValid (O : Set ℕ) (t : ℕ) : Prop :=
  (∀ q : ℕ, t.unpair.1.testBit q = true → q ∈ O) ∧
  (∀ q : ℕ, t.unpair.2.testBit q = true → q ∉ O)

/-- A total function `f : ℕ → ℕ` is computable relative to oracle `O` if some
partial recursive code computes `f x` from `Nat.pair x t` for a valid
oracle certificate `t`. -/
def ComputableIn (O : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ c : Code,
    (∀ x : ℕ, ∃ t : ℕ, OracleValid O t ∧ c.eval (Nat.pair x t) = Part.some (f x)) ∧
    (∀ x t v : ℕ, OracleValid O t → c.eval (Nat.pair x t) = Part.some v → v = f x)

/-- The Turing jump `O'` of an oracle `O : Set ℕ`. -/
def turingJump (O : Set ℕ) : Set ℕ :=
  {p : ℕ | ∃ t : ℕ, OracleValid O t ∧
    ((Code.ofNatCode p.unpair.1).eval (Nat.pair p.unpair.2 t)).Dom}

/-- Kleene-style computable ordinal notation trees. -/
inductive OrdNot : Type
  | zero : OrdNot
  | succ : OrdNot → OrdNot
  | lim : ℕ → (ℕ → OrdNot) → OrdNot

/-- Canonical natural-number code of an ordinal notation. -/
def OrdNot.code : OrdNot → ℕ
  | .zero => 0
  | .succ a => Nat.pair 1 a.code
  | .lim e _ => Nat.pair 2 e

/-- Validity of a computable ordinal notation. -/
def OrdNot.Valid : OrdNot → Prop
  | .zero => True
  | .succ a => a.Valid
  | .lim e f => ∀ n : ℕ, (Code.ofNatCode e).eval n = Part.some (f n).code ∧ (f n).Valid

/-- Transfinite Turing jump along an ordinal notation. -/
def transJump : OrdNot → Set ℕ
  | .zero => ∅
  | .succ a => turingJump (transJump a)
  | .lim _ f => {p : ℕ | p.unpair.2 ∈ transJump (f p.unpair.1)}

/-- Encoding of `ℤ` into `ℕ` (`0 ↦ 0`, `k > 0 ↦ 2k`, `-k < 0 ↦ 2k - 1`). -/
def encodeInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Fast Cauchy real represented by dyadic approximations `seq n / 2^n`. -/
structure FastReal where
  seq : ℕ → ℤ
  cauchy : ∀ n : ℕ, Int.natAbs (2 * seq n - seq (n + 1)) ≤ 1

/-- Equivalence of fast Cauchy reals (`|r₁ n - r₂ n| ≤ 2` at every precision). -/
def RealEq (r₁ r₂ : FastReal) : Prop :=
  ∀ n : ℕ, Int.natAbs (r₁.seq n - r₂.seq n) ≤ 2

/-- A fast Cauchy real `r` is computable with oracle `O` if an `O`-computable
sequence `f : ℕ → ℤ` approximates `r` infinitely well (`Int.natAbs (f n - r.seq n) ≤ 2`). -/
def OracleComputableReal (O : Set ℕ) (r : FastReal) : Prop :=
  ∃ f : ℕ → ℤ, ComputableIn O (fun n => encodeInt (f n)) ∧
    ∀ n : ℕ, Int.natAbs (f n - r.seq n) ≤ 2

theorem main :
    (∀ a : OrdNot, ∃ r : FastReal,
      OracleComputableReal (transJump (.succ a)) r ∧
      ¬ OracleComputableReal (transJump a) r) ∧
    (∃ r : FastReal, ∀ a : OrdNot, a.Valid →
      ¬ OracleComputableReal (transJump a) r) ∧
    (∀ S : Set FastReal,
      (∀ r ∈ S, ∃ a : OrdNot, a.Valid ∧ OracleComputableReal (transJump a) r) →
      ∃ ι : FastReal → ℕ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ι r₁ = ι r₂ → RealEq r₁ r₂) := by
  sorry

end OMA.S_mo_448138
