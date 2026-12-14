import Mathlib.Logic.Equiv.Defs

/-!
# MO-474196: Computational Type Systems for EFA vs. System T (PA)

Formalizes the computational correspondence between:
1. Elementary Function Arithmetic (EFA) via a first-order elementary term calculus
   `ElemTerm` equipped with `zero`, `succ`, `add`, `mul`, `pow2`, and bounded
   primitive recursion `bRec` (with no higher-type recursion): every `ElemTerm` is
   provably bounded by a finite exponential tower `tower k (n + c)`.
2. Gödel's System T (`Ty`, `TTerm`) with full higher-type primitive recursion `natRec`:
   every `ElemTerm` embeds into `TTerm (.nat ⇒ .nat)` preserving denotation, while
   higher-type recursion defines Ackermann's function `ack`, which strictly dominates
   every finite exponential tower.
3. Positive and negative separation witnesses:
   - Positive: `elemDoubleExp` (`2 ^ (2 ^ n)`) is definable in `ElemTerm` and embeds
     into `TTerm`.
   - Negative: `ack` is definable in `TTerm` and is not representable by any `ElemTerm`.
-/

namespace OMA.S_mo_474196

/-- Simple types of Gödel's System T. -/
inductive Ty : Type where
  | nat : Ty
  | arr : Ty → Ty → Ty

/-- Semantic interpretation of System T types. -/
abbrev denoteTy : Ty → Type
  | .nat => Nat
  | .arr α β => denoteTy α → denoteTy β

/-- Combinatory Gödel System T terms with higher-type primitive recursion `natRec`. -/
inductive TTerm : Ty → Type where
  | kComb {α β : Ty} : TTerm (Ty.arr α (Ty.arr β α))
  | sComb {α β γ : Ty} :
      TTerm (Ty.arr (Ty.arr α (Ty.arr β γ)) (Ty.arr (Ty.arr α β) (Ty.arr α γ)))
  | app {α β : Ty} : TTerm (Ty.arr α β) → TTerm α → TTerm β
  | zero : TTerm Ty.nat
  | succ : TTerm (Ty.arr Ty.nat Ty.nat)
  | natRec {α : Ty} : TTerm (Ty.arr α (Ty.arr (Ty.arr Ty.nat (Ty.arr α α)) (Ty.arr Ty.nat α)))

/-- Standard denotational semantics of System T terms. -/
def denoteT {τ : Ty} : TTerm τ → denoteTy τ
  | .kComb => fun x _ => x
  | .sComb => fun f g x => f x (g x)
  | .app f a => denoteT f (denoteT a)
  | .zero => (0 : Nat)
  | .succ => Nat.succ
  | .natRec => fun z s n => Nat.rec z (fun m acc => s m acc) n

/-- First-order elementary term language for EFA (unary variable `var0` plus bounded recursion). -/
inductive ElemTerm : Type where
  | var0 : ElemTerm
  | zero : ElemTerm
  | succ : ElemTerm → ElemTerm
  | add : ElemTerm → ElemTerm → ElemTerm
  | mul : ElemTerm → ElemTerm → ElemTerm
  | pow2 : ElemTerm → ElemTerm
  | bRec : ElemTerm → ElemTerm → ElemTerm → ElemTerm → ElemTerm

/-- Bounded primitive recursion on `Nat`, clamped by `bound` at every step. -/
def boundedRec (base : Nat) (step : Nat → Nat → Nat) (bound : Nat) : Nat → Nat
  | 0 => min base bound
  | n + 1 => min (step n (boundedRec base step bound n)) bound

/-- Denotation of a unary `ElemTerm` on `x : Nat`. -/
def evalElem : ElemTerm → Nat → Nat
  | .var0, x => x
  | .zero, _ => 0
  | .succ t, x => evalElem t x + 1
  | .add t₁ t₂, x => evalElem t₁ x + evalElem t₂ x
  | .mul t₁ t₂, x => evalElem t₁ x * evalElem t₂ x
  | .pow2 t, x => 2 ^ evalElem t x
  | .bRec base step bound n, x =>
      boundedRec (evalElem base x) (fun _ acc => evalElem step acc) (evalElem bound x) (evalElem n x)

/-- Iterated base-2 exponential tower `tower k x`. -/
def tower : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => 2 ^ tower k x

/-- Standard two-argument Ackermann function. -/
def ack : Nat → Nat → Nat
  | 0, y => y + 1
  | x + 1, 0 => ack x 1
  | x + 1, y + 1 => ack x (ack (x + 1) y)

/-- Explicit elementary witness `2 ^ (2 ^ x)`. -/
def elemDoubleExp : ElemTerm :=
  ElemTerm.pow2 (ElemTerm.pow2 ElemTerm.var0)

/-- General EFA tower bound, System T embedding, and Ackermann separation. -/
def part1_efa_vs_systemT : Prop :=
  (∀ t : ElemTerm, ∃ k c : Nat, ∀ x : Nat, evalElem t x ≤ tower k (x + c)) ∧
  (∀ t : ElemTerm, ∃ u : TTerm (Ty.arr Ty.nat Ty.nat), ∀ x : Nat, denoteT u x = evalElem t x) ∧
  (∃ u : TTerm (Ty.arr Ty.nat Ty.nat), ∀ x : Nat, denoteT u x = ack x x) ∧
  (∀ k c : Nat, ∃ n : Nat, tower k (n + c) < ack n n)

/-- Positive (`elemDoubleExp`) and negative (non-elementary `ack`) witnesses. -/
def part2_witnesses : Prop :=
  (∃ u : TTerm (Ty.arr Ty.nat Ty.nat), ∀ x : Nat, denoteT u x = evalElem elemDoubleExp x ∧
    evalElem elemDoubleExp x = 2 ^ (2 ^ x)) ∧
  (¬ ∃ t : ElemTerm, ∀ x : Nat, evalElem t x = ack x x)

theorem main : part1_efa_vs_systemT ∧ part2_witnesses := by
  sorry

end OMA.S_mo_474196
