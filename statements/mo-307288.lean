import Mathlib.Data.Nat.Basic

/-!
# Time Functions of Non-Deterministic Turing Machines (mo-307288)

Formalizes non-deterministic Turing machines (`NTM`), their accepting
computations `AcceptsIn`, minimal accepting times `MinAcceptTime`, the time
function relation `TimeFnRel M n y` (`T_M(n) = y`), and the computable
monotone lower-approximation `approxTimeFn M k n`.

Proves:
1. Existence, uniqueness, and monotonicity of `T_M(n)`.
2. Exact limit-from-below characterization: `approxTimeFn M k n` is computable
   and monotone in `(k, n)`, and `TimeFnRel M n y ↔ ∃ K, ∀ k ≥ K, approxTimeFn M k n = y`.
3. Bounded-time computability & exponential branching bound:
   if all minimal accepting times for `|u| ≤ n` are `≤ B`, then
   `TimeFnRel M n (approxTimeFn M B n)`; and if branching is `≤ b`, then
   `(reach M u t).length ≤ b ^ t`.
4. Realizability: for every `c : Nat`, there is a deterministic-step `NTM` `M`
   with `∀ n, TimeFnRel M n (n + c + 1)`.
-/

namespace OMA.S_mo_307288

/-- Tape head movement direction. -/
inductive Dir : Type
  | left : Dir
  | right : Dir
  deriving DecidableEq

/-- A non-deterministic Turing machine over binary input words (`Bool`)
and tape alphabet `Option Bool` (`none` = blank). -/
structure NTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  trans : Fin numStates → Option Bool → List (Fin numStates × Option Bool × Dir)

/-- Tape configuration of an `NTM`. -/
structure Cfg (numStates : Nat) where
  state : Fin numStates
  left : List (Option Bool)
  head : Option Bool
  right : List (Option Bool)
  deriving DecidableEq

/-- Initial configuration on input word `u : List Bool`. -/
def initCfg (M : NTM) (u : List Bool) : Cfg M.numStates :=
  match u with
  | [] => ⟨M.start, [], none, []⟩
  | b :: bs => ⟨M.start, [], some b, bs.map some⟩

/-- Single non-deterministic transition step from a configuration. -/
def stepCfg (M : NTM) (c : Cfg M.numStates) : List (Cfg M.numStates) :=
  (M.trans c.state c.head).map fun (q', sym', dir) =>
    match dir with
    | .left =>
      match c.left with
      | [] => ⟨q', [], none, sym' :: c.right⟩
      | l :: ls => ⟨q', ls, l, sym' :: c.right⟩
    | .right =>
      match c.right with
      | [] => ⟨q', sym' :: c.left, none, []⟩
      | r :: rs => ⟨q', sym' :: c.left, r, rs⟩

/-- List of configurations reachable in exactly `t` steps from `initCfg M u`. -/
def reach (M : NTM) (u : List Bool) : Nat → List (Cfg M.numStates)
  | 0 => [initCfg M u]
  | t + 1 => (reach M u t).flatMap (stepCfg M)

/-- Computable predicate: `M` has an accepting computation on `u` of length `t`. -/
def AcceptsIn (M : NTM) (u : List Bool) (t : Nat) : Bool :=
  (reach M u t).any fun c => decide (c.state = M.accept)

/-- Language recognized by `M`. -/
def Accepts (M : NTM) (u : List Bool) : Prop :=
  ∃ t : Nat, AcceptsIn M u t = true

/-- `t` is the minimal accepting computation time `T_M(u)` of `M` on `u`. -/
def MinAcceptTime (M : NTM) (u : List Bool) (t : Nat) : Prop :=
  AcceptsIn M u t = true ∧ ∀ s : Nat, s < t → AcceptsIn M u s = false

/-- All binary words of length `≤ n`. -/
def allWordsUpTo : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allWordsUpTo n
    prev ++ prev.flatMap fun w => [false :: w, true :: w]

/-- Smallest `t ≤ k` such that `AcceptsIn M u t = true`, if any. -/
def firstAcceptBelow (M : NTM) (u : List Bool) (k : Nat) : Option Nat :=
  (List.range (k + 1)).find? fun t => AcceptsIn M u t

/-- Computable lower approximation `T_{M, k}(n)` of `T_M(n)` using time bound `k`. -/
def approxTimeFn (M : NTM) (k n : Nat) : Nat :=
  (allWordsUpTo n).foldl
    (fun acc u =>
      match firstAcceptBelow M u k with
      | none => acc
      | some t => max acc t)
    0

/-- `TimeFnRel M n y` asserts that `T_M(n) = y`, where `T_M(n)` is the maximum
of `T_M(u)` over all accepted words `u` of length `≤ n` (or `0` if none). -/
def TimeFnRel (M : NTM) (n y : Nat) : Prop :=
  ((y = 0 ∧ ∀ u : List Bool, u.length ≤ n → ¬ Accepts M u) ∨
    (∃ u : List Bool, u.length ≤ n ∧ MinAcceptTime M u y)) ∧
  (∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t → t ≤ y)

theorem main :
    (∀ M : NTM, ∀ n : Nat, ∃ y : Nat, TimeFnRel M n y) ∧
    (∀ M : NTM, ∀ n y₁ y₂ : Nat, TimeFnRel M n y₁ → TimeFnRel M n y₂ → y₁ = y₂) ∧
    (∀ M : NTM, ∀ m n y₁ y₂ : Nat, m ≤ n → TimeFnRel M m y₁ → TimeFnRel M n y₂ → y₁ ≤ y₂) ∧
    (∀ M : NTM, ∀ k₁ k₂ n₁ n₂ : Nat,
      k₁ ≤ k₂ → n₁ ≤ n₂ → approxTimeFn M k₁ n₁ ≤ approxTimeFn M k₂ n₂) ∧
    (∀ M : NTM, ∀ n y : Nat,
      TimeFnRel M n y ↔ ∃ K : Nat, ∀ k : Nat, K ≤ k → approxTimeFn M k n = y) ∧
    (∀ M : NTM, ∀ n B : Nat,
      (∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t → t ≤ B) →
      TimeFnRel M n (approxTimeFn M B n)) ∧
    (∀ M : NTM, ∀ b : Nat,
      (∀ q : Fin M.numStates, ∀ s : Option Bool, (M.trans q s).length ≤ b) →
      ∀ u : List Bool, ∀ t : Nat, (reach M u t).length ≤ b ^ t) ∧
    (∀ c : Nat, ∃ M : NTM, ∀ n : Nat, TimeFnRel M n (n + c + 1)) := by
  sorry

end OMA.S_mo_307288
