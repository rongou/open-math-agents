import Mathlib.Logic.Basic

/-!
# MathOverflow 265546: Recursion-Theoretic Characterization of Time Complexity Classes

We formalize Cobham's recursion-theoretic algebra (`Cobham`) of bounded recursion on binary
notation together with an explicit fixed-degree stratification (`lenDeg`, `timeDeg`) and
bit-level operational time measure (`cobhamTime`) characterizing polynomial-time and
fixed-degree time-bounded classes `DTIME(O(n^k))`:

1. **Binary Length & Smash Arithmetic**: exact binary-length identities for `bitLen` and
   Cobham's smash operation `smash x y := 2 ^ (bitLen x * bitLen y)` (`n < 2 ^ bitLen n`,
   monotonicity, `bitLen (2 * n + 1) = bitLen n + 1`, `bitLen (smash x y) = bitLen x * bitLen y + 1`).
2. **Fixed-Degree Polynomial Length & Time Bounds**: every `f : Cobham k` obeys both an
   explicit syntactic degree output-length bound `bitLen (evalCobham f v) ≤ C * (maxBitLen v + 1) ^ (lenDeg f)`
   and an explicit fixed-degree bit-operation time bound
   `cobhamTime f v ≤ C * (maxBitLen v + 1) ^ (timeDeg f)`.
3. **Strict Fixed-Degree Hierarchy**: for every degree `d : Nat`, there exists a unary
   Cobham function `P_d : Cobham 1` with `lenDeg P_d = d + 1` whose output length strictly
   dominates every `f : Cobham 1` of degree `lenDeg f ≤ d` on some input.
4. **Strict Separation from Exponential Time**: `fun n => 2 ^ n` is not realizable by any
   `f : Cobham 1`.
-/

namespace OMA.S_mo_265546

/-- Binary length of a natural number: `bitLen 0 = 0`, `bitLen (n + 1) = bitLen ((n + 1) / 2) + 1`. -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
termination_by n => n

/-- Cobham's smash operation `x # y = 2 ^ (|x| * |y|)`. -/
def smashHF (x y : Nat) : Nat := 2 ^ (bitLen x * bitLen y)

/-- Maximum of a finite tuple of natural numbers. -/
def maxNatTuple : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, v =>
      Nat.max (maxNatTuple (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (v ⟨k, Nat.lt_succ_self k⟩)

/-- Sum of a finite tuple of natural numbers. -/
def sumNatTuple : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, v =>
      sumNatTuple (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
        v ⟨k, Nat.lt_succ_self k⟩

/-- Maximum binary length across a finite input tuple. -/
def maxBitLen {k : Nat} (v : Fin k → Nat) : Nat :=
  maxNatTuple (fun i => bitLen (v i))

/-- Cobham's function algebra on `Nat` (binary successors, projections, smash, composition,
and bounded recursion on notation). -/
inductive Cobham : Nat → Type where
  | zero : Cobham 0
  | s0 : Cobham 1
  | s1 : Cobham 1
  | proj {k : Nat} (i : Fin k) : Cobham k
  | smash {k : Nat} (a b : Cobham k) : Cobham k
  | comp {k m : Nat} (g : Cobham m) (hs : Fin m → Cobham k) : Cobham k
  | brn {k : Nat} (base : Cobham k) (step0 step1 : Cobham (k + 2))
      (bound : Cobham (k + 1)) : Cobham (k + 1)

/-- Bounded recursion on binary notation evaluator. -/
def evalBrnRec {k : Nat} (base : (Fin k → Nat) → Nat)
    (step0 step1 : (Fin (k + 2) → Nat) → Nat)
    (bound : (Fin (k + 1) → Nat) → Nat)
    (u : Fin k → Nat) : Nat → Nat
  | 0 => base u
  | y + 1 =>
      let prev := evalBrnRec base step0 step1 bound u ((y + 1) / 2)
      let stepArg : Fin (k + 2) → Nat := fun i =>
        if h : i.1 < k then u ⟨i.1, h⟩
        else if i.1 = k then y + 1
        else prev
      let bdArg : Fin (k + 1) → Nat := fun i =>
        if h : i.1 < k then u ⟨i.1, h⟩
        else y + 1
      let raw := if (y + 1) % 2 = 0 then step0 stepArg else step1 stepArg
      Nat.min raw (bound bdArg)
termination_by y => y

/-- Standard semantic evaluator for Cobham function codes. -/
def evalCobham : {k : Nat} → Cobham k → (Fin k → Nat) → Nat
  | _, Cobham.zero, _ => 0
  | _, Cobham.s0, v => 2 * v ⟨0, by decide⟩
  | _, Cobham.s1, v => 2 * v ⟨0, by decide⟩ + 1
  | _, Cobham.proj i, v => v i
  | _, Cobham.smash a b, v => smashHF (evalCobham a v) (evalCobham b v)
  | _, Cobham.comp g hs, v => evalCobham g (fun j => evalCobham (hs j) v)
  | k + 1, Cobham.brn base step0 step1 bound, v =>
      evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1) (evalCobham bound)
        (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (v ⟨k, Nat.lt_succ_self k⟩)

/-- Bit-level operational time counter for bounded recursion on binary notation. -/
def evalBrnTime {k : Nat} (base : (Fin k → Nat) → Nat)
    (step0 step1 : (Fin (k + 2) → Nat) → Nat)
    (bound : (Fin (k + 1) → Nat) → Nat)
    (tBase : (Fin k → Nat) → Nat)
    (tStep0 tStep1 : (Fin (k + 2) → Nat) → Nat)
    (tBound : (Fin (k + 1) → Nat) → Nat)
    (u : Fin k → Nat) : Nat → Nat
  | 0 => tBase u
  | y + 1 =>
      let prev := evalBrnRec base step0 step1 bound u ((y + 1) / 2)
      let stepArg : Fin (k + 2) → Nat := fun i =>
        if h : i.1 < k then u ⟨i.1, h⟩
        else if i.1 = k then y + 1
        else prev
      let bdArg : Fin (k + 1) → Nat := fun i =>
        if h : i.1 < k then u ⟨i.1, h⟩
        else y + 1
      evalBrnTime base step0 step1 bound tBase tStep0 tStep1 tBound u ((y + 1) / 2) +
        (if (y + 1) % 2 = 0 then tStep0 stepArg else tStep1 stepArg) +
        tBound bdArg + bitLen (bound bdArg) + 1
termination_by y => y

/-- Bit-level operational evaluation time of a Cobham function code. -/
def cobhamTime : {k : Nat} → Cobham k → (Fin k → Nat) → Nat
  | _, Cobham.zero, _ => 1
  | _, Cobham.s0, v => bitLen (v ⟨0, by decide⟩) + 1
  | _, Cobham.s1, v => bitLen (v ⟨0, by decide⟩) + 1
  | _, Cobham.proj i, v => bitLen (v i) + 1
  | _, Cobham.smash a b, v =>
      cobhamTime a v + cobhamTime b v +
        (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1)
  | _, Cobham.comp g hs, v =>
      sumNatTuple (fun j => cobhamTime (hs j) v) +
        cobhamTime g (fun j => evalCobham (hs j) v)
  | k + 1, Cobham.brn base step0 step1 bound, v =>
      evalBrnTime (evalCobham base) (evalCobham step0) (evalCobham step1) (evalCobham bound)
        (cobhamTime base) (cobhamTime step0) (cobhamTime step1) (cobhamTime bound)
        (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (v ⟨k, Nat.lt_succ_self k⟩)

/-- Syntactic output-length polynomial degree of a Cobham function code. -/
def lenDeg : {k : Nat} → Cobham k → Nat
  | _, Cobham.zero => 0
  | _, Cobham.s0 => 1
  | _, Cobham.s1 => 1
  | _, Cobham.proj _ => 1
  | _, Cobham.smash a b => lenDeg a + lenDeg b
  | _, Cobham.comp g hs => lenDeg g * maxNatTuple (fun j => lenDeg (hs j))
  | _, Cobham.brn base _ _ bound => Nat.max (lenDeg base) (lenDeg bound)

/-- Syntactic bit-operation time polynomial degree of a Cobham function code. -/
def timeDeg : {k : Nat} → Cobham k → Nat
  | _, Cobham.zero => 0
  | _, Cobham.s0 => 1
  | _, Cobham.s1 => 1
  | _, Cobham.proj _ => 1
  | _, Cobham.smash a b =>
      Nat.max (Nat.max (timeDeg a) (timeDeg b)) (lenDeg a + lenDeg b)
  | _, Cobham.comp g hs =>
      Nat.max (maxNatTuple (fun j => timeDeg (hs j)))
        (timeDeg g * maxNatTuple (fun j => lenDeg (hs j)))
  | _, Cobham.brn base step0 step1 bound =>
      let dOut := Nat.max 1 (Nat.max (lenDeg base) (lenDeg bound))
      let dStep := Nat.max (timeDeg step0) (timeDeg step1)
      Nat.max (timeDeg base)
        (Nat.max (timeDeg bound) (Nat.max (lenDeg bound) (dOut * dStep)) + 1)

theorem main :
    -- (1) Binary length & smash arithmetic
    ((∀ n : Nat, n < 2 ^ bitLen n) ∧
      (∀ m n : Nat, m ≤ n → bitLen m ≤ bitLen n) ∧
      (∀ n : Nat, bitLen (2 * n + 1) = bitLen n + 1) ∧
      (∀ x y : Nat, bitLen (smashHF x y) = bitLen x * bitLen y + 1)) ∧
    -- (2) Fixed-degree polynomial length & bit-operation time bounds for every Cobham code
    (∀ (k : Nat) (f : Cobham k), ∃ C : Nat, ∀ v : Fin k → Nat,
      bitLen (evalCobham f v) ≤ C * (maxBitLen v + 1) ^ lenDeg f ∧
      cobhamTime f v ≤ C * (maxBitLen v + 1) ^ timeDeg f) ∧
    -- (3) Strict infinite fixed-degree hierarchy
    (∀ d : Nat, ∃ P : Cobham 1, lenDeg P = d + 1 ∧
      ∀ f : Cobham 1, lenDeg f ≤ d →
        ∃ x : Nat, bitLen (evalCobham f (fun _ => x)) < bitLen (evalCobham P (fun _ => x))) ∧
    -- (4) Strict separation from exponential time
    (¬ ∃ f : Cobham 1, ∀ n : Nat, evalCobham f (fun _ => n) = 2 ^ n) := by
  sorry

end OMA.S_mo_265546
