import Mathlib.Init

namespace OMA.S_mo_90731

/-!
# Commutator Baker-Campbell-Hausdorff Formula (MO 90731)

Source: https://mathoverflow.net/questions/90731/commutator-baker-campbell-hausdorff-formula

In the ring of non-commutative formal power series Q<<X, Y>> over the rationals:
- The Baker-Campbell-Hausdorff product is X * Y := Phi(X, Y) = log(exp(X) exp(Y)).
- The group-theoretic commutator is [A, B]_* := (-A) * (-B) * A * B.
- For any positive composition e = (e_1, ..., e_r) of n = <e> = e_1 + ... + e_r,
  the repeated group-theoretic commutator is
    [X, Y]_e := [X, Y, ..., Y (e_1 times), X, ..., X (e_2 times), ...]_*
  with left-normed bracketing [A_1, ..., A_m]_* := [[A_1, ..., A_{m-1}]_*, A_m]_*.

The theorem asserts that there exists a family of rational coefficients t_e such that,
setting v_n(X, Y) = sum_{<e> = n} t_e [X, Y]_e, each v_n has order >= n + 1 in Q<<X, Y>>,
and the Lie bracket XY - YX expands as the formal infinite sum
  XY - YX = sum_{n >= 1} v_n(X, Y),
together with exact low-degree coefficients and non-degeneracy witnesses.
-/

/-- A word in the two non-commutative indeterminates X (false) and Y (true). -/
abbrev Word := List Bool

/-- Non-commutative formal power series Q<<X, Y>> represented by word coefficients. -/
abbrev FPS := Word → Rat

/-- Sum of a list of rational numbers. -/
def ratSum : List Rat → Rat
  | [] => 0
  | a :: l => a + ratSum l

/-- Factorial of a natural number. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- All ordered splits w = u ++ v of a word w. -/
def wordSplits : Word → List (Word × Word)
  | [] => [([], [])]
  | a :: w => ([], a :: w) :: (wordSplits w).map (fun p => (a :: p.1, p.2))

/-- Zero power series in Q<<X, Y>>. -/
def fpsZero : FPS := fun _ => 0

/-- Multiplicative identity 1 in Q<<X, Y>>. -/
def fpsOne : FPS := fun w => match w with | [] => 1 | _ :: _ => 0

/-- Addition in Q<<X, Y>>. -/
def fpsAdd (f g : FPS) : FPS := fun w => f w + g w

/-- Additive inverse in Q<<X, Y>>. -/
def fpsNeg (f : FPS) : FPS := fun w => -(f w)

/-- Subtraction in Q<<X, Y>>. -/
def fpsSub (f g : FPS) : FPS := fun w => f w - g w

/-- Scalar multiplication by Q in Q<<X, Y>>. -/
def fpsSmul (c : Rat) (f : FPS) : FPS := fun w => c * f w

/-- Non-commutative Cauchy product in Q<<X, Y>>. -/
def fpsMul (f g : FPS) : FPS := fun w =>
  ratSum ((wordSplits w).map (fun p => f p.1 * g p.2))

/-- Natural-number powers in Q<<X, Y>>. -/
def fpsPow (f : FPS) : Nat → FPS
  | 0 => fpsOne
  | n + 1 => fpsMul (fpsPow f n) f

/-- The indeterminate X. -/
def varX : FPS := fun w => if w == [false] then 1 else 0

/-- The indeterminate Y. -/
def varY : FPS := fun w => if w == [true] then 1 else 0

/-- The associative Lie bracket [f, g]_Lie = fg - gf in Q<<X, Y>>. -/
def lieBracket (f g : FPS) : FPS := fpsSub (fpsMul f g) (fpsMul g f)

/-- A power series has order >= k if all coefficients on words of length < k vanish. -/
def HasOrderGe (k : Nat) (f : FPS) : Prop :=
  ∀ w : Word, w.length < k → f w = 0

/-- Sum of a finite list of power series. -/
def fpsListSum : List FPS → FPS
  | [] => fpsZero
  | f :: fs => fpsAdd f (fpsListSum fs)

/-- Sum of a sequence of power series for indices k = 0, ..., N - 1. -/
def fpsFinSum (seq : Nat → FPS) : Nat → FPS
  | 0 => fpsZero
  | n + 1 => fpsAdd (fpsFinSum seq n) (seq n)

/-- Alternating sign (-1)^k as a rational number. -/
def negOnePow : Nat → Rat
  | 0 => 1
  | n + 1 => -(negOnePow n)

/-- Formal exponential exp(f) = sum_{k >= 0} f^k / k! for f with zero constant term. -/
def fpsExp (f : FPS) : FPS := fun w =>
  fpsFinSum (fun k => fpsSmul (1 / (natFact k : Rat)) (fpsPow f k)) (w.length + 1) w

/-- Formal logarithm log(1 + u) = sum_{k >= 1} ((-1)^(k-1) / k) u^k for u with zero constant term. -/
def fpsLog1p (u : FPS) : FPS := fun w =>
  fpsFinSum (fun k =>
    match k with
    | 0 => fpsZero
    | j + 1 => fpsSmul (negOnePow j / ((j + 1 : Nat) : Rat)) (fpsPow u (j + 1)))
    (w.length + 1) w

/-- Baker-Campbell-Hausdorff product A * B := Phi(A, B) = log(exp(A) exp(B)). -/
def bch (A B : FPS) : FPS :=
  fpsLog1p (fpsSub (fpsMul (fpsExp A) (fpsExp B)) fpsOne)

/-- Group-theoretic commutator [A, B]_* := (-A) * (-B) * A * B in the BCH group law. -/
def grpComm (A B : FPS) : FPS :=
  bch (bch (bch (fpsNeg A) (fpsNeg B)) A) B

/-- Left-normed iteration of the group-theoretic commutator with a fixed right argument z. -/
def iterGrpComm (init z : FPS) : Nat → FPS
  | 0 => init
  | k + 1 => grpComm (iterGrpComm init z k) z

/-- Auxiliary recursion for [X, Y]_e alternating between Y (even step) and X (odd step). -/
def repeatedCommAux (acc : FPS) (useY : Bool) : List Nat → FPS
  | [] => acc
  | k :: rest =>
    let z := if useY then varY else varX
    repeatedCommAux (iterGrpComm acc z k) (!useY) rest

/-- Repeated group-theoretic commutator [X, Y]_e = [X, Y,...,Y (e_1), X,...,X (e_2), ...]_*. -/
def repeatedComm (e : List Nat) : FPS :=
  repeatedCommAux varX true e

/-- Weight <e> = e_1 + ... + e_r of a multi-index e. -/
def compWeight : List Nat → Nat
  | [] => 0
  | k :: rest => k + compWeight rest

/-- All boolean lists of a given length n. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (allBoolLists n).map (fun l => false :: l) ++
    (allBoolLists n).map (fun l => true :: l)

/-- Run-length encoding of a sequence of alternating Y (true) and X (false) letters. -/
def runLengthStep (cur : Bool) (count : Nat) : List Bool → List Nat
  | [] => [count]
  | b :: rest =>
    if b == cur then runLengthStep cur (count + 1) rest
    else count :: runLengthStep b 1 rest

/-- Bijection from boolean lists of length n to positive compositions of weight n + 1. -/
def bitsToComp (bs : List Bool) : List Nat :=
  runLengthStep true 1 bs

/-- Enumeration of all positive compositions e = (e_1, ..., e_r) with <e> = n. -/
def posComps : Nat → List (List Nat)
  | 0 => []
  | n + 1 => (allBoolLists n).map bitsToComp

/-- The n-th commutator sum v_n(X, Y) = sum_{<e> = n} t_e [X, Y]_e. -/
def vTerm (t : List Nat → Rat) (n : Nat) : FPS :=
  fpsListSum ((posComps n).map (fun e => fpsSmul (t e) (repeatedComm e)))

/-- Formal infinite sum sum_{n >= 0} seq(n) in Q<<X, Y>> for sequences with order >= n + 1. -/
def formalSum (seq : Nat → FPS) : FPS := fun w =>
  fpsFinSum seq (w.length + 1) w

/-- Main theorem (MO 90731): Commutator Baker-Campbell-Hausdorff inversion formula.
There exist rational numbers t_e such that:
1. Every positive composition e in posComps n has weight <e> = n and all entries >= 1,
   and every [X, Y]_e has order >= n + 1, so v_n(X, Y) has order >= n + 1.
2. In Q<<X, Y>>, XY - YX = sum_{n >= 0} v_n(X, Y) (with v_0 = 0).
3. The leading coefficients are t_(1) = 1, t_(2) = -1/2, t_(1,1) = -1/2.
4. Non-degeneracy: XY - YX != [X, Y]_* and Phi(X, Y) != X + Y. -/
theorem main :
    ∃ t : List Nat → Rat,
      (∀ n : Nat, (posComps n).Nodup ∧
        (∀ e : List Nat, e ∈ posComps n ↔ (e ≠ [] ∧ compWeight e = n ∧ ∀ k ∈ e, 1 ≤ k)) ∧
        (∀ e ∈ posComps n, HasOrderGe (n + 1) (repeatedComm e))) ∧
      (∀ n : Nat, HasOrderGe (n + 1) (vTerm t n)) ∧
      lieBracket varX varY = formalSum (vTerm t) ∧
      t [1] = 1 ∧
      t [2] = -(1 / 2 : Rat) ∧
      t [1, 1] = -(1 / 2 : Rat) ∧
      lieBracket varX varY ≠ grpComm varX varY ∧
      bch varX varY ≠ fpsAdd varX varY := by
  sorry

end OMA.S_mo_90731
