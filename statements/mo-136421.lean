import Mathlib.Logic.Function.Defs

/-!
# Maximum-Sum Sub-Rectangle of a Scaled Permutation Matrix in Quadratic Time

For an `n × n` matrix `A = D * P`, where `D = diag(d)` is a diagonal matrix and `P` is a
permutation matrix, 2D Kadane's algorithm finds the maximum-sum contiguous sub-rectangle in
`O(n^3)` time, and a segment-tree sweep over row intervals achieves `O(n^2 log n)` time.

We formalize the exact quadratic `O(n^2)` upper bound (beating both `O(n^3)` and
`O(n^2 log n)`): there is a universal constant `C` such that for every `n` and every
permutation `p : Fin n → Fin n`, there exists a `(+, max, 0)` straight-line program of
length at most `C * n^2 + C` that computes the exact maximum contiguous sub-rectangle sum
of `A = D * P` for every diagonal weight vector `d : Fin n → Int`. Moreover, for `n ≥ 2`,
the maximum over possibly-empty sub-rectangles agrees with the maximum over non-empty
sub-rectangles.
-/

namespace OMA.S_mo_136421

/-- Sum of `f(lo) + f(lo + 1) + ... + f(lo + k - 1)`. -/
def sumN (f : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumN f lo k + f (lo + k)

/-- Sum of `f(k)` over the half-open integer interval `[lo, hi)`. -/
def rangeSum (f : Nat → Int) (lo hi : Nat) : Int :=
  sumN f lo (hi - lo)

/-- Entry `(i, k)` of the diagonal matrix `D = diag(d)`. -/
def diagMat {n : Nat} (d : Fin n → Int) (i k : Nat) : Int :=
  if h : i < n then (if i = k then d ⟨i, h⟩ else 0) else 0

/-- Entry `(k, j)` of the permutation matrix `P` associated to `p : Fin n → Fin n`. -/
def permMat {n : Nat} (p : Fin n → Fin n) (k j : Nat) : Int :=
  if h : k < n then (if (p ⟨k, h⟩).val = j then 1 else 0) else 0

/-- Entry `(i, j)` of the matrix product `A = D * P`. -/
def dpMat {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n) (i j : Nat) : Int :=
  rangeSum (fun k => diagMat d i k * permMat p k j) 0 n

/-- Sum of the contiguous sub-rectangle `[r1, r2) × [c1, c2)` of `A = D * P`. -/
def rectSum {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n) (r1 r2 c1 c2 : Nat) : Int :=
  rangeSum (fun i => rangeSum (fun j => dpMat d p i j) c1 c2) r1 r2

/-- `ans` is the maximum sum over all contiguous sub-rectangles `[r1, r2) × [c1, c2)`
    of `A = D * P`. -/
def IsMaxRectSum {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n) (ans : Int) : Prop :=
  (∃ r1 r2 c1 c2, r1 ≤ r2 ∧ r2 ≤ n ∧ c1 ≤ c2 ∧ c2 ≤ n ∧
    rectSum d p r1 r2 c1 c2 = ans) ∧
  (∀ r1 r2 c1 c2, r1 ≤ r2 → r2 ≤ n → c1 ≤ c2 → c2 ≤ n →
    rectSum d p r1 r2 c1 c2 ≤ ans)

/-- `ans` is the maximum sum over all non-empty contiguous sub-rectangles `[r1, r2) × [c1, c2)`
    of `A = D * P`. -/
def IsMaxNonemptyRectSum {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n) (ans : Int) : Prop :=
  (∃ r1 r2 c1 c2, r1 < r2 ∧ r2 ≤ n ∧ c1 < c2 ∧ c2 ≤ n ∧
    rectSum d p r1 r2 c1 c2 = ans) ∧
  (∀ r1 r2 c1 c2, r1 < r2 → r2 ≤ n → c1 < c2 → c2 ≤ n →
    rectSum d p r1 r2 c1 c2 ≤ ans)

/-- Elementary gates of a `(+, max, 0)` straight-line program on `n` diagonal inputs. -/
inductive Gate (n : Nat) where
  | zero : Gate n
  | input (i : Fin n) : Gate n
  | add (a b : Nat) : Gate n
  | max (a b : Nat) : Gate n

/-- Evaluate a single gate against previously computed wire values. -/
def evalGate {n : Nat} (d : Fin n → Int) (env : Nat → Int) : Gate n → Int
  | .zero => 0
  | .input i => d i
  | .add a b => env a + env b
  | .max a b => max (env a) (env b)

/-- Wire values produced by executing a straight-line program (stored in reverse chronological
    order so gate `k` is evaluated solely from wires `0, ..., k - 1`). -/
def evalWires {n : Nat} (d : Fin n → Int) : List (Gate n) → Nat → Int
  | [], _ => 0
  | g :: gs, k =>
      let prev := evalWires d gs
      if k = gs.length then evalGate d prev g else prev k

/-- Final output of a straight-line program (the value of its last-executed gate, or `0` if empty). -/
def evalProg {n : Nat} (d : Fin n → Int) (prog : List (Gate n)) : Int :=
  match prog with
  | [] => 0
  | _ :: gs => evalWires d prog gs.length

/-- Quadratic-time `(+, max, 0)` straight-line programs compute the exact maximum contiguous
    sub-rectangle sum of every scaled permutation matrix `A = D * P`, beating both 2D Kadane
    (`O(n^3)`) and the `O(n^2 log n)` segment-tree sweep; for `n ≥ 2` this coincides with
    the maximum over non-empty sub-rectangles. -/
theorem main :
    (∃ C : Nat,
      ∀ (n : Nat) (p : Fin n → Fin n),
        Function.Bijective p →
        ∃ prog : List (Gate n),
          prog.length ≤ C * n * n + C ∧
          ∀ d : Fin n → Int, IsMaxRectSum d p (evalProg d prog)) ∧
    (∀ (n : Nat) (d : Fin n → Int) (p : Fin n → Fin n),
      2 ≤ n →
      Function.Bijective p →
      ∀ ans : Int, IsMaxRectSum d p ans ↔ IsMaxNonemptyRectSum d p ans) := by
  sorry

end OMA.S_mo_136421
