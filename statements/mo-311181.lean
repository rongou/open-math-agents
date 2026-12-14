import Mathlib.Init

namespace OMA.S_mo_311181

/-- A sparse integer-valued linear combination of Dirac deltas `∑ (pos, coeff) · δ_{pos}`
supported on scaled rational coordinates `pos / Q`. -/
abbrev Sparse := List (Int × Int)

/-- Sum of `g x` over a list `xs`. -/
def sumList {α : Type} (g : α → Int) : List α → Int
  | [] => 0
  | x :: xs => g x + sumList g xs

/-- Sum of `h i` for `i = 0, 1, ..., m - 1`. -/
def sumRange (m : Nat) (h : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k h + h k

/-- Pointwise discrete convolution `(f * g)(m) = ∑_{a + b = m} Δ_a · w_b`. -/
def convEval (f g : Sparse) (m : Int) : Int :=
  sumList (fun p => sumList (fun q => if p.1 + q.1 = m then p.2 * q.2 else 0) g) f

/-- Exact convolution `(F * g)(n)` at an integer `n`, where `F` is the step function
`F(x) = c0 + ∑_{(a, Δ) ∈ f} Δ · 1_{x > a / Q}` and `g = ∑_{(b, w) ∈ g} w · δ_{b / Q}`,
so `n - b / Q > a / Q ↔ a + b < n · Q` (for `Q > 0`). -/
def stepConv (c0 : Int) (f g : Sparse) (Q n : Int) : Int :=
  c0 * sumList (fun q => q.2) g +
    sumList (fun p => sumList (fun q => if p.1 + q.1 < n * Q then p.2 * q.2 else 0) g) f

/-- Block convolution `h(n) = ∑_{r = 0}^{Q - 1} (f * g)(n · Q + r)` from Answer 1,
representing the convolution of `f * g` with the indicator window `J_Q` of `{0, ..., Q - 1}`. -/
def blockSum (f g : Sparse) (Q : Nat) (n : Int) : Int :=
  sumRange Q (fun r => convEval f g (n * (Q : Int) + (r : Int)))

/-- Pure-quotient step convolution depending only on the Euclidean quotients
`a.ediv Q` and `b.ediv Q`. -/
def quotientStepConv (c0 : Int) (f g : Sparse) (Q n : Int) : Int :=
  c0 * sumList (fun q => q.2) g +
    sumList (fun p => sumList (fun q =>
      if Int.ediv p.1 Q + Int.ediv q.1 Q < n then p.2 * q.2 else 0) g) f

/-- Pure-quotient discrete convolution `(f_Q * g_Q)(n)` of the quotient-projected pulses. -/
def quotientConv (f g : Sparse) (Q n : Int) : Int :=
  sumList (fun p => sumList (fun q =>
    if Int.ediv p.1 Q + Int.ediv q.1 Q = n then p.2 * q.2 else 0) g) f

/-- Exact carry defect on the diagonal `q_a + q_b = d`: total weight of pulse pairs whose
remainders overflow (`a.emod Q + b.emod Q ≥ Q`). -/
def carryDefect (f g : Sparse) (Q d : Int) : Int :=
  sumList (fun p => sumList (fun q =>
    if Int.ediv p.1 Q + Int.ediv q.1 Q = d then
      if Q ≤ Int.emod p.1 Q + Int.emod q.1 Q then p.2 * q.2 else 0
    else 0) g) f

/-- Weighted block convolution `∑_{r = 0}^{Q - 1} w(r) · (f * g)(n · Q + r)` for an
approximating window `w : Nat → Int` (such as a smooth window `J_M`). -/
def weightedBlockSum (f g : Sparse) (Q : Nat) (w : Nat → Int) (n : Int) : Int :=
  sumRange Q (fun r => w r * convEval f g (n * (Q : Int) + (r : Int)))

/-- Boundary-strip error of a window `w` over `{0, ..., M - 1} ∪ {Q - M, ..., Q - 1}`. -/
def boundaryError (f g : Sparse) (Q M : Nat) (w : Nat → Int) (n : Int) : Int :=
  sumRange M (fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))) +
    sumRange M (fun r => (1 - w (Q - M + r)) * convEval f g (n * (Q : Int) + ((Q - M + r : Nat) : Int)))

/-- Exact structural theorems for fast convolution of sparse step and Dirac-comb functions
with common denominator `Q > 0`:
1. Exact first-difference block-sum reduction: `(F * g)(n + 1) - (F * g)(n) = h(n)`.
2. Exact telescoping prefix-sum reconstruction over `l` consecutive integers `n0, ..., n0 + l`.
3. Exact quotient-remainder carry decomposition (both at step level and block-sum level):
   `(F * g)(n) = quotientStepConv(n) - carryDefect(n - 1)` and
   `h(n) = quotientConv(n) + carryDefect(n - 1) - carryDefect(n)`.
4. Window approximation error localization: for any window `w` matching `1` on `[M, Q - M)`
   with `2 * M ≤ Q`, `blockSum - weightedBlockSum` equals `boundaryError` supported strictly
   on the two width-`M` boundary strips `{0, ..., M - 1} ∪ {Q - M, ..., Q - 1}`; in particular,
   if `convEval` vanishes on both boundary strips, the windowed block sum is exact.
5. Concrete non-trivial verification with denominator `Q = 10` (mixing negative coordinates,
   carry overflow, non-overflow, and a width-2 tapered window). -/
theorem main :
    (∀ (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int),
      0 < Q →
      stepConv c0 f g (Q : Int) (n + 1) - stepConv c0 f g (Q : Int) n =
        blockSum f g Q n)
    ∧ (∀ (c0 : Int) (f g : Sparse) (Q l : Nat) (n0 : Int),
        0 < Q →
        stepConv c0 f g (Q : Int) (n0 + (l : Int)) =
          stepConv c0 f g (Q : Int) n0 +
            sumRange l (fun t => blockSum f g Q (n0 + (t : Int))))
    ∧ (∀ (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int),
        0 < Q →
        stepConv c0 f g (Q : Int) n =
          quotientStepConv c0 f g (Q : Int) n - carryDefect f g (Q : Int) (n - 1) ∧
        blockSum f g Q n =
          quotientConv f g (Q : Int) n +
            carryDefect f g (Q : Int) (n - 1) -
            carryDefect f g (Q : Int) n)
    ∧ (∀ (f g : Sparse) (Q M : Nat) (w : Nat → Int) (n : Int),
        2 * M ≤ Q →
        (∀ r : Nat, M ≤ r → r < Q - M → w r = 1) →
        blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n ∧
        ((∀ r : Nat, r < M → convEval f g (n * (Q : Int) + (r : Int)) = 0) →
         (∀ r : Nat, r < M → convEval f g (n * (Q : Int) + ((Q - M + r : Nat) : Int)) = 0) →
         weightedBlockSum f g Q w n = blockSum f g Q n))
    ∧ (let f : Sparse := [(-3, 2), (7, -1), (16, 3)]
       let g : Sparse := [(5, 5), (12, -2)]
       let w : Nat → Int := fun r => if r < 2 then 0 else if r < 8 then 1 else 0
       stepConv 4 f g 10 1 = 18 ∧
       stepConv 4 f g 10 2 = 15 ∧
       blockSum f g 10 1 = -3 ∧
       quotientConv f g 10 1 = 17 ∧
       carryDefect f g 10 0 = -5 ∧
       carryDefect f g 10 1 = 15 ∧
       weightedBlockSum f g 10 w 1 = -5 ∧
       boundaryError f g 10 2 w 1 = 2) := by
  sorry

end OMA.S_mo_311181
