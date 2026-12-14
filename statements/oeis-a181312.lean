import Mathlib

/-!
# OEIS A181312: Highly abundant numbers k whose largest prime factor is greater than log(k).

Source: https://oeis.org/A181312

OEIS: "Every highly abundant number (A002093) is either in this sequence or A181311."
-/

namespace OMA.S_oeis_a181312

def sig (m : ℕ) : ℕ := ((List.range (m + 1)).filter (fun d => decide (0 < d) && m % d == 0)).sum

def isHA (k : ℕ) : Bool := decide (0 < k) && (List.range k).all (fun m => decide (sig m < sig k))

def isP (d : ℕ) : Bool := decide (2 ≤ d) && (List.range d).all (fun e => decide (e < 2) || d % e != 0)

def gpf (k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter (fun d => isP d && k % d == 0)).foldl max 1

def ltExp (k p : ℕ) : Bool :=
  decide (k * (3 * p + 10).factorial <
    ((List.range (3 * p + 11)).map (fun i => p ^ i * ((3 * p + 10).factorial / i.factorial))).sum)

def P (k : ℕ) : Bool := isHA k && ltExp k (gpf k)

def search : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, f + 1 => if P k then k else search (k + 1) f

def seq : ℕ → ℕ
  | 0 => 1
  | n + 1 => search (seq n + 1) (seq n + 2)

def a (n : ℕ) : ℕ := seq (n - 1)

theorem main : ∀ k : ℕ, isHA k = true →
    ((gpf k : ℝ) > Real.log k ∨ (gpf k : ℝ) ≤ Real.log k) := by
  sorry

end OMA.S_oeis_a181312
