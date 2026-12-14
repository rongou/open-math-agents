import Mathlib

/-!
# A sharp local central limit theorem for a binomial array

For even n, each subset of n elements contributes an independent random
choice of its signed weight, zero, or the negative weight. A subset of
size j has weight n/2-j. This uses the binomial multiplicities and the
total of 2^n summands specified in the question. The source's displayed
index endpoints do not literally give that total. Independence is the
interpretation suggested by zhoraster in the source discussion.

The function atom gives the probability of each integer total, expressed
also as a count of equiprobable outcomes. The standard deviation is
B = sqrt(2^n n/6). At every integer k the normalized mass B P(S=k)
has a Gaussian approximation at x=k/B with a fourth-order correction
and a uniform O(4^-n) remainder. Omitting the correction gives a
uniform O(2^-n) error. The matching lower bound at zero is positive.

Source: user2282, https://mathoverflow.net/questions/8573/
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_8573

section
open Real

def signedWeights : ℕ → List ℤ
  | 0 => [0]
  | n+1 => (signedWeights n).map (·+1) ++ (signedWeights n).map (·-1)
end

section
open MeasureTheory Real

def atom : List ℤ → ℤ → ℝ
  | [], k => if k = 0 then 1 else 0
  | w :: ws, k => (atom ws (k-w) + atom ws k + atom ws (k+w))/3

def weights (n : ℕ) := (signedWeights n).map (fun x : ℤ => x/2)
end

section


def totals : List ℤ → List ℤ
  | [] => [0]
  | w::ws => (totals ws).map (·+w) ++ totals ws ++ (totals ws).map (·-w)

def bitCounts : ℕ → List ℕ
  | 0 => [0]
  | n+1 => bitCounts n ++ (bitCounts n).map Nat.succ
end

section
open Real

def rowSize (n : ℕ) : ℝ := 2^n

def deviation (n : ℕ) := sqrt (rowSize n * n / 6)

def correction (n : ℕ) : ℝ := (3-2/(n:ℝ))/(16*rowSize n)
end

section
open MeasureTheory ProbabilityTheory Real
open scoped ContDiff ENNReal NNReal

def bell (t : ℝ) := exp (-(t^2/2))

def density (x : ℝ) := bell x / sqrt (2*π)

def hermite4 (x : ℝ) := x^4-6*x^2+3
end

open Filter Real
open scoped Topology

theorem main :
    (∀ n j : ℕ, (bitCounts n).count j = n.choose j) ∧
    (∀ n : ℕ, weights n = (bitCounts n).map (fun j : ℕ => ((n:ℤ)-2*j)/2)) ∧
    (∀ n : ℕ, (weights n).length = 2^n) ∧
    (∀ (n : ℕ) (k : ℤ), atom (weights n) k =
      ((totals (weights n)).count k : ℝ) / (3:ℝ)^(2^n : ℕ)) ∧
    ∃ K c C : ℝ, 0<K ∧ 0<c ∧ 0<C ∧
      ∀ᶠ n : ℕ in atTop, Even n →
        (∀ k : ℤ, let x := (k:ℝ)/deviation n
          |deviation n*atom (weights n) k -
            (1-correction n*hermite4 x)*density x| ≤ K/(rowSize n)^2) ∧
        c/rowSize n ≤ |deviation n*atom (weights n) 0-density 0| ∧
        (∀ k : ℤ, |deviation n*atom (weights n) k-density ((k:ℝ)/deviation n)| ≤ C/rowSize n) := by
  sorry

end OMA.S_mo_8573
