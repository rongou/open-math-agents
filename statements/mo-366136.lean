import Mathlib

/-!
# Analytic orders and ordinary truncation errors for Dirichlet series

Milo Moses asks why a higher-order zero at s=1 need not accelerate the
partial sums at that same point. The motivating examples have coefficients
μ(n) gcd(n,k). Source and Peter Humphries's distinction between the two
limits: https://mathoverflow.net/questions/366136.

First, for any Dirichlet series with holomorphic continuation F near 1,
F(1)=F'(1)=0, add 1 to its first coefficient and subtract 2 from its
second. This adds 1−2·2⁻ˢ. The continued function now has a simple zero
with derivative log 2. All ordinary partial sums at s=1 with cutoff N≥2
are unchanged. This also applies to a series given initially only on
Re(s)>1, without assuming absolute convergence at 1.

Second, write z=2⁻ˢ and take Fᵣ(s)=((1−2z)/3)ʳ/(1+z). For each r≥0 we
construct concrete coefficients bounded by one, supported on powers of
two. Their ordinary Dirichlet series converges on Re(s)>0, and the
analytic order at 1 is exactly r. At every cutoff 2ᴹ with M+1≥r, the
signed error is (−1/2)ᴹ⁺¹ · 2/3, independent of r. The question asks
for the reason there is no implication from zero order alone. It does
not posit a particular asymptotic error term for the Möbius example.
-/

noncomputable section
open Filter
open scoped Topology
namespace OMA.S_mo_366136

def delayed (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => a n

def weights : ℕ → ℕ → ℂ
  | 0 => fun n => (-1)^n
  | r+1 => fun n => (weights r n - 2 * delayed (weights r) n)/3

def generating (r : ℕ) (z : ℂ) : ℂ := ((1-2*z)/3)^r / (1+z)

def coefficient (r n : ℕ) : ℂ :=
  if 2^(Nat.log 2 n)=n then weights r (Nat.log 2 n) else 0

def zvar (s : ℂ) := (2:ℂ)^(-s)

def value (r : ℕ) (s : ℂ) := generating r (zvar s)

def partialSum (a : ℕ → ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.range (N+1), LSeries.term a 1 n

def bump (s : ℂ) := 1 - 2*zvar s

def correction (n : ℕ) : ℂ := (if n=1 then 1 else 0) - (if n=2 then 2 else 0)

theorem main :
    (∀ (a : ℕ → ℂ) (F : ℂ → ℂ), AnalyticAt ℂ F 1 → F 1=0 → deriv F 1=0 →
      (∀ s : ℂ, 1<s.re → LSeriesHasSum a s (F s)) →
      (∀ s : ℂ, 1<s.re → LSeriesHasSum (a+correction) s ((F+bump) s)) ∧
      AnalyticAt ℂ (F+bump) 1 ∧ analyticOrderAt (F+bump) 1 = 1 ∧
      ∀ N : ℕ, 2≤N → partialSum (a+correction) N = partialSum a N) ∧
    (∀ r : ℕ, (∀ n, ‖coefficient r n‖ ≤ 1) ∧
      (∀ s : ℂ, 0<s.re → LSeriesHasSum (coefficient r) s (value r s)) ∧
      AnalyticAt ℂ (value r) 1 ∧ analyticOrderAt (value r) 1 = r ∧
      ∀ M : ℕ, r ≤ M+1 →
        value r 1 - partialSum (coefficient r) (2^M) = (-1/2:ℂ)^(M+1) * (2/3)) := by
  sorry

end OMA.S_mo_366136
