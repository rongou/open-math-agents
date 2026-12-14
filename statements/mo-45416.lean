import Mathlib

/-!
# A shift identity for two hypergeometric series

Blue asked for a relation between T(r), whose denominators are squared,
and S(r), whose central binomial coefficients are squared. The functions
below are exactly those series. The weights c and d are explicit finite
sums of rational numbers depending only on the shift index. For every
complex parameter away from the poles, S(r) is the absolutely convergent
sum of (d(j) + r c(j)) T(r+j). All weights are nonnegative for positive
real r, and at r=1/2 the first term is T(1/2)/2. The remaining shifted
values give a direct relation at the parameter emphasized in the question.

Source: Blue, https://mathoverflow.net/questions/45416/
The question cites the evaluation of S(1/2) from Victor Adamchik and
gives a dilogarithmic evaluation of T(1/2). Those evaluations motivate
the parameter and are not used to derive this identity.
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_45416

section
open Finset PowerSeries

def a (n : ℕ) : ℝ := n.centralBinom / (16:ℝ)^n

def b (n : ℕ) : ℝ := (n.centralBinom:ℝ)^2 / (16:ℝ)^n

def delta (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => f (n+1) - f n / 4

def weight (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, a p.1 * delta f p.2

def c (n : ℕ) := weight b n

def d (n : ℕ) := weight (fun j => (j:ℝ)*b j) n
end

section
open Finset Filter
open scoped Topology

def S (r : ℂ) : ℂ := ∑' n : ℕ, (b n : ℂ)/(r+n)

def T (r : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ)/(r+n)^2
end

open Finset

theorem main :
    (∀ j : ℕ, 0 ≤ c j ∧ 0 ≤ d j) ∧
    (∀ r : ℂ, (∀ n : ℕ, r + n ≠ 0) →
      Summable (fun n : ℕ => (a n:ℂ)/(r+n)^2) ∧
      Summable (fun n : ℕ => (b n:ℂ)/(r+n)) ∧
      HasSum (fun j : ℕ => ((d j:ℂ)+r*(c j:ℂ))*T (r+j)) (S r)) ∧
    S (1/2) = (1/2:ℂ)*T (1/2) +
      ∑' j : ℕ, ((d (j+1):ℂ)+(1/2:ℂ)*(c (j+1):ℂ))*T ((1/2:ℂ)+(j+1:ℕ)) := by
  sorry

end OMA.S_mo_45416
