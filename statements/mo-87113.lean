import Mathlib

/-!
# Alternating powers of logarithms of factorials

In January 2012 Gottfried Helms asked for closed forms or alternative series
with known analytic properties for the sums of powers of log(k!) at x = -1.
https://mathoverflow.net/questions/87113

The value below is an explicit absolutely convergent series in factorials,
logarithms, binomial coefficients, and rational arithmetic. The finite
differences in delta are taken after normalizing log((n+2)!) by (n+1)(n+2).
For every natural exponent, including zero, the theorem identifies the
ordinary Abel limit. The final inequality is an effective truncation bound.
-/

open scoped BigOperators Topology
open Filter Finset

namespace OMA.S_mo_87113
noncomputable def combine (j : ℕ) (a b c : ℝ) : ℝ :=
  ((j:ℝ)+1)*((j:ℝ)+2)*a - 2*j*((j:ℝ)+1)*b + j*((j:ℝ)-1)*c

noncomputable def gen (p:ℕ) (t:ℝ) : ℝ := ∑' n:ℕ, Real.log (n.factorial:ℝ)^p*t^n

noncomputable def coeff : ℕ → ℕ → ℕ → ℝ
  | 0, j, h => ((h+j).choose j:ℝ) / 2^(h+j+1)
  | p+1, j, h => combine j (coeff p (j+2) h) (coeff p (j+1) h) (coeff p j h)

noncomputable def delta (p h : ℕ) : ℝ :=
  ∑ i ∈ range (h+1), (-1:ℝ)^i * (h.choose i) *
    (Real.log ((i+2).factorial:ℝ) / (((i:ℝ)+1)*((i:ℝ)+2)))^p

noncomputable def bound : ℕ → ℕ → ℝ
  | 0, j => 2^(j+1)
  | p+1, j => ((j:ℝ)+1)*((j:ℝ)+2)*bound p (j+2) +
      2*j*((j:ℝ)+1)*bound p (j+1) + |(j:ℝ)*((j:ℝ)-1)| * bound p j

theorem main : ∀ p : ℕ,
    (∀ t : ℝ, ‖t‖ < 1 → Summable (fun n : ℕ => Real.log (n.factorial:ℝ)^p*t^n)) ∧
    Summable (fun h => |coeff p 0 h * delta p h| * (3/2:ℝ)^h) ∧
    Tendsto (gen p) (𝓝[>] (-1:ℝ)) (𝓝 (∑' h, coeff p 0 h * delta p h)) ∧
    ∀ M : ℕ, |(∑' h, coeff p 0 h * delta p h) -
      ∑ h ∈ range M, coeff p 0 h * delta p h| ≤ 3*bound p 0*(2/3:ℝ)^M := by
  sorry

end OMA.S_mo_87113
