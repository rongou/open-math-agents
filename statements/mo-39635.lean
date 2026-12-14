import Mathlib

/-!
# The reciprocal of ∑ x^(3n²−2n) over ℤ/2: relative density 1/2 in the class 0 mod 8

Source: https://mathoverflow.net/questions/39635
P. Monsky, MathOverflow, CC BY-SA.
Credit: @EHRobinson

Question 1 replaces the exponents 0, 1, 4, 9, … of g by the numbers
3n² − 2n with n ∈ ℤ. These numbers are pairwise distinct, so g has
coefficient 1 exactly at them. B is the set of n ≥ 0 whose coefficient in
1/g is 1. B is stable in a class I with relative density c when B has
relative density c in every class J ⊆ I whose modulus is a power of 2.
A class r mod 2^j lies in the class 0 mod 8 exactly when j ≥ 3 and
8 ∣ r. We state the suggested answer: B is stable in the class 0 mod 8
with relative density 1/2.
-/

namespace OMA.S_mo_39635

open Filter Topology

open Classical in
/-- `∑_{n ∈ ℤ} x^(3n² − 2n)` in `(ℤ/2)[[x]]`. -/
noncomputable def g : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if ∃ n : ℤ, 3 * n ^ 2 - 2 * n = (k : ℤ) then 1 else 0

/-- The exponents whose coefficient in `1/g` is `1`. -/
def B : Set ℕ :=
  {k | PowerSeries.coeff k g⁻¹ = 1}

open Classical in
/-- `S` has relative density `c` in the class `r mod q`. -/
def HasRelDensity (S : Set ℕ) (q r : ℕ) (c : ℝ) : Prop :=
  Tendsto
    (fun M : ℕ => (((Finset.range M).filter (fun m => r + q * m ∈ S)).card : ℝ) / M)
    atTop (𝓝 c)

theorem main :
    ∀ j r : ℕ, 3 ≤ j → r < 2 ^ j → 8 ∣ r → HasRelDensity B (2 ^ j) r (1 / 2) := by
  sorry

end OMA.S_mo_39635
