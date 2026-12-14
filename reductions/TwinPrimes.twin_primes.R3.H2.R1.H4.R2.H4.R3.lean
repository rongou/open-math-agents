import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2
import Mathlib

-- Credit: @mattdax

/-
# An agreement test for pairs of odd composites

Fix x = N^5 and r = floor(sqrt(log₂(x)/16)). Starting just above
2^r, take the shortest initial interval of primes for which the
product of 1-1/p has dropped to 1/2 or below. Color a number according
to whether it has a prime divisor in that interval.

H1 gives the endpoint and its calibration. H2 shows that agreements
minus disagreements on the composite pairs give the raw twin count
to within any fixed inverse power of log x times x. H3 proves the
same precision for a range of truncated Möbius tests that includes
the cutoff N² of the parent problem. In particular H2 allows a weaker
sufficient test for infinitude at arbitrarily large x.

H4 is open. It asks for a positive excess of agreements on the scale
x/log²(x) throughout the fifth-power windows. Its test uses only
integer arithmetic.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/-- The first crossing is reached in the required range. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let r := Nat.sqrt (Nat.log 2 x / 16)
    let U := fun m : ℕ => m.primesLE \ (2^r:ℕ).primesLE
    let low := fun m : ℕ => 2 * (∏ p ∈ U m, (p-1)) ≤ ∏ p ∈ U m, p
    ∃ y : ℕ, low y ∧ (∀ m < y, ¬ low m) ∧
      let P := U y
      1 ≤ r ∧ (∀ p ∈ P, p.Prime ∧ 2^r < p ∧ p ≤ 2^(3*r)) ∧
      (∑ p ∈ P, 1/(p:ℝ)) ≤ 2 ∧ |2 * (∏ p ∈ P, (1-1/(p:ℝ))) - 1| * 2^r ≤ 2

/-- Uniform signed agreement estimate for any calibrated set of primes. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ᶠ x : ℕ in atTop,
    let r := Nat.sqrt (Nat.log 2 x / 16)
    ∀ P : Finset ℕ, (1 ≤ r ∧ (∀ p ∈ P, p.Prime ∧ 2^r < p ∧ p ≤ 2^(3*r)) ∧
      (∑ p ∈ P, 1/(p:ℝ)) ≤ 2 ∧ |2 * (∏ p ∈ P, (1-1/(p:ℝ))) - 1| * 2^r ≤ 2) →
      let O := (Ioc x (2*x)).filter Odd
      let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
      let free := fun n : ℕ => ∀ p ∈ P, ¬p ∣ n
      let same := fun n : ℕ => (free n ↔ free (n+2))
      let S := ((E.filter same).card:ℤ) - ((E.filter fun n => ¬same n).card:ℤ)
      let T := (((Ioc x (2*x)).filter Nat.Prime).filter fun n => (n+2).Prime).card
      |(S:ℝ) - T| * Real.log x ^ j ≤ x

/-- Uniform estimates for sharp divisor cutoffs, with arbitrary log saving. -/
def H3 : Prop :=
  ∀ j k : ℕ, ∀ a : ℝ, a < 1/2 → ∀ᶠ x : ℕ in atTop,
    ∀ z : ℕ, 0 < z → Real.log x ≤ Real.log z ^ k → Real.log z ≤ a * Real.log x →
      let O := (Ioc x (2*x)).filter Odd
      let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
      let D := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ z, μ d
      let T := (((Ioc x (2*x)).filter Nat.Prime).filter fun n => (n+2).Prime).card
      |((∑ n ∈ E, D n * D (n+2) : ℤ):ℝ) - T| * Real.log x ^ j ≤ x

/-- The open step. Count matches and mismatches between the two colors. -/
def H4 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let r := Nat.sqrt (Nat.log 2 x / 16)
    let U := fun m : ℕ => m.primesLE \ (2^r:ℕ).primesLE
    let low := fun m : ℕ => 2 * (∏ p ∈ U m, (p-1)) ≤ ∏ p ∈ U m, p
    ∀ y : ℕ, low y → (∀ m < y, ¬ low m) →
      let P := U y
      let O := (Ioc x (2*x)).filter Odd
      let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
      let free := fun n : ℕ => ∀ p ∈ P, ¬p ∣ n
      let same := fun n : ℕ => (free n ↔ free (n+2))
      let S := ((E.filter same).card:ℤ) - ((E.filter fun n => ¬same n).card:ℤ)
      (x:ℤ) ≤ C * (Nat.log 2 x:ℤ)^2 * S

lemma gain {L b x c D S T : ℝ} (hl : 0 < L) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hu : b ≤ 2*L) (hbig : 16*c ≤ L)
    (hd : |D-T| * L^3 ≤ x) (hs : |S-T| * L^3 ≤ x)
    (hv : x ≤ c*b^2*S) : x ≤ 2*c*b^2*D := by
  have hz : (S-D)*L^3 ≤ 2*x := by
    have ha := (mul_le_mul_of_nonneg_right (le_abs_self (S-T)) (by positivity)).trans hs
    have ht := (mul_le_mul_of_nonneg_right (neg_le_abs (D-T)) (by positivity)).trans hd
    linarith only [ha,ht]
  have hw : 2*c*b^2*(2*x) ≤ x*L^3 := by
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hu 2)
      (by positivity : 0 ≤ c*x)
    have ht := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ x*L^2)
    linarith only [ha,ht]
  have ht : 2*c*b^2*(S-D) ≤ x := by
    apply le_of_mul_le_mul_right _ (show 0 < L^3 by positivity)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans hw
  linarith only [ht,hv]

lemma transfer {x C : ℕ} {D S : ℤ} {T : ℕ}
    (hx : 2 ≤ x) (hbig : 16*(C:ℝ) ≤ Real.log x)
    (hd : |(D:ℝ)-T| * Real.log x ^ 3 ≤ x)
    (hs : |(S:ℝ)-T| * Real.log x ^ 3 ≤ x)
    (hv : (x:ℤ) ≤ C*(Nat.log 2 x:ℤ)^2*S) :
    (x:ℤ) ≤ ((2*C:ℕ):ℤ)*(Nat.log 2 x:ℤ)^2*D := by
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hb := OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.binary (show 0 < x by omega)
  have hu : (Nat.log 2 x:ℝ) ≤ 2*Real.log x := by
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)]
  have hv' : (x:ℝ) ≤ C*(Nat.log 2 x:ℝ)^2*S := by exact_mod_cast hv
  have hh := gain hl (Nat.cast_nonneg x) (Nat.cast_nonneg C) (Nat.cast_nonneg _)
    hu hbig hd hs hv'
  exact_mod_cast hh

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.H4 := by
  rintro h1 h2 h3 ⟨C,hC,h4⟩
  refine ⟨2*C,by omega,?_⟩
  have h5 := tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h5.eventually h1,h5.eventually (h2 3),
    h5.eventually (h3 3 2 (2/5) (by norm_num)),h4,eventually_ge_atTop 2,
    h5.eventually (ht.eventually_ge_atTop (16*(C:ℝ))),ht.eventually_ge_atTop 2]
    with N h1' h2' h3' h4' hn hbig hl
  have hx : 2 ≤ N^5 := hn.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  have ha : Real.log (N^5:ℕ) ≤ Real.log (N^2:ℕ)^2 := by
    rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    nlinarith
  have hb : Real.log (N^2:ℕ) ≤ 2/5 * Real.log (N^5:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith
  obtain ⟨y,hy,hmin,hP⟩ := h1'
  have hs := h2' _ hP
  have hd := h3' (N^2) (by positivity) ha hb
  have hv := h4' y hy hmin
  have hE : ((Ioc (N^5) (2*N^5)).filter Odd).filter
      (fun n : ℕ => n.minFac < n ∧ (n+2).minFac < n+2) =
      ((Ioc (N^5) (2*N^5)).filter Odd).filter
      (fun n : ℕ => ¬ n.Prime ∧ ¬ (n+2).Prime) := by
    refine filter_congr fun n hn => ?_
    have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1
    rw [OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.isComposite (by omega : 2 ≤ n),
      OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.isComposite (by omega : 2 ≤ n+2)]
  dsimp only
  rw [hE]
  exact transfer hx hbig hd hs hv

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3
