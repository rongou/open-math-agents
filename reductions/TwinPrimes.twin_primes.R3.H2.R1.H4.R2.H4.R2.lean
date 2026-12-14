import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2
import Mathlib

-- Credit: @mattdax

/-
# The excess in a nonnegative count on composite pairs

The only open input here is H4. It asks for an absolute excess η
above the quadratic term S m(m-2), at arbitrarily large fixed
orders m = k+3. In each sum both numbers are composite and have
at most m distinct prime factors. Repeated factors are allowed.
The threshold for N may depend on k.

H1 compares the integer sum with the unweighted twin count.
H2 integrates the linear divisor cutoff in both coordinates,
holding the cubic cutoff fixed after a third of the logarithm.
H3 bounds the cost of replacing it with the full generalized
von Mangoldt weight. S is given by an absolutely convergent series.
All logarithms in the hypotheses are natural.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/-- The signed sum at level N² approximates the twin count from below. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let D := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ N^2, μ d
    let T := (((Ioc x (2*x)).filter Nat.Prime).filter (fun p => (p+2).Prime)).card
    (T:ℝ) * L^2 / x ≤ (((∑ n ∈ E, D n * D (n+2) : ℤ):ℝ) * L^2 / x) + ε

/-- An upper bound for the count with the cubic cutoff held constant beyond 1/3. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let J := fun m : ℕ => Nat.rec (motive:=fun _ => ℝ → ℝ)
      (fun t : ℝ => ∑ d ∈ m.divisors,
        (μ d:ℝ) * (max (min t (1/3) - Real.log d/L) 0)^3)
      (fun i F t => (i+4:ℝ) * ∫ u in (0:ℝ)..t, F u) k 1
    let T := (((Ioc x (2*x)).filter Nat.Prime).filter (fun p => (p+2).Prime)).card
    let S := (∑' n : ℕ, (∑ d ∈ n.divisors with Odd d, (μ d:ℝ)*d/d.totient) / (n:ℝ))
    L^2 / (x:ℝ) * (∑ n ∈ E, J n * J (n+2)) ≤
      (((k:ℝ)+3)^2-2*((k:ℝ)+3))*S + (T:ℝ) * L^2 / x + ε

/-- The loss in going to full weights tends to zero with the order. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let J := fun m : ℕ => Nat.rec (motive:=fun _ => ℝ → ℝ)
      (fun t : ℝ => ∑ d ∈ m.divisors,
        (μ d:ℝ) * (max (min t (1/3) - Real.log d/L) 0)^3)
      (fun i F t => (i+4:ℝ) * ∫ u in (0:ℝ)..t, F u) k 1
    let W := fun m : ℕ =>
      (∑ d ∈ m.divisors, (μ d:ℝ) * Real.log (m/d:ℕ)^(k+3)) / L^(k+3)
    let G := E.filter fun n => n.primeFactors.card ≤ k+3 ∧ (n+2).primeFactors.card ≤ k+3
    L^2 / (x:ℝ) * (∑ n ∈ G, |W n * W (n+2)|) ≤
      L^2 / (x:ℝ) * (∑ n ∈ E, J n * J (n+2)) + ε

/-- The open excess over the quadratic term in the nonnegative count. -/
def H4 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let W := fun m : ℕ =>
      (∑ d ∈ m.divisors, (μ d:ℝ) * Real.log (m/d:ℕ)^(k+3)) / L^(k+3)
    let G := E.filter fun n => n.primeFactors.card ≤ k+3 ∧ (n+2).primeFactors.card ≤ k+3
    let S := (∑' n : ℕ, (∑ d ∈ n.divisors with Odd d, (μ d:ℝ)*d/d.totient) / (n:ℝ))
    (((k:ℝ)+3)^2-2*((k:ℝ)+3))*S + η ≤
      L^2 / (x:ℝ) * (∑ n ∈ G, |W n * W (n+2)|)

lemma combine {X T P A S η : ℝ} (h1 : T ≤ X+η/6) (h2 : P ≤ S+T+η/6)
    (h3 : A ≤ P+η/6) (h4 : S+η ≤ A) : η/2 ≤ X := by
  linarith

lemma log_size {x : ℕ} (hx : 2 ≤ x) : Real.log x ≤ 2*(Nat.log 2 x:ℝ) := by
  have h := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
    (Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_succ] at h
  have hl : (1:ℝ) ≤ Nat.log 2 x := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hx
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith

lemma integer_gain {x C : ℕ} {η : ℝ} {v : ℤ} (hx : 2 ≤ x) (he : 0 < η)
    (hc : 8/η ≤ C) (hv : η/2*x ≤ (v:ℝ)*(Real.log x)^2) :
    (x:ℤ) ≤ C*(Nat.log 2 x:ℤ)^2*v := by
  have h0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hv0 : 0 ≤ (v:ℝ) := by
    by_contra! hn
    have h1 := mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (Real.log x))
    exact (show 0 < η/2*x by positivity).not_ge (hv.trans h1)
  have h1 := pow_le_pow_left₀ (Real.log_natCast_nonneg x) (log_size hx) 2
  have h2 : 8 ≤ (C:ℝ)*η := (div_le_iff₀ he).mp hc
  have hg := mul_le_mul_of_nonneg_right h2 h0.le
  have h3 := mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left h1 hv0)) (Nat.cast_nonneg C)
  have h4 : (x:ℝ) ≤ (C:ℝ)*(Nat.log 2 x:ℝ)^2*v := by linarith only [h3,hg]
  exact_mod_cast h4

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.H4 := by
  rintro h1 h2 h3 ⟨η,he,h4⟩
  have ha : 0 < η/6 := by positivity
  obtain ⟨k,hk,hb,hc⟩ := (h4.and_eventually ((h2 _ ha).and (h3 _ ha))).exists
  obtain ⟨C,hC⟩ := exists_nat_gt (8/η)
  have h0 : 0 < (C:ℝ) := (show 0 < 8/η by positivity).trans hC
  have h5 := tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)
  refine ⟨C,by exact_mod_cast h0,?_⟩
  filter_upwards [h1 _ ha,h5.eventually hb,h5.eventually hc,hk,h5.eventually
    (eventually_ge_atTop 2)] with N h1' h2' h3' h4' hx
  have hh := combine (η:=η) h1' h2' h3' h4'
  have hv := (le_div_iff₀ (show (0:ℝ) < (N^5:ℕ) by
    exact_mod_cast (show 0 < N^5 by omega))).mp hh
  have hf : (N^5:ℕ) ≥ 2 := hx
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
  exact integer_gain hf he hC.le hv

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2
