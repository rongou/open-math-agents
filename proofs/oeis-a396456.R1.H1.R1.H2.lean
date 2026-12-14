import OMAReductions.R_oeis_a396456_R1_H1_R1
import Mathlib

-- Step oeis-a396456.R1.H1.R1.H2 (proverK1q).
-- The namespace ChebyshevThirty below is copied verbatim from the merged proof
-- proofs/oeis-a396456.R1.H1.lean (credit to its authors); the rest of that file is not needed
-- (its PrimeCompleteMersenne part is already in the imported reduction).



/-! A factorial ratio with period 30 improves the elementary lcm lower bound.
Each prime-power layer contributes at most one to the ratio. -/
namespace ChebyshevThirty
open Nat Finset Chebyshev

private theorem floor_bound (n : ℕ) :
    n + n/30 ≤ n/2 + n/3 + n/5 + 1 := by
  have he := Nat.mod_add_div n 30
  have hlt : n%30 < 30 := Nat.mod_lt _ (by decide)
  generalize n%30 = r at he hlt
  interval_cases r <;> omega

private theorem div_scale (k d c : ℕ) (hc : 0<c) : ((c*k)/d)/c = k/d := by
  calc
    _ = ((c*k)/c)/d := by simp only [Nat.div_div_eq_div_mul,Nat.mul_comm d c]
    _ = _ := by rw [Nat.mul_div_cancel_left _ hc]

private theorem layer (k d : ℕ) :
    30*k/d + k/d ≤ 15*k/d + 10*k/d + 6*k/d + 1 := by
  have h := floor_bound (30*k/d)
  have f (c t : ℕ) (hc : 0<c) (hct : c*t=30) :
      ((30*k)/d)/c = (t*k)/d := by rw [←hct,Nat.mul_assoc,div_scale _ _ _ hc]
  rw [f 30 1 (by decide) (by decide),f 2 15 (by decide) (by decide),
    f 3 10 (by decide) (by decide),f 5 6 (by decide) (by decide),one_mul] at h
  exact h

private theorem ratio_dvd (k : ℕ) :
    (30*k).factorial*k.factorial ∣
      ((15*k).factorial*(10*k).factorial*(6*k).factorial)*lcmUpto (30*k) := by
  have hD : (15*k).factorial*(10*k).factorial*(6*k).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero _) k.factorial_ne_zero)
    (mul_ne_zero hD (lcmUpto_ne_zero _))]
  intro p hp
  let L := Nat.log p (30*k)
  have f (a : ℕ) (ha : a ≤ 30*k) :
      a.factorial.factorization p = ∑ i ∈ Ico 1 (L+1), a/(p^i) :=
    Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right ha))
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) k.factorial_ne_zero,
    Nat.factorization_mul hD (lcmUpto_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add,Pi.add_apply, factorization_lcmUpto _ hp]
  rw [f (30*k) (by omega), f k (by omega), f (15*k) (by omega), f (10*k) (by omega),
    f (6*k) (by omega)]
  have hs := Finset.sum_le_sum (s := Ico 1 (L+1)) (fun i _ => layer k (p^i))
  simpa [Finset.sum_add_distrib, Nat.card_Ico,L] using hs

private theorem ratio_step (k : ℕ) :
    2^32*((15*k+1).ascFactorial 15*(10*k+1).ascFactorial 10*(6*k+1).ascFactorial 6)
      ≤ (30*k+1).ascFactorial 30*(k+1) := by
  simp only [Nat.ascFactorial]
  ring_nf
  omega

private theorem factorial_step (d k : ℕ) :
    (d*(k+1)).factorial = (d*k).factorial*(d*k+1).ascFactorial d := by
  rw [Nat.factorial_mul_ascFactorial, Nat.mul_add, Nat.mul_one]

private theorem ratio_growth (k : ℕ) :
    2^(32*k)*((15*k).factorial*(10*k).factorial*(6*k).factorial) ≤
      (30*k).factorial*k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 32*(k+1)=32*k+32 by omega,pow_add,factorial_step 15,factorial_step 10,
      factorial_step 6, factorial_step 30, Nat.factorial_succ]
    have h := Nat.mul_le_mul ih (ratio_step k)
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- At every multiple of thirty, the lcm of 1,...,30k exceeds 2^(32k). -/
theorem lcm_lower (k : ℕ) : 2^(32*k) ≤ lcmUpto (30*k) := by
  have hp := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos (15*k)) (Nat.factorial_pos (10*k))) (Nat.factorial_pos (6*k))
  have h := (ratio_growth k).trans (Nat.le_of_dvd (Nat.mul_pos hp (lcmUpto_pos _)) (ratio_dvd k))
  rw [Nat.mul_comm _ (lcmUpto _)] at h
  exact Nat.le_of_mul_le_mul_right h hp

end ChebyshevThirty
namespace ChebyshevThirty
open Real Chebyshev

private theorem error_bound {x : ℝ} (hx : 2^40 ≤ x) :
    2 * √x * log x ≤ x / 100 := by
  let t := √(√x)
  have hx0 : 0 ≤ x := by linarith
  have ht2 : t^2 = √x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t^4 = x := by rw [show t^4=(t^2)^2 by ring, ht2,Real.sq_sqrt hx0]
  have ht : 1024 ≤ t := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    norm_num at hx ⊢
    exact hx
  have htlog : log x ≤ 4*t := by
    rw [←ht4,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (show 0<t by linarith)]
  have he := mul_le_mul_of_nonneg_left htlog (show 0 ≤ 2*√x by positivity)
  have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ t^3 by positivity)
  rw [←ht2] at he ⊢
  nlinarith only [he,hh,ht4,show 0≤t^3 by positivity]

/-- At every multiple of thirty above 2^40 the primorial beats twice the Mersenne number. -/
theorem primorial_lower (k : ℕ) (hk : 2^40 ≤ 30*k) :
    2*(2^(30*k)-1) < primorial (30*k) := by
  let m := 30*k
  have hm : 2^40 ≤ m := hk
  have hr : (2:ℝ)^40 ≤ (m : ℝ) := by exact_mod_cast hm
  have herr := error_bound hr
  have hpsi : (32*k : ℕ)*Real.log 2 ≤ Chebyshev.psi (m : ℝ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^(32*k))
      (show (2:ℝ)^(32*k) ≤ (Nat.lcmUpto m : ℝ) by exact_mod_cast lcm_lower k)
    simpa only [Real.log_pow] using h
  have ht := Chebyshev.psi_sub_theta_le (x := (m : ℝ)) (by linarith)
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at ht
  have hlog : Real.log ((2:ℝ)^(m+1)) < Real.log (primorial m) := by
    rw [Real.log_pow]
    dsimp [m] at *
    push_cast at *
    have hl := Real.log_two_gt_d9
    have hkpos : 1 ≤ (k:ℝ) := by linarith
    have hgap := mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0 ≤ Real.log 2 - 0.6 by linarith)
    nlinarith
  have hstrong : 2^(m+1) < primorial m := by
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos m)).mp hlog
  rw [pow_succ] at hstrong
  change 2*(2^m-1) < primorial m
  omega

end ChebyshevThirty

-- Step R1.H2: write m = 30 * k (30 divides primorial 127) and apply primorial_lower.
theorem OMA.solution : OMA.R_oeis_a396456_R1_H1_R1.H2 := by
  intro m hm hmul
  obtain ⟨k, rfl⟩ := dvd_trans (by decide +kernel : 30 ∣ primorial 127) hmul
  exact ChebyshevThirty.primorial_lower k
    ((show 2^40 ≤ primorial 127 by decide +kernel).trans (Nat.le_of_dvd hm hmul))
