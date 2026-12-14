import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1
import Mathlib

-- Credit: @mattdax
/-!
# Mass estimates for the weights in the proper-divisor decomposition

Remove odd primes from the set of available factors one at a time. The mass
removed at p is at most 1/(p-1) times the current mass, even when p divides
the remaining quotient. The reciprocal Euler product bounds the initial mass.

For the logarithmic sum use w(r) ≥ 1/r and the elementary bounds for the sum
of Λ(r)/r. The even terms supported on powers of 2 cost at most two.
-/

namespace OddMass
open Finset Filter
open scoped ArithmeticFunction
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.R1.H3.lean (via LTS Wiki)
-- Credit: @Oceanswave
private lemma prime_pow_div_dvd_factorial {p N : ℕ} (hp : p.Prime) :
    p ^ (N / p) ∣ N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ]
    have hdm : p * (N / p) + N % p = N := Nat.div_add_mod N p
    have hmod : N % p < p := Nat.mod_lt N hp.pos
    by_cases hd : p ∣ N + 1
    · obtain ⟨k, hk⟩ := hd
      have h1 : N / p < k := lt_of_mul_lt_mul_left (by omega : p * (N / p) < p * k) (Nat.zero_le p)
      have h2 : k ≤ N / p + 1 :=
        le_of_mul_le_mul_left (by rw [Nat.mul_add, mul_one]; omega : p * k ≤ p * (N / p + 1)) hp.pos
      have hq : (N + 1) / p = N / p + 1 := by
        rw [hk, Nat.mul_div_cancel_left _ hp.pos]; omega
      rw [hq, pow_succ']; exact Nat.mul_dvd_mul ⟨k, hk⟩ ih
    · have hlt : N % p + 1 < p := by
        by_contra hge; exact hd ⟨N / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      have hq : (N + 1) / p = N / p := by
        rw [show N + 1 = (N % p + 1) + p * (N / p) by omega,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hlt, zero_add]
      rw [hq]; exact dvd_mul_of_dvd_right ih (N + 1)

private lemma prod_prime_pow_dvd {s : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ^ f p ∣ M) : (∏ p ∈ s, p ^ f p) ∣ M := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hap : a.Prime := hp a (Finset.mem_cons.mpr (Or.inl rfl))
    have hcop : (a ^ f a).Coprime (∏ p ∈ s, p ^ f p) := Nat.Coprime.prod_right fun p hp' =>
      ((Nat.coprime_primes hap (hp p (Finset.mem_cons.mpr (Or.inr hp')))).mpr
        (fun h => ha (h ▸ hp'))).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih (fun p hp' => hp p (Finset.mem_cons.mpr (Or.inr hp')))
          (fun p hp' => hd p (Finset.mem_cons.mpr (Or.inr hp'))))

private lemma sum_log_div_prime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) + Real.log 4 := by
  have hdvd : (∏ p ∈ Nat.primesLE N, p ^ (N / p)) ∣ N.factorial :=
    prod_prime_pow_dvd (fun _ hp => Nat.prime_of_mem_primesLE hp)
      (fun _ hp => prime_pow_div_dvd_factorial (Nat.prime_of_mem_primesLE hp))
  have hle_real : (∏ p ∈ Nat.primesLE N, (p : ℝ) ^ (N / p)) ≤ (N : ℝ) ^ N := by
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos N) hdvd).trans (Nat.factorial_le_pow N)
  have hlog := Real.log_le_log (Finset.prod_pos fun _ hp =>
    pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos) _) hle_real
  rw [Real.log_prod fun _ hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero),
      Real.log_pow] at hlog
  simp_rw [Real.log_pow] at hlog
  have hstep : ∑ p ∈ Nat.primesLE N, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
    have hdm := Nat.div_add_mod N p; have hmlt := Nat.mod_lt N hp_prime.pos
    have hreal : (N : ℝ) ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) := by
      exact_mod_cast (by omega : N ≤ p * (N / p) + p)
    rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
    linarith [show (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) = (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) by ring]
  have hexpand : ∑ p ∈ Nat.primesLE N, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
      (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have htheta : ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) ≤ Real.log 4 * (N : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]; exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (N : ℝ))

private lemma sum_Ico_sub_eq {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private lemma abel_sum_Icc (a : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Icc 3 N, a k / Real.log (k : ℝ) =
      (∑ j ∈ Finset.Icc 3 N, a j) / Real.log (N : ℝ) +
        ∑ k ∈ Finset.Ico 3 N,
          (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Ico_succ_top hN, ih]; push_cast; ring

private lemma sum_inv_primes_Icc_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + 3 := by
  let a : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  have hrew : ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 3 N, a k / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only [a]; split_ifs with hp
    · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 1 < k)
      field_simp [(Real.log_pos hk1).ne', (by linarith : (k : ℝ) ≠ 0)]
    · simp
  have hB : ∀ k, 3 ≤ k → ∑ j ∈ Finset.Icc 3 k, a j ≤ Real.log (k : ℝ) + Real.log 4 := by
    intro k hk
    rw [show ∑ j ∈ Finset.Icc 3 k, a j =
        ∑ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) by rw [Finset.sum_filter]]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
        (Nat.cast_nonneg p))).trans (sum_log_div_prime_le k (by omega))
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogN : (1 : ℝ) < Real.log (N : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hhead : (∑ j ∈ Finset.Icc 3 N, a j) / Real.log (N : ℝ) ≤
      1 + Real.log 4 / Real.log (N : ℝ) := by
    calc (∑ j ∈ Finset.Icc 3 N, a j) / Real.log (N : ℝ)
        ≤ (Real.log (N : ℝ) + Real.log 4) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (hB N hN) (by linarith)
      _ = 1 + Real.log 4 / Real.log (N : ℝ) := by rw [add_div, div_self (by linarith)]
  have htail : ∑ k ∈ Finset.Ico 3 N,
      (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
        Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico 3 N,
        (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            Real.log 4 * (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) := fun k hk => by
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlk_pos : 0 < Real.log (k : ℝ) := by
        linarith [hlog3.trans_le (Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk3))]
      have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
      have hlk1_pos : 0 < Real.log ((k : ℝ) + 1) := by linarith
      have h1 := mul_le_mul_of_nonneg_right (hB k hk3)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk1))
      have h2 : 1 - (Real.log ((k : ℝ) + 1) / Real.log (k : ℝ))⁻¹ ≤
          Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)) := by
        rw [← Real.log_div hlk1_pos.ne' hlk_pos.ne']
        exact Real.one_sub_inv_le_log_of_pos (div_pos hlk1_pos hlk_pos)
      have h3 : (Real.log (k : ℝ) + Real.log 4) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
          (1 - (Real.log ((k : ℝ) + 1) / Real.log (k : ℝ))⁻¹) +
            Real.log 4 * (-(1 / Real.log ((k : ℝ) + 1)) - -(1 / Real.log (k : ℝ))) := by
        rw [inv_div]; field_simp [hlk_pos.ne', hlk1_pos.ne']; ring
      push_cast; linarith
    calc ∑ k ∈ Finset.Ico 3 N,
            (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))
        ≤ (∑ k ∈ Finset.Ico 3 N, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          Real.log 4 * ∑ k ∈ Finset.Ico 3 N, (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
      _ = (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
          Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) := by
          rw [sum_Ico_sub_eq hN (fun k => Real.log (Real.log (k : ℝ))),
            sum_Ico_sub_eq hN (fun k => -(1 / Real.log (k : ℝ)))]; norm_num; ring
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4_div3 : Real.log 4 * (1 / Real.log 3) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr hlog3.le)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]
  have hll3_nn : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg hlog3.le
  rw [hrew, abel_sum_Icc a N hN]
  linarith [show Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) =
    Real.log 4 * (1 / Real.log 3) - Real.log 4 / Real.log (N : ℝ) by ring]

private lemma prod_one_sub_inv_pred_ge (N : ℕ) (hN : 3 ≤ N) :
    Real.exp (-5) / Real.log (N : ℝ) ≤
      ∏ q ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) := by
  let S := (Finset.Icc 3 N).filter Nat.Prime
  let extra : ℕ → ℝ := fun k => if k = 3 then 1 else 2 * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1))
  have hpos : ∀ q ∈ S, 0 < 1 - 1 / ((q : ℝ) - 1) := fun q hq => by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hlt : (1 : ℝ) / ((q : ℝ) - 1) < 1 := (div_lt_one (by linarith : (0 : ℝ) < (q : ℝ) - 1)).mpr (by linarith)
    linarith
  have hterm : ∀ q ∈ S, -Real.log (1 - 1 / ((q : ℝ) - 1)) ≤ (1 : ℝ) / (q : ℝ) + extra q := by
    intro q hq
    have hq3N : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    dsimp only [extra]; by_cases hq3 : q = 3
    · subst hq3; rw [if_pos rfl, show (1 : ℝ) - 1 / (((3 : ℕ) : ℝ) - 1) = (2 : ℝ)⁻¹ by norm_num,
        Real.log_inv, neg_neg]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢; linarith
    · rw [if_neg hq3]
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
      have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      rw [show 1 - 1 / ((q : ℝ) - 1) = (((q : ℝ) - 1) / ((q : ℝ) - 2))⁻¹ by
        rw [inv_div]; field_simp [hq1.ne']; ring, Real.log_inv, neg_neg]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq1 hq2)
      have h2 : (1 / (q : ℝ) + 2 * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1))) -
            (((q : ℝ) - 1) / ((q : ℝ) - 2) - 1) = 2 / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) := by
        field_simp [hq0.ne', hq1.ne', hq2.ne']; ring
      have h3 : (0 : ℝ) ≤ 2 / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) := by positivity
      linarith
  have hextra_sum : ∑ q ∈ S, extra q ≤ 2 := by
    have hle1 : ∑ q ∈ S, extra q ≤ ∑ k ∈ Finset.Icc 3 N, extra k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ => ?_
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [extra]; split_ifs with h
      · norm_num
      · have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (k : ℝ) - 2) (by linarith : (k : ℝ) - 2 ≤ (k : ℝ) - 1)]
    have hsplit : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htail_le : ∑ k ∈ Finset.Icc 4 N, extra k ≤ 1 := by
      by_cases hN4 : 4 ≤ N
      · rw [show Finset.Icc 4 N = Finset.Ico 4 (N + 1) by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
        have hcongr : ∑ k ∈ Finset.Ico 4 (N + 1), extra k =
            2 * ∑ k ∈ Finset.Ico 4 (N + 1), (-(1 / (((k + 1 : ℕ) : ℝ) - 2)) - -(1 / ((k : ℝ) - 2))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
          dsimp only [extra]; rw [if_neg (by omega)]; push_cast; ring
        rw [hcongr, sum_Ico_sub_eq (by omega : 4 ≤ N + 1) (fun k => -(1 / ((k : ℝ) - 2)))]
        have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) - 2 := by
          push_cast; linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN4]
        have hinv_nn : 0 ≤ 1 / (((N + 1 : ℕ) : ℝ) - 2) := by positivity
        rw [show (1 : ℝ) / (((4 : ℕ) : ℝ) - 2) = 1 / 2 by norm_num]; linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
    rw [hsplit, Finset.sum_insert (by simp)] at hle1
    linarith [show extra 3 = 1 by simp [extra]]
  have hsum_neg : -∑ q ∈ S, Real.log (1 - 1 / ((q : ℝ) - 1)) ≤ Real.log (Real.log (N : ℝ)) + 5 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ q ∈ S, -Real.log (1 - 1 / ((q : ℝ) - 1))
        ≤ (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) + ∑ q ∈ S, extra q := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
      _ ≤ (Real.log (Real.log (N : ℝ)) + 3) + 2 := add_le_add (sum_inv_primes_Icc_le N hN) hextra_sum
      _ = Real.log (Real.log (N : ℝ)) + 5 := by ring
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexp_eq : Real.exp (-(Real.log (Real.log (N : ℝ)) + 5)) = Real.exp (-5) / Real.log (N : ℝ) := by
    rw [show -(Real.log (Real.log (N : ℝ)) + 5) = -5 + -Real.log (Real.log (N : ℝ)) by ring,
      Real.exp_add, Real.exp_neg (Real.log (Real.log (N : ℝ))), Real.exp_log hlogN_pos, div_eq_mul_inv]
  have hprod_eq : ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) =
      Real.exp (∑ q ∈ S, Real.log (1 - 1 / ((q : ℝ) - 1))) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun q hq => (Real.exp_log (hpos q hq)).symm
  rw [← hexp_eq, hprod_eq]
  exact Real.exp_le_exp.mpr (by linarith)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.R1.H1.lean (via LTS Wiki)
-- Logarithmic von Mangoldt sum from the shifted-prime Brun sieve.
open Real
private lemma log_factorial_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (Nat.zero_le n)]
    exact add_comm _ _

private lemma log_factorial_eq_vonMangoldt_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hi'.1, (Nat.le_of_dvd hi'.1 hd).trans hi'.2⟩, hd⟩
      · exact fun ⟨_, hd⟩ => ⟨hd, hi'.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

private def mangoldtSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

private lemma mangoldtSum_bounds {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ mangoldtSum n ∧ mangoldtSum n ≤ log (n : ℝ) + 7 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) * log (n : ℝ) - n ≤ log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
    linarith [log_natCast_nonneg n]
  have h₂ : log (n.factorial : ℝ) ≤ (n : ℝ) * log (n : ℝ) := by
    rw [log_factorial_eq_sum]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 n, log (n : ℝ) := sum_le_sum fun d hd =>
        log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1) (by exact_mod_cast (mem_Ioc.mp hd).2)
      _ = _ := by simp
  have hψ : ∑ d ∈ Ioc 0 n, Λ d ≤ 7 * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simp only [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hnR.le)
  have he : (n : ℝ) * mangoldtSum n = ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d) := by
    rw [mangoldtSum, mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hl : log (n.factorial : ℝ) ≤ (n : ℝ) * mangoldtSum n := by
    rw [he, log_factorial_eq_vonMangoldt_sum]
    exact sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hu : (n : ℝ) * mangoldtSum n ≤ log (n.factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
    rw [he, log_factorial_eq_vonMangoldt_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have hdpos := (mem_Ioc.mp hd).1
    rw [div_le_iff₀ (by exact_mod_cast hdpos)]
    have h := (Nat.lt_mul_div_succ n hdpos).le
    exact_mod_cast (by simpa [mul_comm] using h : n ≤ (n / d + 1) * d)
  constructor <;> apply le_of_mul_le_mul_left _ hnR <;> linarith


end
end OddMass

namespace OddMass
open Finset Filter
open scoped ArithmeticFunction
noncomputable section

private def w (r : ℕ) : ℝ :=
  ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)

private lemma w_nonneg (r : ℕ) : 0 ≤ w r :=
  (OMA.R_TwinPrimes_twin_primes_R3_H2_R1.weight_facts w (fun _ => rfl)).1 r

private lemma w_mul_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    w (p*k) = (1 / ((p : ℝ) - 1)) * w k := by
  have h := (OMA.R_TwinPrimes_twin_primes_R3_H2_R1.weight_facts w (fun _ => rfl)).2
    p k hp.squarefree hk
  rw [h, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  ring

private def sift (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ioc 0 M).filter (fun k => Odd k ∧ ∀ q ∈ S, ¬ q ∣ k)

private lemma mem_sift {M k : ℕ} {S : Finset ℕ} :
    k ∈ sift M S ↔ (0 < k ∧ k ≤ M) ∧ Odd k ∧ ∀ q ∈ S, ¬q ∣ k := by
  simp only [sift, mem_filter, mem_Ioc]

private lemma remove_prime {M p : ℕ} {S : Finset ℕ} (hp : p.Prime) :
    (∑ k ∈ sift M S, w k) * (1 - 1 / ((p : ℝ) - 1)) ≤
      ∑ k ∈ sift M (insert p S), w k := by
  let T := sift M S
  let A := T.filter (fun n => p ∣ n)
  have hf : T.filter (fun n => ¬ p ∣ n) = sift M (insert p S) := by
    ext n
    simp only [T, mem_filter, mem_sift, forall_mem_insert]
    tauto
  have hsub : A ⊆ T.image (fun k => p*k) := by
    intro r hr
    obtain ⟨hm,k,rfl⟩ := mem_filter.mp hr
    obtain ⟨hi,ho,hs⟩ := mem_sift.mp hm
    have hj : k ∣ p*k := dvd_mul_left k p
    have hko := Odd.of_dvd_nat ho hj
    refine mem_image.mpr ⟨k, mem_sift.mpr ⟨⟨hko.pos, (Nat.le_of_dvd hi.1 hj).trans hi.2⟩,
      hko, ?_⟩, rfl⟩
    exact fun q hq h => hs q hq (h.trans hj)
  have hle : (∑ r ∈ A, w r) ≤ (1 / ((p:ℝ)-1)) * (∑ k ∈ T, w k) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => w_nonneg r)) ?_
    rw [sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h), mul_sum]
    exact le_of_eq (sum_congr rfl fun k hk => w_mul_prime hp (mem_sift.mp hk).1.1)
  have he := sum_filter_add_sum_filter_not T (fun n => p ∣ n) w
  rw [hf] at he
  change (∑ k ∈ T, w k) * _ ≤ _
  change (∑ r ∈ A, w r) + _ = _ at he
  linarith only [he, hle]

private lemma sift_bound (M : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 3 ≤ p ∧ p.Prime) :
    (∑ r ∈ (Ioc 0 M).filter (fun r => Odd r), w r) *
      (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) ≤ ∑ r ∈ sift M S, w r := by
  induction S using Finset.induction_on with
  | empty => simp [sift]
  | @insert p S hp ih =>
    obtain ⟨hp3, hpr⟩ := hS p (mem_insert_self _ _)
    have h : 0 ≤ (1 - 1 / ((p : ℝ) - 1)) := by
      have : (3:ℝ) ≤ p := by exact_mod_cast hp3
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ) - 1)).mpr (by linarith))
    rw [prod_insert hp, mul_comm (1 - 1 / ((p : ℝ) - 1)), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih (fun q hq => hS q (mem_insert_of_mem hq))) h).trans
      (remove_prime hpr)

private lemma mass_upper {M : ℕ} (hM : 3 ≤ M) :
    ∑ r ∈ (Ioc 0 M).filter (fun r => Odd r), w r ≤ Real.exp 5 * Real.log M := by
  let S := (Icc 3 M).filter Nat.Prime
  have ht : sift M S = {1} := by
    ext r
    rw [mem_sift, mem_singleton]
    constructor
    · rintro ⟨hi,ho,hs⟩
      by_contra h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      have hp2 := Odd.ne_two_of_dvd_nat ho hd
      have hp3 := hp.two_le
      exact hs p (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
        (Nat.le_of_dvd hi.1 hd).trans hi.2⟩, hp⟩) hd
    · rintro rfl
      exact ⟨⟨by decide, by omega⟩, odd_one, fun q hq => (mem_filter.mp hq).2.not_dvd_one⟩
  have hu := sift_bound M S (by
    intro p hp
    exact ⟨(mem_Icc.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
  rw [ht, sum_singleton, show w 1 = 1 by simp [w]] at hu
  have hx := (mul_le_mul_of_nonneg_left (prod_one_sub_inv_pred_ge M hM)
    (sum_nonneg fun k _ => w_nonneg k)).trans hu
  have hl : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  rw [Real.exp_neg] at hx
  field_simp at hx
  linarith only [hx]

end
end OddMass

namespace OddMass
open Finset Filter
open scoped ArithmeticFunction
noncomputable section

private lemma one_div_le_w {r : ℕ} (hr : 0 < r) : 1 / (r:ℝ) ≤ w r := by
  have hprod : ∏ q ∈ r.primeFactors, q ^ r.factorization q = r := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hr.ne'
  calc
    _ = ∏ q ∈ r.primeFactors, (1 / (q:ℝ)) ^ r.factorization q := by
      conv_lhs => rw [← hprod]
      simp [Nat.cast_prod, prod_inv_distrib]
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro q hq
      have hq1 : 1 < (q:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
      exact pow_le_pow_left₀ (by positivity)
        (one_div_le_one_div_of_le (by linarith) (by linarith)) _

private lemma even_bound (a M : ℕ) :
    (∑ n ∈ Ioc a M with ¬ Odd n, Λ n / (n:ℝ)) ≤ 2 := by
  let S := (Ioc a M).filter (fun n => ¬ Odd n)
  let F : ℕ → ℝ := fun n => Λ n / (n:ℝ)
  have hsub : S.filter (fun n => F n ≠ 0) ⊆ (range M).image (fun j => 2^j) := by
    intro n hn
    obtain ⟨hi,hf⟩ := mem_filter.mp hn
    have hΛ : Λ n ≠ 0 := by intro h; exact hf (by simp [F, h])
    obtain ⟨p,k,hp,hk,rfl⟩ :=
      (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hd : 2 ∣ p^k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mem_filter.mp hi).2)
    have he : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow hd)).symm
    subst p
    exact mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_two_pow_self.trans_le
      (mem_Ioc.mp (mem_filter.mp hi).1).2), rfl⟩
  have hge := geom_sum_Ico_le_of_lt_one (m := 0) (n := M)
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  rw [← range_eq_Ico] at hge
  change (∑ n ∈ S, F n) ≤ 2
  rw [← sum_filter_ne_zero]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))) ?_
  rw [sum_image (by
    intro i _ j _ h
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h)]
  refine le_trans (b := ∑ k ∈ range M, (2:ℝ)⁻¹ ^ k) ?_ (by norm_num at hge ⊢; exact hge)
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k = 0
  · simp [F, hk]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold F
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_pow,
    Nat.cast_ofNat, inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma mass_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 10 ≤ ∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r), w r * Λ r := by
  have hle := Nat.le_self_pow (by decide : 2 ≠ 0) N
  have hs : Ioc 0 N ⊆ Ioc 0 (N^2) := Ioc_subset_Ioc_right hle
  have hdiff : Ioc 0 (N^2) \ Ioc 0 N = Ioc N (N^2) := by
    refine Finset.ext fun r => ?_
    rw [Finset.mem_sdiff,mem_Ioc,mem_Ioc,mem_Ioc]
    omega
  have h := sum_sdiff (f := fun r : ℕ => Λ r / (r:ℝ)) hs
  rw [hdiff] at h
  change (∑ r ∈ Ioc N (N^2), Λ r / (r:ℝ)) + mangoldtSum N = mangoldtSum (N^2) at h
  have hu := (mangoldtSum_bounds (n := N) hN).2
  have hl := (mangoldtSum_bounds (n := N^2) (by positivity)).1
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have hp := sum_filter_add_sum_filter_not (Ioc N (N^2)) Odd (fun r : ℕ => Λ r / (r:ℝ))
  refine le_trans (b := ∑ r ∈ Ioc N (N^2) with Odd r, Λ r / (r:ℝ)) ?_ ?_
  · linarith only [hl,hu,h,hp,even_bound N (N^2)]
  apply sum_le_sum
  intro r hr
  have hd := one_div_le_w (mem_filter.mp hr).2.pos
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hd ArithmeticFunction.vonMangoldt_nonneg

theorem weighted_mertens : OMA.R_TwinPrimes_twin_primes_R3_H2_R1.H2 := by
  refine ⟨2 * Real.exp 5 + 10, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with N hn
  constructor
  · have h := mass_upper (M := N^2) (by nlinarith)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
    refine h.trans ?_
    linarith only [Real.log_natCast_nonneg N]
  · exact le_trans (by linarith [Real.exp_pos 5]) (mass_lower (N := N) (by omega))

end
end OddMass

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1.H2 := OddMass.weighted_mertens
