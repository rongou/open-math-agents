import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R3
import Mathlib

/-!
The prime factorization of `Y!` bounds the sum of `log p / p` over primes up to `Y`
by `2 * log Y`. For `m = Nat.log p T - 1`, the inequality `Y ^ d ≤ T < p ^ (m + 2)`
gives `d * log Y ≤ (m + 2) * log p`. Combining this with `(m + 2) * (3 / 4) ^ m ≤ 3`
yields a digit-sieve sum of at most `12 * T / d`.
-/

open Finset

private lemma sum_log_div_prime_le {Y : ℕ} (hY : 0 < Y) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Y) :
    (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ 2 * Real.log (Y : ℝ) := by
  have hsub : S ⊆ Y.factorial.primeFactors := by
    intro p hp
    obtain ⟨hpP, hpY⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨hpP, hpP.dvd_factorial.mpr hpY, Y.factorial_ne_zero⟩
  have hsum : (∑ p ∈ S, (Y.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.log (Y.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    exact sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
  have hlog : Real.log (Y.factorial : ℝ) ≤ (Y : ℝ) * Real.log (Y : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Y.factorial_pos)
      (by exact_mod_cast Y.factorial_le_pow)
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Y by exact_mod_cast hY)).mp
  calc
    (Y : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / p) ≤
        2 * (∑ p ∈ S, (Y.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpP, hpY⟩ := hS p hp
      have hfactor : Y / p ≤ Y.factorial.factorization p := by
        rw [Nat.factorization_factorial hpP (Nat.lt_succ_self (Nat.log p Y))]
        have hmem : 1 ∈ Ico 1 ((Nat.log p Y).succ) :=
          mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hpP.one_lt hpY)⟩
        simpa only [pow_one] using
          (single_le_sum (f := fun i ↦ Y / p ^ i) (fun _ _ ↦ Nat.zero_le _) hmem)
      have hone : 1 ≤ Y / p := Nat.div_pos hpY hpP.pos
      have hmul : Y ≤ (2 * Y.factorial.factorization p) * p := by
        rw [mul_comm _ p]
        exact (Nat.lt_mul_div_succ Y hpP.pos).le.trans
          (Nat.mul_le_mul_left p (by omega))
      have hdiv : (Y : ℝ) / p ≤ 2 * (Y.factorial.factorization p : ℝ) := by
        apply (div_le_iff₀ (show (0 : ℝ) < p by exact_mod_cast hpP.pos)).mpr
        exact_mod_cast hmul
      calc
        (Y : ℝ) * (Real.log (p : ℝ) / p) = (Y : ℝ) / p * Real.log (p : ℝ) := by ring
        _ ≤ (2 * (Y.factorial.factorization p : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Real.log_natCast_nonneg p)
        _ = 2 * ((Y.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by ring
    _ ≤ 2 * Real.log (Y.factorial : ℝ) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 2 * ((Y : ℝ) * Real.log (Y : ℝ)) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (Y : ℝ) * (2 * Real.log (Y : ℝ)) := by ring

private lemma depth_decay (m : ℕ) : ((m : ℝ) + 3) * (3 / 4 : ℝ) ^ m ≤ 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      ((m : ℝ) + 1 + 3) * ((3 / 4 : ℝ) ^ m * (3 / 4)) =
          (((m : ℝ) + 4) * (3 / 4)) * (3 / 4 : ℝ) ^ m := by ring
      _ ≤ ((m : ℝ) + 3) * (3 / 4 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      _ ≤ 3 := ih

private lemma digit_term_le {Y T p d : ℕ} (hd : 0 < d) (hp : p.Prime) (hpY : p ≤ Y)
    (hYT : Y ^ d ≤ T) :
    (d : ℝ) * Real.log (Y : ℝ) *
        (((T / p ^ Nat.log p T + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) : ℕ) : ℝ) ≤
      6 * (T : ℝ) * (Real.log (p : ℝ) / p) := by
  let m := Nat.log p T - 1
  let q : ℕ := (p + 1) / 2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpT : p ≤ T := calc
    p = p ^ 1 := (pow_one _).symm
    _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos hd
    _ ≤ Y ^ d := Nat.pow_le_pow_left hpY _
    _ ≤ T := hYT
  have hT0 := hp.pos.trans_le hpT
  have hm : Nat.log p T = m + 1 := by
    have := Nat.log_pos hp.one_lt hpT
    dsimp only [m]
    omega
  have hPow : p ^ (m + 1) ≤ T := by
    rw [← hm]
    exact Nat.pow_log_le_self p hT0.ne'
  have hlt : T < p ^ (m + 2) := by
    simpa only [hm, Nat.succ_eq_add_one, Nat.add_assoc] using Nat.lt_pow_succ_log_self hp.one_lt T
  have hLog : (d : ℝ) * Real.log (Y : ℝ) ≤ ((m : ℝ) + 2) * Real.log (p : ℝ) := by
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast hp.pos.trans_le hpY
    have hpow : (Y : ℝ) ^ d ≤ (p : ℝ) ^ (m + 2) := by exact_mod_cast hYT.trans hlt.le
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] using
      Real.log_le_log (pow_pos hY0 d) hpow
  have hq : (q : ℝ) ≤ (3 / 4) * (p : ℝ) := by
    have hq' := Nat.cast_div_le (α := ℝ) (m := p + 1) (n := 2)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hq'
    dsimp only [q]
    linarith
  have hquot : ((T / p ^ (m + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((T : ℝ) / (p : ℝ) ^ (m + 1)) := by
    have hc : ((T / p ^ (m + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (m + 1) := by
      simpa only [Nat.cast_pow] using (Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ (m + 1)))
    have h1 : (1 : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (m + 1) := by
      rw [le_div_iff₀ (pow_pos hp0 _), one_mul]
      exact_mod_cast hPow
    push_cast
    linarith
  have hterm : (((T / p ^ (m + 1) + 1) * q ^ m : ℕ) : ℝ) ≤
      2 * ((T : ℝ) / p) * (3 / 4 : ℝ) ^ m := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (2 * ((T : ℝ) / (p : ℝ) ^ (m + 1))) * ((3 / 4 : ℝ) * p) ^ m :=
        mul_le_mul hquot (pow_le_pow_left₀ (Nat.cast_nonneg q) hq m) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow, pow_succ]
        field_simp [hp0.ne']
  have hdecay : ((m : ℝ) + 2) * (3 / 4 : ℝ) ^ m ≤ 3 :=
    (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 2 ≤ (m : ℝ) + 3)
      (by positivity : 0 ≤ (3 / 4 : ℝ) ^ m)).trans (depth_decay m)
  rw [hm, Nat.add_sub_cancel]
  change (d : ℝ) * Real.log (Y : ℝ) * (((T / p ^ (m + 1) + 1) * q ^ m : ℕ) : ℝ) ≤ _
  calc
    _ ≤ ((m : ℝ) + 2) * Real.log (p : ℝ) * (2 * ((T : ℝ) / p) * (3 / 4 : ℝ) ^ m) :=
      mul_le_mul hLog hterm (by positivity) (by positivity)
    _ = (((m : ℝ) + 2) * (3 / 4 : ℝ) ^ m) * (2 * ((T : ℝ) / p) * Real.log (p : ℝ)) := by ring
    _ ≤ 3 * (2 * ((T : ℝ) / p) * Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hdecay (by positivity)
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R3.H1 := by
  intro k D _
  let C := 4 * D * (k + 1)
  let r := 12 * C + 1
  refine ⟨r, by dsimp only [r]; omega, 2 * k + 2, le_rfl, ?_⟩
  intro T Y hY
  let S := (Ioc (2 * k + 2) Y).filter Nat.Prime
  let f (p : ℕ) := (T / p ^ Nat.log p T + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)
  change 4 * D * ((k + 1) * ∑ p ∈ S, f p) ≤ T
  rw [← mul_assoc]
  change C * (∑ p ∈ S, f p) ≤ T
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ Y :=
    ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  by_cases hsmall : Y ≤ 1
  · have hEmpty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (not_le_of_gt (hsmall.trans_lt (hS p hp).1.one_lt)) (hS p hp).2
    simp [hEmpty]
  have hlogY := Real.log_pos (show (1 : ℝ) < Y by exact_mod_cast lt_of_not_ge hsmall)
  have hscaled :
      ((r + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) * (∑ p ∈ S, (f p : ℝ)) ≤
        12 * (T : ℝ) * Real.log (Y : ℝ) := by
    calc
      _ ≤ 6 * (T : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / p) := by
        simp only [mul_sum]
        exact sum_le_sum (fun p hp ↦ digit_term_le (Nat.succ_pos r) (hS p hp).1 (hS p hp).2 hY)
      _ ≤ 6 * (T : ℝ) * (2 * Real.log (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_log_div_prime_le (by omega) hS) (by positivity)
      _ = _ := by ring
  have hsum : ((r + 1 : ℕ) : ℝ) * (∑ p ∈ S, (f p : ℝ)) ≤ 12 * (T : ℝ) := by
    apply (mul_le_mul_iff_left₀ hlogY).mp
    rwa [mul_right_comm _ _ (Real.log (Y : ℝ))]
  have hbound : (r + 1) * (∑ p ∈ S, f p) ≤ 12 * T := by
    rw [← Nat.cast_sum] at hsum
    exact_mod_cast hsum
  have hr : 12 * C ≤ r + 1 := by dsimp only [r]; omega
  have h12 := (Nat.mul_le_mul_right (∑ p ∈ S, f p) hr).trans hbound
  rw [mul_assoc] at h12
  omega
