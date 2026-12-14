import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5_H2_R1

open Finset Nat

private lemma first_exponent {Y p : ℕ} (hp : p.Prime) :
    Y / p ≤ Y.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p Y))]
  by_cases hb : 1 ≤ Nat.log p Y
  · have hm : 1 ∈ Ico 1 ((Nat.log p Y).succ) := mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hb⟩
    simpa only [pow_one] using
      (Finset.single_le_sum (f := fun i : ℕ => Y / p ^ i) (fun i _ => Nat.zero_le _) hm)
  · have hy : Y < p := by simpa only [pow_one] using (Nat.lt_pow_of_log_lt hp.one_lt (by omega : Nat.log p Y < 1))
    rw [Nat.div_eq_of_lt hy]
    exact Nat.zero_le _

private lemma prime_log_weight (Y B : ℕ) (hY : 2 ≤ Y) :
    ∑ p ∈ (Ioc B Y).filter Nat.Prime, Real.log (p : ℝ) / p ≤ 2 * Real.log (Y : ℝ) := by
  classical
  let S := (Ioc B Y).filter Nat.Prime
  let P := Y.factorial.primeFactors
  have hy : 0 < (Y : ℝ) := by positivity
  have hsub : S ⊆ P := by
    intro p hp
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos (mem_Ioc.mp hI).2,
      Nat.factorial_ne_zero _⟩
  have hprod : ∏ p ∈ P, p ^ Y.factorial.factorization p = Y.factorial := by
    simpa only [P, Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero Y))
  have hlogprod : ∑ p ∈ P, (Y.factorial.factorization p : ℝ) * Real.log p = Real.log (Y.factorial : ℝ) := by
    have hprod' : ∏ p ∈ P, (p : ℝ) ^ Y.factorial.factorization p = (Y.factorial : ℝ) := by exact_mod_cast hprod
    rw [← hprod', Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    simp only [Real.log_pow]
  have hfac : Real.log (Y.factorial : ℝ) ≤ Y * Real.log (Y : ℝ) := by
    have hpos : (0 : ℝ) < Y.factorial := by exact_mod_cast Nat.factorial_pos Y
    have hpow : (Y.factorial : ℝ) ≤ (Y : ℝ) ^ Y := by exact_mod_cast Nat.factorial_le_pow Y
    simpa only [Real.log_pow] using Real.log_le_log hpos hpow
  have hlocal (p : ℕ) (hp : p ∈ S) :
      (Y : ℝ) * (Real.log p / p) ≤ 2 * ((Y.factorial.factorization p : ℝ) * Real.log p) := by
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    have hpY := (mem_Ioc.mp hI).2
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hq : 1 ≤ Y / p := (Nat.le_div_iff_mul_le hprime.pos).2 (by simpa using hpY)
    have he := Nat.mod_add_div Y p
    have hm := Nat.mod_lt Y hprime.pos
    have hq' := Nat.mul_le_mul_left p hq
    have hll : Y ≤ 2 * (p * (Y / p)) := by omega
    have hreal : (Y : ℝ) ≤ 2 * ((p : ℝ) * ((Y / p : ℕ) : ℝ)) := by exact_mod_cast hll
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have hh : ((Y / p : ℕ) : ℝ) ≤ Y.factorial.factorization p := by exact_mod_cast first_exponent (Y := Y) hprime
    calc
      (Y : ℝ) * (Real.log p / p) = (Y / (p : ℝ)) * Real.log p := by ring
      _ ≤ (2 * ((Y / p : ℕ) : ℝ)) * Real.log p := by
        apply mul_le_mul_of_nonneg_right _ hl
        apply (div_le_iff₀ hp0).2
        simpa only [mul_assoc, mul_comm (((Y / p : ℕ) : ℝ)) (p : ℝ)] using hreal
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hh hl]
  change ∑ p ∈ S, Real.log (p : ℝ) / p ≤ _
  apply le_of_mul_le_mul_left _ hy
  calc
    (Y : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / p) ≤
        2 * ∑ p ∈ S, (Y.factorial.factorization p : ℝ) * Real.log p := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_le_sum hlocal
    _ ≤ 2 * ∑ p ∈ P, (Y.factorial.factorization p : ℝ) * Real.log p := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro p hp _
          exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ ≤ (Y : ℝ) * (2 * Real.log Y) := by rw [hlogprod]; linarith

private lemma digit_term (Y T u p : ℕ) (hY : 2 ≤ Y) (hu : 0 < u) (hp : 3 ≤ p) :
    let r := Nat.log p (Y ^ u)
    (((T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r : ℕ) : ℝ) ≤
      (2 * (T : ℝ) / (u * Real.log Y)) * (Real.log p / p) + (Y : ℝ) ^ u := by
  dsimp only
  let r := Nat.log p (Y ^ u)
  let b := (p + 1) / 2
  change (((T / p ^ (r + 1) + 1) * b ^ r : ℕ) : ℝ) ≤ _
  have hp0 : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hy1 : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hlu : 0 < (u : ℝ) * Real.log Y := mul_pos (by positivity) (Real.log_pos hy1)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hrr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hb : (b : ℝ) ≤ (2 / 3 : ℝ) * p := by
    have h := (Nat.cast_div_le (α := ℝ) (m := p + 1) (n := 2))
    push_cast at h
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp only [b]; linarith
  have hratio : (b : ℝ) / p ≤ 2 / 3 := (div_le_iff₀ hp0).2 hb
  have hbpow : (b : ℝ) ^ r ≤ (Y : ℝ) ^ u := by
    calc
      (b : ℝ) ^ r ≤ (p : ℝ) ^ r := by
        have hbp : (b : ℝ) ≤ p := hb.trans (mul_le_of_le_one_left hp0.le (by norm_num))
        exact pow_le_pow_left₀ (by positivity) hbp r
      _ ≤ (Y : ℝ) ^ u := by
        exact_mod_cast (Nat.pow_log_le_self p (pow_ne_zero _ (by omega : Y ≠ 0)))
  have hpow : ((2 / 3 : ℝ) ^ r) * ((r : ℝ) + 1) ≤ 2 := by
    have h := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) r
    norm_num only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
    have hh := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ r by positivity)
    rw [← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow] at hh
    nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ r by positivity]
  have hlog : (u : ℝ) * Real.log Y ≤ ((r : ℝ) + 1) * Real.log p := by
    have h : (Y : ℝ) ^ u ≤ (p : ℝ) ^ (r + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < p by omega) (Y ^ u)).le
    have hh := Real.log_le_log (pow_pos (lt_trans zero_lt_one hy1) _) h
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using hh
  have hdecay : ((b : ℝ) / p) ^ r ≤ (2 / ((u : ℝ) * Real.log Y)) * Real.log p := by
    have hpw : ((b : ℝ) / p) ^ r ≤ (2 / 3 : ℝ) ^ r := by gcongr
    apply hpw.trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hlu]
    calc
      (2 / 3 : ℝ) ^ r * ((u : ℝ) * Real.log Y) ≤ (2 / 3 : ℝ) ^ r * (((r : ℝ) + 1) * Real.log p) := by gcongr
      _ = ((2 / 3 : ℝ) ^ r * ((r : ℝ) + 1)) * Real.log p := by ring
      _ ≤ _ := by gcongr
  have hfloor : ((T / p ^ (r + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (r + 1) := by
    simpa only [Nat.cast_pow] using (Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ (r + 1)))
  push_cast
  calc
    (((T / p ^ (r + 1) : ℕ) : ℝ) + 1) * (b : ℝ) ^ r ≤
        ((T : ℝ) / (p : ℝ) ^ (r + 1) + 1) * (b : ℝ) ^ r := by gcongr
    _ = ((T : ℝ) / p) * ((b : ℝ) / p) ^ r + (b : ℝ) ^ r := by
        rw [div_pow, pow_succ]
        field_simp [hp0.ne']
    _ ≤ ((T : ℝ) / p) * ((2 / ((u : ℝ) * Real.log Y)) * Real.log p) + (Y : ℝ) ^ u := by gcongr
    _ = _ := by ring

private lemma digits_total (Y T u B : ℕ) (hB : 2 ≤ B) (hY : B ≤ Y) (hu : 0 < u)
    (hT : Y ^ (u + 2) ≤ T) :
    let R (p : ℕ) := Nat.log p (Y ^ u)
    ((∑ p ∈ (Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p : ℕ) : ℝ) ≤
          4 * (T : ℝ) / u + (T : ℝ) / Y := by
  let S := (Ioc B Y).filter Nat.Prime
  have hy : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hly := Real.log_pos hy
  have hu0 : (0 : ℝ) < u := by positivity
  have hden : 0 < (u : ℝ) * Real.log Y := mul_pos hu0 hly
  have hcard : S.card ≤ Y := by
    calc
      S.card ≤ (Ioc 0 Y).card := card_le_card (fun p hp => mem_Ioc.mpr
        ⟨by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
      _ = Y := by simp
  have hpower : (Y : ℝ) ^ (u + 2) ≤ T := by exact_mod_cast hT
  dsimp only
  rw [Nat.cast_sum]
  change (∑ p ∈ S, (((T / p ^ (Nat.log p (Y ^ u) + 1) + 1) * ((p + 1) / 2) ^ Nat.log p (Y ^ u) : ℕ) : ℝ)) ≤ _
  calc
    _ ≤ ∑ p ∈ S, ((2 * (T : ℝ) / (u * Real.log Y)) * (Real.log p / p) + (Y : ℝ) ^ u) := by
      apply Finset.sum_le_sum
      intro p hp
      exact digit_term Y T u p (hB.trans hY) hu (by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
    _ = (2 * (T : ℝ) / (u * Real.log Y)) * (∑ p ∈ S, Real.log p / p) + S.card * (Y : ℝ) ^ u := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (T : ℝ) / (u * Real.log Y)) * (2 * Real.log Y) + (T : ℝ) / Y := by
      apply _root_.add_le_add
      · exact mul_le_mul_of_nonneg_left (prime_log_weight Y B (hB.trans hY)) (by positivity)
      · apply (le_div_iff₀ (lt_trans zero_lt_one hy)).2
        rw [mul_assoc, ← pow_succ]
        have hcard' : (S.card : ℝ) ≤ Y := by exact_mod_cast hcard
        calc
          (S.card : ℝ) * (Y : ℝ) ^ (u + 1) ≤ (Y : ℝ) * (Y : ℝ) ^ (u + 1) :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
          _ = (Y : ℝ) ^ (u + 2) := (pow_succ' (Y : ℝ) (u + 1)).symm
          _ ≤ T := hpower
    _ = _ := by field_simp [hu0.ne', hly.ne']; ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R5_H2_R1.H1 := by
  intro k c hc
  let A := 8 * c * (k + 1)
  let B := A + 2 * k + 3
  let u := 8 * A
  let M := (k + 1).factorial * primorial B
  let T₀ := (2 * A) ^ 2 * M + 2 * A
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hAB : A ≤ B := by dsimp [B]; omega
  have hu : 2 ≤ u := by dsimp [u]; omega
  refine ⟨B, u, T₀, hB, by dsimp [B]; omega, hu, ?_⟩
  intro Y T hY hT₀ hT
  refine ⟨fun p => Nat.log p (Y ^ u), ?_⟩
  let S := (Ioc B Y).filter Nat.Prime
  let D := ∑ p ∈ S, (T / p ^ (Nat.log p (Y ^ u) + 1) + 1) * ((p + 1) / 2) ^ Nat.log p (Y ^ u)
  change c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + Y ^ 2 + (k + 1) * D) < T
  have hT2 : 2 * A ≤ T := le_trans (Nat.le_add_left _ _) hT₀
  have hTa : (2 * A) ^ 2 * M ≤ T := le_trans (Nat.le_add_right _ _) hT₀
  have hTA : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hAr : (0 : ℝ) < A := by positivity
  have hBr : (0 : ℝ) < B := by positivity
  have hYr : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hABr : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hAYr : (A : ℝ) ≤ Y := by exact_mod_cast (hAB.trans hY)
  have hTB : (((T / B : ℕ) : ℝ)) ≤ (T : ℝ) / A :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left hTA.le hAr hABr)
  have hsq : (Nat.sqrt (M * T) : ℝ) ^ 2 ≤ (M : ℝ) * T := by exact_mod_cast (Nat.sqrt_le' (M * T))
  have hTar : (2 * (A : ℝ)) ^ 2 * M ≤ T := by exact_mod_cast hTa
  have hadd1 : (1 : ℝ) ≤ (T : ℝ) / (2 * (A : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [one_mul] using (show (2 : ℝ) * A ≤ T by exact_mod_cast hT2)
  have hsqrt : (Nat.sqrt (M * T) : ℝ) ≤ (T : ℝ) / (2 * (A : ℝ)) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two, ← pow_two, div_pow]
    apply (le_div_iff₀ (show 0 < (2 * (A : ℝ)) ^ 2 by positivity)).2
    calc
      (↑(Nat.sqrt (M * T)) : ℝ) ^ 2 * (2 * (A : ℝ)) ^ 2 ≤ ((M : ℝ) * T) * (2 * (A : ℝ)) ^ 2 := by gcongr
      _ = ((2 * (A : ℝ)) ^ 2 * M) * T := by ring
      _ ≤ (T : ℝ) ^ 2 := by simpa only [pow_two] using (mul_le_mul_of_nonneg_right hTar hTA.le)
  have hs : (Nat.sqrt (M * T) : ℝ) + 1 ≤ (T : ℝ) / A := by
    calc
      _ ≤ (T : ℝ) / (2 * (A : ℝ)) + (T : ℝ) / (2 * (A : ℝ)) := add_le_add hsqrt hadd1
      _ = _ := by ring
  have hY2 : (Y : ℝ) ^ 2 ≤ (T : ℝ) / A := by
    apply (le_div_iff₀ hAr).2
    calc
      (Y : ℝ) ^ 2 * A ≤ (Y : ℝ) ^ 2 * Y := by gcongr
      _ = (Y : ℝ) ^ 3 := by ring
      _ ≤ T := by
        exact_mod_cast (le_trans (pow_le_pow_right' (show 1 ≤ Y by omega) (show 3 ≤ u + 2 by omega)) hT)
  have hD : (D : ℝ) ≤ 2 * ((T : ℝ) / A) := by
    refine (digits_total Y T u B hB hY (by omega) hT).trans ?_
    have h1 : (T : ℝ) / Y ≤ (T : ℝ) / A := div_le_div_of_nonneg_left hTA.le hAr hAYr
    have h2 : 4 * (T : ℝ) / u ≤ (T : ℝ) / A := by
      change 4 * (T : ℝ) / (↑(8 * A : ℕ) : ℝ) ≤ _
      push_cast
      have he : 4 * (T : ℝ) / (8 * A) = ((T : ℝ) / A) / 2 := by ring
      rw [he]
      linarith [show 0 ≤ (T : ℝ) / A by positivity]
    linarith
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ k by positivity]
  have hnon : 0 ≤ (T : ℝ) / A := by positivity
  have hYA : (Y : ℝ) ^ 2 ≤ ((k : ℝ) + 1) * ((T : ℝ) / A) := by
    exact hY2.trans (by simpa using mul_le_mul_of_nonneg_right hk hnon)
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  push_cast
  have hmid : (↑(T / B : ℕ) : ℝ) + (Nat.sqrt (M * T) : ℝ) + 1 ≤
      (T : ℝ) / A + (T : ℝ) / A := by linarith only [hTB, hs]
  have hfirst := mul_le_mul_of_nonneg_left hmid (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
  have hlast := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
  calc
    _ ≤ (c : ℝ) * (((k : ℝ) + 1) * ((T : ℝ) / A + (T : ℝ) / A) +
                    ((k : ℝ) + 1) * ((T : ℝ) / A) + ((k : ℝ) + 1) * (2 * ((T : ℝ) / A))) := by
          exact mul_le_mul_of_nonneg_left (_root_.add_le_add (_root_.add_le_add hfirst hYA) hlast) (by positivity)
    _ = (5 / 8 : ℝ) * T := by
          have hA' : (A : ℝ) = 8 * c * ((k : ℝ) + 1) := by dsimp [A]; push_cast; ring
          field_simp [hAr.ne']
          rw [hA']
          ring
    _ < T := by linarith
