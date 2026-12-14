import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R1

-- Step oeis-a067843.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a067843.R1.H2.R1.H3.R1
-- Credit: @sashaMSU

open scoped BigOperators

private def sixPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19}

private def eulerFactor (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private lemma eulerFactor_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    eulerFactor a ≤ eulerFactor b := by
  have hinv : (1 : ℚ) / b ≤ 1 / a :=
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  exact sub_le_sub_left (by simpa only [one_div] using hinv) 1

private lemma prod_factor_lower (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hcard : S.card ≤ 6) :
    (1 / 2 : ℚ) < ∏ p ∈ S, eulerFactor p := by
  have hsmall : ∀ i : Fin 19, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 → i.val ∈ sixPrimes := by
    unfold sixPrimes
    decide +kernel
  have hsize : sixPrimes.card = 6 := by decide
  have href (p : ℕ) (hp : p ∈ sixPrimes) : 1 ≤ p ∧ p ≤ 19 := by
    simp [sixPrimes] at hp
    omega
  have hlarge (p : ℕ) (hp : p ∈ S \ sixPrimes) : 19 ≤ p := by
    by_contra! h
    obtain ⟨hprime, htwo, hthree⟩ := hS p (Finset.mem_sdiff.mp hp).1
    exact (Finset.mem_sdiff.mp hp).2 (hsmall ⟨p, h⟩ hprime htwo hthree)
  let r := eulerFactor 19
  have hr : 0 ≤ r ∧ r ≤ 1 := by norm_num [r, eulerFactor]
  have hdiff : (S \ sixPrimes).card ≤ (sixPrimes \ S).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr (by simpa [hsize] using hcard)
  have hdifprod : (∏ p ∈ sixPrimes \ S, eulerFactor p) ≤ ∏ p ∈ S \ sixPrimes, eulerFactor p := by
    calc
      _ ≤ ∏ _p ∈ sixPrimes \ S, r := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp' := (href p (Finset.mem_sdiff.mp hp).1).1
          simpa [eulerFactor] using eulerFactor_le (by decide : 0 < 1) hp'
        · exact eulerFactor_le (lt_of_lt_of_le Nat.zero_lt_one (href p (Finset.mem_sdiff.mp hp).1).1)
            (href p (Finset.mem_sdiff.mp hp).1).2
      _ = r ^ (sixPrimes \ S).card := by rw [Finset.prod_const]
      _ ≤ r ^ (S \ sixPrimes).card := pow_le_pow_of_le_one hr.1 hr.2 hdiff
      _ = ∏ _p ∈ S \ sixPrimes, r := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hr.1) (fun p hp => eulerFactor_le (by decide) (hlarge p hp))
  have hcommon : 0 ≤ ∏ p ∈ S ∩ sixPrimes, eulerFactor p := by
    refine Finset.prod_nonneg fun p hp => ?_
    simpa [eulerFactor] using
      eulerFactor_le (by decide : 0 < 1) (href p (Finset.mem_inter.mp hp).2).1
  calc
    (1 / 2 : ℚ) < ∏ p ∈ sixPrimes, eulerFactor p := by
      norm_num [sixPrimes, eulerFactor, Finset.prod_insert]
    _ = (∏ p ∈ sixPrimes \ S, eulerFactor p) * ∏ p ∈ S ∩ sixPrimes, eulerFactor p := by
      simpa only [Finset.sdiff_inter_self_right] using
        (Finset.prod_sdiff (f := eulerFactor) (Finset.inter_subset_right : S ∩ sixPrimes ⊆ sixPrimes)).symm
    _ ≤ (∏ p ∈ S \ sixPrimes, eulerFactor p) * ∏ p ∈ S ∩ sixPrimes, eulerFactor p :=
      mul_le_mul_of_nonneg_right hdifprod hcommon
    _ = ∏ p ∈ S, eulerFactor p := by
      simpa only [Finset.sdiff_inter_self_left] using
        Finset.prod_sdiff (f := eulerFactor) (Finset.inter_subset_left : S ∩ sixPrimes ⊆ S)

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H3_R1.H2 := by
  intro N hodd hthree hN hcard
  have hprod := prod_factor_lower N.primeFactors (fun p hp => by
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · rintro rfl
      exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    · rintro rfl
      exact hthree (Nat.dvd_of_mem_primeFactors hp)) hcard
  have hpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmul := mul_lt_mul_of_pos_left hprod hpos
  have hbound : (N : ℚ) < 2 * (Nat.totient N : ℚ) := by
    rw [Nat.totient_eq_mul_prod_factors]
    change (N : ℚ) < 2 * ((N : ℚ) * ∏ p ∈ N.primeFactors, eulerFactor p)
    linarith
  exact_mod_cast hbound

