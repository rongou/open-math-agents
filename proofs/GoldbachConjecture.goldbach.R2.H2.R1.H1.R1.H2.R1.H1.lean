import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1

-- Proof of GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R1.H1`

Proves the Selberg prime-factorization exchange identity for squarefree logarithmic totient sums
and the unconditional cutoff bound `58 ≤ ⌊√((2m) / ⌊√⌊√(2m)⌋⌋)⌋` for `m > 25000`.
-/

private lemma selberg_log_factorization (D N : ℕ) :
    (∑ d ∈ (Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d N ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) -
    (∑ d ∈ (Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d N ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
    ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (N * p) ∧ Squarefree k),
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)) := by
  let S := (Finset.Icc 2 D).filter (fun d => Nat.Coprime d N ∧ Squarefree d)
  let S1 := (Finset.Icc 2 D).filter
    (fun d => Nat.Coprime d N ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)
  let S0 := (Finset.Icc 2 D).filter
    (fun d => Nat.Coprime d N ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)
  let P := (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p N)
  let K : ℕ → Finset ℕ := fun p =>
    (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (N * p) ∧ Squarefree k)
  let g : ℕ → ℝ := fun d =>
    -((-1 : ℝ) ^ ArithmeticFunction.cardFactors d) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))
  have hS1 : S1 = S.filter (fun d => ArithmeticFunction.cardFactors d % 2 = 1) := by
    ext d
    simp only [S1, S, Finset.mem_filter]
    tauto
  have hS0 : S0 = S.filter (fun d => ¬ ArithmeticFunction.cardFactors d % 2 = 1) := by
    ext d
    simp only [S0, S, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, by omega⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, by omega⟩
  have hdiff :
      (∑ d ∈ S1, Real.log (d : ℝ) / (Nat.totient d : ℝ)) -
      (∑ d ∈ S0, Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
      ∑ d ∈ S, g d := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not S
      (fun d => ArithmeticFunction.cardFactors d % 2 = 1) g).symm
    rw [← hS1, ← hS0] at hsplit
    have h1 : ∑ d ∈ S1, g d = ∑ d ∈ S1, Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hmod : ArithmeticFunction.cardFactors d % 2 = 1 := (Finset.mem_filter.mp hd).2.2.2
      have hodd : Odd (ArithmeticFunction.cardFactors d) :=
        ⟨ArithmeticFunction.cardFactors d / 2, by omega⟩
      simp only [g, hodd.neg_one_pow]
      ring
    have h0 : ∑ d ∈ S0, g d = -(∑ d ∈ S0, Real.log (d : ℝ) / (Nat.totient d : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hmod : ArithmeticFunction.cardFactors d % 2 = 0 := (Finset.mem_filter.mp hd).2.2.2
      have heven : Even (ArithmeticFunction.cardFactors d) :=
        ⟨ArithmeticFunction.cardFactors d / 2, by omega⟩
      simp only [g, heven.neg_one_pow]
      ring
    rw [hsplit, h1, h0, sub_eq_add_neg]
  have hlog_expand :
      ∑ d ∈ S, g d =
      ∑ d ∈ S, ∑ p ∈ d.primeFactors,
        -((-1 : ℝ) ^ ArithmeticFunction.cardFactors d) *
          (Real.log (p : ℝ) / (Nat.totient d : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdIcc : d ∈ Finset.Icc 2 D := (Finset.mem_filter.mp hd).1
    have hsf : Squarefree d := (Finset.mem_filter.mp hd).2.2
    have hd0 : d ≠ 0 := by
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      omega
    have hprod_nat : ∏ p ∈ d.primeFactors, p = d := by
      calc ∏ p ∈ d.primeFactors, p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one]
        _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
    have hlog : Real.log (d : ℝ) = ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
      have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← hprod_nat]
        push_cast
        rfl
      rw [hcast, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp only [g, hlog, Finset.sum_div, Finset.mul_sum]
  calc
    (∑ d ∈ S1, Real.log (d : ℝ) / (Nat.totient d : ℝ)) -
      (∑ d ∈ S0, Real.log (d : ℝ) / (Nat.totient d : ℝ))
      = ∑ d ∈ S, g d := hdiff
    _ = ∑ d ∈ S, ∑ p ∈ d.primeFactors,
          -((-1 : ℝ) ^ ArithmeticFunction.cardFactors d) *
            (Real.log (p : ℝ) / (Nat.totient d : ℝ)) := hlog_expand
    _ = ∑ x ∈ S.sigma (fun d => d.primeFactors),
          -((-1 : ℝ) ^ ArithmeticFunction.cardFactors x.1) *
            (Real.log (x.2 : ℝ) / (Nat.totient x.1 : ℝ)) := Finset.sum_sigma' _ _ _
    _ = ∑ y ∈ P.sigma K,
          (Real.log (y.1 : ℝ) / ((y.1 - 1 : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors y.2 / (Nat.totient y.2 : ℝ)) := by
          refine Finset.sum_nbij'
            (fun x : Σ _ : ℕ, ℕ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
            (fun y : Σ _ : ℕ, ℕ => (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨d, p⟩ hx
            rw [Finset.mem_sigma] at hx ⊢
            obtain ⟨hd, hp⟩ := hx
            have hdIcc : d ∈ Finset.Icc 2 D := (Finset.mem_filter.mp hd).1
            have hdN : Nat.Coprime d N := (Finset.mem_filter.mp hd).2.1
            have hdsf : Squarefree d := (Finset.mem_filter.mp hd).2.2
            have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hdIcc).1
            have hdD : d ≤ D := (Finset.mem_Icc.mp hdIcc).2
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
            have hpk : p * (d / p) = d := Nat.mul_div_cancel' hpd
            have hkd : d / p ∣ d := ⟨p, by rw [mul_comm, hpk]⟩
            have hk_ne : d / p ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hpk
              omega
            have hk_le : d / p ≤ D / p :=
              (Nat.le_div_iff_mul_le hpp.pos).mpr (by rw [mul_comm, hpk]; exact hdD)
            have hkN : Nat.Coprime (d / p) N := hdN.coprime_dvd_left hkd
            have hkp : Nat.Coprime (d / p) p := (Nat.coprime_of_squarefree_mul (by rwa [hpk])).symm
            have hksf : Squarefree (d / p) := hdsf.squarefree_of_dvd hkd
            refine ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, le_trans (Nat.le_of_dvd (by omega) hpd) hdD⟩,
                hpp, hdN.coprime_dvd_left hpd⟩, ?_⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk_ne, hk_le⟩,
                Nat.coprime_mul_iff_right.mpr ⟨hkN, hkp⟩, hksf⟩
          · rintro ⟨p, k⟩ hy
            rw [Finset.mem_sigma] at hy ⊢
            obtain ⟨hp, hk⟩ := hy
            have hpIcc : p ∈ Finset.Icc 2 D := (Finset.mem_filter.mp hp).1
            have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
            have hpN : Nat.Coprime p N := (Finset.mem_filter.mp hp).2.2
            have hkIcc : k ∈ Finset.Icc 1 (D / p) := (Finset.mem_filter.mp hk).1
            have hkNp : Nat.Coprime k (N * p) := (Finset.mem_filter.mp hk).2.1
            have hksf : Squarefree k := (Finset.mem_filter.mp hk).2.2
            have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpIcc).1
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
            have hkD : k ≤ D / p := (Finset.mem_Icc.mp hkIcc).2
            have hpkD : p * k ≤ D := by
              rw [mul_comm]
              exact (Nat.le_div_iff_mul_le hpp.pos).mp hkD
            have hkN : Nat.Coprime k N := (Nat.coprime_mul_iff_right.mp hkNp).1
            have hpk_cop : Nat.Coprime p k := (Nat.coprime_mul_iff_right.mp hkNp).2.symm
            have hpksf : Squarefree (p * k) :=
              (Nat.squarefree_mul hpk_cop).mpr ⟨hpp.prime.squarefree, hksf⟩
            refine ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hpkD⟩,
                Nat.coprime_mul_iff_left.mpr ⟨hpN, hkN⟩, hpksf⟩, ?_⟩
            exact Nat.mem_primeFactors.mpr
              ⟨hpp, dvd_mul_right p k, mul_ne_zero hpp.ne_zero (Nat.one_le_iff_ne_zero.mp hk1)⟩
          · rintro ⟨d, p⟩ hx
            have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors (Finset.mem_sigma.mp hx).2
            simp only [Nat.mul_div_cancel' hpd]
          · rintro ⟨p, k⟩ hy
            have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).2.1
            simp only [Nat.mul_div_cancel_left k hpp.pos]
          · rintro ⟨d, p⟩ hx
            obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hx
            have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            have hdsf : Squarefree d := (Finset.mem_filter.mp hd).2.2
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
            have hpk : p * (d / p) = d := Nat.mul_div_cancel' hpd
            have hk_ne : d / p ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hpk
              omega
            have hpk_cop : Nat.Coprime p (d / p) := Nat.coprime_of_squarefree_mul (by rwa [hpk])
            have hΩ : ArithmeticFunction.cardFactors d =
                1 + ArithmeticFunction.cardFactors (d / p) := by
              conv_lhs => rw [← hpk]
              rw [ArithmeticFunction.cardFactors_mul hpp.ne_zero hk_ne,
                ArithmeticFunction.cardFactors_apply_prime hpp]
            have hφ : Nat.totient d = (p - 1) * Nat.totient (d / p) := by
              conv_lhs => rw [← hpk]
              rw [Nat.totient_mul hpk_cop, Nat.totient_prime hpp]
            dsimp only
            rw [hΩ, pow_add, pow_one, hφ, Nat.cast_mul, div_mul_div_comm]
            ring
    _ = ∑ p ∈ P, ∑ k ∈ K p,
          (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)) := by
          rw [Finset.sum_sigma']
    _ = ∑ p ∈ P, (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
          ∑ k ∈ K p, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm

private lemma cutoff_ge_58 {m : ℕ} (hm : 25000 < m) :
    58 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) := by
  set n := 2 * m
  set a := Nat.sqrt n
  set b := Nat.sqrt a
  have hn : 50002 ≤ n := by omega
  have ha1 : 223 ≤ a := Nat.le_sqrt.mpr (by omega)
  have hb1 : 14 ≤ b := Nat.le_sqrt.mpr (by omega)
  have hb_pos : 0 < b := by omega
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hb_pos]
  by_cases hb14 : b ≤ 14
  · omega
  · have hb15 : 15 ≤ b := by omega
    have hb2a : b * b ≤ a := Nat.sqrt_le a
    have ha2n : a * a ≤ n := Nat.sqrt_le n
    have hb4n : b * b * b * b ≤ n := by
      have h := le_trans (Nat.mul_le_mul hb2a hb2a) ha2n
      simpa only [Nat.mul_assoc] using h
    have h3364 : 58 * 58 ≤ b * b * b := by
      have h1 : 15 * 15 * 15 ≤ b * b * b :=
        Nat.mul_le_mul (Nat.mul_le_mul hb15 hb15) hb15
      omega
    exact le_trans (Nat.mul_le_mul_right b h3364) hb4n

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1.H1 :=
  ⟨selberg_log_factorization, fun _ hm => cutoff_ge_58 hm⟩
