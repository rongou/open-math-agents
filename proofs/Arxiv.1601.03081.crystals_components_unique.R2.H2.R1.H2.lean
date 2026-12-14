import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1

/-!
Elementary proof of `Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.H2`.
-/

namespace OMA.P_Arxiv_1601_03081_R2_H2_R1_H2

lemma lt_of_crystal_eq {q r t : ℕ} (hr : 1 < r) (_ht : 0 < t)
    (heq : r ^ 2 + q * t ^ 2 = q * r * t + 1) : t < r ∧ 0 < q := by
  have hr2 : 4 ≤ r ^ 2 := by nlinarith only [hr]
  have hq : 0 < q := by grind
  have htr : t < r := by
    by_contra h
    have hmul : q * r * t ≤ q * t ^ 2 := by simp_all [pow_two, mul_assoc]
    omega
  exact ⟨htr, hq⟩

lemma odd_pow_dvd_sub_or_add {p c r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 1 < r) (hd : p ^ c ∣ (r - 1) * (r + 1)) :
    p ^ c ∣ (r - 1) ∨ p ^ c ∣ (r + 1) := by
  by_cases h1 : p ∣ (r - 1)
  · left
    have hcop : Nat.Coprime (p ^ c) (r + 1) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro h2
      have hd2 : p ∣ (r + 1) - (r - 1) := Nat.dvd_sub h2 h1
      have hsub : (r + 1) - (r - 1) = 2 := by omega
      rw [hsub] at hd2
      have hle := Nat.le_of_dvd (by decide) hd2
      have := hp.two_le
      omega
    exact hcop.dvd_of_dvd_mul_right hd
  · right
    have hcop : Nat.Coprime (p ^ c) (r - 1) := by grind [Nat.Coprime.pow_left, hp.coprime_iff_not_dvd.mpr]
    exact hcop.dvd_of_dvd_mul_left hd

lemma pow_le_two_mul_add_one {p c r t m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : 1 ≤ c) (hr : 1 < r) (ht : 0 < t) (htr : t < r)
    (hm : m + 1 = 2 * r * t) (hdq : p ^ c ∣ (r - 1) * (r + 1)) (hdm : p ^ c ∣ m) :
    p ^ c ≤ 2 * t + 1 ∧ p ^ c ≤ 2 * (r - t) + 1 := by
  rcases odd_pow_dvd_sub_or_add hp hp2 hr hdq with hsub | hadd
  · have h1 : (p ^ c : ℤ) ∣ (2 * (t : ℤ) - 1) := by
      have hmZ : (p ^ c : ℤ) ∣ (m : ℤ) := by exact_mod_cast hdm
      have hrZ : (p ^ c : ℤ) ∣ ((r : ℤ) - 1) := by
        have := Int.ofNat_dvd.mpr hsub
        grind
      have heq : (2 * (t : ℤ) - 1) = (m : ℤ) - 2 * (t : ℤ) * ((r : ℤ) - 1) := by grind
      rw [heq]
      exact dvd_sub hmZ (dvd_mul_of_dvd_right hrZ _)
    have h2 : (p ^ c : ℤ) ∣ (2 * ((r - t : ℕ) : ℤ) - 1) := by
      have hrZ : (p ^ c : ℤ) ∣ ((r : ℤ) - 1) := by
        have := Int.ofNat_dvd.mpr hsub
        grind
      have heq : 2 * ((r - t : ℕ) : ℤ) - 1 = 2 * ((r : ℤ) - 1) - (2 * (t : ℤ) - 1) := by
        rw [Nat.cast_sub htr.le]
        ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hrZ 2) h1
    have h1N : p ^ c ∣ 2 * t - 1 := by
      rw [← Int.ofNat_dvd, Nat.cast_sub (by omega : 1 ≤ 2 * t)]
      simpa using h1
    have h2N : p ^ c ∣ 2 * (r - t) - 1 := by
      rw [← Int.ofNat_dvd, Nat.cast_sub (by omega : 1 ≤ 2 * (r - t))]
      simpa using h2
    have hb1 : p ^ c ≤ 2 * t - 1 := Nat.le_of_dvd (by omega) h1N
    have hb2 : p ^ c ≤ 2 * (r - t) - 1 := Nat.le_of_dvd (by omega) h2N
    omega
  · have h1 : (p ^ c : ℤ) ∣ (2 * (t : ℤ) + 1) := by
      have hmZ : (p ^ c : ℤ) ∣ (m : ℤ) := by exact_mod_cast hdm
      have hrZ : (p ^ c : ℤ) ∣ ((r : ℤ) + 1) := by exact_mod_cast hadd
      have heq : 2 * (t : ℤ) + 1 = 2 * (t : ℤ) * ((r : ℤ) + 1) - (m : ℤ) := by
        grind
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hrZ _) hmZ
    have h2 : (p ^ c : ℤ) ∣ (2 * ((r - t : ℕ) : ℤ) + 1) := by
      have hrZ : (p ^ c : ℤ) ∣ ((r : ℤ) + 1) := by exact_mod_cast hadd
      have heq : 2 * ((r - t : ℕ) : ℤ) + 1 = 2 * ((r : ℤ) + 1) - (2 * (t : ℤ) + 1) := by
        rw [Nat.cast_sub htr.le]
        ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hrZ 2) h1
    have h1N : p ^ c ∣ 2 * t + 1 := by exact_mod_cast h1
    have h2N : p ^ c ∣ 2 * (r - t) + 1 := by exact_mod_cast h2
    exact ⟨Nat.le_of_dvd (by omega) h1N, Nat.le_of_dvd (by omega) h2N⟩

lemma poly_bound_case3 {r t : ℕ} (ht2 : 2 ≤ t) (htr2 : t + 2 ≤ r)
    (hne42 : ¬ (r = 4 ∧ t = 2)) (hne52 : ¬ (r = 5 ∧ t = 2)) :
    (2 * t + 1) * (r ^ 2 - 1) ≤ (2 * r * t - 1) * t * (r - t) := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have h2rt : 1 ≤ 2 * r * t := by nlinarith
  zify [hr2, h2rt, show t ≤ r by omega]
  set s : ℤ := (r : ℤ) - (t : ℤ)
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hr_eq : (r : ℤ) = (t : ℤ) + s := by dsimp [s]; ring
  rw [hr_eq]
  by_cases ht_eq2 : t = 2
  · subst ht_eq2
    have hs4 : 4 ≤ s := by omega
    norm_num
    nlinarith only [hs4]
  · by_cases ht_eq3 : t = 3
    · subst ht_eq3
      norm_num
      nlinarith only [hs]
    · have ht4 : (4 : ℤ) ≤ (t : ℤ) := by omega
      by_cases hs_eq2 : s = 2
      · rw [hs_eq2]
        nlinarith only [ht4, sq_nonneg ((t : ℤ) - 4)]
      · have hs3 : 3 ≤ s := by omega
        have h1 : 0 ≤ (t : ℤ) ^ 2 * (s - 3) := by positivity
        have h2 : 0 ≤ (t : ℤ) * (s - 3) ^ 2 := by positivity
        have h3 : 0 ≤ (t : ℤ) * ((t : ℤ) - 4) * (s - 3) := by positivity
        have h4 : 0 ≤ (t : ℤ) ^ 2 * ((t : ℤ) - 4) := by positivity
        nlinarith only [ht4, hs3, h1, h2, h3, h4]

lemma case4_arith {r t u : ℕ} (ht2 : 2 ≤ t) (htr2 : t + 2 ≤ r)
    (hmul : (2 * r * t - 1) * t * (r - t) < u * (r ^ 2 - 1))
    (hu_le_2t : u + 1 ≤ 2 * t) (hu_le_2rt : u + 1 ≤ 2 * (r - t)) : False := by
  have hr2 : 1 ≤ r ^ 2 := by grind
  have h2rt : 1 ≤ 2 * r * t := by nlinarith
  have htr : t < r := by omega
  zify [hr2, h2rt, htr.le] at hmul hu_le_2t hu_le_2rt
  have hrtZ : (2 : ℤ) ≤ (r : ℤ) - (t : ℤ) := by omega
  by_cases hhalf : 2 * t ≤ r
  · have hhalfZ : 2 * (t : ℤ) ≤ (r : ℤ) := by omega
    have h1 : 2 * (u : ℤ) * ((r : ℤ) ^ 2 - 1) ≤ (4 * (t : ℤ) - 2) * (r : ℤ) ^ 2 := by nlinarith
    have h2 : (2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) * (r : ℤ) ≤
        2 * ((2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) * ((r : ℤ) - (t : ℤ))) := by
      have hrt1 : (1 : ℤ) ≤ 2 * (r : ℤ) * (t : ℤ) := by grind
      have hpos : (0 : ℤ) ≤ (2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) := by positivity
      nlinarith only [hhalfZ, hpos]
    have h3 : (4 * (t : ℤ) - 2) * (r : ℤ) ^ 2 ≤
        (2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) * (r : ℤ) := by
      have hdiff : (2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) * (r : ℤ) -
          (4 * (t : ℤ) - 2) * (r : ℤ) ^ 2 =
          2 * ((t : ℤ) - 1) ^ 2 * (r : ℤ) ^ 2 - (r : ℤ) * (t : ℤ) := by ring
      have hsq : (2 : ℤ) ≤ 2 * ((t : ℤ) - 1) ^ 2 := by nlinarith
      have hr2p : (0 : ℤ) ≤ (r : ℤ) ^ 2 := by simp
      have hrt_le : (r : ℤ) * (t : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
      nlinarith only [hdiff, hsq, hr2p, hrt_le]
    linarith only [hmul, h1, h2, h3]
  · have h2tZ : (r : ℤ) + 1 ≤ 2 * (t : ℤ) := by omega
    have h1 : (u : ℤ) * ((r : ℤ) ^ 2 - 1) < 2 * ((r : ℤ) - (t : ℤ)) * (r : ℤ) ^ 2 := by nlinarith
    have h2 : (2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) * ((r : ℤ) - (t : ℤ)) <
        2 * ((r : ℤ) - (t : ℤ)) * (r : ℤ) ^ 2 := lt_trans hmul h1
    have h3 : (2 * (r : ℤ) * (t : ℤ) - 1) * (t : ℤ) < 2 * (r : ℤ) ^ 2 := by nlinarith
    have h4 : (r : ℤ) * (2 * (t : ℤ)) ^ 2 - 2 * (t : ℤ) < 4 * (r : ℤ) ^ 2 := by grind
    have h5 : (r : ℤ) * ((r : ℤ) + 1) ^ 2 ≤ (r : ℤ) * (2 * (t : ℤ)) ^ 2 := by nlinarith
    have h6 : 4 * (r : ℤ) ^ 2 + 2 * (r : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) ^ 2 := by nlinarith
    nlinarith only [h4, h5, h6, hrtZ]

end OMA.P_Arxiv_1601_03081_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1.H2 := by
  intro N q r t m Q R T k hr ht hR hT heq_r heq_R hm hk hm3 hmk hNm hNk hex
  obtain ⟨p, e, l, _, hp, hke, hpm, hl, hlp, hlm, _, _, _, _⟩ := hex
  have ⟨htr, hq_pos⟩ := OMA.P_Arxiv_1601_03081_R2_H2_R1_H2.lt_of_crystal_eq hr ht heq_r
  have ⟨_, hQ_pos⟩ := OMA.P_Arxiv_1601_03081_R2_H2_R1_H2.lt_of_crystal_eq hR hT heq_R
  have hq_eq : r ^ 2 - 1 = q * t * (r - t) := by
    zify [show 1 ≤ r ^ 2 by nlinarith only [hr], htr.le]
    grind
  have hq_prod : (r - 1) * (r + 1) = q * t * (r - t) := by
    have : (r - 1) * (r + 1) = r ^ 2 - 1 := by
      zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 by nlinarith only [hr]]
      ring
    omega
  have hm_odd : Odd m := by grind
  have hp2 : p ≠ 2 := by grind [hm_odd.not_two_dvd_nat]
  have hl2 : l ≠ 2 := by grind [hm_odd.not_two_dvd_nat]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  set a := m.factorization p with ha_def
  set b := q.factorization p with hb_def
  have hm_ne : m ≠ 0 := by omega
  have hq_ne : q ≠ 0 := by omega
  have ha_pos : 1 ≤ a := by grind [Finsupp.mem_support_iff.symm, Nat.support_factorization, Nat.mem_primeFactors.mpr]
  have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hpb_dvd : p ^ b ∣ q := Nat.ordProj_dvd q p
  obtain ⟨u, hmu⟩ := hpa_dvd
  have hlu : l ∣ u := by
    have hcop : Nat.Coprime l (p ^ a) :=
      (hl.coprime_iff_not_dvd.mpr fun h =>
        hlp ((hp.eq_one_or_self_of_dvd l h).resolve_left hl.ne_one)).pow_right a
    exact hcop.dvd_of_dvd_mul_left (hmu ▸ hlm)
  have hu_pos : 0 < u := by grind
  have hu3 : 3 ≤ u := le_trans hl3 (Nat.le_of_dvd hu_pos hlu)
  have hpe_dvd_qm : p ^ e ∣ q * m := by
    have hpe_dvd_N : p ^ e ∣ q * m * (m + 1) :=
      ⟨Q * (k + 1), by rw [← hNm, hNk, ← hke]; ring⟩
    have hcop : Nat.Coprime (p ^ e) (m + 1) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hpm1
      have h1 : p ∣ (m + 1) - m := Nat.dvd_sub hpm1 hpm
      simp only [Nat.add_sub_cancel_left] at h1
      exact hp.not_dvd_one h1
    exact hcop.dvd_of_dvd_mul_right hpe_dvd_N
  have he_le : e ≤ a + b := by
    have hfac := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hq_ne hm_ne)).mp hpe_dvd_qm
    rw [Nat.factorization_mul hq_ne hm_ne, Finsupp.add_apply] at hfac
    omega
  have ha_lt_e : a < e := by
    by_contra h
    have hea : e ≤ a := by omega
    have hle : p ^ e ≤ p ^ a := Nat.pow_le_pow_right hp.pos hea
    have hlt : p ^ a < m := by
      rw [hmu]
      exact lt_mul_of_one_lt_right (pow_pos hp.pos a) (by omega)
    omega
  set d := e - a with hd_def
  have hd_le_b : d ≤ b := by omega
  have hke_split : k = p ^ a * p ^ d := by
    rw [hke, ← pow_add, show a + d = e by omega]
  have hu_lt_pd : u < p ^ d := by
    have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
    have h1 : p ^ a * u < p ^ a * p ^ d := by omega
    exact (Nat.mul_lt_mul_left hpa_pos).mp h1
  have hpd_le_pb : p ^ d ≤ p ^ b := Nat.pow_le_pow_right hp.pos hd_le_b
  have hpb_odd : Odd (p ^ b) := Odd.pow (hp.odd_of_ne_two hp2)
  have hu_add2_le_pb : u + 2 ≤ p ^ b := by grind
  set c := min a b with hc_def
  have hc_pos : 1 ≤ c := by omega
  have hpc_dvd_m : p ^ c ∣ m :=
    (Nat.pow_dvd_pow p (min_le_left a b)).trans (hmu ▸ dvd_mul_right _ _)
  have hpc_dvd_q : p ^ c ∣ q :=
    (Nat.pow_dvd_pow p (min_le_right a b)).trans hpb_dvd
  have hpc_dvd_prod : p ^ c ∣ (r - 1) * (r + 1) := by grind
  have ⟨hpc_le_t, hpc_le_rt⟩ :=
    OMA.P_Arxiv_1601_03081_R2_H2_R1_H2.pow_le_two_mul_add_one
      hp hp2 hc_pos hr ht htr hm hpc_dvd_prod hpc_dvd_m
  -- Case 1: t = 1
  by_cases ht1 : t = 1
  · subst ht1
    have hq_r1 : q = r + 1 := by
      have h1 : (r - 1) * (r + 1) = (r - 1) * q := by rw [hq_prod]; ring
      exact (Nat.mul_left_cancel (by omega : 0 < r - 1) h1).symm
    have hp_eq3 : p = 3 := by
      have : p ≤ p ^ c := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc_pos
      omega
    have hc_eq1 : c = 1 := by
      by_contra h
      have hc2 : 2 ≤ c := by omega
      have : 9 ≤ p ^ c := by
        calc 9 = 3 ^ 2 := by norm_num
          _ = p ^ 2 := by rw [hp_eq3]
          _ ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc2
      omega
    have hb_ge2 : 2 ≤ b := by grind
    obtain ⟨w, hw⟩ := hpb_dvd
    have hw_pos : 0 < w := by grind
    have hk_le : k ≤ 3 ^ (b + 1) := by grind
    have h3b_ge9 : 9 ≤ 3 ^ b := by grind
    have hw_eq1 : w = 1 := by
      by_contra h
      have hw2 : 2 ≤ w := by omega
      have hq_ge : 2 * 3 ^ b ≤ q := by rw [hw, hp_eq3]; nlinarith only [hw2, h3b_ge9]
      omega
    have hq_3b : q = 3 ^ b := by grind
    have he_eq : e = b + 1 := by
      by_contra h
      have he_le_b : e ≤ b := by omega
      have hk_le_3b : k ≤ 3 ^ b := by
        rw [hke, hp_eq3]
        exact Nat.pow_le_pow_right (by decide) he_le_b
      omega
    have hQ_eq : 27 * Q * (3 ^ (b + 1) + 1) = 2 * (2 * 3 ^ (b + 1) - 9) * (3 ^ (b + 1) - 3) := by
      have h3b_pos : 0 < 3 ^ b := by positivity
      have hN_eq : Q * (3 ^ (b + 1)) * (3 ^ (b + 1) + 1) = 3 ^ b * m * (m + 1) := by grind
      have hm_val : m = 2 * 3 ^ b - 3 := by omega
      have hmul9 : 3 ^ b * (27 * Q * (3 ^ (b + 1) + 1)) =
          3 ^ b * (2 * (2 * 3 ^ (b + 1) - 9) * (3 ^ (b + 1) - 3)) := by
        zify [show 3 ≤ 2 * 3 ^ b by omega, show 9 ≤ 2 * 3 ^ (b + 1) by omega,
          show 3 ≤ 3 ^ (b + 1) by omega] at hN_eq hm_val ⊢
        have h3bp1Z : ((3 : ℤ) ^ (b + 1)) = 3 * (3 : ℤ) ^ b := by rw [pow_succ]; ring
        rw [hm_val] at hN_eq
        rw [h3bp1Z] at hN_eq ⊢
        linear_combination 9 * hN_eq
      exact Nat.mul_left_cancel h3b_pos hmul9
    have hdvd88 : ((3 ^ (b + 1) : ℤ) + 1) ∣ 88 := by
      have h9 : 9 ≤ 2 * 3 ^ (b + 1) := by omega
      have h3 : 3 ≤ 3 ^ (b + 1) := by omega
      have hZ : 27 * (Q : ℤ) * ((3 : ℤ) ^ (b + 1) + 1) =
          2 * (2 * (3 : ℤ) ^ (b + 1) - 9) * ((3 : ℤ) ^ (b + 1) - 3) := by
        zify [h9, h3] at hQ_eq
        exact hQ_eq
      refine ⟨27 * (Q : ℤ) - (4 * (3 : ℤ) ^ (b + 1) - 34), ?_⟩
      grind
    have hdvd88N : (3 ^ (b + 1) + 1) ∣ 88 := by exact_mod_cast hdvd88
    have hle88 : 3 ^ (b + 1) + 1 ≤ 88 := Nat.le_of_dvd (by decide) hdvd88N
    have hb_lt4 : b < 4 := by
      by_contra h
      have : 243 ≤ 3 ^ (b + 1) := by
        calc 243 = 3 ^ 5 := by norm_num
          _ ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases b <;> norm_num at hdvd88N
  -- Case 2: t = r - 1
  by_cases htr1 : t + 1 = r
  · have hq_r1 : q = r + 1 := by
      have h1 : (r - 1) * (r + 1) = (r - 1) * q := by grind
      exact (Nat.mul_left_cancel (by omega : 0 < r - 1) h1).symm
    have hp_eq3 : p = 3 := by
      have : p ≤ p ^ c := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc_pos
      omega
    have hc_eq1 : c = 1 := by
      by_contra h
      have hc2 : 2 ≤ c := by omega
      have : 9 ≤ p ^ c := by
        calc 9 = 3 ^ 2 := by norm_num
          _ = p ^ 2 := by rw [hp_eq3]
          _ ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc2
      omega
    have hk_le : k ≤ 3 * (r + 1) := by
      have hpb_le_q : p ^ b ≤ q := Nat.le_of_dvd hq_pos hpb_dvd
      calc k = p ^ e := hke
        _ ≤ p ^ (a + b) := Nat.pow_le_pow_right hp.pos he_le
        _ = p ^ a * p ^ b := pow_add p a b
        _ = 3 * p ^ b := by grind
        _ ≤ 3 * q := Nat.mul_le_mul_left 3 hpb_le_q
        _ = 3 * (r + 1) := by rw [hq_r1]
    have hr_le3 : r ≤ 3 := by nlinarith only [hm, htr1, hmk, hk_le]
    have hm_11 : m = 11 := by grind
    rw [hp_eq3, hm_11] at hpm
    norm_num at hpm
  -- Now 2 ≤ t and t + 2 ≤ r (so r ≥ 4)
  have ht2 : 2 ≤ t := by omega
  have htr2 : t + 2 ≤ r := by omega
  -- Case 3 (a ≤ b) vs Case 4 (b < a)
  by_cases hab : a ≤ b
  · have hca : c = a := min_eq_left hab
    have hpa_le : p ^ a ≤ 2 * t + 1 := hca ▸ hpc_le_t
    have hpb_le_q : p ^ b ≤ q := Nat.le_of_dvd hq_pos hpb_dvd
    have hk_le : k ≤ (2 * t + 1) * q := by
      calc k = p ^ e := hke
        _ ≤ p ^ (a + b) := Nat.pow_le_pow_right hp.pos he_le
        _ = p ^ a * p ^ b := pow_add p a b
        _ ≤ (2 * t + 1) * q := Nat.mul_le_mul hpa_le hpb_le_q
    have hmul : (2 * r * t - 1) * t * (r - t) < (2 * t + 1) * (r ^ 2 - 1) := by
      have h1 : 2 * r * t - 1 < (2 * t + 1) * q := by omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos ht (by omega : 0 < r - t))
      calc (2 * r * t - 1) * t * (r - t)
          = (2 * r * t - 1) * (t * (r - t)) := by ring
        _ < ((2 * t + 1) * q) * (t * (r - t)) := h2
        _ = (2 * t + 1) * (q * t * (r - t)) := by ring
        _ = (2 * t + 1) * (r ^ 2 - 1) := by rw [← hq_eq]
    have hne42 : ¬ (r = 4 ∧ t = 2) := by
      rintro ⟨rfl, rfl⟩
      omega
    have hne52 : ¬ (r = 5 ∧ t = 2) := by
      rintro ⟨rfl, rfl⟩
      omega
    have hge := OMA.P_Arxiv_1601_03081_R2_H2_R1_H2.poly_bound_case3 ht2 htr2 hne42 hne52
    omega
  · have hba : b < a := by omega
    have hcb : c = b := min_eq_right hba.le
    have hpb_le_t : p ^ b ≤ 2 * t + 1 := hcb ▸ hpc_le_t
    have hpb_le_rt : p ^ b ≤ 2 * (r - t) + 1 := hcb ▸ hpc_le_rt
    have hpd_dvd_q : p ^ d ∣ q := (Nat.pow_dvd_pow p hd_le_b).trans hpb_dvd
    obtain ⟨q0, hq0⟩ := hpd_dvd_q
    have hQ_eq : Q * (k + 1) = q0 * u * (m + 1) := by
      have h1 : (p ^ a * p ^ d) * (Q * (k + 1)) = (p ^ a * p ^ d) * (q0 * u * (m + 1)) := by
        calc (p ^ a * p ^ d) * (Q * (k + 1))
            = Q * k * (k + 1) := by rw [hke_split]; ring
          _ = q * m * (m + 1) := by rw [← hNk, hNm]
          _ = (p ^ d * q0) * (p ^ a * u) * (m + 1) := by rw [hq0, hmu]
          _ = (p ^ a * p ^ d) * (q0 * u * (m + 1)) := by ring
      exact Nat.mul_left_cancel (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hp.pos d)) h1
    have hQ_lt : Q < q0 * u := by
      by_contra h
      have hge : q0 * u ≤ Q := by omega
      have h1 : q0 * u * (m + 1) < Q * (k + 1) :=
        Nat.mul_lt_mul_of_le_of_lt hge (by omega) hQ_pos
      omega
    have hpa_dvd_diff : p ^ a ∣ (q0 * u - Q) := by
      have hZ : (p ^ a : ℤ) ∣ ((q0 * u : ℤ) - (Q : ℤ)) := by
        refine ⟨(Q : ℤ) * (p ^ d : ℤ) - (q0 * u : ℤ) * (u : ℤ), ?_⟩
        have hQZ : (Q : ℤ) * ((k : ℤ) + 1) = (q0 : ℤ) * (u : ℤ) * ((m : ℤ) + 1) := by
          exact_mod_cast hQ_eq
        have hkZ : (k : ℤ) = (p ^ a : ℤ) * (p ^ d : ℤ) := by grind
        have hmZ : (m : ℤ) = (p ^ a : ℤ) * (u : ℤ) := by exact_mod_cast hmu
        grind
      rw [← Int.ofNat_dvd, Nat.cast_sub hQ_lt.le]
      grind
    have hpa_lt_q0u : p ^ a < q0 * u := by
      have hle : p ^ a ≤ q0 * u - Q := Nat.le_of_dvd (by omega) hpa_dvd_diff
      omega
    have hk_lt_qu : k < q * u := by
      calc k = p ^ a * p ^ d := hke_split
        _ < (q0 * u) * p ^ d := Nat.mul_lt_mul_of_pos_right hpa_lt_q0u (pow_pos hp.pos d)
        _ = (p ^ d * q0) * u := by ring
        _ = q * u := by rw [← hq0]
    have hmul : (2 * r * t - 1) * t * (r - t) < u * (r ^ 2 - 1) := by
      have h1 : 2 * r * t - 1 < q * u := by omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos ht (by omega : 0 < r - t))
      calc (2 * r * t - 1) * t * (r - t)
          = (2 * r * t - 1) * (t * (r - t)) := by ring
        _ < (q * u) * (t * (r - t)) := h2
        _ = u * (q * t * (r - t)) := by ring
        _ = u * (r ^ 2 - 1) := by rw [← hq_eq]
    exact OMA.P_Arxiv_1601_03081_R2_H2_R1_H2.case4_arith ht2 htr2 hmul
      (by omega) (by omega)
