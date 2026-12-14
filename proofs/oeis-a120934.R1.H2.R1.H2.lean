import OMAReductions.R_oeis_a120934_R1_H2_R1

-- Credit: @longvvy

namespace OMA.Proof_oeis_a120934_R1_H2_R1_H2

private lemma log_bound (y : ℕ) (hy : 100 ≤ y) :
    Real.log ((8 * y ^ 2 * 4 ^ y : ℕ) : ℝ) < (2 * y : ℝ) := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hcast : ((8 * y ^ 2 * 4 ^ y : ℕ) : ℝ) =
      ((2 : ℝ) ^ 3 * (y : ℝ) ^ 2) * (2 : ℝ) ^ (2 * y) := by
    push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    ring
  rw [hcast, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog2 : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hdiv : Real.log (y : ℝ) = Real.log ((y : ℝ) / 16) + 4 * Real.log 2 := by
    have h1 : (y : ℝ) = ((y : ℝ) / 16) * (2 : ℝ) ^ 4 := by ring
    conv_lhs => rw [h1]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hsub : Real.log ((y : ℝ) / 16) ≤ (y : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hyR : (100 : ℝ) ≤ y := by exact_mod_cast hy
  push_cast
  nlinarith

private lemma primorial_lower (y : ℕ) (hy : 100 ≤ y) : 15 * y < primorial y := by
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (y / 2) (by omega)
  have hp50 : 50 < p := by omega
  have hp_le : p ≤ y := by omega
  have h2 : 2 ∣ primorial y := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have h3 : 3 ∣ primorial y := Nat.prime_three.dvd_primorial_iff.mpr (by omega)
  have h5 : 5 ∣ primorial y := (by decide : Nat.Prime 5).dvd_primorial_iff.mpr (by omega)
  have hp_dvd : p ∣ primorial y := hp.dvd_primorial_iff.mpr hp_le
  have hc23 : Nat.Coprime 2 3 := by decide
  have hc65 : Nat.Coprime (2 * 3) 5 := by decide
  have h30_dvd : 30 ∣ primorial y := by
    have h6 : 2 * 3 ∣ primorial y := hc23.mul_dvd_of_dvd_of_dvd h2 h3
    exact hc65.mul_dvd_of_dvd_of_dvd h6 h5
  have hc30p : Nat.Coprime 30 p := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have h5p : Nat.Coprime 5 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num]
    exact (h2p.mul_left h3p).mul_left h5p
  have h30p_dvd : 30 * p ∣ primorial y := hc30p.mul_dvd_of_dvd_of_dvd h30_dvd hp_dvd
  have h30p_le : 30 * p ≤ primorial y := Nat.le_of_dvd (primorial_pos y) h30p_dvd
  omega

end OMA.Proof_oeis_a120934_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a120934_R1_H2_R1.H2 := by
  intro b
  let y := max b 100
  have hy100 : 100 ≤ y := le_max_right b 100
  have hyb : b ≤ y := le_max_left b 100
  have hP_pos : 0 < primorial y := primorial_pos y
  have hP_big : 15 * y < primorial y := OMA.Proof_oeis_a120934_R1_H2_R1_H2.primorial_lower y hy100
  have h2P : 2 ∣ primorial y := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  obtain ⟨p1, hp1, hp1_lo, hp1_hi⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
  obtain ⟨p2, hp2, hp2_lo, hp2_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * y) (by omega)
  have hne12 : p1 ≠ p2 := by omega
  have hcop12 : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1 hp2).mpr hne12
  have hnd1 : ¬ p1 ∣ primorial y := mt hp1.dvd_primorial_iff.mp (by omega)
  have hnd2 : ¬ p2 ∣ primorial y := mt hp2.dvd_primorial_iff.mp (by omega)
  let _ : Fact p1.Prime := ⟨hp1⟩
  let _ : Fact p2.Prime := ⟨hp2⟩
  let u1 : ℕ := ((primorial y : ZMod p1)⁻¹).val
  let u2 : ℕ := (-(primorial y : ZMod p2)⁻¹).val
  have hu1 : ((u1 * primorial y : ℕ) : ZMod p1) = 1 := by
    have hnz : (primorial y : ZMod p1) ≠ 0 := by
      intro h
      exact hnd1 ((ZMod.natCast_eq_zero_iff (primorial y) p1).mp h)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hnz]
  have hu2 : ((u2 * primorial y + 1 : ℕ) : ZMod p2) = 0 := by
    have hnz : (primorial y : ZMod p2) ≠ 0 := by
      intro h
      exact hnd2 ((ZMod.natCast_eq_zero_iff (primorial y) p2).mp h)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, neg_mul,
      inv_mul_cancel₀ hnz, neg_add_cancel]
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop12 u1 u2
  let c0 := c % (p1 * p2)
  have hc0_lt : c0 < p1 * p2 := Nat.mod_lt c (mul_pos hp1.pos hp2.pos)
  have hc0_1 : c0 ≡ u1 [MOD p1] :=
    ((Nat.mod_modEq c (p1 * p2)).of_dvd (dvd_mul_right p1 p2)).trans hc1
  have hc0_2 : c0 ≡ u2 [MOD p2] :=
    ((Nat.mod_modEq c (p1 * p2)).of_dvd (dvd_mul_left p2 p1)).trans hc2
  let k := if c0 = 0 then p1 * p2 else c0
  have hk_pos : 1 ≤ k := by
    dsimp [k]
    split_ifs with h
    · exact Nat.mul_pos hp1.pos hp2.pos
    · omega
  have hk_le : k ≤ p1 * p2 := by
    dsimp [k]
    split_ifs with h
    · exact le_rfl
    · exact hc0_lt.le
  have hk1 : k ≡ u1 [MOD p1] := by
    dsimp [k]
    split_ifs with h
    · have h0 : 0 ≡ u1 [MOD p1] := h ▸ hc0_1
      exact (Nat.ModEq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p1 p2)) h0)
    · exact hc0_1
  have hk2 : k ≡ u2 [MOD p2] := by
    dsimp [k]
    split_ifs with h
    · have h0 : 0 ≡ u2 [MOD p2] := h ▸ hc0_2
      exact (Nat.ModEq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p2 p1)) h0)
    · exact hc0_2
  let M := k * primorial y
  have hM_big : 15 * y < M := lt_of_lt_of_le hP_big (Nat.le_mul_of_pos_left (primorial y) hk_pos)
  have hp1_dvd : p1 ∣ M - 1 := by
    have hM1 : ((M - 1 : ℕ) : ZMod p1) = 0 := by
      have hM_ge : 1 ≤ M := by omega
      rw [Nat.cast_sub hM_ge, Nat.cast_one]
      have hcast : (M : ZMod p1) = ((u1 * primorial y : ℕ) : ZMod p1) := by
        dsimp [M]
        rw [Nat.cast_mul, Nat.cast_mul, (ZMod.natCast_eq_natCast_iff k u1 p1).mpr hk1]
      rw [hcast, hu1, sub_self]
    exact (ZMod.natCast_eq_zero_iff (M - 1) p1).mp hM1
  have hp2_dvd : p2 ∣ M + 1 := by
    have hM1 : ((M + 1 : ℕ) : ZMod p2) = 0 := by
      have hcast : ((M + 1 : ℕ) : ZMod p2) = ((u2 * primorial y + 1 : ℕ) : ZMod p2) := by
        dsimp [M]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          (ZMod.natCast_eq_natCast_iff k u2 p2).mpr hk2]
      rw [hcast, hu2]
    exact (ZMod.natCast_eq_zero_iff (M + 1) p2).mp hM1
  have hcomp : ∀ m : ℕ, M - y ≤ m → m ≤ M + y → ¬ m.Prime := by
    intro m hm_lo hm_hi
    have hm_gt4y : 4 * y < m := by omega
    by_cases h_eq : m = M
    · subst h_eq
      exact Nat.not_prime_of_dvd_of_lt (dvd_mul_of_dvd_right h2P k) (by decide) (by omega)
    · by_cases h_m1 : m = M - 1
      · subst h_m1
        exact Nat.not_prime_of_dvd_of_lt hp1_dvd hp1.two_le (by omega)
      · by_cases h_p1 : m = M + 1
        · subst h_p1
          exact Nat.not_prime_of_dvd_of_lt hp2_dvd hp2.two_le (by omega)
        · by_cases h_lt : m < M
          · let j := M - m
            have hj2 : 2 ≤ j := by omega
            have hjy : j ≤ y := by omega
            let d := j.minFac
            have hd_pr : d.Prime := Nat.minFac_prime (by omega)
            have hd_dvd_j : d ∣ j := Nat.minFac_dvd j
            have hd_le_y : d ≤ y := (Nat.minFac_le (by omega)).trans hjy
            have hd_dvd_M : d ∣ M :=
              dvd_mul_of_dvd_right (hd_pr.dvd_primorial_iff.mpr hd_le_y) k
            have hm_eq : m = M - j := by omega
            rw [hm_eq]
            exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_sub hd_dvd_M hd_dvd_j) hd_pr.two_le
              (by omega)
          · let j := m - M
            have hj2 : 2 ≤ j := by omega
            have hjy : j ≤ y := by omega
            let d := j.minFac
            have hd_pr : d.Prime := Nat.minFac_prime (by omega)
            have hd_dvd_j : d ∣ j := Nat.minFac_dvd j
            have hd_le_y : d ≤ y := (Nat.minFac_le (by omega)).trans hjy
            have hd_dvd_M : d ∣ M :=
              dvd_mul_of_dvd_right (hd_pr.dvd_primorial_iff.mpr hd_le_y) k
            have hm_eq : m = M + j := by omega
            rw [hm_eq]
            exact Nat.not_prime_of_dvd_of_lt (dvd_add hd_dvd_M hd_dvd_j) hd_pr.two_le
              (by omega)
  let S := (Finset.Icc b (M - y)).filter Nat.Prime
  have hS_ne : S.Nonempty := by
    obtain ⟨p0, hp0, hp0_lo, hp0_hi⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (max b 2) (by omega)
    refine ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp0⟩⟩
  let q := S.max' hS_ne
  have hq_mem : q ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨hq_icc, hq_pr⟩ := Finset.mem_filter.mp hq_mem
  obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Icc.mp hq_icc
  refine ⟨q, hq_lo, hq_pr, ?_⟩
  intro r hqr hr_pr
  have hr_not_mem : r ∉ S := by
    intro hr_mem
    exact absurd (Finset.le_max' S r hr_mem) (not_le_of_gt hqr)
  have hr_gt_My : M - y < r := by
    by_contra! hle
    exact hr_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hr_pr⟩)
  have hr_gt_Mpy : M + y < r := by
    by_contra! hle
    exact hcomp r (by omega) hle hr_pr
  have hq_le_bound : q ≤ 8 * y ^ 2 * 4 ^ y := by
    have hM_le : M ≤ (2 * y) * (4 * y) * 4 ^ y := by
      dsimp [M]
      have h1 : k ≤ (2 * y) * (4 * y) :=
        hk_le.trans (Nat.mul_le_mul hp1_hi (by omega))
      exact Nat.mul_le_mul h1 (primorial_le_four_pow y)
    have hmul : (2 * y) * (4 * y) * 4 ^ y = 8 * y ^ 2 * 4 ^ y := by ring
    omega
  have hlog_q : Real.log (q : ℝ) < (2 * y : ℝ) := by
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pr.pos
    have hleR : (q : ℝ) ≤ ((8 * y ^ 2 * 4 ^ y : ℕ) : ℝ) := by exact_mod_cast hq_le_bound
    exact (Real.log_le_log hq_pos hleR).trans_lt
      (OMA.Proof_oeis_a120934_R1_H2_R1_H2.log_bound y hy100)
  have hdiff : (2 * y : ℝ) < ((r - q : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * y < r - q by omega)
  exact hlog_q.trans hdiff
