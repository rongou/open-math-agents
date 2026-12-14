import OMAStatements.S_mo_407903
import Mathlib

open OMA.S_mo_407903

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma cp {P x y : H →L[ℂ] H} {s t : ℝ} (hP : IsSelfAdjoint P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < s) (ht : 0 < t) (h : P * (s • x + t • y) * P = 0) : x * P = 0 := by
  have h1 := smul_nonneg hs.le (hP.conjugate_nonneg hx)
  have hsum : s • (P * x * P) + t • (P * y * P) = 0 := by
    simpa [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] using h
  have h2 := le_add_of_nonneg_right (a := s • (P * x * P)) (smul_nonneg ht.le (hP.conjugate_nonneg hy))
  rw [hsum] at h2
  have h0 := (smul_eq_zero.1 (le_antisymm h2 h1)).resolve_left hs.ne'
  obtain ⟨d, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have : d * P = 0 := (CStarRing.star_mul_self_eq_zero_iff _).1 (by
    rw [star_mul, hP.star_eq]; simpa [mul_assoc] using h0)
  rw [mul_assoc, this, mul_zero]

lemma le_of (x y z : H →L[ℂ] H) (e : y - x = z) (h : 0 ≤ z) : x ≤ y := sub_nonneg.1 (e ▸ h)

theorem OMA.solution : type_of% @OMA.S_mo_407903.main := by
  intro H _ _ _ M
  ext h
  constructor
  · rw [mem_extremePoints_iff_left]
    rintro ⟨⟨hM, h1, h2⟩, hext⟩
    have hsa : IsSelfAdjoint h := by
      simpa using (IsSelfAdjoint.one (H →L[ℂ] H)).sub (IsSelfAdjoint.of_nonneg (sub_nonneg.mpr h2))
    have ha := sub_nonneg.mpr h2
    have hb : 0 ≤ 1 + h := (sub_nonneg.2 h1).trans_eq (by abel)
    have hk0 : 0 ≤ (1 / 2 : ℝ) • (1 - h * h) := by
      have := add_nonneg ((((IsSelfAdjoint.one _).sub hsa).conjugate_nonneg hb))
        (((IsSelfAdjoint.one _).add hsa).conjugate_nonneg ha)
      rw [show (1 - h) * (1 + h) * (1 - h) + (1 + h) * (1 - h) * (1 + h) = (2 : ℝ) • (1 - h * h) by
        rw [two_smul]; noncomm_ring] at this
      have := smul_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) this
      rwa [smul_smul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at this
    have hkM : (1 / 2 : ℝ) • (1 - h * h) ∈ M := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact M.toStarSubalgebra.smul_mem (sub_mem (one_mem _) (mul_mem hM hM)) _
    have hn1 := ((IsSelfAdjoint.one _).sub hsa).mul_self_nonneg
    have hn2 := ((IsSelfAdjoint.one _).add hsa).mul_self_nonneg
    have q1 : (1 - h) * (1 - h) = (2 : ℝ) • (1 - h) - (1 - h * h) := by rw [two_smul]; noncomm_ring
    have q2 : (1 + h) * (1 + h) = (2 : ℝ) • (1 + h) - (1 - h * h) := by rw [two_smul]; noncomm_ring
    have hE := hext _ ⟨add_mem hM hkM, le_of _ _ _ (by abel) (add_nonneg hb hk0),
      le_of _ _ ((1 / 2 : ℝ) • ((1 - h) * (1 - h))) (by rw [q1]; module) (smul_nonneg (by norm_num) hn1)⟩
      _ ⟨sub_mem hM hkM, le_of _ _ ((1 / 2 : ℝ) • ((1 + h) * (1 + h))) (by rw [q2]; module)
      (smul_nonneg (by norm_num) hn2),
      le_of _ _ _ (by abel) (add_nonneg ha hk0)⟩ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have : (1 / 2 : ℝ) • (1 - h * h) = 0 := by simpa using congrArg (· - h) hE
    exact ⟨hM, hsa.star_eq, (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (by norm_num))).symm⟩
  · rintro ⟨hM, hst, hsq⟩
    have hsa : IsSelfAdjoint h := hst
    have hP0 : 0 ≤ 1 + h := by
      have := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) ((IsSelfAdjoint.one _).add hsa).mul_self_nonneg
      rwa [show (1 + h) * (1 + h) = (2 : ℝ) • (1 + h) by rw [two_smul]; noncomm_ring; rw [hsq]; abel,
        smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    have hQ0 : 0 ≤ 1 - h := by
      have := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) ((IsSelfAdjoint.one _).sub hsa).mul_self_nonneg
      rwa [show (1 - h) * (1 - h) = (2 : ℝ) • (1 - h) by rw [two_smul]; noncomm_ring; rw [hsq]; abel,
        smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨hM, le_of _ _ _ (by abel) hP0, sub_nonneg.1 hQ0⟩, ?_⟩
    rintro a ⟨-, ha1, ha2⟩ b ⟨-, hb1, hb2⟩ ⟨s, t, hs, ht, hst1, hlin⟩
    have hPQ : (1 + h) * (1 - h) = 0 := by rw [show (1 + h) * (1 - h) = 1 - h * h by noncomm_ring, hsq, sub_self]
    have hQP : (1 - h) * (1 + h) = 0 := by rw [show (1 - h) * (1 + h) = 1 - h * h by noncomm_ring, hsq, sub_self]
    have k1 : (1 - a) * (1 + h) = 0 := cp ((IsSelfAdjoint.one _).add hsa) (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)
      hs ht (by rw [← hlin, show s • (1 - a) + t • (1 - b) = (s + t) • (1 : H →L[ℂ] H) - (s • a + t • b) by module,
        hst1, one_smul, hlin, hPQ, zero_mul])
    have k2 : (1 + a) * (1 - h) = 0 := cp (y := 1 + b) ((IsSelfAdjoint.one _).sub hsa)
      ((sub_nonneg.mpr ha1).trans_eq (by abel)) ((sub_nonneg.mpr hb1).trans_eq (by abel))
      hs ht (by rw [← hlin, show s • (1 + a) + t • (1 + b) = (s + t) • (1 : H →L[ℂ] H) + (s • a + t • b) by module,
        hst1, one_smul, hlin, hQP, zero_mul])
    have e2 : (1 - a) * (1 + h) - (1 + a) * (1 - h) = (2 : ℝ) • (h - a) := by rw [two_smul]; noncomm_ring
    rw [k1, k2, sub_zero] at e2
    have := congrArg ((1 / 2 : ℝ) • ·) e2
    norm_num [smul_smul] at this
    exact (sub_eq_zero.1 this.symm).symm
