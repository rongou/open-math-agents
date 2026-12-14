import OMAStatements.S_mo_504362

namespace OMA.S_mo_504362_Proof

noncomputable def wave (n : ℕ) (x : ℝ) : ℝ :=
  (Real.pi / 2) * Real.sin (2 * Real.pi * n * x)

noncomputable def gFun (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then wave n x else 0

lemma wave_zero (n : ℕ) : wave n 0 = 0 := by
  simp [wave]

lemma wave_one (n : ℕ) : wave n 1 = 0 := by
  unfold wave
  have h : 2 * Real.pi * (n : ℝ) * 1 = (2 * n : ℤ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_int_mul_pi, mul_zero]

lemma wave_lip (n : ℕ) (x y : ℝ) :
    |wave n x - wave n y| ≤ Real.pi ^ 2 * n * |x - y| := by
  unfold wave
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hsin : |Real.sin (2 * Real.pi * n * x) - Real.sin (2 * Real.pi * n * y)| ≤
      |2 * Real.pi * n * x - 2 * Real.pi * n * y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * n * x) (2 * Real.pi * n * y)
  calc
    Real.pi / 2 * |Real.sin (2 * Real.pi * n * x) - Real.sin (2 * Real.pi * n * y)|
      ≤ Real.pi / 2 * |2 * Real.pi * n * x - 2 * Real.pi * n * y| := by gcongr
    _ = Real.pi / 2 * (|2 * Real.pi * n| * |x - y|) := by rw [← mul_sub, abs_mul]
    _ = Real.pi / 2 * (2 * Real.pi * n * |x - y|) := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)]
    _ = Real.pi ^ 2 * n * |x - y| := by ring

lemma gFun_lip (n : ℕ) (x y : ℝ) :
    |gFun n x - gFun n y| ≤ Real.pi ^ 2 * n * |x - y| := by
  unfold gFun
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simp only [hx, hy, ↓reduceIte]
    exact wave_lip n x y
  · simp only [hx, hy, ↓reduceIte, sub_zero]
    rcases not_and_or.mp hy with hy0 | hy1
    · push Not at hy0
      have h1 : |wave n x| = |wave n x - wave n 0| := by rw [wave_zero, sub_zero]
      rw [h1]
      calc
        |wave n x - wave n 0| ≤ Real.pi ^ 2 * n * |x - 0| := wave_lip n x 0
        _ ≤ Real.pi ^ 2 * n * |x - y| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1, hy0])]
          linarith
    · push Not at hy1
      have h1 : |wave n x| = |wave n x - wave n 1| := by rw [wave_one, sub_zero]
      rw [h1]
      calc
        |wave n x - wave n 1| ≤ Real.pi ^ 2 * n * |x - 1| := wave_lip n x 1
        _ ≤ Real.pi ^ 2 * n * |x - y| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2, hy1])]
          linarith
  · simp only [hx, hy, ↓reduceIte, zero_sub, abs_neg]
    rcases not_and_or.mp hx with hx0 | hx1
    · push Not at hx0
      have h1 : |wave n y| = |wave n y - wave n 0| := by rw [wave_zero, sub_zero]
      rw [h1]
      calc
        |wave n y - wave n 0| ≤ Real.pi ^ 2 * n * |y - 0| := wave_lip n y 0
        _ ≤ Real.pi ^ 2 * n * |x - y| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonneg (by linarith [hy.1]), abs_sub_comm, abs_of_nonneg (by linarith [hy.1, hx0])]
          linarith
    · push Not at hx1
      have h1 : |wave n y| = |wave n y - wave n 1| := by rw [wave_one, sub_zero]
      rw [h1]
      calc
        |wave n y - wave n 1| ≤ Real.pi ^ 2 * n * |y - 1| := wave_lip n y 1
        _ ≤ Real.pi ^ 2 * n * |x - y| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonpos (by linarith [hy.2]), abs_sub_comm, abs_of_nonpos (by linarith [hy.2, hx1])]
          linarith
  · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]
    positivity

lemma continuous_gFun (n : ℕ) : Continuous (gFun n) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (Real.pi ^ 2 * n + 1), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc
    |gFun n y - gFun n x| ≤ Real.pi ^ 2 * n * |y - x| := gFun_lip n y x
    _ ≤ (Real.pi ^ 2 * n + 1) * |y - x| := by
      gcongr
      linarith
    _ < (Real.pi ^ 2 * n + 1) * (ε / (Real.pi ^ 2 * n + 1)) := by gcongr
    _ = ε := by field_simp

lemma hasDerivAt_anti (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t => -(1 / (4 * (n : ℝ))) * Real.cos (2 * Real.pi * n * t)) (wave n x) x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : HasDerivAt (fun t => 2 * Real.pi * n * t) (2 * Real.pi * n) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * n)
  have h2 : HasDerivAt (fun t => Real.cos (2 * Real.pi * n * t))
      (-Real.sin (2 * Real.pi * n * x) * (2 * Real.pi * n)) x :=
    (Real.hasDerivAt_cos (2 * Real.pi * n * x)).comp x h1
  have h3 := h2.const_mul (-(1 / (4 * (n : ℝ))))
  have h4 : -(1 / (4 * (n : ℝ))) * (-Real.sin (2 * Real.pi * n * x) * (2 * Real.pi * n)) = wave n x := by
    unfold wave
    field_simp [hn0]
    ring
  rwa [h4] at h3

lemma integral_wave_interval (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    ∫ x in a..b, wave n x =
      (-(1 / (4 * (n : ℝ))) * Real.cos (2 * Real.pi * n * b)) -
      (-(1 / (4 * (n : ℝ))) * Real.cos (2 * Real.pi * n * a)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_anti n hn x)
  exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable a b

lemma integral_wave_subinterval (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∫ x in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), wave n x = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_wave_interval n hn]
  have h1 : 2 * Real.pi * (n : ℝ) * (((k + 1 : ℕ) : ℝ) / n) = (2 * (k + 1 : ℕ) : ℝ) * Real.pi := by
    field_simp [hn0]
  have h2 : 2 * Real.pi * (n : ℝ) * ((k : ℝ) / n) = (2 * (k : ℕ) : ℝ) * Real.pi := by
    field_simp [hn0]
  rw [h1, h2]
  have hc1 : Real.cos ((2 * (k + 1 : ℕ) : ℝ) * Real.pi) = 1 := by
    have : (2 * (k + 1 : ℕ) : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_nat_mul_two_pi]
  have hc2 : Real.cos ((2 * (k : ℕ) : ℝ) * Real.pi) = 1 := by
    have : (2 * (k : ℕ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_nat_mul_two_pi]
  rw [hc1, hc2, sub_self]

lemma integral_abs_wave_subinterval (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∫ x in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), |wave n x| = 1 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let a : ℝ := (k : ℝ) / n
  let m : ℝ := ((k : ℝ) + 1 / 2) / n
  let b : ℝ := ((k + 1 : ℕ) : ℝ) / n
  have hcont : Continuous (fun x => |wave n x|) :=
    continuous_abs.comp (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m b)]
  have hfirst : ∫ x in a..m, |wave n x| = ∫ x in a..m, wave n x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by dsimp [a, m]; gcongr; linarith)] at hx
    apply abs_of_nonneg
    unfold wave
    apply mul_nonneg (by positivity)
    have hθ1 : (k : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi * n * x := by
      have := hx.1
      dsimp [a] at this
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)
      have hsimp : 2 * Real.pi * n * ((k : ℝ) / n) = (k : ℝ) * (2 * Real.pi) := by field_simp [hn0]
      linarith
    have hθ2 : 2 * Real.pi * n * x ≤ (k : ℝ) * (2 * Real.pi) + Real.pi := by
      have := hx.2
      dsimp [m] at this
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)
      have hsimp : 2 * Real.pi * n * (((k : ℝ) + 1 / 2) / n) = (k : ℝ) * (2 * Real.pi) + Real.pi := by
        field_simp [hn0]
      linarith
    have hshift : Real.sin (2 * Real.pi * n * x) = Real.sin (2 * Real.pi * n * x - (k : ℝ) * (2 * Real.pi)) := by
      symm
      simp [Real.sin_sub_nat_mul_two_pi]
    rw [hshift]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsecond : ∫ x in m..b, |wave n x| = ∫ x in m..b, -(wave n x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by dsimp [m, b]; gcongr; push_cast; linarith)] at hx
    apply abs_of_nonpos
    unfold wave
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have hθ1 : (k : ℝ) * (2 * Real.pi) + Real.pi ≤ 2 * Real.pi * n * x := by
      have := hx.1
      dsimp [m] at this
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)
      have hsimp : 2 * Real.pi * n * (((k : ℝ) + 1 / 2) / n) = (k : ℝ) * (2 * Real.pi) + Real.pi := by
        field_simp [hn0]
      linarith
    have hθ2 : 2 * Real.pi * n * x ≤ (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      have := hx.2
      dsimp [b] at this
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)
      have hsimp : 2 * Real.pi * n * (((k + 1 : ℕ) : ℝ) / n) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        field_simp [hn0]; push_cast; ring
      linarith
    have hshift : Real.sin (2 * Real.pi * n * x) = -Real.sin (2 * Real.pi * n * x - ((k : ℝ) * (2 * Real.pi) + Real.pi)) := by
      have h1 : 2 * Real.pi * n * x - ((k : ℝ) * (2 * Real.pi) + Real.pi) =
          (2 * Real.pi * n * x - (k : ℝ) * (2 * Real.pi)) - Real.pi := by ring
      rw [h1, Real.sin_sub_pi, neg_neg]
      symm
      simp [Real.sin_sub_nat_mul_two_pi]
    rw [hshift, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [hfirst, hsecond, intervalIntegral.integral_neg, integral_wave_interval n hn, integral_wave_interval n hn]
  have ha : Real.cos (2 * Real.pi * n * a) = 1 := by
    have : 2 * Real.pi * n * a = (k : ℝ) * (2 * Real.pi) := by dsimp [a]; field_simp [hn0]
    rw [this, Real.cos_nat_mul_two_pi]
  have hm : Real.cos (2 * Real.pi * n * m) = -1 := by
    have : 2 * Real.pi * n * m = (k : ℝ) * (2 * Real.pi) + Real.pi := by dsimp [m]; field_simp [hn0]
    rw [this, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  have hb : Real.cos (2 * Real.pi * n * b) = 1 := by
    have : 2 * Real.pi * n * b = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [b]; field_simp [hn0]
    rw [this, Real.cos_nat_mul_two_pi]
  rw [ha, hm, hb]
  field_simp [hn0]
  ring

end OMA.S_mo_504362_Proof

theorem OMA.solution : type_of% @OMA.S_mo_504362.main := by
  intro L_f hL f hflip hfsupp n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨OMA.S_mo_504362_Proof.gFun n, OMA.S_mo_504362_Proof.gFun_lip n, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [OMA.S_mo_504362_Proof.gFun, hx]
  · have hcongr : ∫ x in (0 : ℝ)..1, OMA.S_mo_504362_Proof.gFun n x =
        ∫ x in (0 : ℝ)..1, OMA.S_mo_504362_Proof.wave n x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp [OMA.S_mo_504362_Proof.gFun, hx]
    rw [hcongr, OMA.S_mo_504362_Proof.integral_wave_interval n hn]
    have h1 : 2 * Real.pi * (n : ℝ) * 1 = (n : ℝ) * (2 * Real.pi) := by ring
    rw [h1, Real.cos_nat_mul_two_pi, mul_zero, Real.cos_zero, sub_self]
  · have hcongr : ∫ x in (0 : ℝ)..1, |OMA.S_mo_504362_Proof.gFun n x| =
        ∫ x in (0 : ℝ)..1, |OMA.S_mo_504362_Proof.wave n x| := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp [OMA.S_mo_504362_Proof.gFun, hx]
    rw [hcongr]
    have hcont : Continuous (fun x => |OMA.S_mo_504362_Proof.wave n x|) :=
      continuous_abs.comp (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hsplit : ∑ k ∈ Finset.range n,
        ∫ x in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), |OMA.S_mo_504362_Proof.wave n x| =
        ∫ x in ((0 : ℕ) : ℝ) / n..((n : ℕ) : ℝ) / n, |OMA.S_mo_504362_Proof.wave n x| :=
      intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hcont.intervalIntegrable _ _)
    have h0 : ((0 : ℕ) : ℝ) / n = 0 := by simp
    have h1 : ((n : ℕ) : ℝ) / n = 1 := div_self hn0
    rw [h0, h1] at hsplit
    rw [← hsplit]
    simp_rw [OMA.S_mo_504362_Proof.integral_abs_wave_subinterval n hn]
    simp [hn0]
  · intro t ht
    trans (∫ _ in (0 : ℝ)..1, (0 : ℝ))
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have htx : t - x ∉ Set.Icc (0 : ℝ) 1 := by
        intro hmem
        apply ht
        exact ⟨by linarith [hmem.1, hx.1], by linarith [hmem.2, hx.2]⟩
      dsimp only
      rw [hfsupp (t - x) htx, zero_mul]
    · simp
  · have hfcont : Continuous f := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (L_f + 1), by positivity, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc
        |f y - f x| ≤ L_f * |y - x| := hflip y x
        _ ≤ (L_f + 1) * |y - x| := by gcongr; linarith
        _ < (L_f + 1) * (ε / (L_f + 1)) := by gcongr
        _ = ε := by field_simp
    have hpt : ∀ t : ℝ, |∫ x in (0 : ℝ)..1, f (t - x) * OMA.S_mo_504362_Proof.gFun n x| ≤ L_f / n := by
      intro t
      have hcongr : ∫ x in (0 : ℝ)..1, f (t - x) * OMA.S_mo_504362_Proof.gFun n x =
          ∫ x in (0 : ℝ)..1, f (t - x) * OMA.S_mo_504362_Proof.wave n x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        simp [OMA.S_mo_504362_Proof.gFun, hx]
      rw [hcongr]
      have hcont : Continuous (fun x => f (t - x) * OMA.S_mo_504362_Proof.wave n x) :=
        (hfcont.comp (continuous_const.sub continuous_id)).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      have hsplit : ∑ k ∈ Finset.range n,
          ∫ x in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), f (t - x) * OMA.S_mo_504362_Proof.wave n x =
          ∫ x in ((0 : ℕ) : ℝ) / n..((n : ℕ) : ℝ) / n, f (t - x) * OMA.S_mo_504362_Proof.wave n x :=
        intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hcont.intervalIntegrable _ _)
      have h0 : ((0 : ℕ) : ℝ) / n = 0 := by simp
      have h1 : ((n : ℕ) : ℝ) / n = 1 := div_self hn0
      rw [h0, h1] at hsplit
      rw [← hsplit]
      calc
        |∑ k ∈ Finset.range n, ∫ x in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n),
            f (t - x) * OMA.S_mo_504362_Proof.wave n x|
          ≤ ∑ k ∈ Finset.range n, |∫ x in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n),
              f (t - x) * OMA.S_mo_504362_Proof.wave n x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, (L_f / (n : ℝ)) * (1 / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro k _
          let a : ℝ := (k : ℝ) / n
          let b : ℝ := ((k + 1 : ℕ) : ℝ) / n
          have hab : a ≤ b := by dsimp [a, b]; gcongr; push_cast; linarith
          have hzero : ∫ x in a..b, f (t - a) * OMA.S_mo_504362_Proof.wave n x = 0 := by
            rw [intervalIntegral.integral_const_mul, OMA.S_mo_504362_Proof.integral_wave_subinterval n hn k, mul_zero]
          have hsub : ∫ x in a..b, f (t - x) * OMA.S_mo_504362_Proof.wave n x =
              ∫ x in a..b, (f (t - x) - f (t - a)) * OMA.S_mo_504362_Proof.wave n x := by
            have h1 := intervalIntegral.integral_sub
              (show IntervalIntegrable (fun x => f (t - x) * OMA.S_mo_504362_Proof.wave n x) MeasureTheory.volume a b from
                hcont.intervalIntegrable a b)
              (show IntervalIntegrable (fun x => f (t - a) * OMA.S_mo_504362_Proof.wave n x) MeasureTheory.volume a b from
                (continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable a b)
            rw [hzero, sub_zero] at h1
            rw [← h1]
            apply intervalIntegral.integral_congr
            intro x _
            ring
          rw [hsub]
          calc
            |∫ x in a..b, (f (t - x) - f (t - a)) * OMA.S_mo_504362_Proof.wave n x|
              ≤ ∫ x in a..b, |(f (t - x) - f (t - a)) * OMA.S_mo_504362_Proof.wave n x| :=
                intervalIntegral.abs_integral_le_integral_abs hab
            _ ≤ ∫ x in a..b, (L_f / (n : ℝ)) * |OMA.S_mo_504362_Proof.wave n x| := by
              apply intervalIntegral.integral_mono_on hab
              · exact (continuous_abs.comp (((hfcont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
                  (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable a b
              · exact (continuous_const.mul (continuous_abs.comp
                  (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable a b
              · intro x hx
                rw [abs_mul]
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                calc
                  |f (t - x) - f (t - a)| ≤ L_f * |(t - x) - (t - a)| := hflip (t - x) (t - a)
                  _ = L_f * |a - x| := by ring_nf
                  _ = L_f * (x - a) := by rw [abs_of_nonpos (by linarith [hx.1])]; ring
                  _ ≤ L_f * (b - a) := by gcongr; exact hx.2
                  _ = L_f / (n : ℝ) := by dsimp [a, b]; field_simp [hn0]; push_cast; ring
            _ = (L_f / (n : ℝ)) * ∫ x in a..b, |OMA.S_mo_504362_Proof.wave n x| :=
              intervalIntegral.integral_const_mul _ _
            _ = (L_f / (n : ℝ)) * (1 / (n : ℝ)) := by
              rw [OMA.S_mo_504362_Proof.integral_abs_wave_subinterval n hn k]
        _ = L_f / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn0]
    have hconv_cont : Continuous (fun t => |∫ x in (0 : ℝ)..1, f (t - x) * OMA.S_mo_504362_Proof.gFun n x|) := by
      refine continuous_abs.comp ?_
      refine continuous_iff_continuousAt.mpr fun t => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (L_f * (Real.pi / 2) + 1), by positivity, fun s hs => ?_⟩
      rw [Real.dist_eq] at hs ⊢
      have hsub : (∫ x in (0 : ℝ)..1, f (s - x) * OMA.S_mo_504362_Proof.gFun n x) -
          (∫ x in (0 : ℝ)..1, f (t - x) * OMA.S_mo_504362_Proof.gFun n x) =
          ∫ x in (0 : ℝ)..1, (f (s - x) - f (t - x)) * OMA.S_mo_504362_Proof.gFun n x := by
        have h1 := intervalIntegral.integral_sub
          (show IntervalIntegrable (fun x => f (s - x) * OMA.S_mo_504362_Proof.gFun n x) MeasureTheory.volume 0 1 from
            ((hfcont.comp (continuous_const.sub continuous_id)).mul (OMA.S_mo_504362_Proof.continuous_gFun n)).intervalIntegrable 0 1)
          (show IntervalIntegrable (fun x => f (t - x) * OMA.S_mo_504362_Proof.gFun n x) MeasureTheory.volume 0 1 from
            ((hfcont.comp (continuous_const.sub continuous_id)).mul (OMA.S_mo_504362_Proof.continuous_gFun n)).intervalIntegrable 0 1)
        rw [← h1]
        apply intervalIntegral.integral_congr
        intro x _
        ring
      rw [hsub]
      calc
        |∫ x in (0 : ℝ)..1, (f (s - x) - f (t - x)) * OMA.S_mo_504362_Proof.gFun n x|
          ≤ ∫ x in (0 : ℝ)..1, |(f (s - x) - f (t - x)) * OMA.S_mo_504362_Proof.gFun n x| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _ in (0 : ℝ)..1, L_f * |s - t| * (Real.pi / 2) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (continuous_abs.comp (((hfcont.comp (continuous_const.sub continuous_id)).sub
              (hfcont.comp (continuous_const.sub continuous_id))).mul (OMA.S_mo_504362_Proof.continuous_gFun n))).intervalIntegrable 0 1
          · exact continuous_const.intervalIntegrable 0 1
          · intro x hx
            rw [abs_mul]
            apply mul_le_mul
            · calc
                |f (s - x) - f (t - x)| ≤ L_f * |(s - x) - (t - x)| := hflip (s - x) (t - x)
                _ = L_f * |s - t| := by ring_nf
            · simp only [OMA.S_mo_504362_Proof.gFun, hx, ↓reduceIte, OMA.S_mo_504362_Proof.wave, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
              calc
                Real.pi / 2 * |Real.sin (2 * Real.pi * n * x)| ≤ Real.pi / 2 * 1 := by
                  gcongr; exact Real.abs_sin_le_one _
                _ = Real.pi / 2 := mul_one _
            · exact abs_nonneg _
            · positivity
        _ = L_f * (Real.pi / 2) * |s - t| := by simp [intervalIntegral.integral_const]; ring
        _ ≤ (L_f * (Real.pi / 2) + 1) * |s - t| := by gcongr; linarith
        _ < (L_f * (Real.pi / 2) + 1) * (ε / (L_f * (Real.pi / 2) + 1)) := by gcongr
        _ = ε := by field_simp
    calc
      ∫ t in (0 : ℝ)..2, |∫ x in (0 : ℝ)..1, f (t - x) * OMA.S_mo_504362_Proof.gFun n x|
        ≤ ∫ _ in (0 : ℝ)..2, L_f / (n : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact hconv_cont.intervalIntegrable 0 2
          · exact continuous_const.intervalIntegrable 0 2
          · intro t _
            exact hpt t
      _ = 2 * L_f / (n : ℝ) := by simp [intervalIntegral.integral_const]
