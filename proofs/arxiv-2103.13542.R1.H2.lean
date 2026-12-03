import OMAReductions.R_arxiv_2103_13542_R1

namespace Arxiv210313542R1H2

namespace Asym

open Filter Asymptotics

theorem Q62 : (fun y : ℝ => Real.sqrt y) =o[atTop] (fun y : ℝ => y) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop ((1 / ε) ^ 2), eventually_gt_atTop 0] with y hy hy0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg y), abs_of_pos hy0]
  have h1 : 1 / ε ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hy
  have h2 : 1 ≤ ε * Real.sqrt y := by
    rw [div_le_iff₀ hε] at h1
    linarith
  have h3 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  nlinarith [Real.sqrt_nonneg y]

theorem Q45 :
    (fun T : ℝ => T * Real.sqrt (Real.log T)) =o[atTop] (fun T : ℝ => T * Real.log T) :=
  (isBigO_refl (fun T : ℝ => T) atTop).mul_isLittleO
    (Q62.comp_tendsto Real.tendsto_log_atTop)

end Asym

namespace DirichletPoly

open Filter Asymptotics Finset Complex

theorem Q23 {w : ℝ} (hw : w ≠ 0) (T : ℝ) :
    ‖∫ t in T..(2 * T), cexp (↑t * ↑w * I)‖ ≤ 2 / |w| := by
  have hc : (↑w * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hw) I_ne_zero
  have e : (fun t : ℝ => cexp (↑t * ↑w * I)) = fun t : ℝ => cexp ((↑w * I) * ↑t) := by
    ext t
    ring_nf
  rw [e, integral_exp_mul_complex hc, norm_div]
  have h1 : ∀ x : ℝ, ‖cexp ((↑w * I) * ↑x)‖ = 1 := by
    intro x
    rw [norm_exp]
    simp
  have hn : ‖(↑w * I : ℂ)‖ = |w| := by simp
  rw [hn]
  have : ‖cexp ((↑w * I) * ↑(2 * T)) - cexp ((↑w * I) * ↑T)‖ ≤ 2 := by
    calc _ ≤ ‖cexp ((↑w * I) * ↑(2 * T))‖ + ‖cexp ((↑w * I) * ↑T)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, h1]; norm_num
  exact div_le_div_of_nonneg_right this (abs_nonneg _)

theorem Q56 {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + ↑t * I)) = cexp (-(1 / 2 + ↑t * I) * ↑(Real.log n)) := by
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm, natCast_log]

theorem Q46 (a b : ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    a * (m : ℂ) ^ (-(1 / 2 + ↑t * I)) * (starRingEnd ℂ) (b * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) =
      a * (starRingEnd ℂ) b * cexp (↑(-(Real.log m + Real.log n) / 2)) *
        cexp (↑t * ↑(Real.log n - Real.log m) * I) := by
  rw [Q56 hm, Q56 hn, map_mul, ← exp_conj]
  rw [show a * cexp (-(1 / 2 + ↑t * I) * ↑(Real.log m)) *
      ((starRingEnd ℂ) b * cexp ((starRingEnd ℂ) (-(1 / 2 + ↑t * I) * ↑(Real.log n)))) =
      a * (starRingEnd ℂ) b * (cexp (-(1 / 2 + ↑t * I) * ↑(Real.log m)) *
        cexp ((starRingEnd ℂ) (-(1 / 2 + ↑t * I) * ↑(Real.log n)))) by ring,
    ← Complex.exp_add, mul_assoc (a * (starRingEnd ℂ) b), ← Complex.exp_add]
  congr 2
  simp only [map_mul, map_neg, map_add, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
  push_cast
  ring

theorem sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_norm, ← Complex.mul_conj]

theorem Q63 (a : ℕ → ℂ) (N : ℕ) (T : ℝ) :
    ((∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        a m * (starRingEnd ℂ) (a n) * cexp (↑(-(Real.log m + Real.log n) / 2)) *
          ∫ t in T..(2 * T), cexp (↑t * ↑(Real.log n - Real.log m) * I) := by
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ t : ℝ, ((‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        a m * (starRingEnd ℂ) (a n) * cexp (↑(-(Real.log m + Real.log n) / 2)) *
          cexp (↑t * ↑(Real.log n - Real.log m) * I) := by
    intro t
    rw [sq_norm_eq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm1 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn1 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    exact Q46 (a m) (a n) hm1 hn1 t
  simp_rw [hpt]
  have hc : ∀ (c : ℂ) (w : ℝ), Continuous fun t : ℝ => c * cexp (↑t * ↑w * I) := by
    intro c w
    fun_prop
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (continuous_finsetSum _ fun n _ => hc _ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n _ => (hc _ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul]

theorem Q65 (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    2 * Real.exp (-(Real.log m + Real.log n) / 2) ≤ 1 / (m : ℝ) + 1 / n := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set x := Real.exp (-Real.log m / 2)
  set y := Real.exp (-Real.log n / 2)
  have hx : x ^ 2 = 1 / (m : ℝ) := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.log m / 2) = -Real.log m by push_cast; ring,
      Real.exp_neg, Real.exp_log hm', one_div]
  have hy : y ^ 2 = 1 / (n : ℝ) := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.log n / 2) = -Real.log n by push_cast; ring,
      Real.exp_neg, Real.exp_log hn', one_div]
  have hxy : Real.exp (-(Real.log m + Real.log n) / 2) = x * y := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hxy, ← hx, ← hy]
  nlinarith [sq_nonneg (x - y)]

theorem Q68 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| ≤
      1 / (m : ℝ) + 1 / n + 2 / |(n : ℝ) - m| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1m : 0 < 1 / (m : ℝ) := by positivity
  have h1n : 0 < 1 / (n : ℝ) := by positivity
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · have hlt : (m : ℝ) < n := by exact_mod_cast h
    have hlog : ((n : ℝ) - m) / n ≤ Real.log n - Real.log m := by
      have := Real.one_sub_inv_le_log_of_pos (x := (n : ℝ) / m) (by positivity)
      rw [Real.log_div hn'.ne' hm'.ne', inv_div] at this
      calc ((n : ℝ) - m) / n = 1 - m / n := by field_simp
        _ ≤ _ := this
    have hpos : 0 < ((n : ℝ) - m) / n := div_pos (by linarith) hn'
    rw [abs_of_pos (lt_of_lt_of_le hpos hlog), abs_of_pos (by linarith : (0 : ℝ) < n - m)]
    calc (1 / (m : ℝ) + 1 / n) / (Real.log n - Real.log m)
        ≤ (1 / (m : ℝ) + 1 / n) / (((n : ℝ) - m) / n) :=
          div_le_div_of_nonneg_left (by positivity) hpos hlog
      _ = 1 / (m : ℝ) + 2 / ((n : ℝ) - m) := by
          have : (n : ℝ) - m ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ _ := by linarith
  · have hlt : (n : ℝ) < m := by exact_mod_cast h
    have hlog : ((m : ℝ) - n) / m ≤ Real.log m - Real.log n := by
      have := Real.one_sub_inv_le_log_of_pos (x := (m : ℝ) / n) (by positivity)
      rw [Real.log_div hm'.ne' hn'.ne', inv_div] at this
      calc ((m : ℝ) - n) / m = 1 - n / m := by field_simp
        _ ≤ _ := this
    have hpos : 0 < ((m : ℝ) - n) / m := div_pos (by linarith) hm'
    rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hpos hlog), abs_sub_comm,
      abs_of_pos (by linarith : (0 : ℝ) < m - n)]
    calc (1 / (m : ℝ) + 1 / n) / (Real.log m - Real.log n)
        ≤ (1 / (m : ℝ) + 1 / n) / (((m : ℝ) - n) / m) :=
          div_le_div_of_nonneg_left (by positivity) hpos hlog
      _ = 1 / (n : ℝ) + 2 / ((m : ℝ) - n) := by
          have : (m : ℝ) - n ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ _ := by linarith

theorem Q57 {S U : Finset ℕ} (φ : ℕ → ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hinj : Set.InjOn φ S) (hmap : ∀ n ∈ S, φ n ∈ U) :
    ∑ n ∈ S, g (φ n) ≤ ∑ k ∈ U, g k := by
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
    (fun k _ _ => hg k)

theorem Q58 {m N : ℕ} (hm : m ∈ Icc 1 N) :
    ∑ n ∈ (Icc 1 N).erase m, 1 / |(n : ℝ) - m| ≤ 2 * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) := by
  have hm1 := Finset.mem_Icc.mp hm
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => n < m), two_mul]
  have hg : ∀ k : ℕ, 0 ≤ 1 / (k : ℝ) := fun k => by positivity
  refine add_le_add ?_ ?_
  · have e : ∀ n ∈ ((Icc 1 N).erase m).filter (fun n => n < m),
        1 / |(n : ℝ) - m| = 1 / ((m - n : ℕ) : ℝ) := by
      intro n hn
      have hlt := (Finset.mem_filter.mp hn).2
      rw [Nat.cast_sub hlt.le, abs_sub_comm, abs_of_pos (by
        have : (n : ℝ) < m := by exact_mod_cast hlt
        linarith)]
    rw [Finset.sum_congr rfl e]
    refine Q57 (fun n => m - n) (fun k => 1 / (k : ℝ)) hg ?_ ?_
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      simp only at hxy
      omega
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hn'' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn'.1)
      simp only [Finset.mem_Icc]
      omega
  · have e : ∀ n ∈ ((Icc 1 N).erase m).filter (fun n => ¬ n < m),
        1 / |(n : ℝ) - m| = 1 / ((n - m : ℕ) : ℝ) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hne := Finset.ne_of_mem_erase hn'.1
      have hlt : m < n := by omega
      rw [Nat.cast_sub hlt.le, abs_of_pos (by
        have : (m : ℝ) < n := by exact_mod_cast hlt
        linarith)]
    rw [Finset.sum_congr rfl e]
    refine Q57 (fun n => n - m) (fun k => 1 / (k : ℝ)) hg ?_ ?_
    · intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hx2 := Finset.ne_of_mem_erase hx'.1
      have hy2 := Finset.ne_of_mem_erase hy'.1
      simp only at hxy
      omega
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hne := Finset.ne_of_mem_erase hn'.1
      have hn'' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn'.1)
      simp only [Finset.mem_Icc]
      omega

theorem Q47 (N : ℕ) :
    ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m,
        (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| ≤
      6 * N * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) := by
  set H := ∑ k ∈ Icc 1 N, 1 / (k : ℝ)
  have step : ∀ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m,
      (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| ≤ N * (1 / (m : ℝ)) + 5 * H := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    calc ∑ n ∈ (Icc 1 N).erase m, (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m|
        ≤ ∑ n ∈ (Icc 1 N).erase m, (1 / (m : ℝ) + 1 / n + 2 / |(n : ℝ) - m|) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1
          exact Q68 hm1 hn1 (Finset.ne_of_mem_erase hn).symm
      _ = ∑ n ∈ (Icc 1 N).erase m, (1 / (m : ℝ) + 1 / n) +
            2 * ∑ n ∈ (Icc 1 N).erase m, 1 / |(n : ℝ) - m| := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
      _ ≤ ∑ n ∈ Icc 1 N, (1 / (m : ℝ) + 1 / n) + 2 * (2 * H) := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun n _ _ => by positivity)
          · exact mul_le_mul_of_nonneg_left (Q58 hm) (by norm_num)
      _ = N * (1 / (m : ℝ)) + 5 * H := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          ring
  calc _ ≤ ∑ m ∈ Icc 1 N, (N * (1 / (m : ℝ)) + 5 * H) := Finset.sum_le_sum step
    _ = 6 * N * H := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul]
        simp only [add_tsub_cancel_right]
        ring

end DirichletPoly

namespace DiagonalSum

open Filter Asymptotics Finset Complex

open DirichletPoly

theorem Q48 (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (N : ℕ) (T : ℝ) :
    |(∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2) -
        T * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / n| ≤ 6 * N * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) := by
  set J : ℕ → ℕ → ℂ := fun m n => a m * (starRingEnd ℂ) (a n) *
    cexp (↑(-(Real.log m + Real.log n) / 2)) *
      ∫ t in T..(2 * T), cexp (↑t * ↑(Real.log n - Real.log m) * I) with hJ
  have hdiag : ∀ m ∈ Icc 1 N, J m m = ((T * (‖a m‖ ^ 2 / m) : ℝ) : ℂ) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    have h0 : (fun t : ℝ => cexp (↑t * ↑(Real.log m - Real.log m) * I)) = fun _ => 1 := by
      ext t
      simp
    have he : cexp (↑(-(Real.log m + Real.log m) / 2)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_exp, show -(Real.log m + Real.log m) / 2 = -Real.log m by ring,
        Real.exp_neg, Real.exp_log hm', one_div]
    simp only [hJ]
    rw [h0, intervalIntegral.integral_const, he, ← sq_norm_eq]
    simp only [real_smul, mul_one]
    push_cast
    ring
  have hoff : ∀ m ∈ Icc 1 N, ∀ n ∈ (Icc 1 N).erase m,
      ‖J m n‖ ≤ (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| := by
    intro m hm n hn
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1
    have hmn : n ≠ m := Finset.ne_of_mem_erase hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hw : Real.log n - Real.log m ≠ 0 := by
      intro h
      have h2 : Real.log n = Real.log m := by linarith
      have := Real.log_injOn_pos (Set.mem_Ioi.mpr hn') (Set.mem_Ioi.mpr hm') h2
      exact hmn (by exact_mod_cast this)
    have hwpos : 0 < |Real.log n - Real.log m| := abs_pos.mpr hw
    simp only [hJ]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_exp, ofReal_re]
    have h2 := Q23 hw T
    have h3 := Q65 m n (by omega) (by omega)
    have hexp : 0 ≤ Real.exp (-(Real.log m + Real.log n) / 2) := (Real.exp_pos _).le
    calc ‖a m‖ * ‖a n‖ * Real.exp (-(Real.log ↑m + Real.log ↑n) / 2) *
          ‖∫ t in T..(2 * T), cexp (↑t * ↑(Real.log n - Real.log m) * I)‖
        ≤ 1 * 1 * Real.exp (-(Real.log ↑m + Real.log ↑n) / 2) *
            (2 / |Real.log n - Real.log m|) := by
          gcongr
          · exact ha m
          · exact ha n
      _ = 2 * Real.exp (-(Real.log ↑m + Real.log ↑n) / 2) / |Real.log n - Real.log m| := by
          ring
      _ ≤ (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| :=
          div_le_div_of_nonneg_right h3 hwpos.le
  have hsplit : (((∫ t in T..(2 * T),
      ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2) -
        T * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / n : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, J m n := by
    rw [ofReal_sub, Q63]
    have e1 : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, J m n =
        ∑ m ∈ Icc 1 N, J m m + ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, J m n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m hm => (Finset.add_sum_erase _ _ hm).symm
    have e2 : ∑ m ∈ Icc 1 N, J m m = ((T * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / n : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl hdiag, Finset.mul_sum]
      push_cast
      rfl
    simp only [hJ] at e1 e2
    rw [e1, e2]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit]
  calc ‖∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, J m n‖
      ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, ‖J m n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
    _ ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m,
          (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hoff m hm n hn
    _ ≤ _ := Q47 N

theorem Icc_one_eq (N : ℕ) : Icc 1 N = Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N

theorem Q75 (N : ℕ) : ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n * (n + 1)) = N / (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

end DiagonalSum

namespace Continuation

open Filter Asymptotics Finset Complex MeasureTheory

noncomputable def Q6 {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊u⌋₊, χ k

noncomputable def Q7 {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := (∑ k ∈ Icc 1 q, χ k) / q

noncomputable def Q1 {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ := Q6 χ u - Q7 χ * u

theorem Q52 (f : ℕ → ℂ) (q : ℕ) (hf : ∀ n, f (n + q) = f n) (N : ℕ) :
    ∑ k ∈ Ioc N (N + q), f k = ∑ k ∈ Ioc 0 q, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := Finset.sum_Ioc_consecutive f (Nat.le_succ N) (show N + 1 ≤ N + q + 1 by omega)
    have h2 := Finset.sum_Ioc_consecutive f (show N ≤ N + q by omega)
      (show N + q ≤ N + q + 1 by omega)
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton] at h1 h2
    have h3 : f (N + q + 1) = f (N + 1) := by
      rw [show N + q + 1 = N + 1 + q by omega]
      exact hf _
    rw [← ih, show N + 1 + q = N + q + 1 by omega]
    linear_combination h1 - h2 + h3

theorem Icc_one_eq (N : ℕ) : Icc 1 N = Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N

theorem Q29 {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ ((n + q : ℕ) : ZMod q) = χ (n : ZMod q) := by
  push_cast
  rw [ZMod.natCast_self, add_zero]

theorem Q32 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ) :
    ∑ k ∈ Icc 1 (M + q), χ k = ∑ k ∈ Icc 1 M, χ k + q * Q7 χ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Q7, mul_div_cancel₀ _ hq, Icc_one_eq, Icc_one_eq, Icc_one_eq,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) (Nat.le_add_right M q),
    Q52 (fun k => χ k) q (fun n => Q29 χ n) M]

theorem Q30 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ‖Q7 χ‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [Q7, norm_div, Complex.norm_natCast, div_le_one hq]
  calc ‖∑ k ∈ Icc 1 q, χ k‖ ≤ ∑ k ∈ Icc 1 q, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc 1 q, (1 : ℝ) := Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
    _ = q := by simp

theorem Q59 {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    ‖∑ k ∈ Icc 1 M, χ k‖ ≤ M := by
  calc ‖∑ k ∈ Icc 1 M, χ k‖ ≤ ∑ k ∈ Icc 1 M, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
    _ = M := by simp

theorem Q69 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ‖∑ k ∈ Icc 1 M, χ k - Q7 χ * ((M : ℝ) + θ : ℝ)‖ ≤ 2 * q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hc := Q30 χ
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < q
    · have hM' : (M : ℝ) + 1 ≤ q := by exact_mod_cast hM
      have h1 := Q59 χ M
      have h2 : ‖Q7 χ * (((M : ℝ) + θ : ℝ) : ℂ)‖ ≤ q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc ‖Q7 χ‖ * ((M : ℝ) + θ) ≤ 1 * ((M : ℝ) + θ) := by gcongr
          _ ≤ q := by linarith
      calc _ ≤ ‖∑ k ∈ Icc 1 M, χ k‖ + ‖Q7 χ * (((M : ℝ) + θ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ (M : ℝ) + q := add_le_add h1 h2
        _ ≤ 2 * q := by linarith
    · have hlt : M - q < M := by omega
      have h := ih (M - q) hlt
      have hMq : M = (M - q) + q := by omega
      have hsum := Q32 χ (M - q)
      rw [← hMq] at hsum
      rw [hsum]
      have hcast : ((M - q : ℕ) : ℝ) = (M : ℝ) - q := by rw [Nat.cast_sub (by omega)]
      rw [hcast] at h
      have e : ∑ k ∈ Icc 1 (M - q), χ k + q * Q7 χ - Q7 χ * (((M : ℝ) + θ : ℝ) : ℂ) =
          ∑ k ∈ Icc 1 (M - q), χ k - Q7 χ * ((((M : ℝ) - q) + θ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e]
      exact h

theorem Q14 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    ‖Q1 χ u‖ ≤ 2 * q := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have h := Q69 χ ⌊u⌋₊ (u - ⌊u⌋₊) (by linarith) (by linarith)
  rw [show ((⌊u⌋₊ : ℝ) + (u - ⌊u⌋₊) : ℝ) = u by ring] at h
  exact h

theorem Q27 {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (Q6 χ) := by
  have : Q6 χ = (fun n : ℕ => ∑ k ∈ Icc 1 n, χ k) ∘ Nat.floor := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

theorem Q13 {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (Q1 χ) := by
  have : Q1 χ = fun u => Q6 χ u - Q7 χ * (u : ℂ) := rfl
  rw [this]
  exact (Q27 χ).sub (measurable_const.mul Complex.measurable_ofReal)

theorem Q10 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Q1 χ t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 2 * q) (integrableOn_Ioi_cpow_of_lt hre ha)
    (Q13 χ).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact Q14 χ (le_of_lt (lt_trans ha ht))

theorem Q35 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ), Q6 χ t * (t : ℂ) ^ (-(s + 1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    LSeries_eq_mul_integral' (fun n => χ n) zero_le_one (by simpa using hs)]
  · rfl
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _), Nat.abs_cast]
    calc ∑ k ∈ Icc 1 n, ‖χ k‖ ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
      _ = n := by simp

theorem Q24 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    Q6 χ t * (t : ℂ) ^ (-(s + 1)) =
      Q7 χ * (t : ℂ) ^ (-s) + Q1 χ t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, Q1]
  ring

theorem Q64 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), Q6 χ t * (t : ℂ) ^ (-(s + 1)) =
      Q7 χ / (s - 1) + ∫ t in Set.Ioi (1 : ℝ), Q1 χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => Q24 χ s (lt_trans one_pos ht)),
    integral_add ((integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _)
      (Q10 χ hs0 one_pos),
    integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

noncomputable def Q3 {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ → ℂ := Set.indicator (Set.Ioi 1) (Q1 χ)

theorem Q15 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (Q3 χ) (-s) = ∫ t in Set.Ioi (1 : ℝ), Q1 χ t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • Q3 χ t =
      Set.indicator (Set.Ioi 1) (fun t : ℝ => Q1 χ t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Q3, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [Q3, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem Q17 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : ‖Q3 χ t‖ ≤ 2 * q := by
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · rw [Q3, Set.indicator_of_mem ht]
    exact Q14 χ (le_of_lt (lt_trans one_pos ht))
  · rw [Q3, Set.indicator_of_notMem ht, norm_zero]
    positivity

theorem Q12 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (fun z => mellin (Q3 χ) (-z)) s := by
  have hmeas : Measurable (Q3 χ) := (Q13 χ).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn (Q3 χ) (Set.Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable (2 * q)
      (Eventually.of_forall fun t => Q17 χ t)
  have h1 : Q3 χ =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine IsBigO.of_bound (2 * q) (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact Q17 χ t
  have h2 : Q3 χ =O[nhdsWithin 0 (Set.Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Q3, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2 (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem Q60 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hs' : 0 < s.im) :
    χ.LFunction s = s * (Q7 χ / (s - 1) + ∫ t in Set.Ioi (1 : ℝ), Q1 χ t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (Q7 χ / (z - 1) + mellin (Q3 χ) (-z)) with hF
  have hLd : DifferentiableOn ℂ χ.LFunction U := fun z hz =>
    (χ.differentiableAt_LFunction z (Or.inl (hne1 z hz))).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (Q12 χ hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : χ.LFunction =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [Q35 χ hz, Q64 χ hz, Q15]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [Q15]

end Continuation

namespace Truncation

open Filter Asymptotics Finset Complex MeasureTheory

open Continuation

theorem Q25 {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∑ k ∈ Icc 0 n, (if k = 0 then 0 else χ k) = ∑ k ∈ Icc 1 n, χ k := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), if_pos rfl, zero_add, ← Icc_one_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := (Finset.mem_Icc.mp hk).1
  rw [if_neg (by omega)]

theorem Q28 (r : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ r) (Set.Icc a b) := fun t ht =>
  (Complex.continuousAt_ofReal_cpow_const t r (Or.inr (by linarith [ht.1]))).continuousWithinAt

theorem Q76 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, χ k * (k : ℂ) ^ (-s) =
      (x : ℂ) ^ (-s) * Q6 χ x + s * ∫ t in Set.Ioc 1 x, Q6 χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set c' : ℕ → ℂ := fun k => if k = 0 then 0 else χ k with hc'
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) with hf
  have hderiv : ∀ t : ℝ, t ≠ 0 → deriv f t = -s * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    rw [hf, Complex.deriv_ofReal_cpow_const ht hns, show -s - 1 = -(s + 1) by ring]
  have hdiff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ f t := fun t ht =>
    (hasDerivAt_ofReal_cpow_const (by linarith [ht.1] : t ≠ 0) hns).differentiableAt
  have hint : IntegrableOn (deriv f) (Set.Icc 1 x) := by
    have hc : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-(s + 1))) (Set.Icc 1 x) :=
      continuousOn_const.mul (Q28 _ one_pos)
    exact hc.integrableOn_Icc.congr_fun
      (fun t ht => (hderiv t (by linarith [ht.1] : t ≠ 0)).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c' zero_le_one hx hdiff hint
  rw [Nat.floor_one, Q25, Q25] at h
  have hint2 : ∫ t in Set.Ioc 1 x, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c' k =
      -s * ∫ t in Set.Ioc 1 x, Q6 χ t * (t : ℂ) ^ (-(s + 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hderiv t (by linarith [ht.1] : t ≠ 0), Q25, Q6]
    ring
  rw [hint2] at h
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hN]
  have hsum : ∑ k ∈ Ioc 1 ⌊x⌋₊, χ k * (k : ℂ) ^ (-s) = ∑ k ∈ Ioc 1 ⌊x⌋₊, f k * c' k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := (Finset.mem_Ioc.mp hk).1
    rw [hf, hc']
    simp only
    rw [if_neg (by omega), ofReal_natCast, mul_comm]
  rw [hsum, h]
  simp only [hf, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, map_one, ofReal_one,
    one_cpow, one_mul]
  rw [Q6]
  ring

theorem Q84 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    s * (Q7 χ / (s - 1) + ∫ t in Set.Ioi (1 : ℝ), Q1 χ t * (t : ℂ) ^ (-(s + 1))) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, χ k * (k : ℂ) ^ (-s) - (x : ℂ) ^ (-s) * Q1 χ x +
        Q7 χ * (x : ℂ) ^ (1 - s) / (s - 1) +
          s * ∫ t in Set.Ioi x, Q1 χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hx0 : 0 < x := by linarith
  have hIoi1 := Q10 χ hs one_pos
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), Q1 χ t * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Set.Ioc 1 x, Q1 χ t * (t : ℂ) ^ (-(s + 1))) +
        ∫ t in Set.Ioi x, Q1 χ t * (t : ℂ) ^ (-(s + 1)) := by
    have := setIntegral_union (f := fun t : ℝ => Q1 χ t * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioc_disjoint_Ioi_same (a := (1 : ℝ)) (b := x)) measurableSet_Ioi
      (hIoi1.mono_set Set.Ioc_subset_Ioi_self) (Q10 χ hs hx0)
    rwa [Set.Ioc_union_Ioi_eq_Ioi hx] at this
  have hpowint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioc 1 x) :=
    ((Q28 (-s) one_pos).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcRint : IntegrableOn (fun t : ℝ => Q1 χ t * (t : ℂ) ^ (-(s + 1))) (Set.Ioc 1 x) :=
    hIoi1.mono_set Set.Ioc_subset_Ioi_self
  have hcSint : IntegrableOn (fun t : ℝ => Q6 χ t * (t : ℂ) ^ (-(s + 1))) (Set.Ioc 1 x) := by
    refine IntegrableOn.congr_fun
      (f := fun t : ℝ => Q7 χ * (t : ℂ) ^ (-s) + Q1 χ t * (t : ℂ) ^ (-(s + 1)))
      ((hpowint.const_mul (Q7 χ)).add hcRint) (fun t ht => ?_) measurableSet_Ioc
    exact (Q24 χ s (lt_trans one_pos ht.1)).symm
  have hIoc : ∫ t in Set.Ioc 1 x, Q1 χ t * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Set.Ioc 1 x, Q6 χ t * (t : ℂ) ^ (-(s + 1))) -
        Q7 χ * ∫ t in Set.Ioc 1 x, (t : ℂ) ^ (-s) := by
    rw [← integral_const_mul, ← integral_sub hcSint (hpowint.const_mul (Q7 χ))]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [Q24 χ s (lt_trans one_pos ht.1)]
    ring
  have hs1' : -s ≠ -1 := fun h => hs1 (by linear_combination -h)
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 x := by
    rw [Set.uIcc_of_le hx]
    intro h
    linarith [h.1]
  have hpow : ∫ t in Set.Ioc 1 x, (t : ℂ) ^ (-s) = ((x : ℂ) ^ (-s + 1) - 1) / (-s + 1) := by
    rw [← intervalIntegral.integral_of_le hx, integral_cpow (Or.inr ⟨hs1', h0⟩), ofReal_one,
      one_cpow]
  have habel := Q76 χ hs hx
  have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hx1 : (x : ℂ) ^ (-s + 1) = (x : ℂ) ^ (-s) * x := by
    rw [cpow_add _ _ hxne, cpow_one]
  have hx2 : (x : ℂ) ^ (1 - s) = (x : ℂ) ^ (-s) * x := by
    rw [show (1 : ℂ) - s = -s + 1 by ring, hx1]
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsm1' : -s + 1 ≠ 0 := fun h => hsm1 (by linear_combination -h)
  rw [hsplit, hIoc, hpow, habel, hx1, hx2, Q1]
  field_simp
  ring

theorem repr {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (hs' : 0 < s.im) {x : ℝ} (hx : 1 ≤ x) :
    χ.LFunction s - ∑ k ∈ Icc 1 ⌊x⌋₊, χ k * (k : ℂ) ^ (-s) =
      -((x : ℂ) ^ (-s) * Q1 χ x) + Q7 χ * (x : ℂ) ^ (1 - s) / (s - 1) +
        s * ∫ t in Set.Ioi x, Q1 χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs'
    simp at hs'
  rw [Q60 χ hs hs', Q84 χ hs hs1 hx]
  ring

end Truncation

namespace GaussianWeight

open Filter Asymptotics Finset Complex MeasureTheory

noncomputable def Q4 (T t : ℝ) : ℝ := Real.exp (1 - t ^ 2 / (4 * T ^ 2))

noncomputable def Q16 (T l : ℝ) : ℂ := ∫ t : ℝ, (Q4 T t : ℂ) * cexp (↑t * ↑l * I)

noncomputable def Q2 (T l : ℝ) : ℝ :=
  (4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (1 - T ^ 2 * l ^ 2)

theorem Q49 {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t ≤ 2 * T) : 1 ≤ Q4 T t := by
  rw [Q4]
  apply Real.one_le_exp
  have h1 : t ^ 2 ≤ 4 * T ^ 2 := by nlinarith
  have h4 : 0 < 4 * T ^ 2 := by positivity
  rw [sub_nonneg, div_le_one h4]
  exact h1

theorem Q33 (T : ℝ) : Continuous (Q4 T) := by
  unfold Q4
  fun_prop

theorem Q20 {T : ℝ} (hT : 0 < T) : Integrable (Q4 T) := by
  have hb : 0 < 1 / (4 * T ^ 2) := by positivity
  have := (integrable_exp_neg_mul_sq hb).const_mul (Real.exp 1)
  refine this.congr (Eventually.of_forall fun t => ?_)
  simp only [Q4]
  rw [← Real.exp_add]
  congr 1
  ring

theorem Q42 {T : ℝ} (l t : ℝ) :
    (Q4 T t : ℂ) * cexp (↑t * ↑l * I) =
      cexp (((-(1 / (4 * T ^ 2)) : ℝ) : ℂ) * ↑t ^ 2 + (↑l * I) * ↑t + 1) := by
  rw [Q4, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Q43 {T : ℝ} (hT : 0 < T) (l : ℝ) : ‖Q16 T l‖ = Q2 T l := by
  have hb : (((-(1 / (4 * T ^ 2)) : ℝ) : ℂ)).re < 0 := by
    rw [ofReal_re]
    have : 0 < 1 / (4 * T ^ 2) := by positivity
    linarith
  rw [Q16]
  simp_rw [Q42 l]
  rw [integral_cexp_quadratic hb, norm_mul]
  have e1 : (↑Real.pi / -(((-(1 / (4 * T ^ 2)) : ℝ) : ℂ))) = ((4 * Real.pi * T ^ 2 : ℝ) : ℂ) := by
    have hT2 : (T : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hT.ne')
    push_cast
    field_simp
  have e2 : (1 : ℂ) - (↑l * I) ^ 2 / (4 * (((-(1 / (4 * T ^ 2)) : ℝ) : ℂ))) =
      ((1 - T ^ 2 * l ^ 2 : ℝ) : ℂ) := by
    have hT2 : (T : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hT.ne')
    rw [mul_pow, I_sq]
    push_cast
    field_simp
  have e3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, norm_cpow_eq_rpow_re_of_pos (by positivity), ofReal_re, norm_exp, ofReal_re, Q2]

theorem Q22 (T : ℝ) : Continuous (Q2 T) := by
  unfold Q2
  fun_prop

theorem F_le {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    Real.exp (-u / 2) * Q2 T u ≤
      ((4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (9 / 8)) * Real.exp (-(T ^ 2 / 2) * u ^ 2) := by
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  calc Real.exp (-u / 2) * Q2 T u
      = (4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-u / 2 + (1 - T ^ 2 * u ^ 2)) := by
        rw [Q2, Real.exp_add]
        ring
    _ ≤ (4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (9 / 8 + -(T ^ 2 / 2) * u ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_nonneg (u + 1 / 2), mul_le_mul_of_nonneg_right hT2 hu2]
    _ = ((4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (9 / 8)) *
          Real.exp (-(T ^ 2 / 2) * u ^ 2) := by
        rw [Real.exp_add]
        ring

theorem Q53 {T : ℝ} (hT : 1 ≤ T) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * Q2 T u) := by
  have hb : 0 < T ^ 2 / 2 := by positivity
  refine Integrable.mono' ((integrable_exp_neg_mul_sq hb).const_mul
    ((4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (9 / 8)))
    ((Real.continuous_exp.comp (by fun_prop)).mul (Q22 T)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold Q2; positivity)]
  exact F_le hT u

theorem K_le {T : ℝ} (hT : 1 ≤ T) : ∫ u : ℝ, Real.exp (-u / 2) * Q2 T u ≤ 100 := by
  have hT0 : 0 < T := by linarith
  have hb : 0 < T ^ 2 / 2 := by positivity
  have h1 : ∫ u : ℝ, Real.exp (-u / 2) * Q2 T u ≤
      ∫ u : ℝ, ((4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (9 / 8)) *
        Real.exp (-(T ^ 2 / 2) * u ^ 2) :=
    integral_mono (Q53 hT) ((integrable_exp_neg_mul_sq hb).const_mul _) (F_le hT)
  rw [integral_const_mul, integral_gaussian] at h1
  have h2 : (4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.sqrt (Real.pi / (T ^ 2 / 2)) =
      Real.sqrt (8 * Real.pi ^ 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have h3 : Real.sqrt (8 * Real.pi ^ 2) ≤ 12 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h4 : Real.exp (9 / 8) ≤ 8 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    have h5 : Real.exp (9 / 8) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have h6 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  calc ∫ u : ℝ, Real.exp (-u / 2) * Q2 T u
      ≤ (4 * Real.pi * T ^ 2) ^ (1 / 2 : ℝ) * Real.exp (9 / 8) *
          Real.sqrt (Real.pi / (T ^ 2 / 2)) := h1
    _ = Real.sqrt (8 * Real.pi ^ 2) * Real.exp (9 / 8) := by rw [← h2]; ring
    _ ≤ 12 * 8 := by gcongr
    _ ≤ 100 := by norm_num

end GaussianWeight

namespace MeanSquareBound

open Filter Asymptotics Finset Complex MeasureTheory

open GaussianWeight

noncomputable def Q8 (t y : ℝ) : ℂ := cexp (-(↑t * ↑y) * I)

theorem Q19 (t y : ℝ) : ‖Q8 t y‖ = 1 := by
  rw [Q8, show -(↑t * ↑y) * I = ((-(t * y) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem Q9 : Continuous (fun p : ℝ × ℝ => Q8 p.1 p.2) := by
  unfold Q8
  fun_prop

theorem Q50 (t y y' : ℝ) :
    Q8 t y * (starRingEnd ℂ) (Q8 t y') = cexp (↑t * ↑(y' - y) * I) := by
  rw [Q8, Q8, ← exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, conj_ofReal, conj_I]
  push_cast
  ring

noncomputable def Q5 (h : ℝ → ℂ) (t : ℝ) : ℂ := ∫ y, h y * Q8 t y

theorem Q26 (h : ℝ → ℂ) (t : ℝ) : ‖Q5 h t‖ ≤ ∫ y, ‖h y‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext y
  rw [norm_mul, Q19, mul_one]

theorem Q18 (h : ℝ → ℂ) (hint : Integrable h) : Continuous (Q5 h) := by
  refine continuous_of_dominated (F := fun t y => h y * Q8 t y) (bound := fun y => ‖h y‖)
    (fun t => hint.aestronglyMeasurable.mul
      (Q9.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun y => by rw [norm_mul, Q19, mul_one])
    hint.norm
    (Eventually.of_forall fun y => continuous_const.mul
      (Q9.comp (continuous_id.prodMk continuous_const)))

theorem sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_norm, ← Complex.mul_conj]

theorem Q61 (h : ℝ → ℂ) (hint : Integrable h) {T : ℝ} (hT : 0 < T) :
    ∫ t, (Q4 T t : ℂ) * (Q5 h t * (starRingEnd ℂ) (Q5 h t)) =
      ∫ y, h y * ∫ y', (starRingEnd ℂ) (h y') * Q16 T (y' - y) := by
  have hGc := Q18 h hint
  have hGb := Q26 h
  have hwc := Q33 T
  have hwi := Q20 hT
  have hwpos : ∀ t, 0 ≤ Q4 T t := fun t => (Real.exp_pos _).le
  have hGwi : Integrable (fun t => ‖Q5 h t‖ * Q4 T t) :=
    hwi.bdd_mul (c := ∫ y, ‖h y‖) hGc.norm.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_norm]; exact hGb t)
  have stepA : ∀ t, (Q4 T t : ℂ) * (Q5 h t * (starRingEnd ℂ) (Q5 h t)) =
      ∫ y, ((Q4 T t : ℂ) * (starRingEnd ℂ) (Q5 h t)) * (h y * Q8 t y) := by
    intro t
    rw [integral_const_mul]
    rw [show (∫ y, h y * Q8 t y) = Q5 h t from rfl]
    ring
  simp_rw [stepA]
  have hF : Integrable (Function.uncurry fun t y =>
      ((Q4 T t : ℂ) * (starRingEnd ℂ) (Q5 h t)) * (h y * Q8 t y)) (volume.prod volume) := by
    refine Integrable.mono' (hGwi.mul_prod hint.norm) ?_ (Eventually.of_forall fun ⟨t, y⟩ => ?_)
    · have h1 : Continuous fun p : ℝ × ℝ => (Q4 T p.1 : ℂ) * (starRingEnd ℂ) (Q5 h p.1) :=
        ((continuous_ofReal.comp hwc).mul (continuous_conj.comp hGc)).comp continuous_fst
      exact h1.aestronglyMeasurable.mul
        (hint.aestronglyMeasurable.comp_snd.mul Q9.aestronglyMeasurable)
    · simp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Q19, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hwpos t)]
      ring_nf
      exact le_refl _
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  have stepC : ∫ t, ((Q4 T t : ℂ) * (starRingEnd ℂ) (Q5 h t)) * (h y * Q8 t y) =
      h y * ∫ t, ((Q4 T t : ℂ) * Q8 t y) * (starRingEnd ℂ) (Q5 h t) := by
    rw [← integral_const_mul]
    congr 1
    ext t
    ring
  rw [stepC]
  congr 1
  have hconj : ∀ t, (starRingEnd ℂ) (Q5 h t) =
      ∫ y', (starRingEnd ℂ) (h y') * (starRingEnd ℂ) (Q8 t y') := by
    intro t
    rw [Q5, ← integral_conj]
    congr 1
    ext y'
    rw [map_mul]
  have stepD : ∀ t, ((Q4 T t : ℂ) * Q8 t y) * (starRingEnd ℂ) (Q5 h t) =
      ∫ y', ((Q4 T t : ℂ) * Q8 t y) * ((starRingEnd ℂ) (h y') * (starRingEnd ℂ) (Q8 t y')) := by
    intro t
    rw [hconj, integral_const_mul]
  simp_rw [stepD]
  have hF2 : Integrable (Function.uncurry fun t y' =>
      ((Q4 T t : ℂ) * Q8 t y) * ((starRingEnd ℂ) (h y') * (starRingEnd ℂ) (Q8 t y')))
      (volume.prod volume) := by
    refine Integrable.mono' (hwi.mul_prod hint.norm) ?_ (Eventually.of_forall fun ⟨t, y''⟩ => ?_)
    · have h1 : Continuous fun p : ℝ × ℝ => (Q4 T p.1 : ℂ) * Q8 p.1 y :=
        ((continuous_ofReal.comp hwc).comp continuous_fst).mul
          (Q9.comp (continuous_fst.prodMk continuous_const))
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => (starRingEnd ℂ) (h p.2))
          (volume.prod volume) :=
        continuous_conj.comp_aestronglyMeasurable hint.aestronglyMeasurable.comp_snd
      have h3 : Continuous fun p : ℝ × ℝ => (starRingEnd ℂ) (Q8 p.1 p.2) :=
        continuous_conj.comp Q9
      exact h1.aestronglyMeasurable.mul (h2.mul h3.aestronglyMeasurable)
    · simp only [Function.uncurry_apply_pair]
      simp only [norm_mul]
      rw [Complex.norm_conj, Complex.norm_conj, Q19,
        Q19, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwpos t)]
      ring_nf
      exact le_refl _
  rw [integral_integral_swap hF2]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  beta_reduce
  rw [Q16, ← integral_const_mul]
  congr 1
  ext t
  rw [← Q50]
  ring

theorem Q54 (h : ℝ → ℂ) (hm : AEStronglyMeasurable h volume) {a M : ℝ}
    (hM : 0 ≤ M) (h0 : ∀ y, y ≤ a → h y = 0) (hb : ∀ y, ‖h y‖ ≤ M * Real.exp (-y / 2))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in T..(2 * T), ‖Q5 h t‖ ^ 2 ≤ 100 * M ^ 2 * Real.exp (-a) := by
  have hT0 : 0 < T := by linarith
  set ρ : ℝ → ℝ := Set.indicator (Set.Ioi a) (fun y => M * Real.exp (-y / 2)) with hρ
  have hρi : Integrable ρ := by
    rw [hρ, integrable_indicator_iff measurableSet_Ioi]
    have := (exp_neg_integrableOn_Ioi a (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
    rw [show -(1 / 2) * y = -y / 2 by ring]
  have hhρ : ∀ y, ‖h y‖ ≤ ρ y := by
    intro y
    by_cases hy : y ∈ Set.Ioi a
    · rw [hρ, Set.indicator_of_mem hy]
      exact hb y
    · rw [hρ, Set.indicator_of_notMem hy, h0 y (not_lt.mp hy), norm_zero]
  have hint : Integrable h := hρi.mono' hm (Eventually.of_forall hhρ)
  have hGc := Q18 h hint
  have hGb := Q26 h
  have hwi := Q20 hT0
  have hGwi : Integrable (fun t => ‖Q5 h t‖ ^ 2 * Q4 T t) :=
    hwi.bdd_mul (c := (∫ y, ‖h y‖) ^ 2) (hGc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hGb t) 2)
  have hB3 : ∫ t in T..(2 * T), ‖Q5 h t‖ ^ 2 ≤ ∫ t, ‖Q5 h t‖ ^ 2 * Q4 T t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc T (2 * T), ‖Q5 h t‖ ^ 2
        ≤ ∫ t in Set.Ioc T (2 * T), ‖Q5 h t‖ ^ 2 * Q4 T t := by
          refine setIntegral_mono_on
            (((hGc.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            hGwi.integrableOn measurableSet_Ioc fun t ht => ?_
          exact le_mul_of_one_le_right (by positivity)
            (Q49 hT0 (by linarith [ht.1]) ht.2)
      _ ≤ ∫ t, ‖Q5 h t‖ ^ 2 * Q4 T t :=
          setIntegral_le_integral hGwi (Eventually.of_forall fun t => by
            have := (Real.exp_pos (1 - t ^ 2 / (4 * T ^ 2))).le
            simp only [Pi.zero_apply]
            exact mul_nonneg (by positivity) this)
  set K := ∫ u : ℝ, Real.exp (-u / 2) * Q2 T u with hK
  have hK0 : 0 ≤ K := integral_nonneg fun u => by unfold Q2; positivity
  have hK1 : K ≤ 100 := K_le hT
  set Q : ℝ → ℂ := fun y => ∫ y', (starRingEnd ℂ) (h y') * Q16 T (y' - y) with hQ
  have hQb : ∀ y, ‖Q y‖ ≤ M * Real.exp (-y / 2) * K := by
    intro y
    have hgi : Integrable (fun y' => M * Real.exp (-y / 2) *
        (Real.exp (-(y' - y) / 2) * Q2 T (y' - y))) :=
      ((Q53 hT).comp_sub_right y).const_mul _
    calc ‖Q y‖ ≤ ∫ y', ‖(starRingEnd ℂ) (h y') * Q16 T (y' - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y', M * Real.exp (-y / 2) * (Real.exp (-(y' - y) / 2) * Q2 T (y' - y)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y' => norm_nonneg _) hgi
            (Eventually.of_forall fun y' => ?_)
          beta_reduce
          rw [norm_mul, Complex.norm_conj, Q43 hT0]
          have hW : 0 ≤ Q2 T (y' - y) := by unfold Q2; positivity
          have he : Real.exp (-y' / 2) = Real.exp (-y / 2) * Real.exp (-(y' - y) / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc ‖h y'‖ * Q2 T (y' - y) ≤ M * Real.exp (-y' / 2) * Q2 T (y' - y) :=
                mul_le_mul_of_nonneg_right (hb y') hW
            _ = M * Real.exp (-y / 2) * (Real.exp (-(y' - y) / 2) * Q2 T (y' - y)) := by
                rw [he]
                ring
      _ = M * Real.exp (-y / 2) * K := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_right_eq_self (fun u => Real.exp (-u / 2) * Q2 T u) y
  have hgi2 : Integrable (Set.indicator (Set.Ioi a) (fun y => M ^ 2 * K * Real.exp (-y))) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_neg_Ioi a).const_mul _
  have hB7 : ‖∫ y, h y * Q y‖ ≤ M ^ 2 * K * Real.exp (-a) := by
    calc ‖∫ y, h y * Q y‖ ≤ ∫ y, ‖h y * Q y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, Set.indicator (Set.Ioi a) (fun y => M ^ 2 * K * Real.exp (-y)) y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hgi2
            (Eventually.of_forall fun y => ?_)
          beta_reduce
          by_cases hy : y ∈ Set.Ioi a
          · rw [Set.indicator_of_mem hy, norm_mul]
            have he : Real.exp (-y) = Real.exp (-y / 2) * Real.exp (-y / 2) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc ‖h y‖ * ‖Q y‖ ≤ (M * Real.exp (-y / 2)) * (M * Real.exp (-y / 2) * K) :=
                  mul_le_mul (hb y) (hQb y) (norm_nonneg _) (by positivity)
              _ = M ^ 2 * K * Real.exp (-y) := by
                  rw [he]
                  ring
          · rw [Set.indicator_of_notMem hy, h0 y (not_lt.mp hy), zero_mul, norm_zero]
      _ = M ^ 2 * K * Real.exp (-a) := by
          rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi]
  have hB4 : (((∫ t, ‖Q5 h t‖ ^ 2 * Q4 T t : ℝ)) : ℂ) = ∫ y, h y * Q y := by
    rw [← integral_complex_ofReal, ← Q61 h hint hT0]
    congr 1
    ext t
    push_cast
    rw [← sq_norm_eq]
    push_cast
    ring
  have hB8 : ∫ t, ‖Q5 h t‖ ^ 2 * Q4 T t ≤ M ^ 2 * K * Real.exp (-a) := by
    have := Real.le_norm_self (∫ t, ‖Q5 h t‖ ^ 2 * Q4 T t)
    rw [← Complex.norm_real, hB4] at this
    exact this.trans hB7
  calc ∫ t in T..(2 * T), ‖Q5 h t‖ ^ 2 ≤ M ^ 2 * K * Real.exp (-a) := hB3.trans hB8
    _ ≤ 100 * M ^ 2 * Real.exp (-a) := by
        have : 0 ≤ M ^ 2 * Real.exp (-a) := by positivity
        nlinarith

end MeanSquareBound

namespace Approximation

open Filter Asymptotics Finset Complex MeasureTheory

open Continuation Truncation GaussianWeight MeanSquareBound

noncomputable def Q11 {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi (Real.log x)) (fun y => Q1 χ (Real.exp y) * ((Real.exp (-y / 2) : ℝ) : ℂ))

theorem Q21 {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : Measurable (Q11 χ x) :=
  (((Q13 χ).comp Real.measurable_exp).mul
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop)))).indicator
    measurableSet_Ioi

theorem Q36 {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∀ y, y ≤ Real.log x → Q11 χ x y = 0 := by
  intro y hy
  exact Set.indicator_of_notMem (fun h => absurd (Set.mem_Ioi.mp h) (not_lt.mpr hy)) _

theorem Q31 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∀ y, ‖Q11 χ x y‖ ≤ 2 * q * Real.exp (-y / 2) := by
  intro y
  by_cases hy : y ∈ Set.Ioi (Real.log x)
  · rw [Q11, Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Q14 χ (Real.exp_pos y).le) (Real.exp_pos _).le
  · rw [Q11, Set.indicator_of_notMem hy, norm_zero]
    positivity

theorem Q79 (y : ℝ) (w : ℂ) : ((Real.exp y : ℝ) : ℂ) ^ w = cexp (↑y * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
    ← ofReal_log (Real.exp_pos y).le, Real.log_exp]

theorem Q83 {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ∫ u in Set.Ioi x, Q1 χ u * (u : ℂ) ^ (-((1 / 2 + ↑t * I) + 1)) = Q5 (Q11 χ x) t := by
  have e1 : (∫ u in Set.Ioi x, Q1 χ u * (u : ℂ) ^ (-((1 / 2 + ↑t * I) + 1))) =
      ∫ u in Set.Ioi (Real.exp (Real.log x)), Q1 χ u * (u : ℂ) ^ (-((1 / 2 + ↑t * I) + 1)) := by
    rw [Real.exp_log hx]
  rw [e1, ← integral_comp_exp_Ioi, Q5]
  have e2 : ∀ y, Q11 χ x y * Q8 t y = Set.indicator (Set.Ioi (Real.log x))
      (fun y => Q1 χ (Real.exp y) * ((Real.exp (-y / 2) : ℝ) : ℂ) * Q8 t y) y := by
    intro y
    by_cases hy : y ∈ Set.Ioi (Real.log x)
    · rw [Q11, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Q11, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  simp_rw [e2]
  rw [integral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [Q79, real_smul, ofReal_exp, ofReal_exp, Q8]
  calc cexp ↑y * (Q1 χ (Real.exp y) * cexp (↑y * -((1 / 2 + ↑t * I) + 1)))
      = Q1 χ (Real.exp y) * (cexp ↑y * cexp (↑y * -((1 / 2 + ↑t * I) + 1))) := by ring
    _ = Q1 χ (Real.exp y) * cexp (↑y + ↑y * -((1 / 2 + ↑t * I) + 1)) := by rw [Complex.exp_add]
    _ = Q1 χ (Real.exp y) * cexp (↑(-y / 2) + (-(↑t * ↑y) * I)) := by
        congr 2
        push_cast
        ring
    _ = Q1 χ (Real.exp y) * cexp ↑(-y / 2) * cexp (-(↑t * ↑y) * I) := by
        rw [Complex.exp_add]
        ring

theorem Q80 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x t : ℝ} (hx : 1 ≤ x)
    (hxt : x ≤ t) :
    ‖-((x : ℂ) ^ (-(1 / 2 + ↑t * I)) * Q1 χ x) +
        Q7 χ * (x : ℂ) ^ (1 - (1 / 2 + ↑t * I)) / ((1 / 2 + ↑t * I) - 1)‖ ≤ 2 * q + 1 := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : ‖(x : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hx
    simp
  have h2 : ‖(x : ℂ) ^ (1 - (1 / 2 + ↑t * I))‖ ≤ x := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0]
    have : (1 - (1 / 2 + ↑t * I) : ℂ).re = 1 / 2 := by norm_num
    rw [this]
    calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have h3 : t ≤ ‖(1 / 2 + ↑t * I) - 1‖ := by
    have := Complex.abs_im_le_norm ((1 / 2 + ↑t * I) - 1)
    have him : ((1 / 2 + ↑t * I) - 1 : ℂ).im = t := by simp
    rw [him, abs_of_pos ht0] at this
    exact this
  have hcM := Q30 χ
  have hcR := Q14 χ hx0.le
  calc _ ≤ ‖-((x : ℂ) ^ (-(1 / 2 + ↑t * I)) * Q1 χ x)‖ +
        ‖Q7 χ * (x : ℂ) ^ (1 - (1 / 2 + ↑t * I)) / ((1 / 2 + ↑t * I) - 1)‖ := norm_add_le _ _
    _ ≤ 1 * (2 * q) + 1 * x / t := by
        rw [norm_neg, norm_mul, norm_div, norm_mul]
        gcongr
    _ ≤ 2 * q + 1 := by
        have : 1 * x / t ≤ 1 := by rw [one_mul]; exact (div_le_one ht0).mpr hxt
        linarith

theorem Q81 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : Real.exp 1 ≤ T) :
    ∫ t in T..(2 * T), ‖χ.LFunction (1 / 2 + ↑t * I) -
        ∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, χ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2 ≤
      (2 * (2 * q + 1) ^ 2 + 4000 * q ^ 2) * (T * Real.sqrt (Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hT
  set L := Real.log T with hLdef
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hT0).mpr hT
  have hsL : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hsL0 : 0 < Real.sqrt L := by linarith
  have hsLL : Real.sqrt L ≤ L := by
    calc Real.sqrt L ≤ Real.sqrt L * Real.sqrt L := le_mul_of_one_le_left (by positivity) hsL
      _ = L := Real.mul_self_sqrt (by linarith)
  have hLT : L ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0
    linarith
  set x := T / Real.sqrt L with hxdef
  have hx1 : 1 ≤ x := by
    rw [hxdef, le_div_iff₀ hsL0]
    linarith
  have hxT : x ≤ T := div_le_self hT0.le hsL
  have hx0 : 0 < x := by linarith
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set G := Q5 (Q11 χ x) with hG
  have hGb := Q54 (Q11 χ x) (Q21 χ x).aestronglyMeasurable
    (by positivity : (0 : ℝ) ≤ 2 * q) (Q36 χ x) (Q31 χ x) hT1
  rw [Real.exp_neg, Real.exp_log hx0] at hGb
  have hint : Integrable (Q11 χ x) := by
    refine Integrable.mono' (g := Set.indicator (Set.Ioi (Real.log x))
      (fun y => 2 * q * Real.exp (-(1 / 2) * y))) ?_
      (Q21 χ x).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    · rw [integrable_indicator_iff measurableSet_Ioi]
      exact (exp_neg_integrableOn_Ioi _ (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    · by_cases hy : y ∈ Set.Ioi (Real.log x)
      · rw [Set.indicator_of_mem hy, show -(1 / 2) * y = -y / 2 by ring]
        exact Q31 χ x y
      · rw [Set.indicator_of_notMem hy, Q36 χ x y (not_lt.mp hy), norm_zero]
  have hGc : Continuous G := Q18 _ hint
  set Lf : ℝ → ℂ := fun t => χ.LFunction (1 / 2 + ↑t * I) with hLf
  set Df : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I)) with hDf
  have hLc : Continuous Lf := OMA.R_arxiv_2103_13542_R1.continuous_LFunction_line χ
  have hDc : Continuous Df := by
    refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ t ∈ Set.Icc T (2 * T), ‖Lf t - Df t‖ ^ 2 ≤
      2 * (2 * q + 1) ^ 2 + 2 * (1 / 4 + 4 * T ^ 2) * ‖G t‖ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hrepr := repr χ (s := 1 / 2 + ↑t * I) (by simp) (by simpa using ht0) hx1
    rw [Q83 χ hx0 t] at hrepr
    have e : Lf t - Df t = (-((x : ℂ) ^ (-(1 / 2 + ↑t * I)) * Q1 χ x) +
        Q7 χ * (x : ℂ) ^ (1 - (1 / 2 + ↑t * I)) / ((1 / 2 + ↑t * I) - 1)) +
          (1 / 2 + ↑t * I) * G t := by
      rw [hLf, hDf]
      simp only
      rw [hrepr]
    rw [e]
    have hE := Q80 χ hx1 (hxT.trans ht.1)
    have hs : ‖(1 / 2 + ↑t * I : ℂ)‖ ^ 2 ≤ 1 / 4 + 4 * T ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      nlinarith [ht.1, ht.2]
    set E := -((x : ℂ) ^ (-(1 / 2 + ↑t * I)) * Q1 χ x) +
        Q7 χ * (x : ℂ) ^ (1 - (1 / 2 + ↑t * I)) / ((1 / 2 + ↑t * I) - 1)
    have h1 : ‖E + (1 / 2 + ↑t * I) * G t‖ ≤ ‖E‖ + ‖(1 / 2 + ↑t * I : ℂ)‖ * ‖G t‖ := by
      rw [← norm_mul]
      exact norm_add_le _ _
    have h2 : ‖E + (1 / 2 + ↑t * I) * G t‖ ^ 2 ≤
        2 * ‖E‖ ^ 2 + 2 * (‖(1 / 2 + ↑t * I : ℂ)‖ ^ 2 * ‖G t‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖E‖ - ‖(1 / 2 + ↑t * I : ℂ)‖ * ‖G t‖)]
    have h3 : ‖E‖ ^ 2 ≤ (2 * q + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
    have h4 : ‖(1 / 2 + ↑t * I : ℂ)‖ ^ 2 * ‖G t‖ ^ 2 ≤ (1 / 4 + 4 * T ^ 2) * ‖G t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    nlinarith
  have hT2 : T ≤ 2 * T := by linarith
  have hiL : IntervalIntegrable (fun t => ‖Lf t - Df t‖ ^ 2) volume T (2 * T) :=
    ((hLc.sub hDc).norm.pow 2).intervalIntegrable _ _
  have hiG : IntervalIntegrable (fun t => ‖G t‖ ^ 2) volume T (2 * T) :=
    (hGc.norm.pow 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hT2 hiL
    (intervalIntegrable_const.add (hiG.const_mul (2 * (1 / 4 + 4 * T ^ 2)))) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hiG.const_mul (2 * (1 / 4 + 4 * T ^ 2))), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hmono
  have hGb' : ∫ t in T..(2 * T), ‖G t‖ ^ 2 ≤ 400 * q ^ 2 * (Real.sqrt L / T) := by
    calc ∫ t in T..(2 * T), ‖G t‖ ^ 2 ≤ 100 * (2 * q) ^ 2 * x⁻¹ := hGb
      _ = 400 * q ^ 2 * (Real.sqrt L / T) := by
          rw [hxdef, inv_div]
          ring
  have hfin : (2 * T - T) • (2 * (2 * q + 1) ^ 2 : ℝ) +
      2 * (1 / 4 + 4 * T ^ 2) * ∫ t in T..(2 * T), ‖G t‖ ^ 2 ≤
      (2 * (2 * q + 1) ^ 2 + 4000 * q ^ 2) * (T * Real.sqrt L) := by
    rw [smul_eq_mul]
    have hA : (2 * T - T) * (2 * (2 * q + 1) ^ 2) ≤ 2 * (2 * q + 1) ^ 2 * (T * Real.sqrt L) := by
      have : T ≤ T * Real.sqrt L := le_mul_of_one_le_right hT0.le hsL
      nlinarith [sq_nonneg (2 * (q : ℝ) + 1)]
    have hB : 2 * (1 / 4 + 4 * T ^ 2) * ∫ t in T..(2 * T), ‖G t‖ ^ 2 ≤
        4000 * q ^ 2 * (T * Real.sqrt L) := by
      calc 2 * (1 / 4 + 4 * T ^ 2) * ∫ t in T..(2 * T), ‖G t‖ ^ 2
          ≤ 2 * (1 / 4 + 4 * T ^ 2) * (400 * q ^ 2 * (Real.sqrt L / T)) := by
            gcongr
        _ ≤ 2 * (5 * T ^ 2) * (400 * q ^ 2 * (Real.sqrt L / T)) := by
            gcongr
            nlinarith
        _ = 4000 * q ^ 2 * (T * Real.sqrt L) := by
            field_simp
            ring
    linarith
  exact hmono.trans hfin

theorem Q40 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (fun T : ℝ => ∫ t in T..(2 * T), ‖χ.LFunction (1 / 2 + t * Complex.I) -
        ∑ n ∈ Finset.Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
          χ n * (n : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ ^ 2)
      =o[atTop] (fun T : ℝ => T * Real.log T) := by
  refine IsBigO.trans_isLittleO (g := fun T : ℝ => T * Real.sqrt (Real.log T)) ?_
    Asym.Q45
  refine IsBigO.of_bound (2 * (2 * q + 1) ^ 2 + 4000 * q ^ 2) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ T * Real.sqrt (Real.log T)),
    abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity)]
  exact Q81 χ hT

end Approximation

namespace Bilinear

open Filter Asymptotics Finset Complex

open DirichletPoly

theorem Q39 (a b : ℕ → ℂ) (N : ℕ) (T : ℝ) :
    ∫ t in T..(2 * T), (∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N, b n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        a m * (starRingEnd ℂ) (b n) * cexp (↑(-(Real.log m + Real.log n) / 2)) *
          ∫ t in T..(2 * T), cexp (↑t * ↑(Real.log n - Real.log m) * I) := by
  have hpt : ∀ t : ℝ, (∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
      (starRingEnd ℂ) (∑ n ∈ Icc 1 N, b n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        a m * (starRingEnd ℂ) (b n) * cexp (↑(-(Real.log m + Real.log n) / 2)) *
          cexp (↑t * ↑(Real.log n - Real.log m) * I) := by
    intro t
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm1 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn1 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    exact Q46 (a m) (b n) hm1 hn1 t
  simp_rw [hpt]
  have hc : ∀ (c : ℂ) (w : ℝ), Continuous fun t : ℝ => c * cexp (↑t * ↑w * I) := by
    intro c w
    fun_prop
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (continuous_finsetSum _ fun n _ => hc _ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n _ => (hc _ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul]

theorem Q44 (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (N : ℕ) (T : ℝ) :
    ‖(∫ t in T..(2 * T), (∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N, b n * (n : ℂ) ^ (-(1 / 2 + ↑t * I)))) -
        (T : ℂ) * ∑ n ∈ Icc 1 N, a n * (starRingEnd ℂ) (b n) / n‖ ≤
      6 * N * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) := by
  set J : ℕ → ℕ → ℂ := fun m n => a m * (starRingEnd ℂ) (b n) *
    cexp (↑(-(Real.log m + Real.log n) / 2)) *
      ∫ t in T..(2 * T), cexp (↑t * ↑(Real.log n - Real.log m) * I) with hJ
  have hdiag : ∀ m ∈ Icc 1 N, J m m = (T : ℂ) * (a m * (starRingEnd ℂ) (b m) / m) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    have h0 : (fun t : ℝ => cexp (↑t * ↑(Real.log m - Real.log m) * I)) = fun _ => 1 := by
      ext t
      simp
    have he : cexp (↑(-(Real.log m + Real.log m) / 2)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_exp, show -(Real.log m + Real.log m) / 2 = -Real.log m by ring,
        Real.exp_neg, Real.exp_log hm', one_div]
    simp only [hJ]
    rw [h0, intervalIntegral.integral_const, he]
    simp only [real_smul, mul_one]
    push_cast
    ring
  have hoff : ∀ m ∈ Icc 1 N, ∀ n ∈ (Icc 1 N).erase m,
      ‖J m n‖ ≤ (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| := by
    intro m hm n hn
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1
    have hmn : n ≠ m := Finset.ne_of_mem_erase hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hw : Real.log n - Real.log m ≠ 0 := by
      intro h
      have h2 : Real.log n = Real.log m := by linarith
      have := Real.log_injOn_pos (Set.mem_Ioi.mpr hn') (Set.mem_Ioi.mpr hm') h2
      exact hmn (by exact_mod_cast this)
    have hwpos : 0 < |Real.log n - Real.log m| := abs_pos.mpr hw
    simp only [hJ]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_exp, ofReal_re]
    have h2 := Q23 hw T
    have h3 := Q65 m n (by omega) (by omega)
    have hexp : 0 ≤ Real.exp (-(Real.log m + Real.log n) / 2) := (Real.exp_pos _).le
    calc ‖a m‖ * ‖b n‖ * Real.exp (-(Real.log ↑m + Real.log ↑n) / 2) *
          ‖∫ t in T..(2 * T), cexp (↑t * ↑(Real.log n - Real.log m) * I)‖
        ≤ 1 * 1 * Real.exp (-(Real.log ↑m + Real.log ↑n) / 2) *
            (2 / |Real.log n - Real.log m|) := by
          gcongr
          · exact ha m
          · exact hb n
      _ = 2 * Real.exp (-(Real.log ↑m + Real.log ↑n) / 2) / |Real.log n - Real.log m| := by
          ring
      _ ≤ (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| :=
          div_le_div_of_nonneg_right h3 hwpos.le
  have hsplit : (∫ t in T..(2 * T), (∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N, b n * (n : ℂ) ^ (-(1 / 2 + ↑t * I)))) -
        (T : ℂ) * ∑ n ∈ Icc 1 N, a n * (starRingEnd ℂ) (b n) / n =
      ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, J m n := by
    rw [Q39]
    have e1 : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, J m n =
        ∑ m ∈ Icc 1 N, J m m + ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, J m n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m hm => (Finset.add_sum_erase _ _ hm).symm
    have e2 : ∑ m ∈ Icc 1 N, J m m =
        (T : ℂ) * ∑ n ∈ Icc 1 N, a n * (starRingEnd ℂ) (b n) / n := by
      rw [Finset.sum_congr rfl hdiag, Finset.mul_sum]
    simp only [hJ] at e1 e2
    rw [e1, e2]
    ring
  rw [hsplit]
  calc ‖∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, J m n‖
      ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, ‖J m n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
    _ ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m,
          (1 / (m : ℝ) + 1 / n) / |Real.log n - Real.log m| :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hoff m hm n hn
    _ ≤ _ := Q47 N

end Bilinear

namespace CharSum

open Finset Complex

theorem Q70 (v : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, v n / n = (∑ k ∈ Ioc 0 N, v k) / (N + 1) +
      ∑ n ∈ Ioc 0 N, (∑ k ∈ Ioc 0 n, v k) / (n * (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, Finset.sum_Ioc_succ_top (Nat.zero_le _),
      Finset.sum_Ioc_succ_top (Nat.zero_le _), Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    push_cast
    have h1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have h2 : (N : ℂ) + 1 + 1 ≠ 0 := by
      have := Nat.cast_add_one_ne_zero (R := ℂ) (N + 1)
      push_cast at this
      exact this
    field_simp
    ring

theorem Q73 (v : ℕ → ℂ) (K : ℝ) (hK : ∀ N, ‖∑ n ∈ Icc 1 N, v n‖ ≤ K) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, v n / n‖ ≤ K := by
  have hK' : ∀ n, ‖∑ k ∈ Ioc 0 n, v k‖ ≤ K := fun n => by
    rw [← DiagonalSum.Icc_one_eq]
    exact hK n
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK' 0)
  rw [DiagonalSum.Icc_one_eq, Q70]
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hnorm1 : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
    have := Complex.norm_natCast (N + 1)
    push_cast at this
    exact this
  have hA : ‖(∑ k ∈ Ioc 0 N, v k) / ((N : ℂ) + 1)‖ ≤ K / (N + 1) := by
    rw [norm_div, hnorm1]
    exact div_le_div_of_nonneg_right (hK' N) hN1.le
  have hB : ‖∑ n ∈ Ioc 0 N, (∑ k ∈ Ioc 0 n, v k) / ((n : ℂ) * (n + 1))‖ ≤
      K * (N / (N + 1)) := by
    calc _ ≤ ∑ n ∈ Ioc 0 N, ‖(∑ k ∈ Ioc 0 n, v k) / ((n : ℂ) * (n + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc 0 N, K * (1 / ((n : ℝ) * (n + 1))) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hpos : (0 : ℝ) ≤ n * (n + 1) := by positivity
          have hn : ‖(n : ℂ) * (n + 1)‖ = (n : ℝ) * (n + 1) := by
            have := Complex.norm_natCast (n * (n + 1))
            push_cast at this
            exact this
          rw [norm_div, hn, mul_one_div]
          exact div_le_div_of_nonneg_right (hK' n) hpos
      _ = K * (N / (N + 1)) := by rw [← Finset.mul_sum, DiagonalSum.Q75]
  calc _ ≤ ‖(∑ k ∈ Ioc 0 N, v k) / ((N : ℂ) + 1)‖ +
        ‖∑ n ∈ Ioc 0 N, (∑ k ∈ Ioc 0 n, v k) / ((n : ℂ) * (n + 1))‖ := norm_add_le _ _
    _ ≤ K / (N + 1) + K * (N / (N + 1)) := add_le_add hA hB
    _ = K := by field_simp; ring

theorem Q72 (f : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Ioc 0 n, f k + f 0 = ∑ k ∈ range n, f k + f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), Finset.sum_range_succ]
    linear_combination ih

theorem Q37 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ k ∈ range q, f k = ∑ b : ZMod q, f b := by
  refine Finset.sum_nbij' (fun k => (k : ZMod q)) (fun b => b.val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro b _
    exact Finset.mem_range.mpr (ZMod.val_lt b)
  · intro k hk
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
  · intro b _
    exact ZMod.natCast_zmod_val b
  · intro k _
    rfl

theorem orth {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} (h : χ₁ ≠ χ₂) :
    ∑ b : ZMod q, χ₁ b * (starRingEnd ℂ) (χ₂ b) = 0 := by
  have hne : χ₁ * χ₂⁻¹ ≠ 1 := fun h' => h (mul_inv_eq_one.mp h')
  rw [← MulChar.sum_eq_zero_of_ne_one hne]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.inv_apply_eq_inv']
  by_cases hb : IsUnit b
  · congr 1
    rw [starRingEnd_apply]
    exact (inv_eq_of_mul_eq_one_left (OMA.R_arxiv_2103_13542_R1.star_mul_self_eq_one χ₂ hb)).symm
  · rw [MulChar.map_nonunit χ₁ hb, zero_mul, zero_mul]

theorem Q34 (f : ℕ → ℂ) {q : ℕ} (hq : 0 < q) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hper : ∀ n, f (n + q) = f n) (h0 : ∑ k ∈ Ioc 0 q, f k = 0) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, f n‖ ≤ q := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < q
    · calc ‖∑ n ∈ Icc 1 M, f n‖ ≤ ∑ n ∈ Icc 1 M, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf1 n
        _ = M := by simp
        _ ≤ q := by exact_mod_cast hM.le
    · obtain ⟨K, rfl⟩ : ∃ K, M = K + q := ⟨M - q, by omega⟩
      have hsum : ∑ n ∈ Icc 1 (K + q), f n = ∑ n ∈ Icc 1 K, f n := by
        rw [DiagonalSum.Icc_one_eq, DiagonalSum.Icc_one_eq,
          ← Finset.sum_Ioc_consecutive _ (Nat.zero_le K) (Nat.le_add_right K q),
          Continuation.Q52 f q hper K, h0, add_zero]
      rw [hsum]
      exact ih K (by omega)

theorem Q77 {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} (h : χ₁ ≠ χ₂) :
    ∑ k ∈ Ioc 0 q, χ₁ k * (starRingEnd ℂ) (χ₂ k) = 0 := by
  have h1 : ∑ k ∈ Ioc 0 q, χ₁ k * (starRingEnd ℂ) (χ₂ k) +
      χ₁ ((0 : ℕ) : ZMod q) * (starRingEnd ℂ) (χ₂ ((0 : ℕ) : ZMod q)) =
      ∑ k ∈ range q, χ₁ k * (starRingEnd ℂ) (χ₂ k) +
        χ₁ ((q : ℕ) : ZMod q) * (starRingEnd ℂ) (χ₂ ((q : ℕ) : ZMod q)) :=
    Q72 (fun k : ℕ => χ₁ k * (starRingEnd ℂ) (χ₂ k)) q
  have h2 : χ₁ ((q : ℕ) : ZMod q) * (starRingEnd ℂ) (χ₂ ((q : ℕ) : ZMod q)) =
      χ₁ ((0 : ℕ) : ZMod q) * (starRingEnd ℂ) (χ₂ ((0 : ℕ) : ZMod q)) := by
    rw [ZMod.natCast_self, Nat.cast_zero]
  rw [h2, add_left_inj] at h1
  rw [h1]
  exact (Q37 (fun b => χ₁ b * (starRingEnd ℂ) (χ₂ b))).trans (orth h)

theorem Q74 {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} (h : χ₁ ≠ χ₂) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ₁ n * (starRingEnd ℂ) (χ₂ n) / n‖ ≤ q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine Q73 (fun n => χ₁ n * (starRingEnd ℂ) (χ₂ n)) q (fun M => ?_) N
  refine Q34 (fun n => χ₁ n * (starRingEnd ℂ) (χ₂ n)) hq (fun n => ?_)
    (fun n => ?_) (Q77 h) M
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one χ₁ _) (norm_nonneg _)
      (DirichletCharacter.norm_le_one χ₂ _)
  · show χ₁ ((n + q : ℕ) : ZMod q) * (starRingEnd ℂ) (χ₂ ((n + q : ℕ) : ZMod q)) =
      χ₁ (n : ZMod q) * (starRingEnd ℂ) (χ₂ (n : ZMod q))
    rw [Continuation.Q29 χ₁ n, Continuation.Q29 χ₂ n]

end CharSum

namespace Bounds

open Filter Asymptotics Finset Complex

theorem Q41 {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ∑ k ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, 1 / (k : ℝ) ≤ 2 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hsL : 1 ≤ Real.sqrt (Real.log T) := Real.one_le_sqrt.mpr hL
  have hN : (⌊T / Real.sqrt (Real.log T)⌋₊ : ℝ) ≤ T / Real.sqrt (Real.log T) :=
    Nat.floor_le (by positivity)
  have hNT : (⌊T / Real.sqrt (Real.log T)⌋₊ : ℝ) ≤ T := hN.trans (div_le_self hT0.le hsL)
  have hHh : ∑ k ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, 1 / (k : ℝ) =
      (harmonic ⌊T / Real.sqrt (Real.log T)⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  have hlogN : Real.log ⌊T / Real.sqrt (Real.log T)⌋₊ ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos ⌊T / Real.sqrt (Real.log T)⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      linarith
    · exact Real.log_le_log (by exact_mod_cast h) hNT
  rw [hHh]
  linarith [harmonic_le_one_add_log ⌊T / Real.sqrt (Real.log T)⌋₊]

theorem Q66 {T : ℝ} (hT : Real.exp 1 ≤ T) :
    6 * (⌊T / Real.sqrt (Real.log T)⌋₊ : ℝ) *
        ∑ k ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, 1 / (k : ℝ) ≤
      12 * (T * Real.sqrt (Real.log T)) := by
  have hH := Q41 hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hsL : 1 ≤ Real.sqrt (Real.log T) := Real.one_le_sqrt.mpr hL
  have hsL0 : 0 < Real.sqrt (Real.log T) := by linarith
  have hsLL : Real.sqrt (Real.log T) * Real.sqrt (Real.log T) = Real.log T :=
    Real.mul_self_sqrt (by linarith)
  have hN : (⌊T / Real.sqrt (Real.log T)⌋₊ : ℝ) ≤ T / Real.sqrt (Real.log T) :=
    Nat.floor_le (by positivity)
  have hH0 : 0 ≤ ∑ k ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, 1 / (k : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  calc 6 * (⌊T / Real.sqrt (Real.log T)⌋₊ : ℝ) *
        ∑ k ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, 1 / (k : ℝ)
      ≤ 6 * (T / Real.sqrt (Real.log T)) *
          (2 * (Real.sqrt (Real.log T) * Real.sqrt (Real.log T))) := by
        gcongr
        rw [hsLL]
        exact hH
    _ = 12 * (T * Real.sqrt (Real.log T)) := by
        field_simp
        ring

theorem Q67 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : Real.exp 1 ≤ T) :
    ∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2 ≤ 14 * (T * Real.log T) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hsL : 1 ≤ Real.sqrt (Real.log T) := Real.one_le_sqrt.mpr hL
  have hsLL : Real.sqrt (Real.log T) ≤ Real.log T := by
    calc Real.sqrt (Real.log T) ≤ Real.sqrt (Real.log T) * Real.sqrt (Real.log T) :=
          le_mul_of_one_le_left (by positivity) hsL
      _ = Real.log T := Real.mul_self_sqrt (by linarith)
  have hA := DiagonalSum.Q48 (fun n => χ n)
    (fun n => DirichletCharacter.norm_le_one χ _) ⌊T / Real.sqrt (Real.log T)⌋₊ T
  have hO := Q66 hT
  have hH := Q41 hT
  have hS : ∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, ‖χ n‖ ^ 2 / n ≤
      ∑ k ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, 1 / (k : ℝ) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 : ‖χ n‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
  have hTS : T * ∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, ‖χ n‖ ^ 2 / n ≤
      T * (2 * Real.log T) := mul_le_mul_of_nonneg_left (hS.trans hH) hT0.le
  have hTL : T * Real.sqrt (Real.log T) ≤ T * Real.log T :=
    mul_le_mul_of_nonneg_left hsLL hT0.le
  have hA2 := (abs_le.mp hA).2
  linarith

theorem Q71 {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} (h : χ₁ ≠ χ₂)
    {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ‖∫ t in T..(2 * T), (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ₁ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
          χ₂ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I)))‖ ≤
      (q + 12) * (T * Real.sqrt (Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hsL : 1 ≤ Real.sqrt (Real.log T) := Real.one_le_sqrt.mpr hL
  have hA := Bilinear.Q44 (fun n => χ₁ n) (fun n => χ₂ n)
    (fun n => DirichletCharacter.norm_le_one χ₁ _) (fun n => DirichletCharacter.norm_le_one χ₂ _)
    ⌊T / Real.sqrt (Real.log T)⌋₊ T
  have hO := Q66 hT
  have hD := CharSum.Q74 h ⌊T / Real.sqrt (Real.log T)⌋₊
  have hTD : ‖(T : ℂ) * ∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
      χ₁ n * (starRingEnd ℂ) (χ₂ n) / n‖ ≤ q * (T * Real.sqrt (Real.log T)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    calc T * ‖∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, χ₁ n * (starRingEnd ℂ) (χ₂ n) / n‖
        ≤ T * q := mul_le_mul_of_nonneg_left hD hT0.le
      _ ≤ T * q * Real.sqrt (Real.log T) := le_mul_of_one_le_right (by positivity) hsL
      _ = q * (T * Real.sqrt (Real.log T)) := by ring
  set I0 := ∫ t in T..(2 * T), (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ₁ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
          χ₂ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) with hI0
  set D0 := (T : ℂ) * ∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
      χ₁ n * (starRingEnd ℂ) (χ₂ n) / n with hD0
  calc ‖I0‖ = ‖(I0 - D0) + D0‖ := by rw [sub_add_cancel]
    _ ≤ ‖I0 - D0‖ + ‖D0‖ := norm_add_le _ _
    _ ≤ 12 * (T * Real.sqrt (Real.log T)) + q * (T * Real.sqrt (Real.log T)) :=
        add_le_add (hA.trans hO) hTD
    _ = (q + 12) * (T * Real.sqrt (Real.log T)) := by ring

end Bounds

namespace Cross

open Filter Asymptotics Complex

theorem amgm {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) :
    x * y ≤ ε * y ^ 2 + ε⁻¹ * x ^ 2 := by
  have h1 : 0 ≤ (ε * y - x) ^ 2 + ε * (x * y) := by positivity
  have h2 : ε * (ε * y ^ 2 + ε⁻¹ * x ^ 2 - x * y) = (ε * y - x) ^ 2 + ε * (x * y) := by
    rw [mul_sub, mul_add, ← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne']
    ring
  have h3 : 0 ≤ ε * (ε * y ^ 2 + ε⁻¹ * x ^ 2 - x * y) := by
    rw [h2]
    exact h1
  have h4 := (mul_nonneg_iff_of_pos_left hε).mp h3
  linarith

theorem Q78 (a₁ a₂ d₁ d₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ‖a₁ * star a₂ - d₁ * star d₂‖ ≤
      ε * (‖d₁‖ ^ 2 + ‖d₂‖ ^ 2) + (1 + ε⁻¹) * (‖a₁ - d₁‖ ^ 2 + ‖a₂ - d₂‖ ^ 2) := by
  have e : a₁ * star a₂ - d₁ * star d₂ =
      (a₁ - d₁) * star d₂ + d₁ * star (a₂ - d₂) + (a₁ - d₁) * star (a₂ - d₂) := by
    rw [star_sub]
    ring
  rw [e]
  have h1 := amgm (norm_nonneg (a₁ - d₁)) (norm_nonneg d₂) hε
  have h2 := amgm (norm_nonneg (a₂ - d₂)) (norm_nonneg d₁) hε
  have h3 : ‖a₁ - d₁‖ * ‖a₂ - d₂‖ ≤ ‖a₁ - d₁‖ ^ 2 + ‖a₂ - d₂‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a₁ - d₁‖ - ‖a₂ - d₂‖), norm_nonneg (a₁ - d₁), norm_nonneg (a₂ - d₂)]
  calc ‖(a₁ - d₁) * star d₂ + d₁ * star (a₂ - d₂) + (a₁ - d₁) * star (a₂ - d₂)‖
      ≤ ‖(a₁ - d₁) * star d₂‖ + ‖d₁ * star (a₂ - d₂)‖ + ‖(a₁ - d₁) * star (a₂ - d₂)‖ :=
        norm_add₃_le
    _ = ‖a₁ - d₁‖ * ‖d₂‖ + ‖a₂ - d₂‖ * ‖d₁‖ + ‖a₁ - d₁‖ * ‖a₂ - d₂‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, mul_comm ‖d₁‖]
    _ ≤ _ := by linarith

theorem Q51 {f₁ f₂ g₁ g₂ : ℝ → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ t in T..(2 * T), f₁ t * star (f₂ t)) - ∫ t in T..(2 * T), g₁ t * star (g₂ t)‖ ≤
      ε * ((∫ t in T..(2 * T), ‖g₁ t‖ ^ 2) + ∫ t in T..(2 * T), ‖g₂ t‖ ^ 2) +
        (1 + ε⁻¹) * ((∫ t in T..(2 * T), ‖f₁ t - g₁ t‖ ^ 2) +
          ∫ t in T..(2 * T), ‖f₂ t - g₂ t‖ ^ 2) := by
  have hT2 : T ≤ 2 * T := by linarith
  have hi : ∀ F : ℝ → ℂ, Continuous F →
      IntervalIntegrable (fun t => ‖F t‖ ^ 2) MeasureTheory.volume T (2 * T) :=
    fun F hF => (hF.norm.pow 2).intervalIntegrable _ _
  have hif : IntervalIntegrable (fun t => f₁ t * star (f₂ t)) MeasureTheory.volume T (2 * T) :=
    (hf₁.mul hf₂.star).intervalIntegrable _ _
  have hig : IntervalIntegrable (fun t => g₁ t * star (g₂ t)) MeasureTheory.volume T (2 * T) :=
    (hg₁.mul hg₂.star).intervalIntegrable _ _
  have hiA := (hi g₁ hg₁).add (hi g₂ hg₂)
  have hiB := (hi (fun t => f₁ t - g₁ t) (hf₁.sub hg₁)).add (hi (fun t => f₂ t - g₂ t) (hf₂.sub hg₂))
  have e : ε * ((∫ t in T..(2 * T), ‖g₁ t‖ ^ 2) + ∫ t in T..(2 * T), ‖g₂ t‖ ^ 2) +
        (1 + ε⁻¹) * ((∫ t in T..(2 * T), ‖f₁ t - g₁ t‖ ^ 2) +
          ∫ t in T..(2 * T), ‖f₂ t - g₂ t‖ ^ 2) =
      ∫ t in T..(2 * T), (ε * (‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2) +
        (1 + ε⁻¹) * (‖f₁ t - g₁ t‖ ^ 2 + ‖f₂ t - g₂ t‖ ^ 2)) := by
    rw [intervalIntegral.integral_add (hiA.const_mul ε) (hiB.const_mul (1 + ε⁻¹)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi g₁ hg₁) (hi g₂ hg₂),
      intervalIntegral.integral_add (hi (fun t => f₁ t - g₁ t) (hf₁.sub hg₁))
        (hi (fun t => f₂ t - g₂ t) (hf₂.sub hg₂))]
  rw [e, ← intervalIntegral.integral_sub hif hig]
  refine (intervalIntegral.norm_integral_le_integral_norm hT2).trans ?_
  exact intervalIntegral.integral_mono_on hT2 (hif.sub hig).norm
    ((hiA.const_mul ε).add (hiB.const_mul (1 + ε⁻¹))) fun t _ => Q78 _ _ _ _ hε

end Cross

namespace Eps

open Filter Asymptotics

theorem Q55 {X : ℝ → ℂ} {A B φ : ℝ → ℝ} (hA : A =O[atTop] φ)
    (hB : B =o[atTop] φ)
    (h : ∀ ε > 0, ∀ᶠ T in atTop, ‖X T‖ ≤ ε * A T + (1 + ε⁻¹) * B T) :
    X =o[atTop] φ := by
  rw [isLittleO_iff]
  intro δ hδ
  obtain ⟨K, hK0, hK⟩ := hA.exists_pos
  rw [IsBigOWith] at hK
  have hε0 : 0 < δ / (2 * K) := by positivity
  have hC0 : 0 < 1 + (δ / (2 * K))⁻¹ := by positivity
  have hB' := hB.def (show 0 < δ / (2 * (1 + (δ / (2 * K))⁻¹)) by positivity)
  filter_upwards [hK, hB', h (δ / (2 * K)) hε0] with T hKT hBT hT
  have h1 : δ / (2 * K) * A T ≤ δ / 2 * ‖φ T‖ := by
    calc δ / (2 * K) * A T ≤ δ / (2 * K) * ‖A T‖ := by
          gcongr
          exact Real.le_norm_self _
      _ ≤ δ / (2 * K) * (K * ‖φ T‖) := by gcongr
      _ = δ / 2 * ‖φ T‖ := by field_simp
  have h2 : (1 + (δ / (2 * K))⁻¹) * B T ≤ δ / 2 * ‖φ T‖ := by
    calc (1 + (δ / (2 * K))⁻¹) * B T ≤ (1 + (δ / (2 * K))⁻¹) * ‖B T‖ := by
          gcongr
          exact Real.le_norm_self _
      _ ≤ (1 + (δ / (2 * K))⁻¹) * (δ / (2 * (1 + (δ / (2 * K))⁻¹)) * ‖φ T‖) := by gcongr
      _ = δ / 2 * ‖φ T‖ := by field_simp
  linarith

end Eps

namespace Final

open Filter Asymptotics Finset Complex

theorem Q38 {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Continuous fun t : ℝ => ∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
      χ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I)) := by
  refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
  refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
  have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact Nat.cast_ne_zero.mpr (by omega)

theorem Q82 {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} (h : χ₁ ≠ χ₂) :
    (fun T : ℝ => ∫ t in T..(2 * T),
        χ₁.LFunction (1 / 2 + t * Complex.I) * star (χ₂.LFunction (1 / 2 + t * Complex.I)))
      =o[atTop] (fun T : ℝ => T * Real.log T) := by
  have hmain : (fun T : ℝ => ∫ t in T..(2 * T),
      (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, χ₁ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
        star (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
          χ₂ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))))
      =o[atTop] (fun T : ℝ => T * Real.log T) := by
    refine IsBigO.trans_isLittleO (g := fun T : ℝ => T * Real.sqrt (Real.log T)) ?_
      Asym.Q45
    refine IsBigO.of_bound ((q : ℝ) + 12) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ T * Real.sqrt (Real.log T))]
    simpa only [starRingEnd_apply] using Bounds.Q71 h hT
  have hA : (fun T : ℝ => (∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ₁ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2) +
      ∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ₂ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2)
      =O[atTop] (fun T : ℝ => T * Real.log T) := by
    refine IsBigO.of_bound 28 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
    have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
    have h1 := Bounds.Q67 χ₁ hT
    have h2 := Bounds.Q67 χ₂ hT
    have hn1 : 0 ≤ ∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ₁ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
    have hn2 : 0 ≤ ∫ t in T..(2 * T), ‖∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
        χ₂ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
    have hTL : 0 ≤ T * Real.log T := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hn1 hn2),
      abs_of_nonneg hTL]
    linarith
  have hB := (Approximation.Q40 χ₁).add (Approximation.Q40 χ₂)
  have hX := Eps.Q55 hA hB
    (X := fun T : ℝ => (∫ t in T..(2 * T),
        χ₁.LFunction (1 / 2 + t * Complex.I) * star (χ₂.LFunction (1 / 2 + t * Complex.I))) -
      ∫ t in T..(2 * T),
        (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊, χ₁ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))) *
          star (∑ n ∈ Icc 1 ⌊T / Real.sqrt (Real.log T)⌋₊,
            χ₂ n * (n : ℂ) ^ (-(1 / 2 + ↑t * I))))
    (fun ε hε => by
      filter_upwards [eventually_ge_atTop 0] with T hT
      exact Cross.Q51 (OMA.R_arxiv_2103_13542_R1.continuous_LFunction_line χ₁)
        (OMA.R_arxiv_2103_13542_R1.continuous_LFunction_line χ₂) (Q38 χ₁ T)
        (Q38 χ₂ T) hT hε)
  refine (hX.add hmain).congr_left fun T => ?_
  exact sub_add_cancel _ _

end Final

end Arxiv210313542R1H2

theorem OMA.solution : OMA.R_arxiv_2103_13542_R1.H2 := by
  intro q _ χ₁ χ₂ h
  exact Arxiv210313542R1H2.Final.Q82 h
