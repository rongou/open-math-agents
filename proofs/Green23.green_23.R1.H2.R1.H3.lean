import OMAReductions.R_Green23_green_23_R1_H2_R1

/-!
Proof of `OMA.R_Green23_green_23_R1_H2_R1.H3`: uniform positivity of the Archimedean
sector-weighted Type-I Pythagorean integral near the Pell ratio `m / n = 1 + sqrt 2`.
-/

open MeasureTheory Filter Finset
open scoped BigOperators Topology

private noncomputable def wT (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ))
  else 0

private lemma wT_bounds (δ : ℝ) (m n : ℕ) : 0 ≤ wT δ m n ∧ wT δ m n ≤ 1 := by
  unfold wT
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_rfl, by norm_num⟩

private noncomputable def pythF (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (wT δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))

private noncomputable def wSum (δ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wT δ m n

private def archBand (M : ℕ) : Set (ℕ → ℂ) :=
  {f : ℕ → ℂ | ∃ t : ℝ, |t| ≤ (M : ℝ) ∧ ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}

private lemma measurableSet_archBand (M : ℕ) : MeasurableSet (archBand M) := by
  have heq : archBand M =
      ⋂ R : ℕ, ⋂ j : ℕ, ⋃ q : {q : ℚ // |(q : ℝ)| ≤ (M : ℝ)},
        ⋂ r ∈ Finset.Icc 1 R,
          {f : ℕ → ℂ | ‖f r - (r : ℂ) ^ (Complex.I * ((q.1 : ℝ) : ℂ))‖ ≤
            1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [archBand, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨t, htM, ht⟩ R j
      have hcont : Continuous (fun s : ℝ =>
          ∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
            (r : ℂ) ^ (Complex.I * (s : ℂ))‖) := by
        refine continuous_finsetSum _ (fun r hr => ?_)
        have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        refine Continuous.norm (continuous_const.sub ?_)
        exact Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
      have h0 : (∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
          (r : ℂ) ^ (Complex.I * (t : ℂ))‖) = 0 := by simp
      have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t))
        (1 / ((j : ℝ) + 1)) (by positivity)
      rw [h0] at hnhds
      obtain ⟨η, hη_pos, hη⟩ := hnhds
      have hM_approx : ∃ q : ℚ, |(q : ℝ)| ≤ (M : ℝ) ∧ |(q : ℝ) - t| < η := by
        rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
        · have ht_ge : -(M : ℝ) ≤ t := by linarith [neg_abs_le t]
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right t hη_pos) ht_neg)
          have hq_lt_add : (q : ℝ) < t + η := lt_of_lt_of_le hq_hi (min_le_left _ _)
          have hq_neg : (q : ℝ) < 0 := lt_of_lt_of_le hq_hi (min_le_right _ _)
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨0, by simp, by simpa using hη_pos⟩
        · have ht_le : t ≤ (M : ℝ) := (le_abs_self t).trans htM
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (max_lt (sub_lt_self t hη_pos) (by positivity : (0 : ℝ) < t))
          have hq_gt_sub : t - η < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
          have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hqM, hqt⟩ := hM_approx
      refine ⟨q, hqM, fun r hr => ?_⟩
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      rw [ht r hr_pos]
      have hd := hη hqt
      rw [Real.dist_0_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at hd
      have hterm :
          ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) - (r : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ ≤
            ∑ x ∈ Finset.Icc 1 R,
              ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ :=
        Finset.single_le_sum
          (f := fun x : ℕ =>
            ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖)
          (fun _ _ => norm_nonneg _) hr
      exact hterm.trans hd.le
    · intro happrox
      choose q_seq hq_bound hq_close using fun n : ℕ => happrox n n
      have hmem_Icc : ∀ n : ℕ, ((q_seq n : ℚ) : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) :=
        fun n => abs_le.mp (hq_bound n)
      obtain ⟨t, ht_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.isSeqCompact hmem_Icc
      refine ⟨t, abs_le.mpr ht_mem, fun r hr_pos => ?_⟩
      have hlim_pow : Tendsto (fun k : ℕ => (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds ((r : ℂ) ^ (Complex.I * (t : ℂ)))) := by
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hc : Continuous (fun s : ℝ => (r : ℂ) ^ (Complex.I * (s : ℂ))) :=
          Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
        exact hc.continuousAt.tendsto.comp hφ_lim
      have hlim_diff : Tendsto (fun k : ℕ =>
          ‖f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))‖) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop r] with k hk
        have hφk : r ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have h1 := hq_close (φ k) r (Finset.mem_Icc.mpr ⟨hr_pos, hφk⟩)
        have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_trans h1 h2
      have hconst : Tendsto (fun k : ℕ =>
          (f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))) +
            (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds (0 + (r : ℂ) ^ (Complex.I * (t : ℂ)))) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hlim_diff).add hlim_pow
      simp only [sub_add_cancel, zero_add] at hconst
      exact tendsto_nhds_unique tendsto_const_nhds hconst
  rw [heq]
  refine MeasurableSet.iInter (fun R => MeasurableSet.iInter (fun j =>
    MeasurableSet.iUnion (fun q => Finset.measurableSet_biInter (Finset.Icc 1 R) (fun r _ => ?_))))
  exact ((measurable_pi_apply r).sub measurable_const).norm measurableSet_Iic

private lemma natCast_cpow_I_mul {r : ℕ} (hr : 0 < r) (t : ℝ) :
    (r : ℂ) ^ (Complex.I * (t : ℂ)) = Complex.exp (((t * Real.log r : ℝ) : ℂ) * Complex.I) := by
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr_ne]
  have hlog : Complex.log (r : ℂ) = ((Real.log (r : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  rw [hlog]
  congr 1
  push_cast
  ring

private lemma norm_natCast_cpow_I_mul {r : ℕ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  rw [natCast_cpow_I_mul hr t, Complex.norm_exp_ofReal_mul_I]

private lemma mul_star_natCast_cpow_re {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (((a : ℂ) ^ (Complex.I * (t : ℂ))) * star ((b : ℂ) ^ (Complex.I * (t : ℂ)))).re =
      Real.cos (t * Real.log ((a : ℝ) / (b : ℝ))) := by
  rw [natCast_cpow_I_mul ha t, natCast_cpow_I_mul hb t]
  change (Complex.exp (((t * Real.log a : ℝ) : ℂ) * Complex.I) *
      starRingEnd ℂ (Complex.exp (((t * Real.log b : ℝ) : ℂ) * Complex.I))).re = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have hexp :
      ((t * Real.log a : ℝ) : ℂ) * Complex.I + ((t * Real.log b : ℝ) : ℂ) * (-Complex.I) =
      ((t * Real.log ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [Real.log_div (by positivity) (by positivity)]
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma half_le_cos_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.cos x := by
  rw [← Real.cos_abs]
  have hpi : (1 / 2 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hle : |x| ≤ Real.pi / 3 := hx.trans hpi
  have hle_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |x| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hle_pi hle

private lemma pythF_measurable (δ : ℝ) (Q N : ℕ) : Measurable (pythF δ Q N) := by
  unfold pythF
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Finset.Icc 1 N) (fun m _ =>
    Finset.measurable_sum (Finset.Icc 1 N) (fun n _ => ?_))
  exact (measurable_const.mul (measurable_pi_apply _)).mul
    (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))

private lemma pythF_norm_le_wSum {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1) :
    ‖pythF δ Q N f‖ ≤ wSum δ N := by
  unfold pythF wSum
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  by_cases hmn : 0 < n ∧ n < m
  · obtain ⟨hn, hnm⟩ := hmn
    have hlt_q : Q * n < Q * m + 1 := by nlinarith
    have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
    have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
    have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
    rw [norm_mul, norm_mul, hnorm _ hr1, norm_star, hnorm _ hr2, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (wT_bounds δ m n).1]
  · have hw0 : wT δ m n = 0 := by simp [wT, hmn]
    simp [hw0]

private lemma wSum_le_one (δ : ℝ) {N : ℕ} (hN : 1 ≤ N) : wSum δ N ≤ 1 := by
  unfold wSum
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hN2, mul_one]
  calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wT δ m n
      ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => (wT_bounds δ m n).2
    _ = (N : ℝ) ^ 2 := by simp [Nat.card_Icc, sq]

private lemma pythF_re_eq {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q) {f : ℕ → ℂ} {t : ℝ}
    (hf : ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) :
    (pythF δ Q N f).re =
      ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wT δ m n * Real.cos (t * Real.log
          ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) / ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) := by
  unfold pythF
  have hinv : (((N : ℂ) ^ 2)⁻¹) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hmn : 0 < n ∧ n < m
  · obtain ⟨hn, hnm⟩ := hmn
    have hlt_q : Q * n < Q * m + 1 := by nlinarith
    have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
    have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
    have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
    rw [mul_assoc, Complex.re_ofReal_mul, hf _ hr1, hf _ hr2, mul_star_natCast_cpow_re hr1 hr2 t]
  · have hw0 : wT δ m n = 0 := by simp [wT, hmn]
    simp [hw0]

private lemma log_shift_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {Q m n : ℕ} (hQ : 1 ≤ Q) (hmn : 0 < n ∧ n < m)
    (hwpos : 0 < wT δ m n) (hn_large : (3 : ℝ) / δ ≤ (n : ℝ)) :
    |Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
      ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ 2 * δ := by
  obtain ⟨hn, hnm⟩ := hmn
  set r : ℝ := ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)
  set r' : ℝ := (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) / ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ)
  have hlogr_lt : |Real.log r| < δ := by
    unfold wT at hwpos
    simp only [hn, hnm, and_self, ↓reduceIte] at hwpos
    have hmin_pos : 0 < min 1 (2 - 2 * |Real.log r| / δ) := by
      rcases lt_max_iff.mp hwpos with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    have h2_pos : 0 < 2 - 2 * |Real.log r| / δ := lt_of_lt_of_le hmin_pos (min_le_right _ _)
    have hdiv : |Real.log r| / δ < 1 := by
      rw [mul_div_assoc] at h2_pos
      linarith
    exact (div_lt_one hδ0).mp hdiv
  have hsq_mn : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm (by decide)
  have hr_pos : 0 < r := by
    dsimp [r]
    have hnum : (0 : ℝ) < ((m ^ 2 - n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hsq_mn
    have hden : (0 : ℝ) < ((2 * m * n : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * m * n by nlinarith)
    exact div_pos hnum hden
  have hlt_q : Q * n < Q * m + 1 := by nlinarith
  have hsq_q : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
  have hr'_pos : 0 < r' := by
    dsimp [r']
    have hnum : (0 : ℝ) < (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hsq_q
    have hden : (0 : ℝ) < ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * (Q * m + 1) * (Q * n) by positivity)
    exact div_pos hnum hden
  have hr_eq : r = ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / (2 * (m : ℝ) * (n : ℝ)) := by
    dsimp [r]
    rw [Nat.cast_sub hsq_mn.le]
    push_cast
    rfl
  set m' : ℝ := (m : ℝ) + 1 / (Q : ℝ)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm'_gt : (m : ℝ) < m' := by dsimp [m']; linarith [one_div_pos.mpr hQ_pos]
  have hm'_le : m' ≤ (m : ℝ) + 1 := by
    dsimp [m']
    have h1Q : 1 / (Q : ℝ) ≤ 1 := by
      rw [div_le_one hQ_pos]
      exact_mod_cast hQ
    linarith
  have hr'_eq : r' = (m' ^ 2 - (n : ℝ) ^ 2) / (2 * m' * (n : ℝ)) := by
    dsimp [r', m']
    rw [Nat.cast_sub hsq_q.le]
    push_cast
    field_simp [hQ_pos.ne']
  have hr_le_r' : r ≤ r' := by
    rw [hr_eq, hr'_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        (m' ^ 2 - (n : ℝ) ^ 2) * (2 * (m : ℝ) * (n : ℝ)) -
        ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (2 * m' * (n : ℝ)) =
        2 * (n : ℝ) * (m' - (m : ℝ)) * ((m : ℝ) * m' + (n : ℝ) ^ 2) := by ring
    have hpos_diff : 0 ≤ 2 * (n : ℝ) * (m' - (m : ℝ)) * ((m : ℝ) * m' + (n : ℝ) ^ 2) := by
      have : 0 < m' - (m : ℝ) := by linarith
      positivity
    linarith
  have hr_ge_half : (1 / 2 : ℝ) ≤ r := by
    have h1 : -(1 / 4 : ℝ) ≤ Real.log r := by linarith [(abs_lt.mp hlogr_lt).1]
    have h2 : Real.exp (-(1 / 4 : ℝ)) ≤ r := by
      rw [← Real.exp_log hr_pos]
      exact Real.exp_le_exp.mpr h1
    have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ))
      linarith
    exact h3.trans h2
  have hmn_sq_ge : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    rw [hr_eq, le_div_iff₀ (by positivity)] at hr_ge_half
    linarith
  have hratio_le : r' / r ≤ 1 + 3 / (n : ℝ) := by
    have hratio_eq : r' / r = ((m' ^ 2 - (n : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) * ((m : ℝ) / m') := by
      rw [hr_eq, hr'_eq]
      have hmn_pos : (0 : ℝ) < (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
      field_simp [hm_pos.ne', hn_pos.ne', hmn_pos.ne', (hm_pos.trans hm'_gt).ne']
    have hstep1 : r' / r ≤ (m' ^ 2 - (n : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
      rw [hratio_eq]
      have hpos_q : 0 ≤ (m' ^ 2 - (n : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
        have hmn_pos : (0 : ℝ) < (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
        have hmn'_pos : (0 : ℝ) < m' ^ 2 - (n : ℝ) ^ 2 := by nlinarith
        positivity
      have hdiv_le : (m : ℝ) / m' ≤ 1 := (div_le_one (hm_pos.trans hm'_gt)).mpr hm'_gt.le
      nlinarith
    have hmn_pos : (0 : ℝ) < (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    have hnum_diff : m' ^ 2 - (m : ℝ) ^ 2 ≤ 3 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
    have hstep2 : (m' ^ 2 - (n : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ≤ 1 + 3 / (n : ℝ) := by
      have hsplit : (m' ^ 2 - (n : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) =
          1 + (m' ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
        field_simp [hmn_pos.ne']
        ring
      rw [hsplit]
      have hfrac : (m' ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ≤ 3 / (n : ℝ) := by
        rw [div_le_div_iff₀ hmn_pos hn_pos]
        nlinarith
      linarith
    exact hstep1.trans hstep2
  have hlog_diff_nn : 0 ≤ Real.log (r' / r) := Real.log_nonneg ((one_le_div hr_pos).mpr hr_le_r')
  have hlog_diff_le : Real.log (r' / r) ≤ 3 / (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (div_pos hr'_pos hr_pos)
    linarith
  have h3n_le_δ : 3 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hn_pos]
    have h1 := (div_le_iff₀ hδ0).mp hn_large
    linarith
  have hlogr'_eq : Real.log r' = Real.log r + Real.log (r' / r) := by
    rw [Real.log_div hr'_pos.ne' hr_pos.ne']
    ring
  rw [hlogr'_eq]
  calc |Real.log r + Real.log (r' / r)|
      ≤ |Real.log r| + |Real.log (r' / r)| := abs_add_le _ _
    _ = |Real.log r| + Real.log (r' / r) := by rw [abs_of_nonneg hlog_diff_nn]
    _ ≤ δ + δ := by linarith
    _ = 2 * δ := by ring

private lemma pythF_re_lower_on_band {M Q N : ℕ} {δ : ℝ}
    (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hMδ : (M : ℝ) * (2 * δ) ≤ 1 / 2)
    {f : ℕ → ℂ} (hf : f ∈ archBand M) :
    (1 / 2 : ℝ) * wSum δ N - 2 * ((⌈(3 : ℝ) / δ⌉₊ : ℝ) / (N : ℝ)) ≤ (pythF δ Q N f).re := by
  obtain ⟨t, htM, hft⟩ := hf
  rw [pythF_re_eq hQ hft]
  set n0 : ℕ := ⌈(3 : ℝ) / δ⌉₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hterm_ge : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (1 / 2 : ℝ) * wT δ m n - (if n < n0 then (2 : ℝ) else 0) ≤
      wT δ m n * Real.cos (t * Real.log
        ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) / ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) := by
    intro m _ n _
    have hwb := wT_bounds δ m n
    by_cases hsmall : n < n0
    · simp only [hsmall, ↓reduceIte]
      have hcos : -1 ≤ Real.cos (t * Real.log
          ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
            ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) := Real.neg_one_le_cos _
      nlinarith
    · simp only [hsmall, ↓reduceIte, sub_zero]
      by_cases hw0 : wT δ m n = 0
      · simp [hw0]
      · have hwpos : 0 < wT δ m n := lt_of_le_of_ne hwb.1 (Ne.symm hw0)
        have hmn : 0 < n ∧ n < m := by
          by_contra h
          have : wT δ m n = 0 := by simp [wT, h]
          exact hw0 this
        have hn_ge : (3 : ℝ) / δ ≤ (n : ℝ) := by
          have h1 : n0 ≤ n := Nat.le_of_not_lt hsmall
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have hlog2δ := log_shift_bound hδ0 hδ4 hQ hmn hwpos hn_ge
        have habs_le : |t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
            ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |t| * |Real.log _| ≤ (M : ℝ) * (2 * δ) :=
                mul_le_mul htM hlog2δ (abs_nonneg _) (by positivity)
            _ ≤ 1 / 2 := hMδ
        have hcos := half_le_cos_of_abs_le_half habs_le
        nlinarith
  have hsum_ge :
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((1 / 2 : ℝ) * wT δ m n - (if n < n0 then (2 : ℝ) else 0)) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wT δ m n * Real.cos (t * Real.log
          ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) / ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) :=
    Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm_ge m hm n hn
  have hbad_le :
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if n < n0 then (2 : ℝ) else 0) ≤
      2 * (N : ℝ) * (n0 : ℝ) := by
    have hinner : ∀ m : ℕ,
        ∑ n ∈ Finset.Icc 1 N, (if n < n0 then (2 : ℝ) else 0) ≤ 2 * (n0 : ℝ) := by
      intro m
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hsub : (Finset.Icc 1 N).filter (fun n => n < n0) ⊆ Finset.range n0 := by
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have hcard : ((Finset.Icc 1 N).filter (fun n => n < n0)).card ≤ n0 := by
        simpa using Finset.card_le_card hsub
      have hcardR : (((Finset.Icc 1 N).filter (fun n => n < n0)).card : ℝ) ≤ (n0 : ℝ) := by
        exact_mod_cast hcard
      linarith
    calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if n < n0 then (2 : ℝ) else 0)
        ≤ ∑ _m ∈ Finset.Icc 1 N, (2 * (n0 : ℝ)) := Finset.sum_le_sum fun m _ => hinner m
      _ = (N : ℝ) * (2 * (n0 : ℝ)) := by simp [Nat.card_Icc]
      _ = 2 * (N : ℝ) * (n0 : ℝ) := by ring
  have hsplit_lhs :
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((1 / 2 : ℝ) * wT δ m n - (if n < n0 then (2 : ℝ) else 0)) =
      (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wT δ m n) -
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if n < n0 then (2 : ℝ) else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit_lhs] at hsum_ge
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hN2_pos.le)
  have hbad_scaled :
      ((N : ℝ) ^ 2)⁻¹ * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if n < n0 then (2 : ℝ) else 0)) ≤
      2 * ((n0 : ℝ) / (N : ℝ)) := by
    calc ((N : ℝ) ^ 2)⁻¹ * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (if n < n0 then (2 : ℝ) else 0))
        ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * (N : ℝ) * (n0 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbad_le (inv_nonneg.mpr hN2_pos.le)
      _ = 2 * ((n0 : ℝ) / (N : ℝ)) := by field_simp [hN_pos.ne']
  unfold wSum
  nlinarith

private lemma wT_eq_one_in_sector {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {m n : ℕ} (hn : 0 < n)
    (hlo : (1 + Real.sqrt 2) * (n : ℝ) ≤ (m : ℝ))
    (hhi : (m : ℝ) ≤ (1 + Real.sqrt 2) * (n : ℝ) * (1 + δ / 4)) :
    wT δ m n = 1 := by
  set α : ℝ := 1 + Real.sqrt 2
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hα_gt2 : (2 : ℝ) < α := by dsimp [α]; linarith
  have hα_sq : α ^ 2 - 1 = 2 * α := by
    dsimp [α]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnm_real : (n : ℝ) < (m : ℝ) := by nlinarith
  have hnm : n < m := by exact_mod_cast hnm_real
  have hsq_lt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm (by decide)
  set r : ℝ := ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)
  have hr_eq : r = ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / (2 * (m : ℝ) * (n : ℝ)) := by
    dsimp [r]
    rw [Nat.cast_sub hsq_lt.le]
    push_cast
    rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := hn_pos.trans hnm_real
  have hr_ge_one : 1 ≤ r := by
    rw [hr_eq, one_le_div (by positivity)]
    have hfact : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) =
        ((m : ℝ) - α * (n : ℝ)) * ((m : ℝ) + (α - 2) * (n : ℝ)) := by
      nlinarith [hα_sq]
    have h1 : 0 ≤ (m : ℝ) - α * (n : ℝ) := by linarith
    have h2 : 0 ≤ (m : ℝ) + (α - 2) * (n : ℝ) := by nlinarith
    nlinarith
  have hr_le : r ≤ 1 + (3 / 8 : ℝ) * δ := by
    set t : ℝ := 1 + δ / 4
    have ht_ge : 1 ≤ t := by dsimp [t]; linarith
    have ht_le : t ≤ 2 := by dsimp [t]; linarith
    have hm_le : (m : ℝ) ≤ t * α * (n : ℝ) := by
      have : α * (n : ℝ) * t = t * α * (n : ℝ) := by ring
      linarith
    rw [hr_eq, div_le_iff₀ (by positivity)]
    have hstep1 : ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / (2 * (m : ℝ) * (n : ℝ)) ≤
        ((t * α * (n : ℝ)) ^ 2 - (n : ℝ) ^ 2) / (2 * (t * α * (n : ℝ)) * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac :
          ((t * α * (n : ℝ)) ^ 2 - (n : ℝ) ^ 2) * (2 * (m : ℝ) * (n : ℝ)) -
          ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (2 * (t * α * (n : ℝ)) * (n : ℝ)) =
          2 * (n : ℝ) * (t * α * (n : ℝ) - (m : ℝ)) * ((m : ℝ) * (t * α * (n : ℝ)) + (n : ℝ) ^ 2) := by
        ring
      have hnn : 0 ≤ 2 * (n : ℝ) * (t * α * (n : ℝ) - (m : ℝ)) *
          ((m : ℝ) * (t * α * (n : ℝ)) + (n : ℝ) ^ 2) := by
        have : 0 ≤ t * α * (n : ℝ) - (m : ℝ) := by linarith
        positivity
      linarith
    have hstep2 : ((t * α * (n : ℝ)) ^ 2 - (n : ℝ) ^ 2) / (2 * (t * α * (n : ℝ)) * (n : ℝ)) ≤
        1 + (3 / 8 : ℝ) * δ := by
      rw [div_le_iff₀ (by positivity)]
      have hexp : (t * α * (n : ℝ)) ^ 2 - (n : ℝ) ^ 2 = (t ^ 2 * (2 * α + 1) - 1) * (n : ℝ) ^ 2 := by
        have : α ^ 2 = 2 * α + 1 := by linarith
        nlinarith
      rw [hexp]
      have hpoly : t ^ 2 * (2 * α + 1) - 1 ≤ (1 + (3 / 8 : ℝ) * δ) * (2 * t * α) := by
        have hdiff : (1 + (3 / 8 : ℝ) * δ) * (2 * t * α) - (t ^ 2 * (2 * α + 1) - 1) =
            (α - 2) * (δ / 4) + (α - 1) * (δ ^ 2 / 16) := by
          dsimp [t]
          ring
        have h1 : 0 ≤ (α - 2) * (δ / 4) := by nlinarith
        have h2 : 0 ≤ (α - 1) * (δ ^ 2 / 16) := by nlinarith [sq_nonneg δ]
        linarith
      nlinarith [sq_nonneg (n : ℝ)]
    have hcomb := hstep1.trans hstep2
    rw [div_le_iff₀ (by positivity)] at hcomb
    exact hcomb
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr_ge_one
  have hlog_le : Real.log r ≤ δ / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hr_ge_one)
    linarith
  have habs_log : |Real.log r| ≤ δ / 2 := by rwa [abs_of_nonneg hlog_nn]
  have hdiv_le : 2 * |Real.log r| / δ ≤ 1 := by
    rw [div_le_one hδ0]
    linarith
  unfold wT
  simp only [hn, hnm, and_self, ↓reduceIte]
  change max 0 (min 1 (2 - 2 * |Real.log r| / δ)) = 1
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma wSum_lower_eventually {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∀ᶠ N : ℕ in atTop, δ / 288 ≤ wSum δ N := by
  set α : ℝ := 1 + Real.sqrt 2
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hα_gt2 : (2 : ℝ) < α := by dsimp [α]; linarith
  have hα_lt : α < 5 / 2 := by dsimp [α]; linarith
  have hα_prod_lt3 : α * (1 + δ / 4) < 3 := by nlinarith
  set N0 : ℕ := max 48 (⌈(24 : ℝ) / δ⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hN48 : 48 ≤ N := le_trans (le_max_left _ _) hN
  have hNδ : (24 : ℝ) / δ ≤ (N : ℝ) := by
    have h1 : ⌈(24 : ℝ) / δ⌉₊ ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  -- Swap sum order so we sum over n in [N/6 + 1, N/3] first
  have hswap :
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wT δ m n =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wT δ m n := Finset.sum_comm
  have hsub_n : Finset.Icc (N / 6 + 1) (N / 3) ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have hsum_ge_n :
      ∑ n ∈ Finset.Icc (N / 6 + 1) (N / 3), ∑ m ∈ Finset.Icc 1 N, wT δ m n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wT δ m n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_n (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => (wT_bounds δ _ _).1)
  have hinner_ge : ∀ n ∈ Finset.Icc (N / 6 + 1) (N / 3),
      δ * (N : ℝ) / 24 ≤ ∑ m ∈ Finset.Icc 1 N, wT δ m n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn_pos : 0 < n := by omega
    set A : ℝ := α * (n : ℝ)
    set B : ℝ := α * (n : ℝ) * (1 + δ / 4)
    have hA_ge1 : 1 ≤ A := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      dsimp [A]
      nlinarith
    have hB_leN : B ≤ (N : ℝ) := by
      have hn3 : (n : ℝ) ≤ (N : ℝ) / 3 := by
        have h3 : 3 * n ≤ N := by omega
        have h3R : (3 : ℝ) * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
        linarith
      dsimp [B]
      nlinarith
    set lo : ℕ := ⌈A⌉₊
    set hi : ℕ := ⌊B⌋₊
    have hsub_m : Finset.Icc lo hi ⊆ Finset.Icc 1 N := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      constructor
      · have : 1 ≤ lo := by
          dsimp [lo]
          exact Nat.one_le_iff_ne_zero.mpr (by
            intro h0
            have := (Nat.ceil_eq_zero.mp h0)
            linarith)
        omega
      · have hhi_le : hi ≤ N := Nat.floor_le_of_le hB_leN
        omega
    have hsum_m_ge :
        ((Finset.Icc lo hi).card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, wT δ m n := by
      calc ((Finset.Icc lo hi).card : ℝ)
          = ∑ _m ∈ Finset.Icc lo hi, (1 : ℝ) := by simp
        _ = ∑ m ∈ Finset.Icc lo hi, wT δ m n := by
            refine Finset.sum_congr rfl fun m hm => (wT_eq_one_in_sector hδ0 hδ4 hn_pos ?_ ?_).symm
            · rw [Finset.mem_Icc] at hm
              exact (Nat.le_ceil A).trans (by exact_mod_cast hm.1)
            · rw [Finset.mem_Icc] at hm
              have hBnn : 0 ≤ B := by dsimp [B]; positivity
              exact (by exact_mod_cast hm.2 : (m : ℝ) ≤ (hi : ℝ)).trans (Nat.floor_le hBnn)
        _ ≤ ∑ m ∈ Finset.Icc 1 N, wT δ m n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => (wT_bounds δ _ _).1)
    have hlen : δ * (N : ℝ) / 12 ≤ B - A := by
      have hn6 : (N : ℝ) / 6 ≤ (n : ℝ) := by
        have h6 : N < 6 * n := by omega
        have h6R : (N : ℝ) < 6 * (n : ℝ) := by exact_mod_cast h6
        linarith
      dsimp [A, B]
      have : α * (n : ℝ) * (1 + δ / 4) - α * (n : ℝ) = α * (n : ℝ) * (δ / 4) := by ring
      rw [this]
      have hαn : (N : ℝ) / 3 ≤ α * (n : ℝ) := by nlinarith
      nlinarith
    have hδN_ge24 : (24 : ℝ) ≤ δ * (N : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hNδ
      linarith
    have hlo_lt : (lo : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
    have hhi_gt : B - 1 < (hi : ℝ) := Nat.sub_one_lt_floor B
    have hcard_ge : δ * (N : ℝ) / 24 ≤ ((Finset.Icc lo hi).card : ℝ) := by
      have hle_lh : lo ≤ hi := by
        have : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
        have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.card_Icc]
      have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      linarith
    exact hcard_ge.trans hsum_m_ge
  have hncard_ge : (N : ℝ) / 12 ≤ ((Finset.Icc (N / 6 + 1) (N / 3)).card : ℝ) := by
    rw [Nat.card_Icc]
    have hnat : N ≤ 12 * (N / 3 + 1 - (N / 6 + 1)) := by omega
    have hR : (N : ℝ) ≤ 12 * ((N / 3 + 1 - (N / 6 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have htot :
      ((N : ℝ) / 12) * (δ * (N : ℝ) / 24) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wT δ m n := by
    rw [hswap]
    calc ((N : ℝ) / 12) * (δ * (N : ℝ) / 24)
        ≤ ((Finset.Icc (N / 6 + 1) (N / 3)).card : ℝ) * (δ * (N : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right hncard_ge (by positivity)
      _ = ∑ _n ∈ Finset.Icc (N / 6 + 1) (N / 3), (δ * (N : ℝ) / 24) := by simp
      _ ≤ ∑ n ∈ Finset.Icc (N / 6 + 1) (N / 3), ∑ m ∈ Finset.Icc 1 N, wT δ m n :=
          Finset.sum_le_sum hinner_ge
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wT δ m n := hsum_ge_n
  unfold wSum
  have hfinal := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hN2_pos.le)
  have hsimp : ((N : ℝ) ^ 2)⁻¹ * (((N : ℝ) / 12) * (δ * (N : ℝ) / 24)) = δ / 288 := by
    field_simp [hN_pos.ne']
    ring
  rwa [hsimp] at hfinal

theorem OMA.solution : OMA.R_Green23_green_23_R1_H2_R1.H3 := by
  intro μ hfin hatom harch
  have : IsFiniteMeasure μ := hfin
  set c : ℝ := (μ {fun _ : ℕ => (1 : ℂ)}).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hatom.ne' (measure_ne_top μ _)
  -- Choose M >= 1 so that mu (archBand M)^c <= c / 4
  have hanti : Antitone (fun M : ℕ => (archBand M)ᶜ) := by
    intro M₁ M₂ hle f hf hmem
    apply hf
    obtain ⟨t, htM, hft⟩ := hmem
    exact ⟨t, htM.trans (by exact_mod_cast hle), hft⟩
  have hinter_zero : μ (⋂ M : ℕ, (archBand M)ᶜ) = 0 := by
    have hcompl : (⋂ M : ℕ, (archBand M)ᶜ) = (⋃ M : ℕ, archBand M)ᶜ :=
      (Set.compl_iUnion _).symm
    rw [hcompl]
    have hsub : (⋃ M : ℕ, archBand M)ᶜ ⊆
        {f : ℕ → ℂ | ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}ᶜ := by
      intro f hf hmem
      apply hf
      obtain ⟨t, ht⟩ := hmem
      obtain ⟨M, hM⟩ := exists_nat_ge |t|
      exact Set.mem_iUnion.mpr ⟨M, t, hM, ht⟩
    exact measure_mono_null hsub (ae_iff.mp harch)
  have htend_compl : Tendsto (fun M : ℕ => μ (archBand M)ᶜ) atTop (nhds 0) := by
    rw [← hinter_zero]
    exact tendsto_measure_iInter_atTop
      (fun M => (measurableSet_archBand M).compl.nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
  have htend_real : Tendsto (fun M : ℕ => (μ (archBand M)ᶜ).toReal) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_compl
  have hev_M : ∀ᶠ M : ℕ in atTop, (μ (archBand M)ᶜ).toReal < c / 4 :=
    htend_real.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 4))
  obtain ⟨M, hM1, hM_small⟩ := (eventually_ge_atTop 1 |>.and hev_M).exists
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  set δ : ℝ := min (1 / 4 : ℝ) (1 / (4 * (M : ℝ)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt hδ4 (by norm_num)
  have hMδ : (M : ℝ) * (2 * δ) ≤ 1 / 2 := by
    have hδM : δ ≤ 1 / (4 * (M : ℝ)) := min_le_right _ _
    have h1 : (M : ℝ) * (2 * δ) ≤ (M : ℝ) * (2 * (1 / (4 * (M : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδM (by norm_num)) hM_pos.le
    have h2 : (M : ℝ) * (2 * (1 / (4 * (M : ℝ)))) = 1 / 2 := by
      field_simp [hM_pos.ne']
      ring
    linarith
  set ρ : ℝ := c * δ / 2304
  have hρ0 : 0 < ρ := by positivity
  refine ⟨δ, ρ, hδ0, hδ_lt_half, hρ0, fun Q hQ => ?_⟩
  have hone_mem : (fun _ : ℕ => (1 : ℂ)) ∈ archBand M :=
    ⟨0, by simp, fun r _ => by simp⟩
  have hμE_ge : c ≤ (μ (archBand M)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.singleton_subset_iff.mpr hone_mem))
  have hnorm_ae : ∀ᵐ f ∂μ, ∀ r : ℕ, 0 < r → ‖f r‖ = 1 := by
    filter_upwards [harch] with f ⟨t, ht⟩ r hr
    rw [ht r hr]
    exact norm_natCast_cpow_I_mul hr t
  set n0 : ℕ := ⌈(3 : ℝ) / δ⌉₊
  set U : ℝ := (μ Set.univ).toReal
  have hU_nn : 0 ≤ U := ENNReal.toReal_nonneg
  have hμE_le_U : (μ (archBand M)).toReal ≤ U :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  set N_err : ℕ := ⌈(2 * (U + 1) * ((n0 : ℝ) + 1)) / ρ⌉₊ + 1
  filter_upwards [wSum_lower_eventually hδ0 hδ4, eventually_ge_atTop (max 1 N_err)] with N hwS hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_err : N_err ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hInt : Integrable (pythF δ Q N) μ := by
    refine Integrable.of_bound (pythF_measurable δ Q N).aestronglyMeasurable 1 ?_
    filter_upwards [hnorm_ae] with f hf
    exact (pythF_norm_le_wSum hQ hN1 hf).trans (wSum_le_one δ hN1)
  have hInt_re : Integrable (fun f => (pythF δ Q N f).re) μ :=
    Complex.reCLM.integrable_comp hInt
  have hre_eq : (∫ f, pythF δ Q N f ∂μ).re = ∫ f, (pythF δ Q N f).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hInt).symm
  change ρ ≤ (∫ f, pythF δ Q N f ∂μ).re
  rw [hre_eq, ← integral_add_compl (measurableSet_archBand M) hInt_re]
  -- Lower bound on archBand M
  set L_in : ℝ := (1 / 2 : ℝ) * wSum δ N - 2 * ((n0 : ℝ) / (N : ℝ))
  have h_in : (μ (archBand M)).toReal * L_in ≤ ∫ f in archBand M, (pythF δ Q N f).re ∂μ := by
    have hconst : ∫ _f in archBand M, L_in ∂μ = (μ (archBand M)).toReal * L_in := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hInt_re.integrableOn
      (measurableSet_archBand M) (fun f hf => pythF_re_lower_on_band hQ hN1 hδ0 hδ4 hMδ hf)
  -- Lower bound on (archBand M)ᶜ
  have h_out : (μ (archBand M)ᶜ).toReal * (-wSum δ N) ≤
      ∫ f in (archBand M)ᶜ, (pythF δ Q N f).re ∂μ := by
    have hconst : ∫ _f in (archBand M)ᶜ, (-wSum δ N) ∂μ = (μ (archBand M)ᶜ).toReal * (-wSum δ N) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [← hconst]
    refine integral_mono_ae (integrableOn_const (measure_ne_top μ _)) hInt_re.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hnorm_ae] with f hf
    have hnb := pythF_norm_le_wSum (δ := δ) hQ hN1 hf
    have hre_le : |(pythF δ Q N f).re| ≤ ‖pythF δ Q N f‖ := Complex.abs_re_le_norm _
    linarith [(abs_le.mp (hre_le.trans hnb)).1]
  -- Error term <= rho
  have herr_le : (μ (archBand M)).toReal * (2 * ((n0 : ℝ) / (N : ℝ))) ≤ ρ := by
    have hN_ge_R : (2 * (U + 1) * ((n0 : ℝ) + 1)) / ρ ≤ (N : ℝ) := by
      have h1 : ⌈(2 * (U + 1) * ((n0 : ℝ) + 1)) / ρ⌉₊ ≤ N := le_trans (Nat.le_succ _) hN_err
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hmul_rho : 2 * (U + 1) * ((n0 : ℝ) + 1) ≤ ρ * (N : ℝ) := by
      have := (div_le_iff₀ hρ0).mp hN_ge_R
      linarith
    have hstep : (μ (archBand M)).toReal * (2 * (n0 : ℝ)) ≤ 2 * (U + 1) * ((n0 : ℝ) + 1) := by
      have hnn : 0 ≤ (μ (archBand M)).toReal := ENNReal.toReal_nonneg
      nlinarith
    have hdiv : (μ (archBand M)).toReal * (2 * ((n0 : ℝ) / (N : ℝ))) =
        ((μ (archBand M)).toReal * (2 * (n0 : ℝ))) / (N : ℝ) := by ring
    rw [hdiv, div_le_iff₀ hN_pos]
    linarith
  have hwS_nn : 0 ≤ wSum δ N := by linarith
  have hmain : 2 * ρ ≤ ((1 / 2 : ℝ) * (μ (archBand M)).toReal - (μ (archBand M)ᶜ).toReal) * wSum δ N := by
    have hcoeff : c / 4 ≤ (1 / 2 : ℝ) * (μ (archBand M)).toReal - (μ (archBand M)ᶜ).toReal := by
      linarith
    calc 2 * ρ = (c / 4) * (δ / 288) := by dsimp [ρ]; ring
      _ ≤ ((1 / 2 : ℝ) * (μ (archBand M)).toReal - (μ (archBand M)ᶜ).toReal) * wSum δ N :=
        mul_le_mul hcoeff hwS (by positivity) (by linarith)
  have hcomb :
      (μ (archBand M)).toReal * L_in + (μ (archBand M)ᶜ).toReal * (-wSum δ N) =
      ((1 / 2 : ℝ) * (μ (archBand M)).toReal - (μ (archBand M)ᶜ).toReal) * wSum δ N -
        (μ (archBand M)).toReal * (2 * ((n0 : ℝ) / (N : ℝ))) := by
    dsimp [L_in]
    ring
  linarith
