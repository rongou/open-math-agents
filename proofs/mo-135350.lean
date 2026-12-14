import OMAStatements.S_mo_135350

-- Crux: For every pair of real numbers a and b with 1 < a < b and every
-- natural number Q, there exist a natural number q > max 2 Q, a Dirichlet
-- character χ modulo q with complex values and conductor q, and a complex
-- number s such that 0 < s.re < 1, a < s.im < b, and L(χ, s) = 0.
-- The MathOverflow thread offers numerical observations. The argument uses
-- the functional equation and holomorphic limits as q tends to infinity.

open Set Filter Complex Metric DirichletCharacter
open scoped Topology ArithmeticFunction.Moebius

-- Schwarz bounds give equicontinuity, so pointwise ultrafilter limits converge locally uniformly.
private theorem holomorphic_subnet (U : Set ℂ) (hU : IsOpen U) (F : ℕ → ℂ → ℂ)
    (C : ℝ) (hC : 0 < C) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hB : ∀ n z, z ∈ U → ‖F n z‖ ≤ C) :
    ∃ (f : ℂ → ℂ), DifferentiableOn ℂ f U ∧
      ∀ z ∈ U, Tendsto (fun n ↦ F n z) (hyperfilter ℕ).toFilter (𝓝 (f z)) := by
  classical
  let u := hyperfilter ℕ
  have hlimit (z : ℂ) (hz : z ∈ U) :
      ∃ l : ℂ, Tendsto (fun n ↦ F n z) u.toFilter (𝓝 l) := by
    have hm : ((u.map (fun n ↦ F n z) : Ultrafilter ℂ) : Filter ℂ) ≤
        𝓟 (closedBall 0 C) := by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      change ∀ᶠ n : ℕ in u.toFilter, F n z ∈ closedBall 0 C
      exact Eventually.of_forall fun n ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hB n z hz
    obtain ⟨l, _, hl⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds _ hm
    exact ⟨l, hl⟩
  let f (z : ℂ) := if hz : z ∈ U then (hlimit z hz).choose else 0
  have hf (z : ℂ) (hz : z ∈ U) : Tendsto (fun n ↦ F n z) u.toFilter (𝓝 (f z)) := by
    simpa only [f, dif_pos hz] using (hlimit z hz).choose_spec
  refine ⟨f, ?_, hf⟩
  have hmod (z : ℂ) (hz : z ∈ U) :
      ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧
        ∀ n w, w ∈ ball z r → dist (F n w) (F n z) ≤ (2 * C / r) * dist w z := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU z hz
    refine ⟨r, hr, hsub, fun n w hw ↦ ?_⟩
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF n).mono hsub) ?_ hw
    intro t ht
    exact (dist_triangle (F n t) 0 (F n z)).trans (by
      rw [dist_zero_right, dist_zero_left, two_mul]
      exact add_le_add (hB n t (hsub ht)) (hB n z hz))
  have hEq (K : Set ℂ) (hKU : K ⊆ U) : EquicontinuousOn F K := by
    intro z hz
    rw [equicontinuousWithinAt_iff_pair hz]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
    obtain ⟨r, hr, _, hm⟩ := hmod z (hKU hz)
    let δ := min r ((ε / 2) / (2 * C / r))
    have hδ : 0 < δ := lt_min hr (by positivity)
    refine ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), ?_⟩
    have hsmall (w : ℂ) (hw : w ∈ ball z δ) (n : ℕ) :
        dist (F n w) (F n z) < ε / 2 := by
      have hd : dist w z < δ := hw
      exact (hm n w (lt_of_lt_of_le hd (min_le_left _ _))).trans_lt
        (by
          have hh := lt_of_lt_of_le hd (min_le_right r ((ε / 2) / (2 * C / r)))
          exact (by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 2 * C / r)).mp hh))
    intro x hx y hy n
    apply hεV
    have ht := dist_triangle (F n x) (F n z) (F n y)
    rw [dist_comm (F n z) (F n y)] at ht
    linarith [hsmall x hx n, hsmall y hy n]
  have hloc : TendstoLocallyUniformlyOn F f u.toFilter U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K hKU hK
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    apply UniformFun.tendsto_iff_tendstoUniformly.mp
    apply (((equicontinuous_restrict_iff F).mpr (hEq K hKU)).tendsto_uniformFun_iff_pi _ _).mpr
    exact tendsto_pi_nhds.mpr fun z ↦ hf z (hKU z.2)
  exact hloc.differentiableOn (Eventually.of_forall hF) hU

private theorem exists_differentiable_log (U : Set ℂ) (hU : IsOpen U)
    (hcv : Convex ℝ U) (hne : U.Nonempty) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g U) (hnz : ∀ z ∈ U, g z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, cexp (f z) = g z := by
  letI := hcv.contractibleSpace hne
  have hsc : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  obtain ⟨f, hf, he⟩ := exists_continuousOn_eqOn_exp_comp hsc hU hd.continuousOn
    (by rintro ⟨z, hz, hez⟩; exact hnz z hz hez)
  refine ⟨f, fun z hz ↦ ?_, he⟩
  have hez : cexp (f z) = g z := he hz
  let H := hasStrictDerivAt_exp (f z)
  let I := H.localInverse cexp (cexp (f z)) (f z) (exp_ne_zero _)
  have hi : DifferentiableAt ℂ I (g z) := by
    rw [← hez]
    exact (H.to_localInverse (exp_ne_zero _)).hasDerivAt.differentiableAt
  have hfe : I ∘ g =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hz, ((hf z hz).continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (H.eventually_left_inverse (exp_ne_zero _))] with w hw hw'
    exact (show I (g w) = f w by rw [← (show cexp (f w) = g w from he hw)]; exact hw')
  exact ((hi.comp z ((hd z hz).differentiableAt (hU.mem_nhds hz))).congr_of_eventuallyEq hfe.symm).differentiableWithinAt

-- Exponentiating the scaled holomorphic logarithms produces a bounded family.
private theorem tendsto_normalized_log_on
    {U V : Set ℂ} (hU : IsOpen U) (hcv : Convex ℝ U)
    (hV : IsOpen V) (hvc : Convex ℝ V) (hVU : V ⊆ U) (hv : V.Nonempty)
    {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hn : ∀ n z, z ∈ U → F n z ≠ 0) {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (C : ℝ) (hC : ∀ n z, z ∈ U → Real.log ‖F n z‖ ≤ C * T n)
    (hR : ∀ z ∈ V, Tendsto (fun n ↦ Real.log ‖F n z‖ / T n) atTop (𝓝 0)) :
    ∀ z ∈ U, Tendsto (fun n ↦ Real.log ‖F n z‖ / T n)
      (hyperfilter ℕ).toFilter (𝓝 0) := by
  classical
  obtain ⟨c, hc⟩ := hv
  choose g hg he using fun n ↦ exists_differentiable_log U hU hcv ⟨c, hVU hc⟩ (F n) (hd n) (hn n)
  let G (n : ℕ) (z : ℂ) := cexp (g n z / (T n : ℂ))
  have hD n : DifferentiableOn ℂ (G n) U := by
    exact differentiable_exp.comp_differentiableOn ((hg n).div_const _)
  have hnorm (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖G n z‖ = Real.exp (Real.log ‖F n z‖ / T n) := by
    change ‖cexp (g n z / (T n : ℂ))‖ = _
    rw [norm_exp, Complex.div_ofReal_re]
    rw [← he n z hz, norm_exp, Real.log_exp]
  obtain ⟨f, hf, hlim⟩ := holomorphic_subnet U hU G (Real.exp C) (Real.exp_pos _) hD
    (fun n z hz ↦ by rw [hnorm n z hz]; exact Real.exp_le_exp.mpr ((div_le_iff₀ (hT n)).mpr (hC n z hz)))
  have hunit (z : ℂ) (hz : z ∈ V) : ‖f z‖ = 1 := by
    have hl := (continuous_norm.tendsto (f z)).comp (hlim z (hVU hz))
    have hr := (Real.continuous_exp.tendsto (0 : ℝ)).comp
      ((hR z hz).mono_left Nat.hyperfilter_le_atTop)
    have hr' : Tendsto (fun n ↦ ‖G n z‖) (hyperfilter ℕ).toFilter (𝓝 (1 : ℝ)) := by
      simp only [hnorm _ _ (hVU hz)]
      simpa only [Function.comp_def, Real.exp_zero] using hr
    exact tendsto_nhds_unique hl hr'
  have heq : EqOn f (Function.const ℂ (f c)) V :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hvc.isPreconnected hV (hf.mono hVU) hc
      (fun z hz ↦ by change ‖f z‖ ≤ ‖f c‖; rw [hunit z hz, hunit c hc])
  have hfconst : EqOn f (Function.const ℂ (f c)) U :=
    (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const) hcv.isPreconnected (hVU hc)
      (by filter_upwards [hV.mem_nhds hc] with z hz; exact heq hz)
  intro z hz
  have hnormlim := (continuous_norm.tendsto (f z)).comp (hlim z hz)
  have hz1 : ‖f z‖ = 1 := by rw [hfconst hz]; exact hunit c hc
  rw [hz1] at hnormlim
  have hl := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto).comp hnormlim
  simpa only [Function.comp_def, hnorm _ _ hz, Real.log_exp, Real.log_one] using hl
section Bounds
open Finset MeasureTheory Asymptotics

private theorem norm_char_partialSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Icc 1 n, χ (k : ZMod q)‖ ≤ (q : ℝ) := by
  have hperiod (m k : ℕ) : χ ((q * m + k : ℕ) : ZMod q) = χ (k : ZMod q) := by
    simp
  have hq : ∑ k ∈ range q, χ (k : ZMod q) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ k : ZMod q, χ k := by
        let e : Fin q ≃ ZMod q := Equiv.ofBijective (fun i ↦ (i.val : ZMod q)) ⟨
          fun i j hij ↦ Fin.ext (by
            simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
              using congrArg ZMod.val hij),
          fun k ↦ ⟨⟨k.val, k.val_lt⟩, ZMod.natCast_zmod_val k⟩⟩
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblocks (m : ℕ) : ∑ k ∈ range (q * m), χ (k : ZMod q) = 0 := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [Nat.mul_succ, Finset.sum_range_add, hm, zero_add]
      simpa only [hperiod] using hq
  have hs : ∑ k ∈ Icc 1 n, χ (k : ZMod q) =
      ∑ k ∈ range (n + 1), χ (k : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,
      sum_insert (by simp), Nat.cast_zero, χ.map_zero' (fun h ↦ hχ (level_one' χ h)), zero_add, Nat.zero_add]
  rw [← Nat.div_add_mod (n + 1) q] at hs
  rw [Finset.sum_range_add, hblocks, zero_add] at hs
  simp only [hperiod] at hs
  rw [hs]
  calc
    _ ≤ ∑ k ∈ range ((n + 1) % q), ‖χ (k : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range ((n + 1) % q), (1 : ℝ) := sum_le_sum fun _ _ ↦ χ.norm_le_one _
    _ ≤ (q : ℝ) := by simpa using (show (((n + 1) % q : ℕ) : ℝ) ≤ (q : ℝ) by
      exact_mod_cast (Nat.mod_lt (n + 1) (Nat.pos_of_ne_zero (NeZero.ne q))).le)

-- Abel summation identifies the L-function with the Mellin transform of bounded partial sums.
private theorem norm_LFunction_re_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : ‖LFunction χ s‖ ≤ ‖s‖ * (q / s.re) := by
  let S (t : ℝ) := ∑ k ∈ Icc 1 ⌊t⌋₊, χ (k : ZMod q)
  let A := (Ioi (1 : ℝ)).indicator S
  have hS (t : ℝ) : ‖S t‖ ≤ q := norm_char_partialSum χ hχ _
  have hA (t : ℝ) : ‖A t‖ ≤ q := by
    classical
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simpa [A, ht] using hS t
    · simp [A, ht]
  have hli : LocallyIntegrableOn A (Ioi 0) := by
    have h : LocallyIntegrableOn S (Ici 0) := by
      simpa [S] using locallyIntegrableOn_mul_sum_Icc (fun k : ℕ ↦ χ (k : ZMod q))
        (a := (0 : ℝ)) (m := 1) le_rfl
        (locallyIntegrableOn_const (c := (1 : ℂ)))
    refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun K hK hcomp ↦ ?_
    exact (h.integrableOn_compact_subset (hK.trans Ioi_subset_Ici_self) hcomp).indicator measurableSet_Ioi
  have htop : A =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) :=
    isBigO_of_le' (c := (q : ℝ)) atTop (by simpa using hA)
  have hbot (r : ℝ) : A =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-r)) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    simp [A, show t ∉ Ioi (1 : ℝ) from not_lt.mpr (show t < 1 from ht).le]
  let G (z : ℂ) := z * mellin A (-z)
  have hD : DifferentiableOn ℂ G {z | 0 < z.re} := by
    intro z hz
    have hdz : DifferentiableAt ℂ (mellin A) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow hli htop
        (by simpa using hz) (hbot (-z.re - 1)) (by simp)
    exact (differentiableAt_id.mul (hdz.comp z differentiableAt_id.neg)).differentiableWithinAt
  have hG (z : ℂ) : G z = z * ∫ t in Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(z + 1)) := by
    unfold G mellin
    congr 1
    have he : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • A t) =
        (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ S t * (t : ℂ) ^ (-(z + 1))) := by
      classical
      funext t
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · simp [A, ht, smul_eq_mul, mul_comm, show -z - 1 = -(z + 1) by ring]
      · simp [A, ht]
    rw [he, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr]
    exact Ioi_subset_Ioi (by norm_num)
  have hEq : EqOn (LFunction χ) G {z | 0 < z.re} := by
    have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
    have hc : Convex ℝ {z : ℂ | 0 < z.re} := by
      exact (convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap
    refine (differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
      |>.eqOn_of_preconnected_of_eventuallyEq (hD.analyticOnNhd ho) hc.isPreconnected
        (z₀ := 2) (by norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 1 < (2 : ℂ).re by norm_num)]
      with z hz
    rw [LFunction_eq_LSeries χ hz, hG]
    exact LSeries_eq_mul_integral _ (r := 0) le_rfl (zero_lt_one.trans hz)
      (LSeriesSummable_of_one_lt_re χ hz)
      (isBigO_of_le' (c := (q : ℝ)) atTop (by simpa using fun n ↦ norm_char_partialSum χ hχ n))
  rw [hEq hs, hG, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : -s.re - 1 < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), (q : ℝ) * t ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le
      · exact (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re, add_re, one_re]
        rw [show -(s.re + 1) = -s.re - 1 by ring]
        exact mul_le_mul_of_nonneg_right (hS t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow]
      rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
      simp [div_eq_mul_inv]

end Bounds

private theorem completed_eq_mul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {s : ℂ} (hs : 0 < s.re) :
    completedLFunction χ s = LFunction χ s * gammaFactor χ s := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hg : gammaFactor χ s ≠ 0 := by
    classical
    unfold gammaFactor
    split
    · exact Gammaℝ_ne_zero_of_re_pos hs
    · apply Gammaℝ_ne_zero_of_re_pos
      simp only [add_re, one_re]
      linarith
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl hs0), div_mul_cancel₀ _ hg]

private theorem norm_LSeries_bound {s : ℂ} (hs : 1 < s.re) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖LSeries f s‖ ≤ max 1 (∑' n, ‖LSeries.term (1 : ℕ → ℂ) s n‖) := by
  have hg := (LSeriesSummable_one_iff.mpr hs).norm
  have hterm (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term (1 : ℕ → ℂ) s n‖ :=
    LSeries.norm_term_le s (by simpa using hf n)
  have hsum : Summable (fun n ↦ ‖LSeries.term f s n‖) :=
    hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hterm hg).trans (le_max_right _ _))

private theorem completed_log_bounded {s : ℂ} (hs : 1 < s.re) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      |Real.log ‖completedLFunction χ s‖| ≤ C := by
  let A := max 1 (∑' n, ‖LSeries.term (1 : ℕ → ℂ) s n‖)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Real.log A + max |Real.log ‖Gammaℝ s‖| |Real.log ‖Gammaℝ (s + 1)‖|, ?_⟩
  intro q _ χ
  have h₁ : ‖LFunction χ s‖ ≤ A := by
    rw [LFunction_eq_LSeries χ hs]
    exact norm_LSeries_bound hs _ (fun n ↦ χ.norm_le_one n)
  have hμ : ‖LSeries ((fun n : ℕ ↦ χ (n : ZMod q)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ ≤ A := by
    apply norm_LSeries_bound hs
    intro n
    rw [Pi.mul_apply, norm_mul]
    have hb : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) hb
  have hprod : LFunction χ s * LSeries ((fun n : ℕ ↦ χ (n : ZMod q)) * (fun n : ℕ ↦ (μ n : ℂ))) s = 1 := by
    rw [LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hn : 0 < ‖LFunction χ s‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hprod)
  have hlo : A⁻¹ ≤ ‖LFunction χ s‖ := by
    apply (inv_le_iff_one_le_mul₀ hA).mpr
    have hh := congrArg norm hprod
    rw [norm_mul, norm_one] at hh
    rw [← hh]
    exact mul_le_mul_of_nonneg_left hμ hn.le
  have hlog : |Real.log ‖LFunction χ s‖| ≤ Real.log A := by
    rw [abs_le]
    have hlow := Real.log_le_log (inv_pos.mpr hA) hlo
    rw [Real.log_inv] at hlow
    exact ⟨hlow, Real.log_le_log hn h₁⟩
  rw [completed_eq_mul (zero_lt_one.trans hs), norm_mul, Real.log_mul hn.ne']
  · refine (abs_add_le _ _).trans (add_le_add hlog ?_)
    classical
    unfold gammaFactor
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  · apply norm_ne_zero_iff.mpr
    classical
    unfold gammaFactor
    split
    · exact Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
    · apply Gammaℝ_ne_zero_of_re_pos
      simp only [add_re, one_re]
      linarith

private theorem gamma_bound (R : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ R →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ‖gammaFactor χ s‖ ≤ D := by
  let K := closedBall (0 : ℂ) R ∩ {s : ℂ | (1 / 2 : ℝ) ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_re)
  have hg (s : ℂ) (hs : 0 < s.re) : ContinuousAt Gammaℝ s := by
    have he : (fun z : ℂ ↦ ((Gammaℝ z)⁻¹)⁻¹) = Gammaℝ := by
      funext z
      exact inv_inv _
    rw [← he]
    exact (differentiable_Gammaℝ_inv.continuous.continuousAt (x := s)).inv₀
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := Gammaℝ) (fun s hs ↦ (hg s (lt_of_lt_of_le (by norm_num) hs.2)).continuousWithinAt)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun s ↦ Gammaℝ (s + 1)) (fun s hs ↦ by
      have hs' : (1 / 2 : ℝ) ≤ s.re := hs.2
      have hpos : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
      have hcs : ContinuousAt (fun z : ℂ ↦ z + 1) s :=
        (continuous_id.add continuous_const).continuousAt
      exact ((hg (s + 1) hpos).comp_of_eq hcs rfl).continuousWithinAt)
  refine ⟨max 1 (max A B), le_max_left _ _, fun s hs hn q χ ↦ ?_⟩
  have hsK : s ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn, hs⟩
  classical
  unfold gammaFactor
  split
  · exact (hA s hsK).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB s hsK).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem norm_rootNumber_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖rootNumber χ‖ ≤ (q : ℝ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hGauss : ‖gaussSum χ ZMod.stdAddChar‖ ≤ (q : ℝ) := by
    unfold gaussSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
        exact χ.norm_le_one a
      _ = _ := by simp [ZMod.card]
  classical
  rw [rootNumber, norm_div, norm_div, norm_pow, norm_I, one_pow, div_one,
    ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq]
  have he : ((1 / 2 : ℂ).re) = 1 / 2 := by norm_num
  rw [he]
  refine (div_le_iff₀ (Real.rpow_pos_of_pos hq _)).mpr
    (hGauss.trans (le_mul_of_one_le_right hq.le ?_))
  exact Real.one_le_rpow (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))) (by norm_num)

private theorem completed_ne_zero_of_L_ne_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} {s : ℂ} (hs : LFunction χ s ≠ 0) :
    completedLFunction χ s ≠ 0 := by
  intro hz
  exact hs (by rw [LFunction_eq_completed_div_gammaFactor χ s (.inr (by omega)), hz, zero_div])

private theorem completed_reflect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : IsPrimitive χ) (z : ℂ) :
    completedLFunction χ z =
      (q : ℂ) ^ ((1 : ℂ) / 2 - z) * rootNumber χ * completedLFunction χ⁻¹ (1 - z) := by
  have he : 1 - z - 1 / 2 = 1 / 2 - z := by ring
  simpa only [sub_sub_cancel, he] using hχ.completedLFunction_one_sub (1 - z)

private theorem rootNumber_ne_zero' {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : IsPrimitive χ) (hχ : χ ≠ 1) :
    rootNumber χ ≠ 0 := by
  intro hz
  have hn := completed_ne_zero_of_L_ne_zero hq
    (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (s := 2) (by norm_num))
  exact hn (by rw [completed_reflect hp, hz, mul_zero, zero_mul])

private theorem completed_right_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re)
    {R D : ℝ} (hR : ‖s‖ ≤ R) (hD : ‖gammaFactor χ s‖ ≤ D) :
    ‖completedLFunction χ s‖ ≤ (2 * R * D) * q := by
  have hpos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hquot : (q : ℝ) / s.re ≤ 2 * q := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hs)]
  rw [completed_eq_mul hpos, norm_mul]
  calc
    _ ≤ (‖s‖ * ((q : ℝ) / s.re)) * ‖gammaFactor χ s‖ :=
      mul_le_mul_of_nonneg_right (norm_LFunction_re_pos χ hχ hpos) (norm_nonneg _)
    _ ≤ (R * (2 * q)) * D :=
      mul_le_mul (mul_le_mul hR hquot (div_nonneg hq hpos.le) ((norm_nonneg _).trans hR))
        hD (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hR) (by positivity))
    _ = _ := by ring

private theorem tendsto_div_of_abs_le {v T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hp : ∀ n, 0 < T n) (C : ℝ) (hC : ∀ n, |v n| ≤ C) :
    Tendsto (fun n ↦ v n / T n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n ↦ C * (T n)⁻¹)
  · intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp n), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hC n) (hp n).le
  · simpa only [Pi.inv_apply, mul_zero] using hT.inv_tendsto_atTop.const_mul C

private theorem primitive_character_of_prime {q : ℕ} [NeZero q] (hp : q.Prime) (hq : 2 < q) :
    ∃ χ : DirichletCharacter ℂ q, IsPrimitive χ ∧ χ ≠ 1 := by
  letI : Fact (2 < q) := ⟨hq⟩
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (ZMod.neg_one_ne_one (n := q))
  have hn : χ ≠ 1 := by
    intro he
    apply hχ
    rw [he]
    exact MulChar.one_apply (isUnit_one.neg)
  refine ⟨χ, ?_, hn⟩
  rcases (Nat.dvd_prime hp).mp χ.conductor_dvd_level with he | he
  · exact (hn ((eq_one_iff_conductor_eq_one (χ := χ)).mpr he)).elim
  · exact he

private theorem zeros_in_horizontal_strips (a b : ℝ) (ha : 1 < a) (hab : a < b)
    (Q : ℕ) :
    ∃ (q : ℕ) (hq : max 2 Q < q) (χ : DirichletCharacter ℂ q) (s : ℂ),
      IsPrimitive χ ∧ 0 < s.re ∧ s.re < 1 ∧ a < s.im ∧ s.im < b ∧
        @LFunction q ⟨by omega⟩ χ s = 0 := by
  classical
  by_contra hno
  let U : Set ℂ := {z | -3 < z.re} ∩ {z | z.re < 4} ∩
    ({z | a < z.im} ∩ {z | z.im < b})
  let V := U ∩ {z : ℂ | 1 < z.re}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hcv : Convex ℝ U :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_re_lt 4)).inter
      ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b))
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_re)
  have hvc : Convex ℝ V := hcv.inter (convex_halfSpace_re_gt 1)
  let t := (a + b) / 2
  have ht : a < t ∧ t < b := by dsimp [t]; constructor <;> linarith
  let z₀ : ℂ := ⟨2, t⟩
  let z₁ : ℂ := ⟨-1, t⟩
  let z₂ : ℂ := ⟨-2, t⟩
  have hz₀ : z₀ ∈ V := ⟨⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, ht⟩, by norm_num [z₀]⟩
  have hz₁ : z₁ ∈ U := ⟨⟨by norm_num [z₁], by norm_num [z₁]⟩, ht⟩
  have hz₂ : z₂ ∈ U := ⟨⟨by norm_num [z₂], by norm_num [z₂]⟩, ht⟩
  let R := b + 6
  obtain ⟨D, hD, hgam⟩ := gamma_bound R
  let E := 2 * R * D
  obtain ⟨N, hN⟩ := exists_nat_gt E
  have hchars (n : ℕ) :
      ∃ q, max (max 2 Q) (max N n) < q ∧ ∃ χ : DirichletCharacter ℂ q, IsPrimitive χ ∧ χ ≠ 1 := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max (max 2 Q) (max N n) + 1)
    have htq : 2 < q := by omega
    letI : NeZero q := ⟨by omega⟩
    exact ⟨q, by omega, primitive_character_of_prime hp htq⟩
  choose q hq χ hcprim hχ using hchars
  letI (n : ℕ) : NeZero (q n) := ⟨by have := hq n; omega⟩
  have hq1 (n : ℕ) : 1 < q n := by have := hq n; omega
  have hqr (n : ℕ) : (1 : ℝ) < q n := by exact_mod_cast hq1 n
  have hE (n : ℕ) : E ≤ q n := hN.le.trans (by
    exact_mod_cast (show N ≤ q n by have := hq n; omega))
  let F (n : ℕ) := completedLFunction (χ n)
  have hright (n : ℕ) (s : ℂ) (hs : 1 ≤ s.re) : F n s ≠ 0 :=
    completed_ne_zero_of_L_ne_zero (hq1 n)
      ((χ n).LFunction_ne_zero_of_one_le_re (.inl (hχ n)) hs)
  have hInv (n : ℕ) : (χ n)⁻¹ ≠ 1 := inv_ne_one.mpr (hχ n)
  have hroot (n : ℕ) : rootNumber (χ n) ≠ 0 := rootNumber_ne_zero' (hq1 n) (hcprim n) (hχ n)
  have hnonzero (n : ℕ) (s : ℂ) (hs : s ∈ U) : F n s ≠ 0 := by
    by_cases hr : 1 ≤ s.re
    · exact hright n s hr
    by_cases hl : 0 < s.re
    · apply completed_ne_zero_of_L_ne_zero (hq1 n)
      intro hz
      apply hno
      exact ⟨q n, by have := hq n; omega, χ n, s, hcprim n, hl, lt_of_not_ge hr, hs.2.1, hs.2.2, hz⟩
    · change completedLFunction (χ n) s ≠ 0
      rw [completed_reflect (hcprim n)]
      have hbase : (q n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (q n))
      exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hbase)) (hroot n)) (by
        apply completed_ne_zero_of_L_ne_zero (hq1 n)
        apply LFunction_ne_zero_of_one_le_re ((χ n)⁻¹) (.inl (hInv n))
        simp only [sub_re, one_re]
        linarith)
  have hpoly (n : ℕ) (s : ℂ) (hs : s ∈ U) : ‖F n s‖ ≤ (q n : ℝ) ^ 7 := by
    have hsre₁ : -3 < s.re := hs.1.1
    have hsre₂ : s.re < 4 := hs.1.2
    have hsim₁ : a < s.im := hs.2.1
    have hsim₂ : s.im < b := hs.2.2
    have hn₀ : ‖s‖ ≤ b + 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [abs_of_pos (by linarith : 0 < s.im)]
      have hh : |s.re| ≤ 4 := abs_le.mpr ⟨by linarith, hsre₂.le⟩
      linarith
    have hn₁ : ‖1 - s‖ ≤ R := by
      exact (norm_sub_le _ _).trans (by rw [norm_one]; dsimp [R]; linarith)
    have hnr : ‖s‖ ≤ R := by dsimp [R]; linarith
    have hqnon : (0 : ℝ) ≤ q n := Nat.cast_nonneg _
    by_cases hhalf : (1 / 2 : ℝ) ≤ s.re
    · calc
        ‖F n s‖ ≤ E * (q n : ℝ) :=
          completed_right_bound (hχ n) hhalf hnr (hgam s hhalf hnr _ _)
        _ ≤ (q n : ℝ) ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hE n) hqnon
        _ ≤ _ := pow_le_pow_right₀ (hqr n).le (by norm_num)
    · have hhalf' : (1 / 2 : ℝ) ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
      have hterm := completed_right_bound (hInv n) hhalf' hn₁ (hgam (1 - s) hhalf' hn₁ _ _)
      have hpow : ‖(q n : ℂ) ^ (1 / 2 - s)‖ ≤ (q n : ℝ) ^ 4 := by
        rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (hqr n))]
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (hqr n).le
        simp only [sub_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num, Nat.cast_ofNat]
        linarith
      change ‖completedLFunction (χ n) s‖ ≤ _
      rw [completed_reflect (hcprim n), norm_mul, norm_mul]
      calc
        _ ≤ ((q n : ℝ) ^ 4 * q n) * (E * q n) :=
          mul_le_mul (mul_le_mul hpow (norm_rootNumber_le _) (norm_nonneg _) (by positivity))
            hterm (norm_nonneg _) (by positivity)
        _ ≤ ((q n : ℝ) ^ 4 * q n) * ((q n : ℝ) * q n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hE n) hqnon) (by positivity)
        _ = _ := by ring
  let T (n : ℕ) := Real.log (q n : ℝ)
  have hT (n : ℕ) : 0 < T n := Real.log_pos (hqr n)
  have hTtop : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    apply tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast (show n ≤ q n by have := hq n; omega)
  have hlog (n : ℕ) (s : ℂ) (hs : s ∈ U) : Real.log ‖F n s‖ ≤ 7 * T n := by
    have hh := Real.log_le_log (norm_pos_iff.mpr (hnonzero n s hs)) (hpoly n s hs)
    rwa [Real.log_pow, Nat.cast_ofNat] at hh
  have hfix (s : ℂ) (hs : 1 < s.re) (ψ : ∀ n, DirichletCharacter ℂ (q n)) :
      Tendsto (fun n ↦ Real.log ‖completedLFunction (ψ n) s‖ / T n) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := completed_log_bounded hs
    exact tendsto_div_of_abs_le hTtop hT C (fun n ↦ hC _ (ψ n))
  have hUlim := tendsto_normalized_log_on hU hcv hV hvc inter_subset_left ⟨z₀, hz₀⟩
    (fun n ↦ (differentiable_completedLFunction (hχ n)).differentiableOn)
    hnonzero hT 7 hlog (fun s hs ↦ hfix s hs.2 χ)
  have hleft₁ := hUlim z₁ hz₁
  have hleft₂ := hUlim z₂ hz₂
  have href₁ : 1 < (1 - z₁).re := by norm_num [z₁]
  have href₂ : 1 < (1 - z₂).re := by norm_num [z₂]
  have hrefLim₁ := (hfix (1 - z₁) href₁ (fun n ↦ (χ n)⁻¹)).mono_left Nat.hyperfilter_le_atTop
  have hrefLim₂ := (hfix (1 - z₂) href₂ (fun n ↦ (χ n)⁻¹)).mono_left Nat.hyperfilter_le_atTop
  have hform (n : ℕ) {z : ℂ} (hz : 1 < (1 - z).re) :
      Real.log ‖F n z‖ =
        (1 / 2 - z.re) * T n + Real.log ‖rootNumber (χ n)‖ +
          Real.log ‖completedLFunction (χ n)⁻¹ (1 - z)‖ := by
    have hrnz := norm_ne_zero_iff.mpr (hroot n)
    have hsnz := norm_ne_zero_iff.mpr (completed_ne_zero_of_L_ne_zero (hq1 n)
      (LFunction_ne_zero_of_one_le_re ((χ n)⁻¹) (.inl (hInv n)) hz.le))
    change Real.log ‖completedLFunction (χ n) z‖ = _
    rw [completed_reflect (hcprim n), norm_mul, norm_mul, ← ofReal_natCast,
      norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (hqr n)),
      Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos (zero_lt_one.trans (hqr n)) _).ne' hrnz) hsnz,
      Real.log_mul (Real.rpow_pos_of_pos (zero_lt_one.trans (hqr n)) _).ne' hrnz,
      Real.log_rpow (zero_lt_one.trans (hqr n)), sub_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  -- Subtracting the two functional equations in logarithmic form cancels the root number.
  have hid (n : ℕ) :
      (Real.log ‖F n z₂‖ / T n - Real.log ‖F n z₁‖ / T n) -
        (Real.log ‖completedLFunction (χ n)⁻¹ (1 - z₂)‖ / T n -
          Real.log ‖completedLFunction (χ n)⁻¹ (1 - z₁)‖ / T n) = 1 := by
    rw [hform n href₁, hform n href₂]
    dsimp [z₁, z₂]
    field_simp [(hT n).ne'] <;> ring
  have hl := (hleft₂.sub hleft₁).sub (hrefLim₂.sub hrefLim₁)
  have hl' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) (hyperfilter ℕ).toFilter (𝓝 0) := by
    simpa only [sub_zero] using (Tendsto.congr (f₂ := fun _ : ℕ ↦ (1 : ℝ)) hid hl)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl')

private theorem mem_cyclotomicZeros_of_LFunction_zero (q : ℕ+) [NeZero (q : ℕ)]
    (χ : DirichletCharacter ℂ (q : ℕ)) {s : ℂ} (h₀ : 0 < s.re)
    (h₁ : s.re < 1) (h : LFunction χ s = 0) :
    s ∈ OMA.S_mo_135350.cyclotomicZeros := by
  classical
  refine ⟨h₀, h₁, q, ?_⟩
  have hs : s ≠ 1 := by
    intro he
    subst s
    simp at h₁
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have he := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (.inr hs)
  rw [changeLevel_primitiveCharacter, h] at he
  have hp (p : ℕ) (hp : p ∈ (q : ℕ).primeFactors) : 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s) ≠ 0 := by
    have hp' : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
    have hn : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp') (by linarith)
    intro hz
    have hm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans_lt hn
    rw [← (sub_eq_zero.mp hz), norm_one] at hm
    exact (lt_irrefl _ hm)
  have hprim : LFunction χ.primitiveCharacter s = 0 := by
    exact (mul_eq_zero.mp he.symm).resolve_right (Finset.prod_ne_zero_iff.mpr hp)
  unfold OMA.S_mo_135350.cyclotomicZeta
  exact Finset.prod_eq_zero (Finset.mem_univ χ) hprim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135350.main) := by
  intro h
  change IsClosed OMA.S_mo_135350.cyclotomicZeros ∧
    DiscreteTopology OMA.S_mo_135350.cyclotomicZeros at h
  let K := Metric.closedBall (0 : ℂ) 4
  have hf : (K ∩ OMA.S_mo_135350.cyclotomicZeros).Finite :=
    ((isCompact_closedBall _ _).inter_right h.1).finite
      ((isDiscrete_iff_discreteTopology.mpr h.2).mono inter_subset_right)
  let T := Complex.im '' (K ∩ OMA.S_mo_135350.cyclotomicZeros)
  have hT : T.Finite := hf.image _
  obtain ⟨x, hx, hxT⟩ : ∃ x ∈ Ioo (1 : ℝ) 2, x ∉ T := by
    by_contra! he
    exact (Set.Ioo_infinite (by norm_num : (1 : ℝ) < 2)) (hT.subset he)
  have ho : IsOpen (Ioo (1 : ℝ) 2 ∩ Tᶜ) := isOpen_Ioo.inter hT.isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x ⟨hx, hxT⟩
  let a := x - r / 2
  let b := x + r / 2
  have hsub : Icc a b ⊆ Metric.ball x r := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change a ≤ t ∧ t ≤ b at ht
    dsimp [a, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hab : a < b := by dsimp [a, b]; linarith
  have ha : 1 < a := (hball (hsub ⟨le_rfl, hab.le⟩)).1.1
  obtain ⟨q, hq, χ, s, _, hs₀, hs₁, hsa, hsb, hz⟩ :=
    zeros_in_horizontal_strips a b ha hab 0
  have hsI := hball (hsub ⟨hsa.le, hsb.le⟩)
  let q' : ℕ+ := ⟨q, by omega⟩
  letI : NeZero (q' : ℕ) := ⟨by change q ≠ 0; omega⟩
  have hsK : s ∈ K := by
    change dist s 0 ≤ 4
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hs₀, abs_of_pos (zero_lt_one.trans hsI.1.1)]
    linarith [hsI.1.2]
  exact hsI.2 ⟨s, ⟨hsK, mem_cyclotomicZeros_of_LFunction_zero q' χ hs₀ hs₁ hz⟩, rfl⟩
