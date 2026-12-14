import OMAStatements.S_mo_221196
import Mathlib

-- Problem: mo-221196
-- Upstream: https://mathoverflow.net/questions/221196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_221196
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

lemma tail_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (α C : ℝ)
    (ha : 1 ≤ α) (ha' : α < 2) (_hC : 0 ≤ C)
    (hcf : ∀ u : ℝ, charFun μ u = Complex.exp (Complex.ofReal (- |u| ^ α))) :
    μ (Set.Iio (-C)) ≠ 0 := by
  intro hz
  have hsym : μ.map (fun x : ℝ ↦ -1 * x) = μ := by
    have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -1 * x)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_map_mul, hcf, hcf]
    simp
  have hz' : μ (Set.Ioi C) = 0 := by
    rw [← hsym, Measure.map_apply (by fun_prop) measurableSet_Iio] at hz
    have he : (fun x : ℝ ↦ -1 * x) ⁻¹' Set.Iio (-C) = Set.Ioi C := by
      ext x
      simp
    rwa [he] at hz
  have habs : ∀ᵐ x ∂μ, |x| ≤ C := by
    have h1 : ∀ᵐ x ∂μ, -C ≤ x := by
      rw [ae_iff]
      simpa [not_le, Set.Iio, Set.Ioi] using hz
    have h2 : ∀ᵐ x ∂μ, x ≤ C := by
      rw [ae_iff]
      simpa [not_le, Set.Iio, Set.Ioi] using hz'
    filter_upwards [h1,h2] with x hx hx'
    exact abs_le.mpr ⟨hx,hx'⟩
  let u : ℝ := (1 / (C^2 + 1)) ^ (1 / (2-α))
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu1 : u ≤ 1 := Real.rpow_le_one (by positivity) (by
    apply div_le_one_of_le₀ <;> nlinarith [sq_nonneg C]) (by positivity)
  have hv : u ^ (2-α) = 1 / (C^2+1) := by
    dsimp [u]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (C^2+1))]
    have hr : 1 / (2-α) * (2-α) = 1 := by field_simp [ne_of_gt (sub_pos.mpr ha')]
    rw [hr, Real.rpow_one]
  have heq : u^2 = u^α * (1 / (C^2+1)) := by
    rw [← hv, ← Real.rpow_add hu, show α + (2-α) = 2 by ring]
    norm_num
  have hp : 0 < u^α := Real.rpow_pos_of_pos hu _
  have hp1 : u^α ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith)
  have hsmall : u^2 * C^2 < u^α := by
    rw [heq]
    have hc : 0 < C^2+1 := by positivity
    field_simp
    nlinarith
  have hi : Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * x * Complex.I)) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    rw [Complex.norm_exp]
    simp
  have hcos : (∫ x, Real.cos (u*x) ∂μ) = Real.exp (-(u^α)) := by
    have hc := congrArg Complex.re (hcf u)
    rw [charFun_apply_real] at hc
    change RCLike.re (∫ x, Complex.exp ((u : ℂ) * x * Complex.I) ∂μ) = _ at hc
    rw [← integral_re hi] at hc
    simpa [Complex.exp_re, abs_of_pos hu, RCLike.re_eq_complex_re] using hc
  have hlower : 1 - u^2*C^2/2 ≤ ∫ x, Real.cos (u*x) ∂μ := by
    have hh : Integrable (fun x : ℝ ↦ Real.cos (u*x)) μ := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards with x
      exact Real.abs_cos_le_one _
    have hconst : (∫ _ : ℝ, 1-u^2*C^2/2 ∂μ) = 1-u^2*C^2/2 := by simp
    rw [← hconst]
    apply integral_mono_ae (integrable_const _) hh
    filter_upwards [habs] with x hx
    have hx2 : x^2 ≤ C^2 := by
      have := abs_le.mp hx
      nlinarith [mul_nonneg (sub_nonneg.mpr this.2) (by linarith : 0 ≤ C+x)]
    have hh' := Real.one_sub_sq_div_two_le_cos (x := u*x)
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg u)]
  have hex : Real.exp (-(u^α)) ≤ 1 - u^α/2 := by
    rw [Real.exp_neg]
    have h := Real.add_one_le_exp (u^α)
    have hm := Real.exp_pos (u^α)
    rw [← one_div]
    apply (div_le_iff₀ hm).2
    have hh : 0 ≤ 1-u^α/2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h hh, mul_nonneg hp.le (sub_nonneg.mpr hp1)]
  linarith [hcos]

end OMA.Aux_mo_221196

namespace OMA.Aux_mo_221196
open OMA.S_mo_221196
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

lemma inc_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (ha : 1 ≤ α) {J : ℝ≥0 → Ω → ℝ} (hJ : IsSymmetricStableLevy P α J)
    {s t : ℝ≥0} (hst : s < t) :
    P.map (fun ω ↦ J t ω - J s ω) =
      (P.map (fun ω ↦ J 1 ω - J 0 ω)).map
        (fun x ↦ ((t : ℝ) - (s : ℝ)) ^ (1 / α) * x) := by
  have hm (v w : ℝ≥0) : Measurable (fun ω ↦ J v ω - J w ω) :=
    (hJ.measurable_at v).sub (hJ.measurable_at w)
  have : IsProbabilityMeasure (P.map (fun ω ↦ J t ω - J s ω)) :=
    Measure.isProbabilityMeasure_map (hm t s).aemeasurable
  have : IsProbabilityMeasure (P.map (fun ω ↦ J 1 ω - J 0 ω)) :=
    Measure.isProbabilityMeasure_map (hm 1 0).aemeasurable
  have : IsProbabilityMeasure ((P.map (fun ω ↦ J 1 ω - J 0 ω)).map
        (fun x ↦ ((t : ℝ) - (s : ℝ)) ^ (1 / α) * x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_map_mul, hJ.increment_charFun s t hst.le,
    hJ.increment_charFun 0 1 (by norm_num)]
  have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hst)
  have he : (1 / α) * α = 1 := by field_simp [show α ≠ 0 by linarith]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hd _),
    Real.mul_rpow (Real.rpow_nonneg hd.le _) (abs_nonneg _),
    ← Real.rpow_mul hd.le, he, Real.rpow_one]
  norm_num
  congr 1
  ring

lemma reverse_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ≥0 → Ω → ℝ} (hJ : HasIndepIncrements J P)
    (t : ℕ → ℝ≥0) (ht : Antitone t) :
    iIndepFun (fun n ω ↦ J (t n) ω - J (t (n+1)) ω) P := by
  refine iIndepFun_iff_finset.2 fun s ↦ ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · have := (hJ 0 (fun _ ↦ t 0) (fun _ ↦ by simp)).isProbabilityMeasure
    exact iIndepFun.of_subsingleton
  let N := s.max' hs + 1
  let r : Fin (N+1) → ℝ≥0 := fun i ↦ t (N - i.val)
  have hr : Monotone r := by
    intro i j hij
    exact ht (Nat.sub_le_sub_left hij N)
  let g : s → Fin N := fun x ↦ ⟨N - (x.val+1), by
    have hx := s.le_max' x.val x.property
    dsimp [N]
    omega⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hx := s.le_max' x.val x.property
    have hy := s.le_max' y.val y.property
    have he := congrArg Fin.val hxy
    change N - (x.val+1) = N - (y.val+1) at he
    dsimp [N] at he
    apply Subtype.ext
    omega
  convert (hJ N r hr).precomp hg using 1
  ext x ω
  have hx := s.le_max' x.val x.property
  change J (t x.val) ω - J (t (x.val+1)) ω =
    J (t (N - (N - (x.val+1)+1))) ω - J (t (N - (N - (x.val+1)))) ω
  have h1 : N - (N - (x.val+1)+1) = x.val := by dsimp [N]; omega
  have h2 : N - (N - (x.val+1)) = x.val+1 := by dsimp [N]; omega
  rw [h1,h2]

lemma exists_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {J : ℝ≥0 → Ω → ℝ} (hJ : IsSymmetricStableLevy P α J)
    (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ t : ℝ≥0, 0 < t ∧ t ≤ r/2 ∧ P {ω | (r : ℝ) ≤ |J t ω|} ≤ ε := by
  let q : ℕ → ℝ≥0 := fun n ↦ (1 : ℝ≥0) / ((n : ℝ≥0)+1)
  have hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hqa : ∀ᵐ ω ∂P, Tendsto (fun n ↦ J (q n) ω) atTop (𝓝 0) := by
    filter_upwards [hJ.starts_at_zero, hJ.ae_cadlag] with ω h0 hc
    have h := hc.1 0
    have hset : Set.Ici (0 : ℝ≥0) = Set.univ := by ext x; simp
    rw [hset, continuousWithinAt_univ] at h
    rw [← h0]
    exact h.tendsto.comp hq
  have hc := tendstoInMeasure_of_tendsto_ae (g := fun _ : Ω ↦ (0 : ℝ))
    (fun n ↦ (hJ.measurable_at (q n)).aestronglyMeasurable) hqa
  have hp := (tendstoInMeasure_iff_norm.mp hc) (r : ℝ) (by exact_mod_cast hr)
  have he : ∀ᶠ n in atTop, P {ω | (r : ℝ) ≤ |J (q n) ω|} < ε := by
    simpa [Real.norm_eq_abs] using hp.eventually_lt_const hε
  have hqr : ∀ᶠ n in atTop, q n < r/2 := hq.eventually_lt_const (by positivity)
  obtain ⟨n, hn, hn'⟩ := (hqr.and he).exists
  exact ⟨q n, by dsimp [q]; positivity, hn.le, hn'.le⟩

end OMA.Aux_mo_221196

open OMA.S_mo_221196 OMA.Aux_mo_221196
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_221196.main := by
  classical
  intro Ω m P hP b α ha ha' J hJ
  let C : ℝ := 2*(|b|+2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let μ := P.map (fun ω ↦ J 1 ω - J 0 ω)
  have hm (s t : ℝ≥0) : Measurable (fun ω ↦ J t ω - J s ω) :=
    (hJ.measurable_at t).sub (hJ.measurable_at s)
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hm 0 1).aemeasurable
  have hcf (u : ℝ) : charFun μ u = Complex.exp (Complex.ofReal (-|u|^α)) := by
    dsimp [μ]
    rw [hJ.increment_charFun 0 1 (by norm_num)]
    norm_num
  have hmass := tail_pos μ α C ha ha' hC hcf
  let S := {r : ℝ≥0 // 0 < r}
  have hex (n : ℕ) (r : S) : ∃ t : S, t.val ≤ r.val/2 ∧
      P {ω | (r.val : ℝ) ≤ |J t.val ω|} ≤ (2⁻¹ : ℝ≥0∞)^n := by
    obtain ⟨t, ht, ht', hz⟩ := exists_small hJ r.val r.property
      ((2⁻¹ : ℝ≥0∞)^n) (pos_iff_ne_zero.mpr (ENNReal.pow_ne_zero (ne_of_gt (ENNReal.inv_pos.mpr (by norm_num))) n))
    exact ⟨⟨t,ht⟩, ht', hz⟩
  choose next hn1 hn2 using hex
  let T : ℕ → S := Nat.rec ⟨1, by norm_num⟩ (fun n r ↦ next n r)
  let t : ℕ → ℝ≥0 := fun n ↦ (T n).val
  have ht (n : ℕ) : 0 < t n := (T n).property
  have ht0 : t 0 = 1 := rfl
  have htstep (n : ℕ) : t (n+1) ≤ t n / 2 := hn1 n (T n)
  have htlt (n : ℕ) : t (n+1) < t n :=
    (htstep n).trans_lt (by
      apply (div_lt_iff₀ (by norm_num : (0:ℝ≥0)<2)).2
      simpa [mul_two] using lt_add_of_pos_right (t n) (ht n))
  have hant : Antitone t := antitone_nat_of_succ_le fun n ↦ (htlt n).le
  have ht1 (n : ℕ) : t n ≤ 1 := by simpa [ht0] using hant (Nat.zero_le n)
  have htbound (n : ℕ) : t n ≤ (1/2 : ℝ≥0)^n := by
    induction n with
    | zero => simp [ht0]
    | succ n ih =>
      rw [pow_succ]
      apply (htstep n).trans
      rw [div_eq_mul_inv, one_div]
      gcongr
      simpa only [one_div] using ih
  have hlim : Tendsto (fun n ↦ (t n : ℝ≥0∞)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ≥0∞)) (by norm_num))
    · intro n
      exact bot_le
    · intro n
      change (t n : ℝ≥0∞) ≤ (1/2 : ℝ≥0∞)^n
      rw [← ENNReal.coe_one, ← ENNReal.coe_two, ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.mpr (htbound n)
  let D (n : ℕ) (ω : Ω) := J (t n) ω - J (t (n+1)) ω
  let d (n : ℕ) : ℝ := (t n : ℝ) - (t (n+1) : ℝ)
  let k (n : ℕ) := (d n) ^ (1/α)
  have hd (n : ℕ) : 0 < d n := sub_pos.mpr (by exact_mod_cast htlt n)
  have hk (n : ℕ) : 0 < k n := Real.rpow_pos_of_pos (hd n) _
  have hdk (n : ℕ) : (t n : ℝ)/2 ≤ k n := by
    have hn : (t (n+1) : ℝ) ≤ (t n : ℝ)/2 := by exact_mod_cast htstep n
    have hle : d n ≤ 1 := by
      have h := ht1 n
      dsimp [d]
      exact sub_le_self _ (by positivity) |>.trans (by exact_mod_cast h)
    have hr : d n ≤ k n := by
      dsimp [k]
      nth_rw 1 [← Real.rpow_one (d n)]
      apply Real.rpow_le_rpow_of_exponent_ge (hd n) hle
      exact (div_le_iff₀ (by linarith : 0 < α)).2 (by linarith)
    exact le_trans (by dsimp [d]; linarith) hr
  let A (n : ℕ) : Set Ω := D n ⁻¹' Set.Iio (-C*k n)
  let B (n : ℕ) : Set Ω := {ω | (t n : ℝ) ≤ |J (t (n+1)) ω|}
  have hAmeas (n : ℕ) : MeasurableSet (A n) := (hm _ _) measurableSet_Iio
  have hAind : iIndepSet A P := by
    rw [iIndepSet_iff_meas_biInter hAmeas]
    intro s
    exact (reverse_indep hJ.independent_increments t hant).measure_inter_preimage_eq_mul s
      (fun i _ ↦ measurableSet_Iio)
  have hAlaw (n : ℕ) : P (A n) = μ (Set.Iio (-C)) := by
    have h := inc_law P ha hJ (htlt n)
    change P.map (D n) = μ.map (fun x ↦ k n * x) at h
    calc
      P (A n) = (P.map (D n)) (Set.Iio (-C*k n)) := by
        rw [Measure.map_apply (hm _ _) measurableSet_Iio]
      _ = μ (Set.Iio (-C)) := by
        rw [h, Measure.map_apply (by fun_prop) measurableSet_Iio]
        congr 1
        ext x
        change k n * x < -C*k n ↔ x < -C
        rw [mul_comm (k n) x, mul_lt_mul_iff_of_pos_right (hk n)]
  have hAsum : (∑' n, P (A n)) = ∞ := by
    simp_rw [hAlaw]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hmass
  have hAfreq : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∈ A n := by
    have h := measure_limsup_eq_one hAmeas hAind hAsum
    have hmeas : MeasurableSet (limsup A atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iUnion (fun j ↦
        MeasurableSet.iUnion (fun _ ↦ hAmeas j)))
    have hmem : ∀ᵐ ω ∂P, ω ∈ limsup A atTop := by
      rw [ae_iff, show {ω | ω ∉ limsup A atTop} = (limsup A atTop)ᶜ by rfl,
        measure_compl hmeas (measure_ne_top _ _), h, measure_univ]
      simp
    exact hmem.mono fun ω hω ↦ mem_limsup_iff_frequently_mem.mp hω
  have hBbound (n : ℕ) : P (B n) ≤ (2⁻¹ : ℝ≥0∞)^n := hn2 n (T n)
  have hBsum : (∑' n, P (B n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by norm_num)
    rw [← ENNReal.tsum_geometric_two]
    exact ENNReal.tsum_le_tsum hBbound
  filter_upwards [hAfreq, ae_eventually_notMem hBsum] with ω hw hw'
  have hneg : ∃ᶠ n in atTop, b * (t n : ℝ) + J (t n) ω < 0 := by
    apply (hw.and_eventually hw').mono
    intro n hn
    have h1 : D n ω < -C*k n := hn.1
    have h2 : |J (t (n+1)) ω| < (t n : ℝ) := lt_of_not_ge hn.2
    have h3 := le_abs_self (J (t (n+1)) ω)
    have h4 := le_abs_self b
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (t n : ℝ) by positivity)
    have h6 := mul_le_mul_of_nonneg_left (hdk n) hC
    have h7 : 0 < (t n : ℝ) := by exact_mod_cast ht n
    dsimp [C] at h6
    dsimp [D] at h1
    nlinarith
  apply bot_unique
  apply ge_of_tendsto_of_frequently hlim
  exact hneg.mono fun n hn ↦ sInf_le ⟨t n, ⟨ht n, hn⟩, rfl⟩
