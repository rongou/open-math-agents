import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Ultra-compact proof of Robin's upper tail bound for Chebyshev's theta function under RH.
-/

namespace OMA_RobinH2

open Real MeasureTheory Filter Topology Set Metric
open Complex hiding log exp arctan log_exp exp_add exp_neg sqrt
open scoped BigOperators ComplexConjugate

noncomputable section
open ArithmeticFunction hiding log
abbrev ord (f : ℂ → ℂ) := analyticOrderNatAt f
abbrev γ := Real.eulerMascheroniConstant
abbrev vM := vonMangoldt
abbrev eof := @Eventually.of_forall
abbrev ncn := @Nat.cast_nonneg
abbrev mll := @mul_le_mul_of_nonneg_left
abbrev mlr := @mul_le_mul_of_nonneg_right
abbrev ca := @congrArg
abbrev da_id := @differentiableAt_id
abbrev da_c := @differentiableAt_const
lemma nr_eq (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
abbrev DOn (f : ℂ → ℂ) := DifferentiableOn ℂ f
abbrev DAt (f : ℂ → ℂ) := DifferentiableAt ℂ f
abbrev AOn (f : ℂ → ℂ) := AnalyticOnNhd ℂ f
abbrev cac := @continuousAt_const
abbrev tcn := @tendsto_const_nhds
abbrev msIoi {a : ℝ} := measurableSet_Ioi (a := a)
abbrev ornz := @ofReal_ne_zero
abbrev mnz := @mul_ne_zero
abbrev snz := @sub_ne_zero
abbrev nnn := @norm_nonneg
abbrev cofR := @Complex.continuous_ofReal
abbrev ncp := @Complex.norm_cpow_eq_rpow_re_of_pos
abbrev nal := @norm_add_le
abbrev nsl := @norm_sub_le
abbrev sez := @sub_eq_zero
abbrev mnn := @mul_nonneg
abbrev dlo := @div_le_one_of_le₀
abbrev nilin := @MeasureTheory.norm_integral_le_integral_norm
abbrev cbscb := @Metric.closedBall_subset_closedBall
abbrev fsc := @Finset.sum_congr
abbrev fms := @Finset.mul_sum
abbrev fsa := @Finset.sum_add_distrib
abbrev fss := @Finset.sum_sub_distrib
abbrev fsl := @Finset.sum_le_sum
abbrev fsn := @Finset.sum_neg_distrib
abbrev fsd := @Finset.sum_div
abbrev fs0 := @Finset.sum_eq_zero
abbrev fmr := @Finset.mem_range
abbrev fr := @Finset.range
abbrev lIcc {α : Type*} [Preorder α] {a b : α} (h : a ≤ b) := left_mem_Icc.mpr h
abbrev rIcc {α : Type*} [Preorder α] {a b : α} (h : a ≤ b) := right_mem_Icc.mpr h
abbrev coc := @continuousOn_const
abbrev cc := @continuous_const
abbrev dwac := @differentiableWithinAt_const
abbrev dwai := @differentiableWithinAt_id
abbrev iiftc := @intervalIntegral.integral_eq_sub_of_hasDerivAt
abbrev iicg := @intervalIntegral.integral_congr
abbrev niloc := @intervalIntegral.norm_integral_le_of_norm_le_const
abbrev iiadd := @intervalIntegral.integral_add
abbrev iifs := @intervalIntegral.integral_finsetSum
abbrev iicm := @intervalIntegral.integral_const_mul
abbrev iiaa := @intervalIntegral.integral_add_adjacent_intervals
abbrev icm := @MeasureTheory.integral_const_mul
abbrev tnu := @tendsto_nhds_unique
abbrev mtat := @Metric.tendsto_atTop
abbrev cnon := @Complex.norm_ofNat
abbrev cnnc := @Complex.norm_natCast
abbrev daG := @Complex.differentiableAt_Gamma
abbrev ncnr (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
abbrev den := @dist_eq_norm
abbrev lda := @logDeriv_apply
abbrev aop := @abs_of_pos
abbrev aon := @abs_of_nonneg
abbrev dldl := @div_le_div_of_nonneg_left
abbrev iorp := @integrableOn_Ioi_rpow_of_lt
abbrev tznt := @tendsto_zero_iff_norm_tendsto_zero
abbrev nm := @norm_mul
abbrev nd := @norm_div
abbrev aeri := @ae_restrict_iff'
abbrev sicf := @setIntegral_congr_fun
abbrev ozm {x : ℝ} (h : x ≠ 0) : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
abbrev lll := @log_le_log
abbrev nlri := @norm_le_abs_re_add_abs_im
abbrev ailn := @abs_im_le_norm
abbrev vmn := @vonMangoldt_nonneg
abbrev egat := @eventually_gt_atTop
abbrev iifdt := @integral_Ioi_of_hasDerivAt_of_tendsto'
abbrev znz1 := @riemannZeta_ne_zero_of_one_le_re
abbrev rlre := @rpow_le_rpow_of_exponent_le
abbrev hdid := @hasDerivAt_id
abbrev ncpm {n : ℕ} (h : 0 < n) : (0 : ℝ) < n := Nat.cast_pos.mpr h
abbrev lp := @log_pos
abbrev fsp := @Finset.prod_ne_zero_iff
abbrev fsrs := @Finset.sum_range_succ
abbrev sfmt := @Set.Finite.mem_toFinset
abbrev fmsu := @Function.mem_support
abbrev npnz := @Nat.pos_of_ne_zero
abbrev szm {α : Type*} [AddGroup α] {a b : α} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h
abbrev tnaa (c : ℝ) := tendsto_natCast_atTop_atTop.atTop_add (tcn (x := c))
lemma mcb {c z : ℂ} {r : ℝ} (h : z ∈ closedBall c r) : ‖z - c‖ ≤ r := by simpa [mem_closedBall, den] using h
lemma mb {c z : ℂ} {r : ℝ} (h : z ∈ ball c r) : ‖z - c‖ < r := by simpa [mem_ball, den] using h
abbrev odl := @one_div_le_one_div_of_le
abbrev fmi := @Finset.mem_insert_of_mem
abbrev fms0 := @Finset.mem_insert_self
abbrev rpn := @rpow_nonneg
abbrev sonl := @Summable.of_nonneg_of_le
abbrev cdz := @Complex.cpow_def_of_ne_zero
abbrev iiti := @intervalIntegral_tendsto_integral
abbrev dldr := @div_le_div_of_nonneg_right
abbrev nttn := @norm_tsum_le_tsum_norm
abbrev iiol := @intervalIntegral.integral_of_le
abbrev dfp := @DifferentiableAt.fun_finsetProd
abbrev arln := @abs_re_le_norm
abbrev demi := @div_eq_mul_inv
abbrev ldm := @logDeriv_mul
abbrev uiol := @uIcc_of_le
abbrev uIol := @uIoc_of_le
abbrev cocc := @Complex.continuousAt_ofReal_cpow_const
abbrev cal := @continuousAt_log
abbrev cre := @continuous_re
abbrev icoi := @integral_Ico_eq_integral_Ioc
abbrev cica := @continuous_iff_continuousAt
abbrev llso := @log_le_sub_one_of_pos
abbrev pnz := @pow_ne_zero
abbrev nn := @norm_neg
abbrev mc := @mul_comm
abbrev nc1 := @Nat.cast_one
abbrev nc0 := @Nat.cast_zero
abbrev nca := @Nat.cast_add
abbrev ncs := @Nat.cast_succ
abbrev oal := @ofReal_log
abbrev fslsn := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev ica := @integral_congr_ae
abbrev mlol := @mul_le_of_le_one_left
abbrev mlor := @mul_le_of_le_one_right
abbrev dld0 := @div_le_div₀
abbrev mlm := @mul_le_mul
abbrev ala := @add_le_add
abbrev sqz := @squeeze_zero'
abbrev bsb := @ball_subset_closedBall

/- Section 1: Entire Completed Zeta `Xi`, Abel Summation for `riemannZeta`, and `Re(s) ≥ 2` Bounds -/

def Xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma dXi : Differentiable ℂ Xi :=
  ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma aXi (U : Set ℂ) : AOn Xi U :=
  fun z _ => dXi.analyticAt z

lemma Xi1s (s : ℂ) : Xi (1 - s) = Xi s := by
  unfold Xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Xi0 : Xi 0 = 1 := by simp [Xi]

lemma Xi1 : Xi 1 = 1 := by simp [Xi]

lemma Xicz {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq s, Xi]; field_simp [hs0, szm hs1]; ring

lemma Xiz {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  rw [Xicz h0 hs1, riemannZeta_def_of_ne_zero h0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hre]

lemma Xine1 {s : ℂ} (hre : 1 ≤ s.re) : Xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [Xi]
  · rw [Xiz (by linarith) hs1]
    have h0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
    exact mnz (mnz (mnz h0 (szm hs1))
      (Gammaℝ_ne_zero_of_re_pos (by linarith))) (znz1 hre)

lemma Xine0 {s : ℂ} (hre : s.re ≤ 0) : Xi s ≠ 0 := by
  rw [← Xi1s]; exact Xine1 (by simp; linarith)

lemma Xiz0 (s : ℂ) :
    Xi s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    have h1 : 0 < s.re := by by_contra h; exact Xine0 (not_lt.mp h) h0
    have h3 : s.re < 1 := by by_contra h; exact Xine1 (not_lt.mp h) h0
    have h4 : s ≠ 1 := fun h => by rw [h, one_re] at h3; exact lt_irrefl 1 h3
    have h5 : s ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl 0 h1
    rw [Xiz h1 h4] at h0
    have h6 : s * (s - 1) * Gammaℝ s ≠ 0 :=
      mnz (mnz h5 (szm h4)) (Gammaℝ_ne_zero_of_re_pos h1)
    exact ⟨h1, h3, (mul_eq_zero.mp h0).resolve_left h6⟩
  · rintro ⟨h1, h3, hζ⟩
    rw [Xiz h1 (fun h => by rw [h, one_re] at h3; exact lt_irrefl 1 h3), hζ, mul_zero]

lemma aoXi (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro htop
  have h0 : EqOn Xi 0 univ :=
    (aXi univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact Xine1 (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (h0 (mem_univ 1))

lemma dGr {s : ℂ} (hs : 0 < s.re) : DAt Gammaℝ s := by
  have hG : DAt Complex.Gamma (s / 2) :=
    daG _ fun m hm => by
      have := ca re hm; simp at this; linarith [ncnr m]
  have h0 : DAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) s :=
    ((da_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast pi_ne_zero)))
  have h1 : DAt (fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) s :=
    h0.mul (hG.comp s (da_id.div_const 2))
  have v0 : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := funext Gammaℝ_def
  exact v0 ▸ h1

lemma hdcc {g : ℂ → ℂ} {d z₀ : ℂ} (h : HasDerivAt g d (conj z₀)) :
    HasDerivAt (fun z => conj (g (conj z))) (conj d) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have h0 : Tendsto (fun z : ℂ => conj z) (𝓝[≠] z₀) (𝓝[≠] (conj z₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz he => hz (by simpa using ca conj he)⟩
  refine (continuous_conj.continuousAt.tendsto.comp (h.comp h0)).congr fun z => ?_
  simp [slope_def_field]

lemma Xic (s : ℂ) : Xi (conj s) = conj (Xi s) := by
  let f : ℂ → ℂ := fun z => conj (Xi (conj z))
  have h0 : Differentiable ℂ f := fun z =>
    (hdcc (dXi (conj z)).hasDerivAt).differentiableAt
  have h1 : ∀ x : ℝ, 2 < x → f (x : ℂ) = Xi (x : ℂ) := fun x hx => by
    have hζ : riemannZeta (x : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [ofReal_div, ofReal_one, ofReal_cpow (ncn n), ofReal_natCast]
    have hΓ : Gammaℝ (x : ℂ) = ((π ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
      rw [Gammaℝ_def, ofReal_mul,
        show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
        show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; rfl,
        Gamma_ofReal, ofReal_cpow pi_pos.le]
    have h3 : Xi (x : ℂ) = (((x * (x - 1) * (π ^ (-x / 2) * Real.Gamma (x / 2)) *
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ)) := by
      rw [Xiz (by simp; linarith) (fun h => by have := ca re h; simp at this; linarith), hζ, hΓ]
      push_cast; ring
    dsimp only [f]; rw [conj_ofReal, h3, conj_ofReal]
  have h4 : ∃ᶠ z in 𝓝[≠] (3 : ℂ), f z = Xi z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((3 + δ : ℝ) : ℂ), ?_, h1 (3 + δ) (by linarith), ?_⟩
    · rw [mem_ball, den, show ((3 + δ : ℝ) : ℂ) - 3 = (δ : ℂ) by push_cast; ring,
        nr_eq, aop hδ]
      linarith [min_le_left (ε / 2) (1 / 2)]
    · intro h; have := ca re h; simp at this; linarith
  have h5 : EqOn f Xi univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ => h0.analyticAt z) (aXi univ) isPreconnected_univ (mem_univ 3) h4
  simpa [f] using ca conj (h5 (mem_univ s))

lemma ldXi1s (s : ℂ) : logDeriv Xi (1 - s) = -logDeriv Xi s := by
  have hd : HasDerivAt (fun z => Xi (1 - z)) (deriv Xi (1 - s) * (-1)) s :=
    (dXi (1 - s)).hasDerivAt.comp s (by simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub (hdid s))
  rw [show (fun z => Xi (1 - z)) = Xi from funext Xi1s] at hd
  rw [lda, lda, Xi1s, hd.deriv]; ring

lemma ldXic (s : ℂ) : logDeriv Xi (conj s) = conj (logDeriv Xi s) := by
  have hd := hdcc (dXi (conj s)).hasDerivAt
  rw [show (fun z => conj (Xi (conj z))) = Xi from funext fun z => by rw [Xic, Complex.conj_conj]] at hd
  rw [lda, lda, Xic, hd.deriv, map_div₀, Complex.conj_conj]

lemma ldXieq {s : ℂ} (hre : 0 < s.re) (h1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv Xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have h0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have h1' : s - 1 ≠ 0 := szm h1
  have h3 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have h4 : Xi =ᶠ[𝓝 s] fun z => z * (z - 1) * Gammaℝ z * riemannZeta z := by
    filter_upwards [(isOpen_lt cc cre).mem_nhds hre, isOpen_ne.mem_nhds h1] with z hz1 hz2
    exact Xiz hz1 hz2
  have h5 := dGr hre
  have v0 : DAt riemannZeta s := differentiableAt_riemannZeta h1
  have h6 : logDeriv (fun w : ℂ => w) s = 1 / s := by rw [lda, deriv_id'', one_div]
  have h7 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    rw [lda, deriv_sub_const, deriv_id'', one_div]
  rw [lda, h4.deriv_eq, h4.eq_of_nhds, ← lda,
    ldm (f := fun z : ℂ => z * (z - 1) * Gammaℝ z) (g := riemannZeta) s
      (mnz (mnz h0 h1') h3) hζ
      ((da_id.mul (da_id.sub_const 1)).mul h5) v0,
    ldm (f := fun z : ℂ => z * (z - 1)) (g := Gammaℝ) s
      (mnz h0 h1') h3 (da_id.mul (da_id.sub_const 1)) h5,
    ldm (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) s
      h0 h1' da_id (da_id.sub_const 1), h6, h7]

lemma ipRhp : IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let dN : ℂ → ℂ := fun w => ((exp w.re : ℝ) : ℂ) + (w.im : ℂ) * I
  have h0 : ∀ w, (dN w).re = exp w.re := fun w => by
    simp only [dN, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have h1 : ∀ w, (dN w).im = w.im := fun w => by simp [dN]
  have h3 : Function.Injective dN := fun w v h => Complex.ext
    (exp_injective (by have := ca re h; rwa [h0, h0] at this))
    (by have := ca im h; rwa [h1, h1] at this)
  have h4 : IsConnected (dN ⁻¹' {(1 : ℂ)})ᶜ :=
    ((Set.countable_singleton (1 : ℂ)).preimage h3).isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])
  have h5 : dN '' (dN ⁻¹' {(1 : ℂ)})ᶜ = {s : ℂ | 0 < s.re} \ {(1 : ℂ)} := by
    ext s; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [Set.mem_ofPred_eq, h0]; exact exp_pos _, hw⟩
    · rintro ⟨hs, hs1⟩
      have h6 : dN ((log s.re : ℂ) + (s.im : ℂ) * I) = s :=
        Complex.ext (by rw [h0]; simp [exp_log hs]) (by rw [h1]; simp)
      exact ⟨_, by show dN _ ∉ ({(1 : ℂ)} : Set ℂ); rw [h6]; exact hs1, h6⟩
  rw [← h5]
  exact h4.isPreconnected.image _ (by dsimp [dN]; fun_prop : Continuous dN).continuousOn

lemma morc (w : ℂ) : Measurable (fun x : ℝ => (x : ℂ) ^ w) :=
  Complex.measurable_ofReal.pow_const w

lemma zAbel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) -
      s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  let v1 (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)
  have h0 : Measurable v1 := measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor)
  have h3 : ∀ x, 0 ≤ v1 x ∧ v1 x ≤ 1 := fun x => ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  let J (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (v1 x : ℂ) * (x : ℂ) ^ (-z - 1)
  let F (z : ℂ) : ℂ := z / (z - 1) - z * J z
  have h4 : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun x : ℝ => (v1 x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi 1) := fun z hz =>
    (iorp (a := -z.re - 1) (by linarith) one_pos).mono'
      ((Complex.measurable_ofReal.comp h0).mul (morc _)).aestronglyMeasurable
      ((aeri msIoi).mpr (eof fun x hx => by
        have h5 : 0 < x := by linarith [mem_Ioi.mp hx]
        rw [nm, nr_eq, aon (h3 x).1, ncp h5]
        simpa using mlol (rpn h5.le _) (h3 x).2))
  have h6 : ∀ z₀ : ℂ, 0 < z₀.re → DAt J z₀ := fun z₀ hz₀ => by
    let σ := z₀.re
    have h7 : ∀ z ∈ ball z₀ (σ / 2), σ / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < σ / 2 := (arln (z - z₀) |> fun h => by simpa using h : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [mem_ball, den] using hz)
      linarith [(abs_lt.1 h1).1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun z x => (v1 x : ℂ) * (x : ℂ) ^ (-z - 1))
      (F' := fun z x => (v1 x : ℂ) * (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-z - 1)))
      (bound := fun x : ℝ => (4 / σ) * x ^ (-(σ / 4) - 1)) (ball_mem_nhds z₀ (by positivity : (0 : ℝ) < σ / 2))
      (eof fun _ => ((Complex.measurable_ofReal.comp h0).mul (morc _)).aestronglyMeasurable)
      (h4 z₀ hz₀)
      (((Complex.measurable_ofReal.comp h0).mul ((Complex.measurable_log.comp Complex.measurable_ofReal).neg.mul (morc _))).aestronglyMeasurable)
      ((aeri msIoi).mpr (eof fun x hx z hz => by
        have h8 : 1 < x := hx; have h5 : 0 < x := by linarith
        rw [nm, nm, nn, nr_eq, aon (h3 x).1,
          ← oal h5.le, nr_eq, aon (log_nonneg h8.le),
          ncp h5]; simp only [sub_re, neg_re, one_re]
        have h9 : log x ≤ (4 / σ) * x ^ (σ / 4) := by
          have h1 : (σ / 4) * log x ≤ exp ((σ / 4) * log x) := (Real.add_one_le_exp _).trans' (by linarith)
          rw [mc (σ / 4), ← rpow_def_of_pos h5] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ hz₀]; linarith
        have hb : x ^ (-z.re - 1) ≤ x ^ (-(σ / 2) - 1) := rlre h8.le (by linarith [h7 z hz])
        calc v1 x * (log x * x ^ (-z.re - 1))
            ≤ log x * x ^ (-z.re - 1) := mlol (mnn (log_nonneg h8.le) (rpn h5.le _)) (h3 x).2
          _ ≤ (4 / σ) * x ^ (σ / 4) * x ^ (-(σ / 2) - 1) := mlm h9 hb (rpn h5.le _) (by positivity)
          _ = (4 / σ) * x ^ (-(σ / 4) - 1) := by rw [mul_assoc, ← rpow_add h5]; congr 2; ring))
      ((iorp (a := -(σ / 4) - 1) (by linarith) one_pos).const_mul (4 / σ))
      ((aeri msIoi).mpr (eof fun x hx z _ => by
        have h5 : 0 < x := by linarith [mem_Ioi.mp hx]
        simpa [mc, mul_assoc, mul_left_comm] using
          ((by simpa using (hdid z).neg.sub_const 1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) z).const_cpow
            (Or.inl (ozm h5.ne'))).const_mul (v1 x : ℂ)))).2.differentiableAt
  have hc : ∀ z : ℂ, 1 < z.re → riemannZeta z = F z := fun z hz => by
    have he : 0 < z.re := by linarith
    have hf : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
    have hg : z - 1 ≠ 0 := fun h => by have := ca re h; simp at this; linarith
    have hh : ∀ (a b : ℝ) (w : ℂ), 0 < a → a ≤ b → ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (uIcc a b) :=
      fun a b w ha hab x hx => by rw [uiol hab] at hx; exact (cocc x w (Or.inr (by linarith [hx.1]))).continuousWithinAt
    have hj : ∀ (x : ℝ) (w : ℂ), 0 < x → HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x :=
      fun x w hx => by simpa using (Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := w) (Or.inl (by simp [hx]))).hasDerivAt.comp_ofReal
    have hk : ∀ n : ℕ, 1 ≤ n → z * (∫ x in (n : ℝ)..((n : ℝ) + 1), (v1 x : ℂ) * (x : ℂ) ^ (-z - 1)) =
        (∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-z)) - ((n : ℂ) + 1) ^ (-z) := fun n hn => by
      have hl : (0 : ℝ) < n := ncpm (by omega)
      have ho : ∫ x in (n : ℝ)..((n : ℝ) + 1), (v1 x : ℂ) * (x : ℂ) ^ (-z - 1) =
          ∫ x in (n : ℝ)..((n : ℝ) + 1), (((x - n : ℝ) : ℂ)) * (x : ℂ) ^ (-z - 1) := by
        rw [iiol (by linarith), iiol (by linarith),
          ← icoi, ← icoi]
        refine sicf measurableSet_Ico fun x hx => ?_
        simp only [v1, Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩]; push_cast; rfl
      rw [ho]
      have hd : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-z))
          ((x : ℂ) ^ (-z) - z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))) x := fun x hx => by
        rw [uiol (by linarith)] at hx
        have hm := (by simpa using (ofRealCLM.hasDerivAt (x := x)).sub_const (n : ℂ) : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) 1 x).mul
          (hj x (-z) (by linarith [hx.1]))
        rwa [show (1 : ℂ) * (x : ℂ) ^ (-z) + ((x - n : ℝ) : ℂ) * (-z * (x : ℂ) ^ (-z - 1)) =
          (x : ℂ) ^ (-z) - z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) by ring] at hm
      have hp := hh n (n + 1) (-z) hl (by linarith)
      have hq : ContinuousOn (fun x : ℝ => z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))) (uIcc (n : ℝ) ((n : ℝ) + 1)) :=
        coc.mul ((cofR.comp (continuous_id.sub cc)).continuousOn.mul (hh n (n + 1) (-z - 1) hl (by linarith)))
      have hr := iiftc hd (hp.sub hq).intervalIntegrable
      rw [intervalIntegral.integral_sub hp.intervalIntegrable hq.intervalIntegrable, iicm] at hr
      simp only [add_sub_cancel_left, ofReal_one, one_mul, sub_self, ofReal_zero, zero_mul, sub_zero, ofReal_add, ofReal_natCast] at hr
      linear_combination -hr
    have hb : ∀ N : ℕ, ∫ x in (1 : ℝ)..((N : ℝ) + 1), (x : ℂ) ^ (-z) = (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) := fun N => by
      have ht : (1 - z) ≠ 0 := fun h => hg (by linear_combination -h)
      have hd : ∀ x ∈ uIcc (1 : ℝ) ((N : ℝ) + 1), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - z) / (1 - z)) ((x : ℂ) ^ (-z)) x := fun x hx => by
        rw [uiol (by linarith [ncnr N])] at hx
        have h1 := (hj x (1 - z) (by linarith [hx.1])).div_const (1 - z)
        rwa [mul_div_cancel_left₀ _ ht, show (1 - z) - 1 = -z by ring] at h1
      rw [iiftc hd (hh 1 (N + 1) (-z) one_pos (by linarith [ncnr N])).intervalIntegrable]
      simp only [ofReal_one, one_cpow, ofReal_add, ofReal_natCast]; field_simp [ht, hg]; ring
    have hu : ∀ N : ℕ, z * (∫ x in (1 : ℝ)..((N : ℝ) + 1), (v1 x : ℂ) * (x : ℂ) ^ (-z - 1)) =
        (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) - (∑ k ∈ fr N, ((k : ℂ) + 2) ^ (-z)) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        have hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun x : ℝ => (v1 x : ℂ) * (x : ℂ) ^ (-z - 1)) volume a b :=
          fun a b ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((h4 z he).mono_set fun x hx => by simp only [mem_Ioi]; linarith [hx.1])
        rw [ncs, ← iiaa
            (hi 1 ((N : ℝ) + 1) le_rfl (by linarith [ncnr N]))
            (hi ((N : ℝ) + 1) ((N : ℝ) + 1 + 1) (by linarith [ncnr N]) (by linarith)),
          mul_add, ih, fsrs]
        have hs := hk (N + 1) (by omega); simp only [nca, nc1] at hs
        rw [hs, ← hb N, ← hb (N + 1), nca, nc1,
          ← iiaa
            (hh 1 (N + 1) (-z) one_pos (by linarith [ncnr N])).intervalIntegrable
            (hh (N + 1) (N + 1 + 1) (-z) (by positivity) (by linarith)).intervalIntegrable,
          show ((N : ℂ) + 1 + 1) = (N : ℂ) + 2 by ring]; ring
    have hL : Tendsto (fun N : ℕ => z * ∫ x in (1 : ℝ)..((N : ℝ) + 1), (v1 x : ℂ) * (x : ℂ) ^ (-z - 1)) atTop (𝓝 (z * J z)) :=
      (intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) (h4 z he) (tnaa _)).const_mul z
    have hv : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tznt]
      rw [show (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - z)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - z.re) from funext fun N => by
        rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, ncp (by positivity)]; simp]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - z.re))).congr (fun _ => by rw [neg_neg]) |>.comp
        (tnaa _)
    have hy : Tendsto (fun N : ℕ => ∑ k ∈ fr N, ((k : ℂ) + 2) ^ (-z)) atTop (𝓝 (riemannZeta z - 1)) := by
      have hA : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ z) (riemannZeta z) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hz]
        exact (Summable.of_norm_bounded (summable_nat_rpow_inv.mpr hz) fun n => by
          rcases eq_or_ne n 0 with rfl | hl
          · rw [nc0, zero_cpow hf, div_zero, norm_zero]; positivity
          · rw [nd, norm_one, norm_natCast_cpow_of_pos (npnz hl), one_div]).hasSum
      rw [show (fun N : ℕ => ∑ k ∈ fr N, ((k : ℂ) + 2) ^ (-z)) = fun N => (∑ n ∈ fr (N + 2), 1 / (n : ℂ) ^ z) - 1 from funext fun N => by
        rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
        simp only [fsrs, Finset.sum_range_zero, zero_add, nc0, zero_cpow hf, div_zero, nc1, one_cpow, div_one, add_sub_cancel_left]
        exact fsc rfl fun k _ => by rw [cpow_neg, one_div]; push_cast; ring_nf]
      exact (hA.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).sub_const 1
    have hB := tnu (hL.congr hu) (((tcn.sub hv).div_const (z - 1)).sub hy)
    rw [show (1 - 0) / (z - 1) - (riemannZeta z - 1) = z / (z - 1) - riemannZeta z by field_simp [hg]; ring] at hB
    dsimp only [F]; linear_combination hB
  have hC : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := (isOpen_lt cc cre).sdiff isClosed_singleton
  have v0 : AOn riemannZeta ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz => differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hz.2)
  have hD : AOn F ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz =>
    DifferentiableOn.analyticAt (fun w hw => (((da_id (𝕜 := ℂ)).div ((da_id (𝕜 := ℂ)).sub_const 1) (szm hw.2)).sub
      ((da_id (𝕜 := ℂ)).mul (h6 w hw.1))).differentiableWithinAt) (hC.mem_nhds hz)
  have hE : riemannZeta =ᶠ[𝓝 (2 : ℂ)] F :=
    Filter.eventually_of_mem ((isOpen_lt cc cre).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) hc
  exact (v0.eqOn_of_preconnected_of_eventuallyEq hD ipRhp ⟨by norm_num, by norm_num⟩ hE) ⟨hs, hs1⟩

lemma nzStrip {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 4) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * (|s.im| + 4) := by
  have h0 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at him; linarith
  rw [zAbel (by linarith) h0]
  have h3 : ‖s‖ ≤ |s.im| + 4 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := nlri s
      _ ≤ 4 + |s.im| := by linarith [abs_le.mpr ⟨by linarith, hhi⟩]
      _ = |s.im| + 4 := by ring
  have h4 : 1 ≤ ‖s - 1‖ := by
    calc (1 : ℝ) ≤ |s.im| := him
      _ = |(s - 1).im| := by simp
      _ ≤ ‖s - 1‖ := ailn _
  have h5 : ‖∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 := by
    have h6 : Measurable (fun x : ℝ => ((x - ⌊x⌋ : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        (measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor))
    have h7 : ∀ x ∈ Ioi (1 : ℝ), ‖((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-(5 / 4 : ℝ)) := fun x hx => by
      have h8 : 1 < x := hx
      rw [nm, nr_eq, aon (sub_nonneg.mpr (Int.floor_le x)),
        ncp (by linarith)]
      simp only [sub_re, neg_re, one_re]
      calc (x - ⌊x⌋) * x ^ (-s.re - 1) ≤ 1 * x ^ (-s.re - 1) :=
            mlr (by linarith [Int.lt_floor_add_one x]) (rpn (by linarith) _)
        _ ≤ x ^ (-(5 / 4 : ℝ)) := by rw [one_mul]; exact rlre h8.le (by linarith)
    have h9 : IntegrableOn (fun x : ℝ => ‖((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖) (Ioi 1) :=
      (iorp (a := -(5 / 4 : ℝ)) (by norm_num) one_pos).mono'
        (h6.mul (morc _)).norm.aestronglyMeasurable
        ((aeri msIoi).mpr (eof fun x hx => by
          rw [norm_eq_abs, aon (nnn _)]; exact h7 x hx))
    have ha := setIntegral_mono_on h9 (iorp (by norm_num) one_pos) msIoi h7
    have hb : ∫ x in Ioi (1 : ℝ), x ^ (-(5 / 4 : ℝ)) = 4 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
    exact (nilin _).trans (ha.trans hb.le)
  calc ‖s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ + ‖s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := nsl _ _
    _ ≤ ‖s‖ + 4 * ‖s‖ := by
        rw [nd, nm]
        have h1 : ‖s‖ / ‖s - 1‖ ≤ ‖s‖ := div_le_self (nnn _) h4
        have h2 : ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 * ‖s‖ := by
          rw [mc]; exact mlr h5 (nnn _)
        linarith
    _ ≤ 5 * (|s.im| + 4) := by linarith

lemma rez2 (t : ℝ) : 1 / 4 ≤ (riemannZeta (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  have h0 : 1 < s.re := by simp [s]
  have h3 : s ≠ 0 := fun h => by have := ca re h; simp [s] at this
  rw [zeta_eq_tsum_one_div_nat_cpow h0]
  have h4 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := summable_nat_rpow_inv.mpr (by norm_num)
    refine Summable.of_norm_bounded h2 fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [nc0, zero_cpow h3, div_zero, norm_zero]; positivity
    · rw [nd, norm_one, norm_natCast_cpow_of_pos (npnz hn), one_div]; simp [s]
  have h5 : ∑' n : ℕ, 1 / (n : ℂ) ^ s = 1 + ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s := by
    have h1 := (h4.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at h1
    rw [h4.tsum_eq_zero_add, h1]; simp [zero_cpow h3, add_assoc]
  have h6 : ‖∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s‖ ≤ 3 / 4 := by
    have h7 : Summable (fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹) :=
      ((summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        (fun a b (h : a + 2 = b + 2) => by omega)).congr fun k => by simp
    have h8 : HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3))) (1 / 2) := by
      have h1 : ∀ N : ℕ, ∑ k ∈ fr N, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) =
          1 / 2 - 1 / ((N : ℝ) + 2) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [fsrs, ih, ncs]
          field_simp [show (N : ℝ) + 2 ≠ 0 by positivity, show (N : ℝ) + 1 + 2 ≠ 0 by positivity]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
      simp_rw [h1]
      simpa using tcn.sub
        ((tcn (x := (1 : ℝ))).div_atTop (tnaa _))
    have h9 : ∑' k : ℕ, (((k : ℝ) + 2) ^ 2)⁻¹ ≤ 3 / 4 := by
      rw [h7.tsum_eq_zero_add]
      have ha : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹ ≤
          ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        refine (h7.comp_injective Nat.succ_injective).tsum_le_tsum (fun k => ?_) h8.summable
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        push_cast; nlinarith [ncnr k]
      rw [h8.tsum_eq] at ha; norm_num at ha ⊢; linarith
    have hb : (fun k : ℕ => ‖1 / ((k + 2 : ℕ) : ℂ) ^ s‖) = fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹ := by
      ext k; rw [nd, norm_one, norm_natCast_cpow_of_pos (by omega), one_div]; simp [s]
    calc ‖∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s‖
        ≤ ∑' k : ℕ, ‖1 / ((k + 2 : ℕ) : ℂ) ^ s‖ := nttn (by rw [hb]; exact h7)
      _ ≤ 3 / 4 := by rw [hb]; exact h9
  rw [h5]
  have hc := (arln (∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s)).trans h6
  simp only [add_re, one_re]; linarith [(abs_le.mp hc).1]

lemma svM {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => vM n / (n : ℝ) ^ σ) := by
  let ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by positivity
  have h0 : Summable (fun n : ℕ => (1 / ε) * (n : ℝ) ^ (-(1 + ε))) :=
    (summable_nat_rpow.mpr (by linarith)).mul_left (1 / ε)
  refine h0.of_nonneg_of_le (fun n => div_nonneg vmn (rpn (ncn n) _)) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : σ ≠ 0)]; positivity
  have h3 : (0 : ℝ) < n := ncpm (npnz hn)
  have h4 : log n ≤ (1 / ε) * (n : ℝ) ^ ε := by
    have h1 : ε * log n ≤ exp (ε * log n) := (Real.add_one_le_exp _).trans' (by linarith)
    rw [mc ε, ← rpow_def_of_pos h3] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
  have h5 : (n : ℝ) ^ (-(1 + ε)) = (n : ℝ) ^ ε / (n : ℝ) ^ σ := by
    rw [← rpow_sub h3]; congr 1; dsimp [ε]; ring
  rw [h5, mul_div_assoc']
  exact dldr (vonMangoldt_le_log.trans h4) (rpn h3.le _)

lemma ldzSum {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = -∑' n : ℕ, (vM n : ℂ) / (n : ℂ) ^ s := by
  have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [lda]
  rw [neg_div] at hL
  rw [← neg_neg (deriv riemannZeta s / riemannZeta s), ← hL]
  congr 1; unfold LSeries
  refine tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn, LSeries.term]

lemma nldz2 {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ C := by
  have h0 := svM hσ
  have h1 : 0 ≤ ∑' n : ℕ, vM n / (n : ℝ) ^ σ :=
    tsum_nonneg fun n => div_nonneg vmn (rpn (ncn n) _)
  refine ⟨(∑' n : ℕ, vM n / (n : ℝ) ^ σ) + 1, by linarith, fun s hs => ?_⟩
  rw [ldzSum (by linarith), nn]
  have h3 : ∀ n : ℕ, ‖(vM n : ℂ) / (n : ℂ) ^ s‖ ≤
      vM n / (n : ℝ) ^ σ := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [nd, nr_eq, aon vmn,
      norm_natCast_cpow_of_pos (npnz hn)]
    exact dldl vmn (rpow_pos_of_pos (ncpm (npnz hn)) _)
      (rlre (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs)
  have h4 : Summable (fun n : ℕ => ‖(vM n : ℂ) / (n : ℂ) ^ s‖) :=
    h0.of_nonneg_of_le (fun _ => nnn _) h3
  linarith [(nttn h4).trans (h4.tsum_le_tsum h3 h0)]

/- Section 2: Digamma Bounds, Shift Identity, and Exact Values `logDeriv Xi 1`, `logDeriv riemannZeta 0` -/

lemma dgW {w : ℂ} (hw : 0 < w.re) :
    digamma w = -↑γ + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -↑γ + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have h3 : IsOpen U := isOpen_lt cc cre
  have h4 : ∀ z ∈ U, Complex.Gamma z ≠ 0 := fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := ca re h; simp at this; linarith [ncnr m]
  have h5 : AOn Complex.Gamma U := DifferentiableOn.analyticOnNhd (fun z hz =>
    (daG z fun m h => by
      have hz' : 0 < z.re := hz; have := ca re h; simp at this; linarith [ncnr m]).differentiableWithinAt) h3
  have h6 : AOn W U := DifferentiableOn.analyticOnNhd (fun z₀ h7 => by
    have h7' : 0 < z₀.re := h7
    let B : Set ℂ := ball z₀ (z₀.re / 2)
    have h8 : ∀ z ∈ B, z₀.re / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < z₀.re / 2 := (by simpa [sub_re] using arln (z - z₀) : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [B, mem_ball, den] using hz)
      linarith [(abs_lt.mp h1).1]
    have h9 : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by simp
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast, sq, mul_inv,
        ← mul_assoc, mc (max 1 (2 / z₀.re)), mul_assoc]
      refine mll ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
        have := mlr (le_max_right (1 : ℝ) (2 / z₀.re)) (by positivity : (0 : ℝ) ≤ z₀.re / 2)
        rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [h7'.ne']] at this
      have ha : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by nlinarith [le_max_left (1 : ℝ) (2 / z₀.re), ncnr n]
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mll ha (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at this; rw [mul_assoc, mul_left_comm]; exact this
    have hc : DOn (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B :=
      differentiableOn_tsum_of_summable_norm (hu := h9.mul_left (‖z₀‖ + z₀.re / 2 + 1))
        (fun n => (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => by
          have := h8 z hz; have := ca re h0; simp at this; linarith [ncnr n]))
        isOpen_ball fun n z hz => by
          have he : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, mem_ball, den] using hz
          have hf := h8 z hz
          have hg : z + (n : ℂ) ≠ 0 := fun h0 => by have := ca re h0; simp at this; linarith [ncnr n]
          have hh : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [show 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) by field_simp [hh, hg]; ring, nd, nm,
            show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, nr_eq, aop (by positivity)],
            demi, mul_inv]
          have hi : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by have := norm_sub_norm_le z z₀; have := nsl z 1; simp at this; linarith
          have hj : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by have := re_le_norm (z + (n : ℂ)); simp at this; linarith
          exact mlm hi (mll (inv_anti₀ (by positivity) hj) (by positivity)) (by positivity) (by positivity)
    exact ((da_c _).add (hc.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith))))).differentiableWithinAt) h3
  have hk : ∀ x : ℝ, 0 < x → x ≤ 1 → digamma (x : ℂ) = W (x : ℂ) := fun x hx0 hx1 => by
    let f : ℝ → ℝ := log ∘ Real.Gamma
    have hl : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (differentiableAt_Gamma fun m => by linarith [ncnr m]).log (Gamma_pos_of_pos hy).ne'
    have hm : MonotoneOn (deriv f) (Ioi 0) := convexOn_log_Gamma.monotoneOn_deriv fun y hy => hl y hy
    have ho : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hq : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + log t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, Function.comp_apply, Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hq.deriv_eq, deriv_fun_add (hl y hy) (differentiableAt_log hy.ne'), Real.deriv_log, one_div]
    have hr : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ), deriv f (y + N) = deriv f y + ∑ n ∈ fr N, 1 / (y + n) := fun y hy N => by
      induction N with
      | zero => simp
      | succ N ih => rw [ncs, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring, ho (y + N) (by positivity), ih, fsrs]; ring
    have hs : deriv f 1 = -γ := by
      have hv : DifferentiableAt ℝ Real.Gamma 1 := differentiableAt_Gamma fun m => by linarith [ncnr m]
      have hd : deriv f 1 = deriv Real.Gamma 1 / Real.Gamma 1 := by
        simpa [f, demi, mc] using ((hasDerivAt_log (Gamma_pos_of_pos zero_lt_one).ne').comp 1 hv.hasDerivAt).deriv
      rw [hd, Real.Gamma_one, div_one]; linarith [eulerMascheroniConstant_eq_neg_deriv]
    have hx : ∀ N : ℕ, ∑ n ∈ fr N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
        (-deriv f x - γ) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      rw [fss, show ∑ n ∈ fr N, (1 / ((n : ℝ) + 1)) =
        ∑ n ∈ fr N, (1 / (1 + (n : ℝ))) from fsc rfl fun _ _ => by ring_nf]
      linarith [hr x hx0 N, hr 1 zero_lt_one N]
    have hA : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hB : (0 : ℝ) < N := ncpm (by omega)
        have hC := hm (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
        have hD := hm hB (show 0 < x + N by positivity) (by linarith)
        have hE : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by rw [add_comm (1 : ℝ) N, ho N hB, one_div]; ring
        rw [norm_eq_abs, abs_of_nonpos (by linarith)]; linarith)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hF : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1)) (-deriv f x - γ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by linarith [odl (show 0 < x + n by positivity) (by linarith : x + n ≤ (n : ℝ) + 1)]]
      have hG := (tcn (x := -deriv f x - γ)).add hA
      rw [add_zero] at hG; exact hG.congr fun N => (hx N).symm
    have hH : deriv f x = -γ + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hn := hF.neg.tsum_eq
      rw [show (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) = fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) from funext fun _ => by ring] at hn
      linarith
    have hI : digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hJ : DAt Complex.Gamma (x : ℂ) := daG (x : ℂ) fun m h => by
        have := ca re h; simp at this; linarith [ncnr m]
      have hK : DifferentiableAt ℝ Real.Gamma x := differentiableAt_Gamma fun m => by linarith [ncnr m]
      have hL : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
        have h1 := hJ.hasDerivAt.comp_ofReal; rw [show (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) from funext Gamma_ofReal] at h1
        exact h1.unique hK.hasDerivAt.ofReal_comp
      have hM : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
        simpa [f, demi, mc] using ((hasDerivAt_log (Gamma_pos_of_pos hx0).ne').comp x hK.hasDerivAt).deriv
      rw [digamma_def, lda, hL, Gamma_ofReal, hM, ofReal_div]
    rw [hI, hH]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((h5.deriv.div h5 h4).eqOn_of_preconnected_of_frequently_eq h6 (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, den, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        nr_eq, aop hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := ca re h0; simp at this; linarith⟩,
      hk (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw

lemma hmLog {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ fr N, (1 : ℝ) / ((n : ℝ) + 1)) - log N| ≤ 1 := by
  have h0 : ∀ k : ℕ, log ((k : ℝ) + 1) ≤ ∑ n ∈ fr k, (1 : ℝ) / ((n : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fsrs, ncs]
      have h1 := llso (show 0 < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity), show ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) by field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  have h4 : ∀ k : ℕ, ∑ n ∈ fr (k + 1), (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 + log ((k : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fsrs, ncs]
      have h1 := llso (show 0 < ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) by positivity)
      rw [log_div (by positivity) (by positivity), show ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) - 1 = -(1 / ((k : ℝ) + 1 + 1)) by field_simp [show ((k : ℝ) + 1 + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 := h0 (m + 1); have h2 := h4 m
  have h3 : log ((m + 1 : ℕ) : ℝ) ≤ log (((m + 1 : ℕ) : ℝ) + 1) := lll (by positivity) (by linarith)
  rw [nca, nc1] at h1 h3 ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma ndgLog :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ w : ℂ, 0 < w.re → 1 ≤ ‖w‖ →
      ‖digamma w - (log ‖w‖ : ℂ)‖ ≤ C_ψ := by
  refine ⟨|γ| + 6, by positivity, fun w hw hb => ?_⟩
  let N : ℕ := Nat.ceil ‖w‖
  have h0 : ‖w‖ ≤ (N : ℝ) := Nat.le_ceil ‖w‖
  have h4 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have h5 : (N : ℝ) < ‖w‖ + 1 := Nat.ceil_lt_add_one (by linarith)
  have h6 : (0 : ℝ) < (N : ℝ) := by positivity
  let a : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) - 1 / (w + n)
  have h7 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by linarith [odl (show 0 < (k : ℝ) + N by positivity) (by linarith : (k : ℝ) + N ≤ (k : ℝ) + N + 1)]]
    have h8 : ∀ M : ℕ, ∑ k ∈ fr M, (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) = 1 / (N : ℝ) - 1 / ((M : ℝ) + N) := fun M => by
      induction M with | zero => simp | succ M ih => rw [fsrs, ih, ncs]; ring
    simp_rw [h8, one_div]
    simpa using tcn.sub (show Tendsto (fun M : ℕ => ((M : ℝ) + N)⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero.comp (tnaa _))
  have h9 : ∀ k : ℕ, ‖a (k + N)‖ ≤ (‖w‖ + 1) * (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) := fun k => by
    have ha : ((k + N : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + N)
    have hb' : w + ((k + N : ℕ) : ℂ) ≠ 0 := fun h => by have := ca re h; simp at this; linarith [ncnr (k + N)]
    rw [show a (k + N) = (w - 1) / ((((k + N : ℕ) : ℂ) + 1) * (w + ((k + N : ℕ) : ℂ))) by dsimp [a]; field_simp [ha, hb']; ring,
      nd, nm,
      show 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1) = 1 / (((k : ℝ) + N + 1) * ((k : ℝ) + N)) by
        field_simp [show (k : ℝ) + N ≠ 0 by positivity, show (k : ℝ) + N + 1 ≠ 0 by positivity]; ring, mul_one_div]
    have hc : ‖((k + N : ℕ) : ℂ) + 1‖ = (k : ℝ) + N + 1 := by
      rw [show ((k + N : ℕ) : ℂ) + 1 = ((((k : ℝ) + N + 1 : ℝ) : ℂ)) by push_cast; ring, nr_eq, aop (by positivity)]
    have hd : (k : ℝ) + N ≤ ‖w + ((k + N : ℕ) : ℂ)‖ := by have := re_le_norm (w + ((k + N : ℕ) : ℂ)); rw [nca]; simp at this; linarith
    exact dld0 (by positivity) (by simpa using nsl w 1) (by positivity) (by rw [hc]; exact mll hd (by positivity))
  have he : Summable (fun k : ℕ => ‖a (k + N)‖) := (h7.summable.mul_left (‖w‖ + 1)).of_nonneg_of_le (fun _ => nnn _) h9
  have hf : Summable a := (summable_nat_add_iff N).mp he.of_norm
  have hg : ‖∑' k : ℕ, a (k + N)‖ ≤ 2 := by
    refine (nttn he).trans ((he.tsum_le_tsum h9 (h7.summable.mul_left (‖w‖ + 1))).trans ?_)
    rw [tsum_mul_left, h7.tsum_eq, mul_one_div, div_le_iff₀ h6]; linarith
  let wS : ℂ := ∑ n ∈ fr N, (1 : ℂ) / (w + (n : ℂ))
  let hS : ℂ := (∑ n ∈ fr N, (1 : ℂ) / ((n : ℂ) + 1)) - (log ‖w‖ : ℂ)
  have hh : ‖wS‖ ≤ 2 := (norm_sum_le _ _).trans <| (fsl (g := fun _ => (1 : ℝ) / ‖w‖) fun n _ => by
    rw [nd, norm_one]
    have hi : ‖w‖ ≤ ‖w + (n : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def]; refine sqrt_le_sqrt ?_
      simp only [normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]; nlinarith [ncnr n]
    exact odl (by linarith) hi).trans (by simp [demi]; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
  have hj : ‖hS‖ ≤ 2 := by
    rw [show hS = (((∑ n ∈ fr N, (1 : ℝ) / ((n : ℝ) + 1)) - log ‖w‖ : ℝ) : ℂ) by dsimp [hS]; push_cast; rfl,
      nr_eq]
    have hk : |log (N : ℝ) - log ‖w‖| ≤ 1 := by
      rw [← log_div h6.ne' (by linarith), aon (log_nonneg ((one_le_div (by linarith)).mpr h0))]
      exact (lll (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith : (N : ℝ) ≤ 2 * ‖w‖))).trans
        ((llso (by norm_num)).trans (by norm_num))
    have hl := abs_add_le ((∑ n ∈ fr N, (1 : ℝ) / ((n : ℝ) + 1)) - log N) (log N - log ‖w‖)
    rw [sub_add_sub_cancel] at hl; linarith [hmLog h4]
  rw [dgW hw, ← hf.sum_add_tsum_nat_add N,
    show -↑γ + ((∑ n ∈ fr N, a n) + ∑' k : ℕ, a (k + N)) - (log ‖w‖ : ℂ) =
      (-↑γ + hS) + (-wS) + ∑' k : ℕ, a (k + N) by simp only [a, hS, wS, fss]; ring]
  have h1 := nal ((-↑γ + hS) + (-wS)) (∑' k : ℕ, a (k + N))
  have h2 := nal (-↑γ + hS) (-wS)
  have h3 := nal (-↑γ) hS
  rw [nn, nr_eq] at h3; rw [nn] at h2; linarith

lemma dgSh (w : ℂ) (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) (K : ℕ) :
    digamma w = digamma (w + (K : ℂ)) - ∑ j ∈ fr K, (w + (j : ℂ))⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ncs, ← add_assoc, fsrs,
      digamma_apply_add_one (w + (K : ℂ)) (fun m h => hw (m + K) (by push_cast; linear_combination h))]
    rw [ih]; ring

lemma ldGr {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = (1 / 2 : ℂ) * (-(log π : ℂ) + digamma (s / 2)) := by
  have h0 : (π : ℂ) ^ (-s / 2) ≠ 0 := by rw [cpow_def_of_ne_zero (ozm pi_ne_zero)]; exact Complex.exp_ne_zero _
  have h1 : Complex.Gamma (s / 2) ≠ 0 := Gamma_ne_zero fun m h => by have := ca re h; simp at this; linarith [ncnr m]
  have h3 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * (log π : ℂ) * (-1 / 2)) s := by
    have h4 := (by simpa using (hdid s).neg.div_const 2 : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s).const_cpow
      (c := (π : ℂ)) (Or.inl (ozm pi_ne_zero))
    rwa [← oal pi_pos.le] at h4
  have h5 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    (daG (s / 2) fun m h => by have := ca re h; simp at this; linarith [ncnr m]).hasDerivAt.comp s
      (by simpa using (hdid s).div_const 2)
  rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def,
    ldm s h0 h1 h3.differentiableAt h5.differentiableAt, lda, lda, h3.deriv, h5.deriv, digamma_def, lda]
  field_simp [h0, h1]

lemma nldGr :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ s : ℂ, 0 < s.re → 2 ≤ ‖s‖ →
      ‖logDeriv Gammaℝ s - (1 / 2 : ℂ) * (log (‖s‖ / 2) : ℂ)‖ ≤ C_G := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := ndgLog
  refine ⟨(C_ψ + |log π|) / 2, by positivity, fun s hs hsn => ?_⟩
  rw [ldGr hs,
    show (1 / 2 : ℂ) * (-(log π : ℂ) + digamma (s / 2)) - (1 / 2 : ℂ) * (log (‖s‖ / 2) : ℂ) =
      (1 / 2 : ℂ) * (-(log π : ℂ) + (digamma (s / 2) - (log ‖s / 2‖ : ℂ))) by rw [nd, cnon]; ring,
    nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have h1 := hψ (s / 2) (by simp; linarith) (by rw [nd, cnon]; linarith)
  have h2 := nal (-(log π : ℂ)) (digamma (s / 2) - (log ‖s / 2‖ : ℂ))
  rw [nn, nr_eq] at h2; linarith

lemma nldXi2 :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv Xi s‖ ≤ C * log (‖s‖ + 4) := by
  obtain ⟨C_ζ, hC_ζ, hζ⟩ := nldz2 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨C_G, h8, hG⟩ := nldGr
  refine ⟨C_ζ + C_G + 3, by positivity, fun s hs => ?_⟩
  have h0 : 2 ≤ ‖s‖ := hs.trans (re_le_norm s)
  have h5 : s ≠ 1 := fun h => by rw [h, one_re] at hs; linarith
  have v0 : riemannZeta s ≠ 0 := znz1 (by linarith)
  rw [ldXieq (by linarith) h5 v0]
  have h1 : ‖(1 : ℂ) / s‖ ≤ 1 := by rw [nd, norm_one]; exact dlo (by linarith) (by positivity)
  have h2 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [nd, norm_one]
    have : 1 ≤ ‖s - 1‖ := by have := re_le_norm (s - 1); simp at this; linarith
    exact dlo this (by positivity)
  have h3 : ‖logDeriv Gammaℝ s‖ ≤ C_G + (1 / 2) * log (‖s‖ + 4) := by
    have hg := hG s (by linarith) h0
    have h6 := nal (logDeriv Gammaℝ s - (1 / 2 : ℂ) * (log (‖s‖ / 2) : ℂ)) ((1 / 2 : ℂ) * (log (‖s‖ / 2) : ℂ))
    rw [sub_add_cancel, nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, nr_eq,
      aon (log_nonneg (by linarith))] at h6
    have hl : log (‖s‖ / 2) ≤ log (‖s‖ + 4) := lll (by linarith) (by linarith)
    linarith
  have h4 := hζ s hs
  have h7 : 1 ≤ log (‖s‖ + 4) := by
    have := exp_one_lt_d9; rw [← log_exp 1]; exact lll (exp_pos 1) (by linarith)
  have t1 := nal (1 / s + 1 / (s - 1) + logDeriv Gammaℝ s) (logDeriv riemannZeta s)
  have t2 := nal (1 / s + 1 / (s - 1)) (logDeriv Gammaℝ s)
  have t3 := nal (1 / s) (1 / (s - 1))
  nlinarith

lemma ifrac :
    ∫ x in Ioi (1 : ℝ), (x - (⌊x⌋ : ℝ)) / x ^ 2 = 1 - γ := by
  let v0 (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)
  have h0 : Measurable v0 := measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor)
  have h3 : IntegrableOn (fun x : ℝ => v0 x / x ^ 2) (Ioi 1) := by
    refine (iorp (a := (-2 : ℝ)) (by norm_num) one_pos).mono'
      (h0.div (measurable_id.pow_const 2)).aestronglyMeasurable
      ((aeri msIoi).mpr (eof fun x hx => ?_))
    have h4 : 0 < x := by linarith [mem_Ioi.mp hx]
    rw [norm_eq_abs, aon (div_nonneg (sub_nonneg.mpr (Int.floor_le x)) (sq_nonneg x)),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg h4.le, rpow_natCast, ← one_div]
    exact dldr (by linarith [Int.lt_floor_add_one x]) (sq_nonneg x)
  have h5 : ∀ k : ℕ, 1 ≤ k →
      ∫ x in (k : ℝ)..((k : ℝ) + 1), v0 x / x ^ 2 =
        log ((k : ℝ) + 1) - log k - 1 / ((k : ℝ) + 1) := fun k hk => by
    have h6 : (0 : ℝ) < k := ncpm (by omega)
    have h7 : ∫ x in (k : ℝ)..((k : ℝ) + 1), v0 x / x ^ 2 =
        ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 / x - (k : ℝ) / x ^ 2) := by
      rw [iiol (by linarith), iiol (by linarith),
        ← icoi, ← icoi]
      refine sicf measurableSet_Ico fun x hx => ?_
      have h4 : x ≠ 0 := by linarith [hx.1]
      have h8 : ⌊x⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
      simp only [v0, h8, Int.cast_natCast]; field_simp [h4]
    rw [h7]
    have hd : ∀ x ∈ uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun t : ℝ => log t + (k : ℝ) / t) (1 / x - (k : ℝ) / x ^ 2) x := fun x hx => by
      rw [uiol (by linarith)] at hx
      have h4 : x ≠ 0 := by linarith [hx.1]
      have h1 := (hasDerivAt_log h4).fun_add ((hdid x).inv h4 |>.const_mul (k : ℝ))
      simpa [demi, sub_eq_add_neg, mul_neg] using h1
    have hc : ContinuousOn (fun x : ℝ => 1 / x - (k : ℝ) / x ^ 2) (uIcc (k : ℝ) ((k : ℝ) + 1)) := by
      intro x hx; rw [uiol (by linarith)] at hx
      have h4 : x ≠ 0 := by linarith [hx.1]
      exact ((cac.div continuousAt_id h4).sub
        (cac.div (continuousAt_id.pow 2) (pnz 2 h4))).continuousWithinAt
    rw [iiftc hd hc.intervalIntegrable]
    field_simp [h6.ne', show (k : ℝ) + 1 ≠ 0 by positivity]; ring
  have h9 : ∀ N : ℕ, ∫ x in (1 : ℝ)..((N : ℝ) + 1), v0 x / x ^ 2 =
      1 - (eulerMascheroniSeq' (N + 1)) := fun N => by
    induction N with
    | zero =>
      simp [eulerMascheroniSeq', harmonic]
    | succ N ih =>
      have hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun x : ℝ => v0 x / x ^ 2) volume a b :=
        fun a b ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (h3.mono_set fun x hx => by simp only [mem_Ioi]; linarith [hx.1])
      rw [ncs, ← iiaa
          (hi 1 ((N : ℝ) + 1) le_rfl (by linarith [ncnr N]))
          (hi ((N : ℝ) + 1) ((N : ℝ) + 1 + 1) (by linarith [ncnr N]) (by linarith)),
        ih]
      have hs := h5 (N + 1) (by omega); simp only [nca, nc1] at hs
      rw [hs]
      have hb : eulerMascheroniSeq' (N + 2) - eulerMascheroniSeq' (N + 1) =
          1 / ((N : ℝ) + 1 + 1) - (log ((N : ℝ) + 1 + 1) - log ((N : ℝ) + 1)) := by
        simp only [eulerMascheroniSeq', Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false,
          ↓reduceIte, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
          nca, nc1, Nat.cast_ofNat, one_div]
        rw [show (N : ℝ) + 2 = (N : ℝ) + 1 + 1 by ring]; ring
      linarith
  have hL : Tendsto (fun N : ℕ => ∫ x in (1 : ℝ)..((N : ℝ) + 1), v0 x / x ^ 2) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), v0 x / x ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) h3 (tnaa _)
  have hR : Tendsto (fun N : ℕ => 1 - eulerMascheroniSeq' (N + 1)) atTop (𝓝 (1 - γ)) :=
    tcn.sub (tendsto_eulerMascheroniSeq'.comp (tendsto_add_atTop_nat 1))
  exact tnu (hL.congr h9) hR

lemma ldXi1 :
    logDeriv Xi 1 = 1 + ↑γ / 2 - (log (4 * π) : ℂ) / 2 := by
  let v0 (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)
  let J (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (v0 x : ℂ) * (x : ℂ) ^ (-z - 1)
  have h0 : ContinuousAt J 1 := by
    have h3 : Measurable v0 := measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor)
    refine continuousAt_of_dominated (F := fun z x => (v0 x : ℂ) * (x : ℂ) ^ (-z - 1))
      (bound := fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
      (eof fun _ => ((Complex.measurable_ofReal.comp h3).mul (morc _)).aestronglyMeasurable)
      (by
        filter_upwards [ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
        refine (aeri msIoi).mpr (eof fun x hx => ?_)
        have h4 : 1 < x := hx; have h6 : 0 < x := by linarith
        have h5 : 1 / 2 < z.re := by
          have := (arln (z - 1)).trans_lt (by simpa [mem_ball, den] using hz)
          simp at this; linarith [(abs_lt.mp this).1]
        rw [nm, nr_eq, aon (sub_nonneg.mpr (Int.floor_le x)),
          ncp h6]; simp only [sub_re, neg_re, one_re]
        calc v0 x * x ^ (-z.re - 1) ≤ 1 * x ^ (-z.re - 1) :=
              mlr (by linarith [Int.lt_floor_add_one x]) (rpn h6.le _)
          _ ≤ x ^ (-(3 / 2 : ℝ)) := by rw [one_mul]; exact rlre h4.le (by linarith))
      (iorp (by norm_num) one_pos)
      ((aeri msIoi).mpr (eof fun x hx => by
        have h6 : 0 < x := by linarith [mem_Ioi.mp hx]
        exact cac.mul (cac.cpow (continuousAt_id.neg.sub cac)
          (Or.inl (by simp [h6])))))
  have h7 : J 1 = ((1 - γ : ℝ) : ℂ) := by
    dsimp only [J]
    rw [← ifrac]
    trans ∫ x in Ioi (1 : ℝ), (((x - (⌊x⌋ : ℝ)) / x ^ 2 : ℝ) : ℂ)
    · refine sicf msIoi fun x hx => ?_
      have h6 : 0 < x := by linarith [mem_Ioi.mp hx]
      rw [show (-1 - 1 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow h6.le,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg h6.le, rpow_natCast, ← ofReal_mul, demi]
    · exact integral_ofReal
  let g (z : ℂ) : ℂ := z - z * (z - 1) * J z
  have h8 : ∀ z : ℂ, 0 < z.re → z ≠ 1 → (z - 1) * riemannZeta z = g z := fun z hz hz1 => by
    rw [zAbel hz hz1]; dsimp only [g, J, v0]; field_simp [szm hz1]
  have h9 : HasDerivAt g ↑γ 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (fun z : ℂ => (1 : ℂ) - z * J z) (𝓝[≠] 1) (𝓝 (1 - 1 * J 1)) :=
      (tcn.sub (continuousAt_id.tendsto.mul h0.tendsto)).mono_left nhdsWithin_le_nhds
    rw [one_mul, h7, show (1 : ℂ) - ((1 - γ : ℝ) : ℂ) = ↑γ by push_cast; ring] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    have ha : z - 1 ≠ 0 := szm hz
    simp only [slope_def_field, g, sub_self, mul_zero]; field_simp [ha]; ring
  have hb : Gammaℝ 1 = 1 := by
    rw [Gammaℝ_def, Complex.Gamma_one_half_eq, ← cpow_add _ _ (ozm pi_ne_zero),
      show (-(1 : ℂ) / 2 + 1 / 2) = 0 by ring, cpow_zero]
  have hc : Xi =ᶠ[𝓝 (1 : ℂ)] fun z => z * Gammaℝ z * g z := by
    filter_upwards [(isOpen_lt cc cre).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    by_cases hz1 : z = 1
    · subst hz1; simp [Xi, g, hb]
    · rw [Xiz hz hz1, ← h8 z hz hz1]; ring
  have hd : HasDerivAt (fun z => z * Gammaℝ z * g z)
      ((1 * Gammaℝ 1 + 1 * deriv Gammaℝ 1) * g 1 + (1 * Gammaℝ 1) * ↑γ) 1 :=
    ((hdid (1 : ℂ)).mul (dGr (by simp)).hasDerivAt).mul h9
  have he : deriv Xi 1 = 1 + logDeriv Gammaℝ 1 + ↑γ := by
    rw [hc.deriv_eq, hd.deriv, lda, hb]
    simp [g]
  rw [lda, Xi1, div_one, he, ldGr (by simp), digamma_one_half]
  have hf : log (4 * π) = 2 * log 2 + log π := by
    rw [log_mul (by norm_num) pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have hg : Complex.log 2 = (log 2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, ← oal (by norm_num)]
  rw [hf, hg]; push_cast; ring

/- Section 3: Zero-Counting, Landau `logDeriv riemannZeta` Bound, and Good Horizontal Lines -/

lemma divEq {f : ℂ → ℂ} {U : Set ℂ} (hf : AOn f U)
    (hnt : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤) {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor f U u = (ord f u : ℤ) := by
  rw [hf.meromorphicOn.divisor_apply hu, (hf u hu).meromorphicOrderAt_eq]
  have h0 : analyticOrderAt f u ≠ ⊤ := hnt u hu
  have h1 : analyticOrderAt f u = (ord f u : ℕ∞) := by
    unfold ord analyticOrderNatAt; exact (ENat.natCast_toNat h0).symm
  rw [h1]; simp

lemma divNe {f : ℂ → ℂ} {U : Set ℂ} (hf : AOn f U)
    (hnt : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤) {u : ℂ} :
    MeromorphicOn.divisor f U u ≠ 0 ↔ u ∈ U ∧ f u = 0 := by
  constructor
  · intro h4
    have hu : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain h4
    refine ⟨hu, ?_⟩
    rw [divEq hf hnt hu] at h4
    have h3 : ord f u ≠ 0 := by exact_mod_cast h4
    by_contra hfne
    exact h3 (by unfold ord analyticOrderNatAt; rw [(hf u hu).analyticOrderAt_eq_zero.mpr hfne]; rfl)
  · rintro ⟨hu, hf0⟩
    rw [divEq hf hnt hu]
    have h3 : ord f u ≠ 0 := fun h0 => by
      have h4 := hnt u hu
      have h5 : analyticOrderAt f u = 0 := by
        have h1 : analyticOrderAt f u = (ord f u : ℕ∞) := by
          unfold ord analyticOrderNatAt; exact (ENat.natCast_toNat h4).symm
        rw [h1, h0]; rfl
      exact (hf u hu).analyticOrderAt_eq_zero.mp h5 hf0
    exact_mod_cast h3

lemma extZ {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AOn f U)
    (hnt : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤) (hfin : (MeromorphicOn.divisor f U).support.Finite) :
    ∃ g : ℂ → ℂ, AOn g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, f z = (∏ ρ ∈ hfin.toFinset, (z - ρ) ^ ord f ρ) * g z := by
  obtain ⟨g₀, h7, h8, h9⟩ := hf.meromorphicOn.extract_zeros_poles
    (fun ⟨u, hu⟩ => by rw [(hf u hu).meromorphicOrderAt_eq]; intro ht; exact hnt u hu (by simpa using ht)) hfin
  refine ⟨g₀, h7, fun z hz => h8 ⟨z, hz⟩, fun z hz => ?_⟩
  let S := hfin.toFinset
  have h1 : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ U ∧ f ρ = 0 := fun ρ => by
    rw [sfmt, fmsu, divNe hf hnt]
  have h3 : ContinuousAt (fun w : ℂ => (∏ ρ ∈ S, (w - ρ) ^ ord f ρ) * g₀ w) z :=
    (continuous_finsetProd S fun ρ _ => (continuous_id.sub cc).pow _).continuousAt.mul (h7 z hz).continuousAt
  have h4 : ∀ᶠ w in 𝓝[≠] z, f w = (∏ ρ ∈ S, (w - ρ) ^ ord f ρ) * g₀ w := by
    have h5 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h9) z hz
    filter_upwards [h5, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hwU
    rcases hw with hw | hw
    · change f w = _ at hw
      rw [hw, Pi.smul_apply', smul_eq_mul]; congr 1
      have h6 : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) ⊆ S := by
        intro u hu; rw [Function.mem_mulSupport] at hu; rw [Finset.mem_coe, h1]
        by_contra hnot
        have h0 : MeromorphicOn.divisor f U u = 0 := by
          by_contra hne; exact hnot ((divNe hf hnt).mp hne)
        rw [h0, zpow_zero] at hu; exact hu rfl
      rw [finprod_eq_prod_of_mulSupport_subset _ h6, Finset.prod_apply]
      exact Finset.prod_congr rfl fun ρ hρ => by simp [divEq hf hnt ((h1 ρ).mp hρ).1]
    · exact False.elim (hw hwU)
  exact tnu ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((h3.tendsto.mono_left nhdsWithin_le_nhds).congr' (h4.mono fun _ h => h.symm))

lemma holLog {c : ℂ} {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh_diff : DOn h (ball c R))
    (hh_ne : ∀ z ∈ ball c R, h z ≠ 0) (hhc : h c = 1) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt L (logDeriv h z) z) ∧
      (∀ z ∈ ball c R, cexp (L z) = h z) := by
  have h0 : DOn (logDeriv h) (ball c R) := fun z hz => by
    have h1 := isOpen_ball.mem_nhds hz
    exact (((hh_diff.analyticOnNhd isOpen_ball).deriv z hz).differentiableAt.div
      (hh_diff.differentiableAt h1) (hh_ne z hz)).differentiableWithinAt
  obtain ⟨L, hLc, h9⟩ := (h0.isExactOn_ball).with_val_at c 0
  refine ⟨L, hLc, h9, fun z hz => ?_⟩
  let q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have h3 : ∀ w ∈ ball c R, HasDerivAt q 0 w := fun w hw => by
    have h4 : HasDerivAt h (deriv h w) w := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h5 := h4.mul ((h9 w hw).neg.cexp)
    refine h5.congr_deriv ?_
    rw [lda]; field_simp [hh_ne w hw]; ring
  have h6 : q z = q c :=
    (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (h3 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen isOpen_ball hw, (h3 w hw).hasFDerivAt.fderiv]; ext; simp)
      hz (Metric.mem_ball_self hR)
  have h7 : q c = 1 := by simp [q, hhc, hLc]
  rw [h7] at h6
  have h8 := ca (· * cexp (L z)) h6
  dsimp only [q] at h8
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at h8
  exact h8.symm

lemma blNorm {c ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - c‖ < R) (hz : z ∈ sphere c R) :
    ‖((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ = 1 := by
  have h0 : ‖z - c‖ = R := by simpa [mem_sphere, den] using hz
  have h1 : z ≠ ρ := fun h => by subst h; linarith
  have h3 : conj (z - c) * (z - c) = (R : ℂ) ^ 2 := by
    rw [mc, Complex.mul_conj, Complex.normSq_eq_norm_sq, h0]; push_cast; rfl
  have h4 : (R : ℂ) ^ 2 - conj (ρ - c) * (z - c) = conj (z - ρ) * (z - c) := by
    rw [← h3, ← sub_mul, ← map_sub]; congr 2; ring
  rw [h4, nd, nm, nm, nr_eq, aop hR,
    Complex.norm_conj, h0, mc R ‖z - ρ‖]
  exact div_self (mnz (norm_ne_zero_iff.mpr (szm h1)) hR.ne')

lemma ldProd {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hd : ∀ i ∈ s, DAt (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv]
  | @insert a t ha ih =>
    have h0 : (∏ i ∈ t, f i z) ≠ 0 :=
      fsp.mpr fun i hi => hne i (fmi hi)
    have h1 : DAt (fun w => ∏ i ∈ t, f i w) z :=
      dfp fun i hi => hd i (fmi hi)
    have h3 : (fun w => ∏ i ∈ insert a t, f i w) = (fun w => f a w * ∏ i ∈ t, f i w) := by
      ext w; exact Finset.prod_insert ha
    rw [h3, ldm z (hne a (fms0 a t)) h0
      (hd a (fms0 a t)) h1,
      ih (fun i hi => hd i (fmi hi)) (fun i hi => hne i (fmi hi)),
      Finset.sum_insert ha]

lemma aZBall {t : ℝ} (ht : 3 ≤ |t|) :
    AOn riemannZeta (closedBall (2 + (t : ℂ) * I) (7 / 4)) := fun z hz => by
  have hd : ‖z - (2 + (t : ℂ) * I)‖ ≤ 7 / 4 := mcb hz
  have him : |z.im - t| ≤ 7 / 4 := by have := (ailn _).trans hd; simpa using this
  have hzim : 1 ≤ |z.im| := by have := abs_sub_abs_le_abs_sub t z.im; rw [abs_sub_comm] at this; linarith
  have hz1 : z ≠ 1 := fun h => by rw [h, one_im, abs_zero] at hzim; linarith
  exact differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hz1)

lemma oZNe {z : ℂ} (hz1 : z ≠ 1) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  intro htop
  have h0 : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (Set.countable_singleton (1 : ℂ)).isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
      |>.isPreconnected
  have h1 : EqOn riemannZeta 0 {(1 : ℂ)}ᶜ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w hw => differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hw))
      h0 hz1 (analyticOrderAt_eq_top.mp htop)
  exact znz1 (by simp : (1 : ℝ) ≤ (2 : ℂ).re) (h1 (by norm_num : (2 : ℂ) ≠ 1))

lemma zRat :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, 3 ≤ |t| → ∀ z ∈ closedBall (2 + (t : ℂ) * I) (7 / 4),
      ‖riemannZeta z‖ / ‖riemannZeta (2 + (t : ℂ) * I)‖ ≤ exp (A₀ * log (|t| + 4)) := by
  refine ⟨4, by norm_num, fun t ht z hz => ?_⟩
  have hd : ‖z - (2 + (t : ℂ) * I)‖ ≤ 7 / 4 := mcb hz
  have h0 : |z.re - 2| ≤ 7 / 4 := by have := (arln _).trans hd; simpa using this
  have h1 : |z.im - t| ≤ 7 / 4 := by have := (ailn _).trans hd; simpa using this
  have h4 : 1 ≤ |z.im| := by have := abs_sub_abs_le_abs_sub t z.im; rw [abs_sub_comm] at this; linarith
  have h5 : |z.im| ≤ |t| + 2 := by have := abs_sub_abs_le_abs_sub z.im t; linarith
  have h6 : ‖riemannZeta z‖ ≤ 5 * (|t| + 6) :=
    (nzStrip (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h0).2]) h4).trans (by linarith)
  have h8 : (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + (t : ℂ) * I)‖ :=
    (rez2 t).trans (re_le_norm _)
  have h9 : exp (4 * log (|t| + 4)) = (|t| + 4) ^ 4 := by
    rw [show (4 : ℝ) * log (|t| + 4) = ((4 : ℕ) : ℝ) * log (|t| + 4) by norm_num,
      Real.exp_nat_mul, exp_log (by linarith [abs_nonneg t])]
  rw [h9]
  calc ‖riemannZeta z‖ / ‖riemannZeta (2 + (t : ℂ) * I)‖
      ≤ (5 * (|t| + 6)) / (1 / 4) := dld0 (by positivity) h6 (by norm_num) h8
    _ = 20 * (|t| + 6) := by ring
    _ ≤ (|t| + 4) ^ 4 := by
        have h7 : 7 ≤ |t| + 4 := by linarith
        have h2 : 49 ≤ (|t| + 4) ^ 2 := by nlinarith
        have h3 : 7 * (|t| + 4) ≤ (|t| + 4) ^ 2 := by nlinarith
        nlinarith [show (|t| + 4) ^ 4 = ((|t| + 4) ^ 2) ^ 2 by ring]

lemma zCnt :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ t : ℝ, 3 ≤ |t| →
      (∑ᶠ u, MeromorphicOn.divisor riemannZeta (closedBall (2 + (t : ℂ) * I) (13 / 8)) u : ℝ) ≤
        C_N * log (|t| + 4) := by
  obtain ⟨A₀, hA₀, hc⟩ := zRat
  have h0 : 0 < log ((7 / 4 : ℝ) / (13 / 8)) := lp (by norm_num)
  refine ⟨A₀ / log ((7 / 4 : ℝ) / (13 / 8)), by positivity, fun t ht => ?_⟩
  let c : ℂ := 2 + (t : ℂ) * I
  have h3 : riemannZeta c ≠ 0 := znz1 (by simp [c])
  let f : ℂ → ℂ := fun z => riemannZeta z / riemannZeta c
  have v0 : AOn riemannZeta (closedBall c (7 / 4)) := aZBall ht
  have h4 : AOn f (closedBall c |(7 / 4 : ℝ)|) := by
    rw [aop (by norm_num)]; exact v0.div analyticOnNhd_const fun _ _ => h3
  have h5 : f c ≠ 0 := by simp [f, h3]
  have h6 : (1 : ℝ) ≤ exp (A₀ * log (|t| + 4)) :=
    Real.one_le_exp (mnn (by linarith) (log_nonneg (by linarith)))
  have h7 : MeromorphicOn.divisor f (closedBall c (13 / 8)) =
      MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8)) := by
    ext u
    by_cases hu : u ∈ closedBall c (13 / 8)
    · have hu7 : u ∈ closedBall c (7 / 4) := cbscb (by norm_num) hu
      have h1 : MeromorphicOn f (closedBall c (13 / 8)) :=
        ((v0.mono (cbscb (by norm_num))).div analyticOnNhd_const fun _ _ => h3).meromorphicOn
      rw [h1.divisor_apply hu, (v0.mono (cbscb (by norm_num))).meromorphicOn.divisor_apply hu]
      have h8 : meromorphicOrderAt (fun _ : ℂ => (riemannZeta c)⁻¹) u = 0 :=
        analyticAt_const.meromorphicOrderAt_eq.trans (by rw [analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero h3)]; rfl)
      have h9 : f = (fun _ : ℂ => (riemannZeta c)⁻¹) * riemannZeta := by ext z; simp [f, div_eq_inv_mul]
      rw [h9, meromorphicOrderAt_mul analyticAt_const.meromorphicAt (v0 u hu7).meromorphicAt, h8, zero_add]
    · have h1 : MeromorphicOn.divisor f (closedBall c (13 / 8)) u = 0 := by
        by_contra hne; exact hu ((MeromorphicOn.divisor f _).supportWithinDomain hne)
      have h2 : MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8)) u = 0 := by
        by_contra hne; exact hu ((MeromorphicOn.divisor riemannZeta _).supportWithinDomain hne)
      rw [h1, h2]
  have hj := h4.sum_divisor_le (r := (13 / 8 : ℝ)) (R := (7 / 4 : ℝ))
    (M := exp (A₀ * log (|t| + 4))) (by norm_num) (by norm_num) h6 h5 (fun z hz => by
      have ha : z ∈ closedBall c (7 / 4) := by
        rw [show (7 / 4 : ℝ) = |(7 / 4 : ℝ)| by norm_num]
        exact Metric.sphere_subset_closedBall hz
      simpa [f, nd] using hc t ht z ha)
  rw [aop (by norm_num : (0 : ℝ) < 13 / 8), h7] at hj
  have hb : ‖f c‖ = 1 := by simp [f, div_self h3]
  rw [hb, div_one, log_exp] at hj
  calc (∑ᶠ u, MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8)) u : ℝ)
      = ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8)) u : ℤ) : ℝ) :=
        (map_finsum (Int.castRingHom ℝ) ((MeromorphicOn.divisor riemannZeta _).finiteSupport (isCompact_closedBall c _))).symm
    _ ≤ A₀ * log (|t| + 4) / log ((7 / 4 : ℝ) / (13 / 8)) := hj
    _ = A₀ / log ((7 / 4 : ℝ) / (13 / 8)) * log (|t| + 4) := by ring

lemma zLand :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ t : ℝ, 3 ≤ |t| →
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ∈ closedBall (2 + (t : ℂ) * I) (13 / 8)) ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ∈ closedBall (2 + (t : ℂ) * I) (8 / 5) → ρ ∈ S) ∧
        ((∑ ρ ∈ S, (ord riemannZeta ρ : ℝ)) ≤ C_L * log (|t| + 4)) ∧
        (∀ z ∈ closedBall (2 + (t : ℂ) * I) (31 / 20), riemannZeta z ≠ 0 →
          ‖logDeriv riemannZeta z - ∑ ρ ∈ S, (ord riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
            C_L * log (|t| + 4)) := by
  obtain ⟨A₀, hA₀, qo⟩ := zRat
  obtain ⟨C_N, qp, qq⟩ := zCnt
  refine ⟨max C_N (6000 * A₀ + 25 * C_N), by positivity, fun t ht => ?_⟩
  let c : ℂ := 2 + (t : ℂ) * I
  have h3 : riemannZeta c ≠ 0 := znz1 (by simp [c])
  have h4 := norm_pos_iff.mpr h3
  have v0 : AOn riemannZeta (closedBall c (7 / 4)) := aZBall ht
  have v1 : AOn riemannZeta (closedBall c (13 / 8)) :=
    v0.mono (cbscb (by norm_num))
  have v2 : ∀ z ∈ closedBall c (7 / 4), analyticOrderAt riemannZeta z ≠ ⊤ := fun z hz => by
    have hd := mcb hz
    have h5 : |z.im - t| ≤ 7 / 4 := by have := (ailn _).trans hd; simpa [c] using this
    have h6 : 1 ≤ |z.im| := by have := abs_sub_abs_le_abs_sub t z.im; rw [abs_sub_comm] at this; linarith
    exact oZNe (fun h => by rw [h, one_im, abs_zero] at h6; linarith)
  have h7 : (MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8))).support.Finite :=
    (MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8))).finiteSupport (isCompact_closedBall c _)
  let va : Finset ℂ := h7.toFinset
  let D : Finset ℝ := (va.image fun ρ => ‖ρ - c‖).filter (fun d => (8 / 5 : ℝ) < d)
  let F : Finset ℝ := insert (13 / 8 : ℝ) D
  have h8 : F.Nonempty := Finset.insert_nonempty _ _
  let m : ℝ := F.min' h8
  have h9 := Finset.min'_le F (13 / 8) (fms0 _ _)
  have ha : (8 / 5 : ℝ) < m := by
    rcases Finset.mem_insert.mp (Finset.min'_mem F h8) with h13 | hD
    · dsimp [m]; rw [h13]; norm_num
    · exact (Finset.mem_filter.mp hD).2
  let R₁ : ℝ := (8 / 5 + m) / 2
  let R₂ : ℝ := (R₁ + m) / 2
  have hb : (8 / 5 : ℝ) < R₁ := by dsimp [R₁]; linarith
  have hc : R₁ < R₂ := by dsimp [R₂, R₁]; linarith
  have he : R₂ < m := by dsimp [R₂, R₁]; linarith
  have hf : R₂ ≤ 13 / 8 := by dsimp [R₂, R₁]; linarith
  have hg : (0 : ℝ) < R₁ := by linarith
  have hh : ball c R₂ ⊆ closedBall c (13 / 8) :=
    bsb.trans (cbscb hf)
  have v3 : AOn riemannZeta (ball c R₂) := v1.mono hh
  have hi : ∀ z ∈ ball c R₂, analyticOrderAt riemannZeta z ≠ ⊤ := fun z hz =>
    v2 z (cbscb (by norm_num) (hh hz))
  have hj : ∀ z ∈ closedBall c (13 / 8), analyticOrderAt riemannZeta z ≠ ⊤ := fun z hz =>
    v2 z (cbscb (by norm_num) hz)
  have hk : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ∈ ball c R₂ → ‖ρ - c‖ ≤ 8 / 5 := fun ρ hρ0 hρb => by
    by_contra hgt; push Not at hgt
    have v4 : ρ ∈ closedBall c (13 / 8) := hh hρb
    have v5 : ρ ∈ va := by
      rw [sfmt, fmsu, divNe v1 hj]
      exact ⟨v4, hρ0⟩
    have hl : m ≤ ‖ρ - c‖ :=
      Finset.min'_le F _ (fmi (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ v5, hgt⟩))
    have hn : ‖ρ - c‖ < R₂ := by simpa [mem_ball, den] using hρb
    linarith
  have ho : (MeromorphicOn.divisor riemannZeta (ball c R₂)).support.Finite := by
    refine h7.subset fun u hu => ?_
    rw [fmsu, divNe v3 hi] at hu
    rw [fmsu, divNe v1 hj]
    exact ⟨hh hu.1, hu.2⟩
  let S : Finset ℂ := ho.toFinset
  have hp : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ ball c R₂ ∧ riemannZeta ρ = 0 := fun ρ => by
    rw [sfmt, fmsu, divNe v3 hi]
  have hq : ∀ ρ ∈ S, ‖ρ - c‖ ≤ 8 / 5 := fun ρ hρ =>
    hk ρ ((hp ρ).mp hρ).2 ((hp ρ).mp hρ).1
  have hr : (∑ ρ ∈ S, (ord riemannZeta ρ : ℝ)) ≤ C_N * log (|t| + 4) := by
    have hs : S ⊆ va := fun ρ hρ => by
      rw [sfmt, fmsu, divNe v1 hj]
      exact ⟨hh ((hp ρ).mp hρ).1, ((hp ρ).mp hρ).2⟩
    calc (∑ ρ ∈ S, (ord riemannZeta ρ : ℝ))
        ≤ ∑ ρ ∈ va, (ord riemannZeta ρ : ℝ) :=
          fslsn hs fun _ _ _ => ncn _
      _ = ∑ ρ ∈ va, (MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8)) ρ : ℝ) := by
          refine fsc rfl fun ρ hρ => ?_
          have v4 : ρ ∈ closedBall c (13 / 8) :=
            ((divNe v1 hj).mp (fmsu.mp ((sfmt h7).mp hρ))).1
          rw [divEq v1 hj v4]; simp
      _ = (∑ᶠ u, (MeromorphicOn.divisor riemannZeta (closedBall c (13 / 8)) u : ℝ)) := by
          symm
          exact finsum_eq_sum_of_support_subset _ fun u hu => by
            rw [Finset.mem_coe, sfmt, fmsu]
            intro h0; exact hu (by simp [h0])
      _ ≤ C_N * log (|t| + 4) := qq t ht
  obtain ⟨g₀, qr, qs, qt⟩ := extZ isOpen_ball v3 hi ho
  let Q : ℂ → ℂ := fun z => ∏ ρ ∈ S, (((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)) / (R₁ : ℂ)) ^ ord riemannZeta ρ
  let g : ℂ → ℂ := fun z => Q z * g₀ z
  have hv : ∀ ρ ∈ S, ∀ z ∈ closedBall c R₁, (R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c) ≠ 0 := fun ρ hρ z hz h0 => by
    have hx : (R₁ : ℂ) ^ 2 = conj (ρ - c) * (z - c) := sez.mp h0
    have h1 := ca norm hx
    rw [norm_pow, nr_eq, aop hg, nm, Complex.norm_conj] at h1
    have v6 : ‖ρ - c‖ < R₁ := lt_of_le_of_lt (hq ρ hρ) hb
    have hy := mcb hz
    nlinarith [nnn (z - c), nnn (ρ - c)]
  have hA : ∀ z ∈ closedBall c R₁, Q z ≠ 0 := fun z hz =>
    fsp.mpr fun ρ hρ => pnz _ (div_ne_zero (hv ρ hρ z hz) (ozm hg.ne'))
  have hB : AOn g (ball c R₂) := fun z hz =>
    (Finset.analyticAt_fun_prod S fun ρ _ =>
      (((analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).div
        analyticAt_const (ozm hg.ne')).pow _)).mul (qr z hz)
  have hC : DiffContOnCl ℂ g (ball c R₁) := by
    have hE : closedBall c R₁ ⊆ ball c R₂ := fun z hz => by
      have hF := mcb hz
      rw [mem_ball, den]; linarith
    refine ⟨(hB.mono (bsb.trans hE)).differentiableOn, ?_⟩
    rw [closure_ball c hg.ne']; exact (hB.mono hE).continuousOn
  have hG : ∀ z ∈ closedBall c R₁, g z ≠ 0 := fun z hz =>
    mnz (hA z hz) (qs z (by
      have hF := mcb hz
      rw [mem_ball, den]; linarith))
  have hH : ∀ z ∈ sphere c R₁, ‖g z‖ ≤ ‖riemannZeta c‖ * exp (A₀ * log (|t| + 4)) := fun z hz => by
    have hI : z ∈ closedBall c R₁ := Metric.sphere_subset_closedBall hz
    have hJ : z ∈ ball c R₂ := by
      have hF : ‖z - c‖ = R₁ := by simpa [mem_sphere, den] using hz
      rw [mem_ball, den]; linarith
    have hK : riemannZeta z = (∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^ ord riemannZeta ρ) * g z := by
      rw [qt z hJ]; dsimp [g, Q]; rw [← mul_assoc]; congr 1; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ hρ => by
        rw [← mul_pow]; congr 1
        rw [div_mul_div_comm, mul_assoc (R₁ : ℂ), mc ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)) (R₁ : ℂ),
          mul_div_mul_left _ _ (ozm hg.ne'),
          mul_div_cancel_right₀ _ (hv ρ hρ z hI)]
    have hL : ‖∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^ ord riemannZeta ρ‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun ρ hρ => by
        rw [norm_pow, blNorm hg (lt_of_le_of_lt (hq ρ hρ) hb) hz, one_pow]
    have hM : ‖riemannZeta z‖ = ‖g z‖ := by rw [hK, nm, hL, one_mul]
    rw [← hM]
    have h := qo t ht z (cbscb (by linarith) hI)
    rwa [div_le_iff₀ h4, mc] at h
  have hN : ∀ z ∈ closedBall c R₁, ‖g z‖ ≤ ‖riemannZeta c‖ * exp (A₀ * log (|t| + 4)) := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hC
      (fun w hw => by rw [frontier_ball c hg.ne'] at hw; exact hH w hw)
      (by rwa [closure_ball c hg.ne'])
  have hO : ‖riemannZeta c‖ ≤ ‖g c‖ := by
    have v7 : riemannZeta c = (∏ ρ ∈ S, ((c - ρ) / (R₁ : ℂ)) ^ ord riemannZeta ρ) * g c := by
      rw [qt c (Metric.mem_ball_self (by linarith))]; dsimp [g, Q]; rw [← mul_assoc]; congr 1
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun ρ _ => by
        rw [← mul_pow]; congr 1; simp [sub_self, mul_zero, sub_zero, sq]; field_simp [ozm hg.ne']
    have hP : ‖∏ ρ ∈ S, ((c - ρ) / (R₁ : ℂ)) ^ ord riemannZeta ρ‖ ≤ 1 := by
      rw [norm_prod]; refine Finset.prod_le_one (fun _ _ => nnn _) fun ρ hρ => ?_
      rw [norm_pow, nd, nr_eq, aop hg, norm_sub_rev]
      exact pow_le_one₀ (by positivity) ((div_le_one hg).mpr (le_trans (hq ρ hρ) hb.le))
    rw [v7, nm]; exact mlol (nnn _) hP
  let h : ℂ → ℂ := fun z => g z / g c
  have hQ : g c ≠ 0 := hG c (Metric.mem_closedBall_self hg.le)
  obtain ⟨L, hLc, qu, qv⟩ := holLog hg (hC.differentiableOn.div_const (g c))
    (fun z hz => div_ne_zero (hG z (bsb hz)) hQ) (div_self hQ)
  let A : ℝ := A₀ * log (|t| + 4)
  have hR : 0 < log (|t| + 4) := lp (by linarith)
  have hS : 0 < A := mul_pos (by linarith) hR
  have hT : ∀ z ∈ ball c R₁, (L z).re ≤ A := fun z hz => by
    have hU : exp (L z).re = ‖h z‖ := by rw [← norm_exp, qv z hz]
    have hV : ‖h z‖ ≤ exp A := by
      dsimp [h]; rw [nd]
      calc ‖g z‖ / ‖g c‖ ≤ (‖riemannZeta c‖ * exp A) / ‖riemannZeta c‖ :=
            dld0 (by positivity) (hN z (bsb hz)) h4 hO
        _ = exp A := mul_div_cancel_left₀ _ h4.ne'
    rw [← exp_le_exp, hU]; exact hV
  have hW : ∀ z ∈ closedBall c (157 / 100), ‖L z‖ ≤ 105 * A := fun z hz => by
    let L0 : ℂ → ℂ := fun w => L (c + w)
    have hX : DOn L0 (ball 0 (8 / 5)) := fun w hw => by
      have hY : c + w ∈ ball c R₁ := by
        rw [mem_ball, den, add_sub_cancel_left]
        have : ‖w‖ < 8 / 5 := mem_ball_zero_iff.mp hw
        linarith
      exact ((qu (c + w) hY).comp w ((hdid w).const_add c)).differentiableAt.differentiableWithinAt
    have hZ : Set.MapsTo L0 (ball 0 (8 / 5)) {w : ℂ | w.re ≤ A} := fun w hw => by
      have hY : c + w ∈ ball c R₁ := by
        rw [mem_ball, den, add_sub_cancel_left]
        have : ‖w‖ < 8 / 5 := mem_ball_zero_iff.mp hw
        linarith
      exact hT (c + w) hY
    have q0 := mcb hz
    have q1 := Complex.borelCaratheodory_zero (z := z - c) hS hX hZ (by norm_num)
      (by rw [mem_ball, dist_zero_right]; linarith) (by simp [L0, hLc])
    have q2 : L0 (z - c) = L z := by simp [L0]
    rw [q2] at q1
    calc ‖L z‖ ≤ 2 * A * ‖z - c‖ / (8 / 5 - ‖z - c‖) := q1
      _ ≤ 2 * A * (157 / 100) / (8 / 5 - 157 / 100) := dld0 (by positivity) (by nlinarith) (by norm_num) (by linarith)
      _ ≤ 105 * A := by rw [show 2 * A * (157 / 100) / (8 / 5 - 157 / 100) = (314 / 3) * A by ring]; linarith
  have q3 : ∀ z ∈ closedBall c (31 / 20), ‖logDeriv g z‖ ≤ 5250 * A := fun z hz => by
    have q4 : z ∈ ball c R₁ := by
      have : ‖z - c‖ ≤ 31 / 20 := mcb hz
      rw [mem_ball, den]; linarith
    have q5 : deriv L z = logDeriv g z := by
      rw [(qu z q4).deriv, lda, lda, deriv_div_const, div_div_div_cancel_right₀ hQ]
    rw [← q5]
    have q6 : closedBall z (1 / 50) ⊆ closedBall c (157 / 100) := fun w hw => by
      have h1 := mcb hw
      have h2 := mcb hz
      rw [mem_closedBall, den]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := nal _ _
        _ ≤ 157 / 100 := by linarith
    have q7 : DiffContOnCl ℂ L (ball z (1 / 50)) := by
      have q8 : DOn L (closedBall z (1 / 50)) := fun w hw => by
        have hY : w ∈ ball c R₁ := by
          have : ‖w - c‖ ≤ 157 / 100 := by simpa [mem_closedBall, den] using q6 hw
          rw [mem_ball, den]; linarith
        exact (qu w hY).differentiableAt.differentiableWithinAt
      refine ⟨q8.mono bsb, ?_⟩
      rw [closure_ball z (by norm_num)]; exact q8.continuousOn
    have q9 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1 / 50) (C := 105 * A)
      (by norm_num) q7 fun w hw => hW w (q6 (Metric.sphere_subset_closedBall hw))
    linarith
  refine ⟨S, fun ρ hρ => ⟨((hp ρ).mp hρ).2, hh ((hp ρ).mp hρ).1⟩,
    fun ρ hρ0 v4 => (hp ρ).mpr ⟨by
      have v8 : ‖ρ - c‖ ≤ 8 / 5 := by simpa [mem_closedBall, den] using v4
      rw [mem_ball, den]; linarith, hρ0⟩,
    hr.trans (mlr (le_max_left _ _) hR.le), fun z hz hz_ne => ?_⟩
  have qa : z ∈ ball c R₂ := by
    have : ‖z - c‖ ≤ 31 / 20 := mcb hz
    rw [mem_ball, den]; linarith
  have qb : z ∈ closedBall c R₁ := by
    have : ‖z - c‖ ≤ 31 / 20 := mcb hz
    rw [mem_closedBall, den]; linarith
  have qc : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => by
    rw [sez.mp h0] at hz_ne; exact hz_ne ((hp ρ).mp hρ).2
  let m₀ := ord riemannZeta
  let Dρ (ρ w : ℂ) : ℂ := (R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)
  have v9 {u : ℂ → ℂ} {u' : ℂ} (k : ℕ) (hd : HasDerivAt u u' z) (hne : u z ≠ 0) :
      logDeriv (fun w => u w ^ k) z = (k : ℂ) * u' / u z := by
    rw [lda, (hd.fun_pow k).deriv]
    cases k with | zero => simp | succ m => rw [Nat.succ_sub_one, pow_succ]; field_simp [hne, pnz m hne]
  have h1 : logDeriv riemannZeta z = (∑ ρ ∈ S, (m₀ ρ : ℂ) / (z - ρ)) + logDeriv g₀ z := by
    have qd : riemannZeta =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ m₀ ρ) * g₀ w := by
      filter_upwards [isOpen_ball.mem_nhds qa] with w hw; exact qt w hw
    rw [lda, qd.deriv_eq, qd.eq_of_nhds, ← lda,
      ldm (f := fun w => ∏ ρ ∈ S, (w - ρ) ^ m₀ ρ) (g := g₀) z
        (fsp.mpr fun ρ hρ => pnz _ (qc ρ hρ)) (qs z qa)
        (dfp fun ρ _ => (da_id.sub_const ρ).fun_pow _) (qr z qa).differentiableAt,
      ldProd S (f := fun ρ w => (w - ρ) ^ m₀ ρ) (fun ρ _ => (da_id.sub_const ρ).fun_pow _)
        (fun ρ hρ => pnz _ (qc ρ hρ))]
    congr 1; refine fsc rfl fun ρ hρ => ?_
    rw [v9 (m₀ ρ) ((hasDerivAt_id' z).sub_const ρ) (qc ρ hρ), mul_one]
  have qe : logDeriv g z = (∑ ρ ∈ S, -(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z) + logDeriv g₀ z := by
    have qf : DAt Q z := dfp fun ρ _ => (((da_c _).sub ((da_c _).mul (da_id.sub_const c))).div_const _).fun_pow _
    rw [show g = fun w => Q w * g₀ w from rfl,
      ldm (f := Q) (g := g₀) z (hA z qb) (qs z qa) qf (qr z qa).differentiableAt,
      show logDeriv Q z = ∑ ρ ∈ S, logDeriv (fun w => (Dρ ρ w / (R₁ : ℂ)) ^ m₀ ρ) z from
        ldProd S (f := fun ρ w => (Dρ ρ w / (R₁ : ℂ)) ^ m₀ ρ)
          (fun ρ _ => (((da_c _).sub ((da_c _).mul (da_id.sub_const c))).div_const _).fun_pow _)
          (fun ρ hρ => pnz _ (div_ne_zero (hv ρ hρ z qb) (ozm hg.ne')))]
    congr 1; refine fsc rfl fun ρ hρ => ?_
    have qh : HasDerivAt (fun w => Dρ ρ w / (R₁ : ℂ)) (-conj (ρ - c) / (R₁ : ℂ)) z :=
      (by simpa [Dρ] using ((hdid z).sub_const c).const_mul (conj (ρ - c)) |>.const_sub ((R₁ : ℂ) ^ 2) :
        HasDerivAt (Dρ ρ) (-conj (ρ - c)) z).div_const (R₁ : ℂ)
    rw [v9 (m₀ ρ) qh (div_ne_zero (hv ρ hρ z qb) (ozm hg.ne'))]
    field_simp [ozm hg.ne', hv ρ hρ z qb]
  rw [show logDeriv riemannZeta z - ∑ ρ ∈ S, (m₀ ρ : ℂ) / (z - ρ) =
      logDeriv g z - ∑ ρ ∈ S, -(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z by rw [h1, qe]; ring]
  have qk : ‖∑ ρ ∈ S, -(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z‖ ≤ 20 * C_N * log (|t| + 4) := by
    refine (norm_sum_le _ _).trans ?_
    have ql : ∀ ρ ∈ S, ‖-(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z‖ ≤ 20 * (m₀ ρ : ℝ) := fun ρ hρ => by
      rw [nd, nm, nn, cnnc, Complex.norm_conj]
      have h2 := hq ρ hρ
      have hy := mcb hz
      have qm : (2 / 25 : ℝ) ≤ ‖Dρ ρ z‖ := by
        have h3 := norm_sub_norm_le ((R₁ : ℂ) ^ 2) (conj (ρ - c) * (z - c))
        rw [norm_pow, nr_eq, aop hg, nm, Complex.norm_conj] at h3; nlinarith [nnn (ρ - c), nnn (z - c)]
      exact (dld0 (by positivity) (mll h2 (ncn _)) (by norm_num) qm).trans_eq (by ring)
    calc ∑ ρ ∈ S, ‖-(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z‖
        ≤ ∑ ρ ∈ S, 20 * (m₀ ρ : ℝ) := fsl ql
      _ = 20 * ∑ ρ ∈ S, (m₀ ρ : ℝ) := (fms _ _ _).symm
      _ ≤ 20 * (C_N * log (|t| + 4)) := mll hr (by norm_num)
      _ = 20 * C_N * log (|t| + 4) := by ring
  calc ‖logDeriv g z - ∑ ρ ∈ S, -(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z‖
      ≤ ‖logDeriv g z‖ + ‖∑ ρ ∈ S, -(m₀ ρ : ℂ) * conj (ρ - c) / Dρ ρ z‖ := nsl _ _
    _ ≤ 5250 * A + 20 * C_N * log (|t| + 4) := ala (q3 z hz) qk
    _ ≤ max C_N (6000 * A₀ + 25 * C_N) * log (|t| + 4) := by
        have hl := le_max_right C_N (6000 * A₀ + 25 * C_N); dsimp [A]; nlinarith [hR]

lemma exAv (Y : Finset ℝ) (a : ℝ) :
    ∃ T : ℝ, a < T ∧ T < a + 1 / 4 ∧
      ∀ y ∈ Y, (1 : ℝ) / (8 * ((Y.card : ℝ) + 1)) ≤ |T - y| := by
  let M : ℕ := Y.card
  let J : ℕ → Set ℝ := fun k => Ioo (a + (k : ℝ) / (4 * ((M : ℝ) + 1))) (a + ((k : ℝ) + 1) / (4 * ((M : ℝ) + 1)))
  have hM : (0 : ℝ) < 4 * ((M : ℝ) + 1) := by positivity
  have h0 : ∀ j k : ℕ, j ≠ k → Disjoint (J j) (J k) := fun j k hjk => by
    rw [Set.disjoint_left]; intro x hxj hxk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have : a + ((j : ℝ) + 1) / (4 * ((M : ℝ) + 1)) ≤ a + (k : ℝ) / (4 * ((M : ℝ) + 1)) :=
        ala le_rfl (dldr hj1 hM.le)
      linarith [hxj.2, hxk.1]
    · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      have : a + ((k : ℝ) + 1) / (4 * ((M : ℝ) + 1)) ≤ a + (j : ℝ) / (4 * ((M : ℝ) + 1)) :=
        ala le_rfl (dldr hk1 hM.le)
      linarith [hxj.1, hxk.2]
  have h3 : ∃ k ∈ fr (M + 1), ∀ y ∈ Y, y ∉ J k := by
    by_contra hall; push Not at hall; choose f hfY hfJ using hall
    have h4 := Finset.card_le_card_of_injOn (s := fr (M + 1)) (t := Y)
      (fun k => if hk : k ∈ fr (M + 1) then f k hk else 0)
      (fun k hk => by
        rw [Finset.mem_coe] at hk ⊢; dsimp only
        rw [dif_pos hk]; exact hfY k hk)
      (fun p hp q hq hpq => by
        rw [Finset.mem_coe] at hp hq; dsimp only at hpq
        rw [dif_pos hp, dif_pos hq] at hpq
        by_contra hne; have h1 := hfJ p hp; rw [hpq] at h1
        exact Set.disjoint_left.mp (h0 p q hne) h1 (hfJ q hq))
    rw [Finset.card_range] at h4; omega
  obtain ⟨k, h6, h7⟩ := h3
  have h5 : k < M + 1 := fmr.mp h6
  let T : ℝ := a + ((k : ℝ) + 1 / 2) / (4 * ((M : ℝ) + 1))
  refine ⟨T, by linarith [div_pos (show (0 : ℝ) < (k : ℝ) + 1 / 2 by positivity) hM], ?_, fun y hy => ?_⟩
  · have hk1 : (k : ℝ) + 1 / 2 < (M : ℝ) + 1 := by
      have hk' : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast h5
      linarith
    have : ((k : ℝ) + 1 / 2) / (4 * ((M : ℝ) + 1)) < 1 / 4 := by rw [div_lt_div_iff₀ hM (by norm_num)]; linarith
    linarith
  · have hnot := h7 y hy
    simp only [J, mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · have hsub : (1 : ℝ) / (8 * ((M : ℝ) + 1)) ≤ T - y := by
        dsimp [T]; have : (1 : ℝ) / (8 * ((M : ℝ) + 1)) = ((k : ℝ) + 1 / 2) / (4 * ((M : ℝ) + 1)) - (k : ℝ) / (4 * ((M : ℝ) + 1)) := by
          field_simp; ring
        linarith
      exact hsub.trans (le_abs_self _)
    · have hsub : (1 : ℝ) / (8 * ((M : ℝ) + 1)) ≤ y - T := by
        dsimp [T]; have : (1 : ℝ) / (8 * ((M : ℝ) + 1)) = ((k : ℝ) + 1) / (4 * ((M : ℝ) + 1)) - ((k : ℝ) + 1 / 2) / (4 * ((M : ℝ) + 1)) := by
          field_simp; ring
        linarith
      exact hsub.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

lemma exGood :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ n : ℕ,
      ∃ T : ℝ, (n : ℝ) + 4 < T ∧ T < (n : ℝ) + 4 + 1 / 4 ∧
        (∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
        (∀ σ ∈ Icc (-1 : ℝ) 2,
          ‖logDeriv Xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C_H * (log (T + 4)) ^ 2 ∧
          ‖logDeriv Xi ((σ : ℂ) - (T : ℂ) * I)‖ ≤ C_H * (log (T + 4)) ^ 2) := by
  obtain ⟨C_L, hF, hL⟩ := zLand
  obtain ⟨C_G, hH, hG⟩ := nldGr
  refine ⟨C_L + 8 * C_L * (C_L + 1) + C_G + 3, by positivity, fun n => ?_⟩
  let t : ℝ := (n : ℝ) + 4
  have h3 : 3 ≤ |t| := by rw [aop (by positivity : (0 : ℝ) < t)]; dsimp [t]; linarith [ncnr n]
  obtain ⟨S, hI, hJ, hK, hM⟩ := hL t h3
  obtain ⟨T, hT1, hT2, hN⟩ := exAv (S.image Complex.im) t
  have h4 : 4 < T := by linarith [ncnr n]
  have h5 : 1 ≤ log (T + 4) := by
    have := exp_one_lt_d9; rw [← log_exp 1]; exact lll (exp_pos 1) (by linarith)
  have h6 : log (|t| + 4) ≤ log (T + 4) := by
    rw [aop (by positivity : (0 : ℝ) < t)]
    exact lll (by positivity) (by linarith)
  have h7 : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ((σ : ℂ) + (T : ℂ) * I) ∈ closedBall (2 + (t : ℂ) * I) (31 / 20) := fun σ hσ => by
    rw [mem_closedBall, den]
    have h8 : ‖((σ : ℂ) + (T : ℂ) * I) - (2 + (t : ℂ) * I)‖ ^ 2 ≤ (31 / 20 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp
      have h1 : (σ - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [hσ.1, hσ.2]
      have h2 : (T - t) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hT1, hT2]
      linarith
    nlinarith [nnn (((σ : ℂ) + (T : ℂ) * I) - (2 + (t : ℂ) * I))]
  have h9 : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := fun σ hσ h0 => by
    have hm : ((σ : ℂ) + (T : ℂ) * I) ∈ S := hJ _ h0 (cbscb (by norm_num) (h7 σ hσ))
    have ha := hN (((σ : ℂ) + (T : ℂ) * I).im) (Finset.mem_image_of_mem _ hm)
    have h0' : |T - ((σ : ℂ) + (T : ℂ) * I).im| = 0 := by simp
    rw [h0'] at ha
    linarith [div_pos one_pos (show (0 : ℝ) < 8 * (((S.image Complex.im).card : ℝ) + 1) by positivity)]
  have hb : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T := fun ρ hρ => by
    have hc : ∀ w : ℂ, Xi w = 0 → w.im ≠ T := fun w hw hwi => by
      rcases le_total (1 / 2 : ℝ) w.re with hge | hle
      · have he := (Xiz0 w).mp hw
        have hd : w = ((w.re : ℂ) + (T : ℂ) * I) := by rw [← hwi]; exact (re_add_im w).symm
        exact h9 w.re ⟨hge, by linarith [he.2.1]⟩ (hd ▸ he.2.2)
      · have hw' : Xi (1 - w) = 0 := by rw [Xi1s]; exact hw
        have hw'' : Xi (conj (1 - w)) = 0 := by rw [Xic, hw', _root_.map_zero]
        have he := (Xiz0 (conj (1 - w))).mp hw''
        have hf' : (conj (1 - w)).re ∈ Icc (1 / 2 : ℝ) 2 := ⟨by simp; linarith, by simp; linarith [(Xiz0 w).mp hw |>.1]⟩
        have hh' : (conj (1 - w)).im = T := by simp [hwi]
        have hd : conj (1 - w) = (((conj (1 - w)).re : ℂ) + (T : ℂ) * I) := by rw [← hh']; exact (re_add_im _).symm
        exact h9 (conj (1 - w)).re hf' (hd ▸ he.2.2)
    refine ⟨hc ρ hρ, fun hneg => hc (conj ρ) (by rw [Xic, hρ, _root_.map_zero]) (by simp [hneg])⟩
  have hi : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      ‖logDeriv Xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ (C_L + 8 * C_L * (C_L + 1) + C_G + 3) * (log (T + 4)) ^ 2 := fun σ hσ => by
    let z : ℂ := (σ : ℂ) + (T : ℂ) * I
    have hj : riemannZeta z ≠ 0 := h9 σ hσ
    have hk : ((S.image Complex.im).card : ℝ) ≤ C_L * log (T + 4) := by
      have h1 : ((S.image Complex.im).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have h2 : (S.card : ℝ) ≤ ∑ ρ ∈ S, (ord riemannZeta ρ : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine fsl fun ρ hρ => ?_
        have hn : 1 ≤ ord riemannZeta ρ := by
          by_contra hlt; push Not at hlt
          have h0 : ord riemannZeta ρ = 0 := by omega
          have v0 : ρ ∈ closedBall (2 + (t : ℂ) * I) (7 / 4) :=
            cbscb (by norm_num) (hI ρ hρ).2
          have v1 : ρ ≠ 1 := fun h => by
            have := (ailn (ρ - (2 + (t : ℂ) * I))).trans (by simpa [mem_closedBall, den] using v0)
            rw [h] at this; simp at this; rw [aop (by positivity : (0 : ℝ) < t)] at h3; linarith [(abs_le.mp this).1, (abs_le.mp this).2]
          have ho := oZNe v1
          have hv : analyticOrderAt riemannZeta ρ = 0 := by
            have : analyticOrderAt riemannZeta ρ = (ord riemannZeta ρ : ℕ∞) := by
              unfold ord analyticOrderNatAt; exact (ENat.natCast_toNat ho).symm
            rw [this, h0]; rfl
          exact ((aZBall h3 ρ v0).analyticOrderAt_eq_zero.mp hv) (hI ρ hρ).1
        exact_mod_cast hn
      exact h1.trans (h2.trans (hK.trans (mll h6 hF.le)))
    have hp : ‖∑ ρ ∈ S, (ord riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
        8 * C_L * (C_L + 1) * (log (T + 4)) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hq : ∀ ρ ∈ S, ‖(ord riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
          8 * (C_L + 1) * log (T + 4) * (ord riemannZeta ρ : ℝ) := fun ρ hρ => by
        rw [nd, cnnc]
        have ha : (1 : ℝ) / (8 * (((S.image Complex.im).card : ℝ) + 1)) ≤ ‖z - ρ‖ := by
          calc (1 : ℝ) / (8 * (((S.image Complex.im).card : ℝ) + 1)) ≤ |T - ρ.im| := hN ρ.im (Finset.mem_image_of_mem _ hρ)
            _ = |(z - ρ).im| := by simp [z]
            _ ≤ ‖z - ρ‖ := ailn _
        have hr : 0 < (1 : ℝ) / (8 * (((S.image Complex.im).card : ℝ) + 1)) := by positivity
        calc (ord riemannZeta ρ : ℝ) / ‖z - ρ‖
            ≤ (ord riemannZeta ρ : ℝ) / ((1 : ℝ) / (8 * (((S.image Complex.im).card : ℝ) + 1))) :=
              dldl (ncn _) hr ha
          _ = 8 * (((S.image Complex.im).card : ℝ) + 1) * (ord riemannZeta ρ : ℝ) := by
              rw [div_div_eq_mul_div, div_one]; ring
          _ ≤ 8 * (C_L * log (T + 4) + log (T + 4)) * (ord riemannZeta ρ : ℝ) := by
              nlinarith [ncnr (ord riemannZeta ρ)]
          _ = 8 * (C_L + 1) * log (T + 4) * (ord riemannZeta ρ : ℝ) := by ring
      calc ∑ ρ ∈ S, ‖(ord riemannZeta ρ : ℂ) / (z - ρ)‖
          ≤ ∑ ρ ∈ S, 8 * (C_L + 1) * log (T + 4) * (ord riemannZeta ρ : ℝ) := fsl hq
        _ = 8 * (C_L + 1) * log (T + 4) * ∑ ρ ∈ S, (ord riemannZeta ρ : ℝ) := (fms _ _ _).symm
        _ ≤ 8 * (C_L + 1) * log (T + 4) * (C_L * log (T + 4)) :=
            mll (hK.trans (mll h6 hF.le)) (by positivity)
        _ = 8 * C_L * (C_L + 1) * (log (T + 4)) ^ 2 := by ring
    have v2 : ‖logDeriv riemannZeta z‖ ≤ (C_L + 8 * C_L * (C_L + 1)) * (log (T + 4)) ^ 2 := by
      have h1 := (hM z (h7 σ hσ) hj).trans (mll h6 hF.le)
      have h2 := norm_le_norm_sub_add (logDeriv riemannZeta z) (∑ ρ ∈ S, (ord riemannZeta ρ : ℂ) / (z - ρ))
      nlinarith [h1, h2, hp, h5]
    have hs : 2 ≤ ‖z‖ := by have := ailn z; simp [z, aop (by linarith : 0 < T)] at this; linarith
    have ht : z ≠ 1 := fun h => by have := ca im h; simp [z] at this; linarith
    rw [ldXieq (by simp [z]; linarith [hσ.1]) ht hj]
    have hu : ‖(1 : ℂ) / z‖ ≤ 1 := by rw [nd, norm_one]; exact dlo (by linarith) (by positivity)
    have hx : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
      rw [nd, norm_one]
      have : 1 ≤ ‖z - 1‖ := by have := ailn (z - 1); simp [z, aop (by linarith : 0 < T)] at this; linarith
      exact dlo this (by positivity)
    have hy : ‖logDeriv Gammaℝ z‖ ≤ (C_G + 1) * log (T + 4) := by
      have hg := hG z (by simp [z]; linarith [hσ.1]) hs
      have hz := nal (logDeriv Gammaℝ z - (1 / 2 : ℂ) * (log (‖z‖ / 2) : ℂ)) ((1 / 2 : ℂ) * (log (‖z‖ / 2) : ℂ))
      rw [sub_add_cancel, nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, nr_eq,
        aon (log_nonneg (by linarith))] at hz
      have hA : ‖z‖ / 2 ≤ T + 4 := by
        have := nlri z; simp [z, aop (by linarith [hσ.1] : 0 < σ), aop (by linarith : 0 < T)] at this
        linarith [hσ.2]
      have hl : log (‖z‖ / 2) ≤ log (T + 4) := lll (by linarith) hA
      nlinarith [h5]
    have t1 := nal (1 / z + 1 / (z - 1) + logDeriv Gammaℝ z) (logDeriv riemannZeta z)
    have t2 := nal (1 / z + 1 / (z - 1)) (logDeriv Gammaℝ z)
    have t3 := nal (1 / z) (1 / (z - 1))
    have hB : 1 ≤ (log (T + 4)) ^ 2 := by nlinarith
    have hC : log (T + 4) ≤ (log (T + 4)) ^ 2 := by nlinarith
    nlinarith [h5, hH]
  refine ⟨T, hT1, hT2, hb, fun σ hσ => ?_⟩
  rcases le_total (1 / 2 : ℝ) σ with hge | hle
  · have hn := hi σ ⟨hge, hσ.2⟩
    refine ⟨hn, ?_⟩
    rw [show (σ : ℂ) - (T : ℂ) * I = conj ((σ : ℂ) + (T : ℂ) * I) by simp [sub_eq_add_neg], ldXic, Complex.norm_conj]
    exact hn
  · have hn := hi (1 - σ) ⟨by linarith, by linarith [hσ.1]⟩
    have hD : (σ : ℂ) + (T : ℂ) * I = 1 - conj (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) := by
      apply Complex.ext <;> simp
    have hE : (σ : ℂ) - (T : ℂ) * I = 1 - (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) := by
      apply Complex.ext <;> simp
    refine ⟨?_, ?_⟩
    · rw [hD, ldXi1s, nn, ldXic, Complex.norm_conj]; exact hn
    · rw [hE, ldXi1s, nn]; exact hn

/- Section 4: Rectangle Contour Integration and Exact RH Zero Sum -/

def rI (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f (x + y₁ * I)) - (∫ x in x₁..x₂, f (x + y₂ * I))) +
    I * (∫ y in y₁..y₂, f (x₂ + y * I)) - I * (∫ y in y₁..y₂, f (x₁ + y * I))

lemma rI0 {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hf : DOn f (Icc x₁ x₂ ×ℂ Icc y₁ y₂)) :
    rI f x₁ x₂ y₁ y₂ = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (x₁ + y₁ * I) (x₂ + y₂ * I) (by
    simpa [uiol hx, uiol hy] using hf)
  simpa [rI, smul_eq_mul] using h

lemma rIcg {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hbot : ∀ x ∈ Icc x₁ x₂, f (x + y₁ * I) = g (x + y₁ * I))
    (htop : ∀ x ∈ Icc x₁ x₂, f (x + y₂ * I) = g (x + y₂ * I))
    (hright : ∀ y ∈ Icc y₁ y₂, f (x₂ + y * I) = g (x₂ + y * I))
    (hleft : ∀ y ∈ Icc y₁ y₂, f (x₁ + y * I) = g (x₁ + y * I)) :
    rI f x₁ x₂ y₁ y₂ = rI g x₁ x₂ y₁ y₂ := by
  unfold rI
  rw [iicg (fun x h => hbot x (by rwa [uiol hx] at h)),
    iicg (fun x h => htop x (by rwa [uiol hx] at h)),
    iicg (fun y h => hright y (by rwa [uiol hy] at h)),
    iicg (fun y h => hleft y (by rwa [uiol hy] at h))]

lemma iiSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (fms0 i t)).add (ih fun j hj => h j (fmi hj))

abbrev RII (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y₁ * I)) volume x₁ x₂ ∧
  IntervalIntegrable (fun x : ℝ => f (x + y₂ * I)) volume x₁ x₂ ∧
  IntervalIntegrable (fun y : ℝ => f (x₂ + y * I)) volume y₁ y₂ ∧
  IntervalIntegrable (fun y : ℝ => f (x₁ + y * I)) volume y₁ y₂

lemma RII.add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hf : RII f x₁ x₂ y₁ y₂) (hg : RII g x₁ x₂ y₁ y₂) :
    RII (fun z => f z + g z) x₁ x₂ y₁ y₂ :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

lemma RII.neg {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hf : RII f x₁ x₂ y₁ y₂) :
    RII (fun z => -f z) x₁ x₂ y₁ y₂ := ⟨hf.1.neg, hf.2.1.neg, hf.2.2.1.neg, hf.2.2.2.neg⟩

lemma RII.const_mul {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (c : ℂ) (hf : RII f x₁ x₂ y₁ y₂) :
    RII (fun z => c * f z) x₁ x₂ y₁ y₂ :=
  ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩

lemma RII.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : ∀ i ∈ s, RII (f i) x₁ x₂ y₁ y₂) : RII (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ :=
  ⟨iiSum s fun i hi => (h i hi).1,
   iiSum s fun i hi => (h i hi).2.1,
   iiSum s fun i hi => (h i hi).2.2.1,
   iiSum s fun i hi => (h i hi).2.2.2⟩

lemma RII.of_contOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (h1 : ContinuousOn (fun x : ℝ => f (x + y₁ * I)) (Icc x₁ x₂))
    (h2 : ContinuousOn (fun x : ℝ => f (x + y₂ * I)) (Icc x₁ x₂))
    (h3 : ContinuousOn (fun y : ℝ => f (x₂ + y * I)) (Icc y₁ y₂))
    (h4 : ContinuousOn (fun y : ℝ => f (x₁ + y * I)) (Icc y₁ y₂)) : RII f x₁ x₂ y₁ y₂ :=
  ⟨(uiol hx ▸ h1).intervalIntegrable, (uiol hx ▸ h2).intervalIntegrable,
   (uiol hy ▸ h3).intervalIntegrable, (uiol hy ▸ h4).intervalIntegrable⟩

lemma RII.of_diffOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hf : DOn f (Icc x₁ x₂ ×ℂ Icc y₁ y₂)) : RII f x₁ x₂ y₁ y₂ :=
  RII.of_contOn hx hy
    (hf.continuousOn.comp (by fun_prop) fun x hm => ⟨by simpa using hm, by simp [hy]⟩)
    (hf.continuousOn.comp (by fun_prop) fun x hm => ⟨by simpa using hm, by simp [hy]⟩)
    (hf.continuousOn.comp (by fun_prop) fun y hm => ⟨by simp [hx], by simpa using hm⟩)
    (hf.continuousOn.comp (by fun_prop) fun y hm => ⟨by simp [hx], by simpa using hm⟩)

lemma RII.div_sub {f : ℂ → ℂ} {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hf : DOn f (Icc x₁ x₂ ×ℂ Icc y₁ y₂))
    (hx1 : x₁ ≠ a.re) (hx2 : x₂ ≠ a.re) (hy1 : y₁ ≠ a.im) (hy2 : y₂ ≠ a.im) :
    RII (fun z => f z / (z - a)) x₁ x₂ y₁ y₂ :=
  RII.of_contOn hx hy
    ((hf.continuousOn.comp (by fun_prop) fun x hm => ⟨by simpa using hm, by simp [hy]⟩).div (by fun_prop) fun x _ h => hy1 (by have := ca im (sez.mp h); simp at this; exact this))
    ((hf.continuousOn.comp (by fun_prop) fun x hm => ⟨by simpa using hm, by simp [hy]⟩).div (by fun_prop) fun x _ h => hy2 (by have := ca im (sez.mp h); simp at this; exact this))
    ((hf.continuousOn.comp (by fun_prop) fun y hm => ⟨by simp [hx], by simpa using hm⟩).div (by fun_prop) fun y _ h => hx2 (by have := ca re (sez.mp h); simp at this; exact this))
    ((hf.continuousOn.comp (by fun_prop) fun y hm => ⟨by simp [hx], by simpa using hm⟩).div (by fun_prop) fun y _ h => hx1 (by have := ca re (sez.mp h); simp at this; exact this))

lemma RII.inv_sub {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hx1 : x₁ ≠ a.re) (hx2 : x₂ ≠ a.re) (hy1 : y₁ ≠ a.im) (hy2 : y₂ ≠ a.im) :
    RII (fun z => (z - a)⁻¹) x₁ x₂ y₁ y₂ := by
  simpa only [one_div] using RII.div_sub (f := fun _ => 1) hx hy (differentiableOn_const 1) hx1 hx2 hy1 hy2

lemma rIadd {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : RII f x₁ x₂ y₁ y₂) (hg : RII g x₁ x₂ y₁ y₂) :
    rI (fun z => f z + g z) x₁ x₂ y₁ y₂ = rI f x₁ x₂ y₁ y₂ + rI g x₁ x₂ y₁ y₂ := by
  unfold rI
  rw [iiadd hf.1 hg.1, iiadd hf.2.1 hg.2.1,
    iiadd hf.2.2.1 hg.2.2.1, iiadd hf.2.2.2 hg.2.2.2]; ring

lemma rImul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rI (fun z => c * f z) x₁ x₂ y₁ y₂ = c * rI f x₁ x₂ y₁ y₂ := by
  unfold rI; simp only [iicm]; ring

lemma rIsum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : ∀ i ∈ s, RII (f i) x₁ x₂ y₁ y₂) :
    rI (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rI (f i) x₁ x₂ y₁ y₂ := by
  unfold rI
  rw [iifs fun i hi => (h i hi).1,
    iifs fun i hi => (h i hi).2.1,
    iifs fun i hi => (h i hi).2.2.1,
    iifs fun i hi => (h i hi).2.2.2,
    fms, fms, ← fss, ← fsa, ← fss]

lemma rIinv {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx1 : x₁ < a.re) (hx2 : a.re < x₂) (hy1 : y₁ < a.im) (hy2 : a.im < y₂) :
    rI (fun z => (z - a)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  have h0 (u : ℝ) (hu : u ≠ 0) (p q : ℝ) :
      ∫ t in p..q, ((t : ℂ) + (u : ℂ) * I)⁻¹ =
        ((log (q ^ 2 + u ^ 2) - log (p ^ 2 + u ^ 2)) / 2 : ℝ) -
          I * ((arctan (q / u) - arctan (p / u) : ℝ) : ℂ) := by
    have hF : ∀ t ∈ uIcc p q, HasDerivAt (fun x : ℝ => (((log (x ^ 2 + u ^ 2) / 2 : ℝ) : ℂ) - I * (arctan (x / u) : ℂ)))
        (((t : ℂ) + (u : ℂ) * I)⁻¹) t := fun t _ => by
      have h5 : 0 < t ^ 2 + u ^ 2 := by positivity
      have h6 : HasDerivAt (fun x : ℝ => log (x ^ 2 + u ^ 2) / 2) (t / (t ^ 2 + u ^ 2)) t := by
        refine ((((hasDerivAt_pow 2 t).add_const (u ^ 2)).log h5.ne').div_const 2).congr_deriv ?_
        push_cast; ring
      have h7 : HasDerivAt (fun x : ℝ => arctan (x / u)) (u / (t ^ 2 + u ^ 2)) t := by
        refine ((hasDerivAt_arctan (t / u)).comp t ((hdid t).div_const u)).congr_deriv ?_
        field_simp [hu, h5.ne']; ring
      have h8 := h6.ofReal_comp.fun_sub (h7.ofReal_comp.const_mul I)
      refine h8.congr_deriv ?_
      have h9 : (t : ℂ) + (u : ℂ) * I ≠ 0 := fun h => hu (by have := ca im h; simp at this; exact this)
      apply mul_left_cancel₀ h9; rw [mul_inv_cancel₀ h9]
      have ha : ((t : ℂ) + (u : ℂ) * I) * ((t : ℂ) - (u : ℂ) * I) = ((t ^ 2 + u ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -((u : ℂ) ^ 2 * I_sq)
      calc ((t : ℂ) + (u : ℂ) * I) * (((t / (t ^ 2 + u ^ 2) : ℝ) : ℂ) - I * ((u / (t ^ 2 + u ^ 2) : ℝ) : ℂ))
          = (((t : ℂ) + (u : ℂ) * I) * ((t : ℂ) - (u : ℂ) * I)) / ((t ^ 2 + u ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [ha, div_self (ozm h5.ne')]
    have hc : ContinuousOn (fun t : ℝ => ((t : ℂ) + (u : ℂ) * I)⁻¹) (uIcc p q) := fun t _ =>
      ((cofR.continuousAt.add cac).inv₀
        (fun h => hu (by have := ca im h; simp at this; exact this))).continuousWithinAt
    rw [iiftc hF hc.intervalIntegrable]; push_cast; ring
  have hb (v : ℝ) (hv : v ≠ 0) (p q : ℝ) :
      I * ∫ t in p..q, ((v : ℂ) + (t : ℂ) * I)⁻¹ =
        ((log (v ^ 2 + q ^ 2) - log (v ^ 2 + p ^ 2)) / 2 : ℝ) +
          I * ((arctan (q / v) - arctan (p / v) : ℝ) : ℂ) := by
    have hF : ∀ t ∈ uIcc p q, HasDerivAt (fun y : ℝ => (((log (v ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) + I * (arctan (y / v) : ℂ)))
        (I * ((v : ℂ) + (t : ℂ) * I)⁻¹) t := fun t _ => by
      have h5 : 0 < v ^ 2 + t ^ 2 := by positivity
      have h6 : HasDerivAt (fun y : ℝ => log (v ^ 2 + y ^ 2) / 2) (t / (v ^ 2 + t ^ 2)) t := by
        refine ((((hasDerivAt_pow 2 t).const_add (v ^ 2)).log h5.ne').div_const 2).congr_deriv ?_
        push_cast; ring
      have h7 : HasDerivAt (fun y : ℝ => arctan (y / v)) (v / (v ^ 2 + t ^ 2)) t := by
        refine ((hasDerivAt_arctan (t / v)).comp t ((hdid t).div_const v)).congr_deriv ?_
        field_simp [hv, h5.ne']
      have he := h6.ofReal_comp.fun_add (h7.ofReal_comp.const_mul I)
      refine he.congr_deriv ?_
      have h9 : (v : ℂ) + (t : ℂ) * I ≠ 0 := fun h => hv (by have := ca re h; simp at this; exact this)
      apply mul_left_cancel₀ h9; rw [mul_left_comm, mul_inv_cancel₀ h9, mul_one]
      have ha : ((v : ℂ) + (t : ℂ) * I) * ((v : ℂ) - (t : ℂ) * I) = ((v ^ 2 + t ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -((t : ℂ) ^ 2 * I_sq)
      calc ((v : ℂ) + (t : ℂ) * I) * (((t / (v ^ 2 + t ^ 2) : ℝ) : ℂ) + I * ((v / (v ^ 2 + t ^ 2) : ℝ) : ℂ))
          = I * (((v : ℂ) + (t : ℂ) * I) * ((v : ℂ) - (t : ℂ) * I)) / ((v ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            push_cast; linear_combination (t : ℂ) * (v : ℂ) / ((v : ℂ) ^ 2 + (t : ℂ) ^ 2) * I_sq +
              I * (t : ℂ) ^ 2 / ((v : ℂ) ^ 2 + (t : ℂ) ^ 2) * I_sq
        _ = I := by rw [ha, mul_div_cancel_right₀ I (ozm h5.ne')]
    have hc : ContinuousOn (fun t : ℝ => I * ((v : ℂ) + (t : ℂ) * I)⁻¹) (uIcc p q) := fun t _ =>
      (cac.mul ((cac.add (cofR.continuousAt.mul cac)).inv₀
        (fun h => hv (by have := ca re h; simp at this; exact this)))).continuousWithinAt
    rw [← iicm, iiftc hF hc.intervalIntegrable]; push_cast; ring
  have hf (y : ℝ) : ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ =
      ∫ x in (x₁ - a.re)..(x₂ - a.re), ((x : ℂ) + ((y - a.im : ℝ) : ℂ) * I)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => ((x : ℂ) + ((y - a.im : ℝ) : ℂ) * I)⁻¹) a.re]
    congr 1 with x; congr 1; apply Complex.ext <;> simp
  have hg (x : ℝ) : ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ =
      ∫ y in (y₁ - a.im)..(y₂ - a.im), (((x - a.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => (((x - a.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) a.im]
    congr 1 with y; congr 1; apply Complex.ext <;> simp
  set a₁ := x₁ - a.re; set a₂ := x₂ - a.re; set b₁ := y₁ - a.im; set b₂ := y₂ - a.im
  have hh : a₁ < 0 := sub_neg.mpr hx1
  have hi : 0 < a₂ := sub_pos.mpr hx2
  have hj : b₁ < 0 := sub_neg.mpr hy1
  have hk : 0 < b₂ := sub_pos.mpr hy2
  unfold rI
  rw [hf y₁, hf y₂, hg x₂, hg x₁,
    h0 b₁ hj.ne a₁ a₂, h0 b₂ hk.ne' a₁ a₂,
    hb a₂ hi.ne' b₁ b₂, hb a₁ hh.ne b₁ b₂]
  have hl (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : arctan (u / v) + arctan (v / u) = π / 2 := by
    have hm : ∀ x > (0 : ℝ), arctan x + arctan x⁻¹ = arctan 1 + arctan (1 : ℝ)⁻¹ := fun x hx => by
      have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => arctan s + arctan s⁻¹) 0 t := fun t ht => by
        have ht' : 0 < t := ht
        have h1 := hasDerivAt_arctan t
        have h2 := (hasDerivAt_arctan t⁻¹).comp t (hasDerivAt_inv ht'.ne')
        refine (h1.add h2).congr_deriv ?_
        have hn : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [ht'.ne', hn]; ring
      exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [fderivWithin_of_isOpen isOpen_Ioi ht, (hd t ht).hasFDerivAt.fderiv]; ext; simp)
        hx (by norm_num)
    rw [show v / u = (u / v)⁻¹ by rw [inv_div], hm (u / v) (div_pos hu hv), inv_one, Real.arctan_one]; ring
  have ho : -(arctan (a₂ / b₁) - arctan (a₁ / b₁)) + (arctan (a₂ / b₂) - arctan (a₁ / b₂)) +
      (arctan (b₂ / a₂) - arctan (b₁ / a₂)) - (arctan (b₂ / a₁) - arctan (b₁ / a₁)) = 2 * π := by
    have h1 := hl a₂ b₂ hi hk
    have h2 := hl (-a₁) b₂ (neg_pos.mpr hh) hk
    have h3 := hl (-a₁) (-b₁) (neg_pos.mpr hh) (neg_pos.mpr hj)
    have h4 := hl a₂ (-b₁) hi (neg_pos.mpr hj)
    rw [neg_div, arctan_neg, div_neg, arctan_neg] at h2
    rw [neg_div_neg_eq, neg_div_neg_eq] at h3
    rw [div_neg, arctan_neg, neg_div, arctan_neg] at h4
    linarith
  have hp : ((-(arctan (a₂ / b₁) - arctan (a₁ / b₁)) + (arctan (a₂ / b₂) - arctan (a₁ / b₂)) +
      (arctan (b₂ / a₂) - arctan (b₁ / a₂)) - (arctan (b₂ / a₁) - arctan (b₁ / a₁)) : ℝ) : ℂ) = 2 * π := by
    exact_mod_cast ho
  have hq : ((log (a₂ ^ 2 + b₁ ^ 2) - log (a₁ ^ 2 + b₁ ^ 2)) / 2 -
      (log (a₂ ^ 2 + b₂ ^ 2) - log (a₁ ^ 2 + b₂ ^ 2)) / 2 +
      (log (a₂ ^ 2 + b₂ ^ 2) - log (a₂ ^ 2 + b₁ ^ 2)) / 2 -
      (log (a₁ ^ 2 + b₂ ^ 2) - log (a₁ ^ 2 + b₁ ^ 2)) / 2 : ℝ) = 0 := by ring
  have hr : (((log (a₂ ^ 2 + b₁ ^ 2) - log (a₁ ^ 2 + b₁ ^ 2)) / 2 -
      (log (a₂ ^ 2 + b₂ ^ 2) - log (a₁ ^ 2 + b₂ ^ 2)) / 2 +
      (log (a₂ ^ 2 + b₂ ^ 2) - log (a₂ ^ 2 + b₁ ^ 2)) / 2 -
      (log (a₁ ^ 2 + b₂ ^ 2) - log (a₁ ^ 2 + b₁ ^ 2)) / 2 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hq
  push_cast at hp hr ⊢
  linear_combination I * hp + hr

lemma rIhdiv {f : ℂ → ℂ} {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx1 : x₁ < a.re) (hx2 : a.re < x₂) (hy1 : y₁ < a.im) (hy2 : a.im < y₂)
    (hf : DOn f (Icc x₁ x₂ ×ℂ Icc y₁ y₂)) :
    rI (fun z => f z / (z - a)) x₁ x₂ y₁ y₂ = 2 * π * I * f a := by
  have hx : x₁ ≤ x₂ := by linarith
  have hy : y₁ ≤ y₂ := by linarith
  have h0 : Icc x₁ x₂ ×ℂ Icc y₁ y₂ ∈ 𝓝 a :=
    mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩)
      fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have h1 : DOn (dslope f a) (Icc x₁ x₂ ×ℂ Icc y₁ y₂) := (differentiableOn_dslope h0).mpr hf
  have h3 (z : ℂ) (hz : z ≠ a) : f z / (z - a) = dslope f a z + f a * (z - a)⁻¹ := by
    have := sub_smul_dslope f a z; rw [smul_eq_mul] at this
    field_simp [szm hz]; linear_combination -this
  have h4 : rI (fun z => f z / (z - a)) x₁ x₂ y₁ y₂ = rI (fun z => dslope f a z + f a * (z - a)⁻¹) x₁ x₂ y₁ y₂ :=
    rIcg hx hy
      (fun x _ => h3 _ fun h => hy1.ne (by have := ca im h; simp at this; exact this))
      (fun x _ => h3 _ fun h => hy2.ne' (by have := ca im h; simp at this; exact this))
      (fun y _ => h3 _ fun h => hx2.ne' (by have := ca re h; simp at this; exact this))
      (fun y _ => h3 _ fun h => hx1.ne (by have := ca re h; simp at this; exact this))
  rw [h4, rIadd (f := dslope f a) (g := fun z => f a * (z - a)⁻¹)
    (RII.of_diffOn hx hy h1) ((RII.inv_sub hx hy hx1.ne hx2.ne' hy1.ne hy2.ne').const_mul _),
    rI0 hx hy h1, zero_add, rImul, rIinv hx1 hx2 hy1 hy2]; ring

lemma extXiR {x₁ x₂ T : ℝ} (hx1 : x₁ ≤ 0) (hx2 : 1 ≤ x₂) (hT : 0 < T)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      DOn (logDeriv g) (Icc x₁ x₂ ×ℂ Icc (-T) T) ∧
      (∀ z ∈ Icc x₁ x₂ ×ℂ Icc (-T) T, Xi z ≠ 0 →
        logDeriv Xi z = (∑ ρ ∈ S, (ord Xi ρ : ℂ) / (z - ρ)) + logDeriv g z) := by
  let K : Set ℂ := Icc (x₁ - 1) (x₂ + 1) ×ℂ Icc (-T - 1) (T + 1)
  have h3 : (MeromorphicOn.divisor Xi K).support.Finite :=
    (MeromorphicOn.divisor Xi K).finiteSupport (isCompact_Icc.reProdIm isCompact_Icc)
  let D : Finset ℝ := (h3.toFinset.image fun ρ => |ρ.im|).filter (fun y => T < y)
  let F : Finset ℝ := insert (T + 1) D
  let m : ℝ := F.min' (Finset.insert_nonempty _ _)
  have h4 : T < m := by
    rcases Finset.mem_insert.mp (Finset.min'_mem F (Finset.insert_nonempty _ _)) with h1 | hD
    · linarith
    · exact (Finset.mem_filter.mp hD).2
  have h5 := Finset.min'_le F (T + 1) (fms0 _ _)
  let U : Set ℂ := Ioo (x₁ - 1) (x₂ + 1) ×ℂ Ioo (-m) m
  have h6 : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have h7 : Icc x₁ x₂ ×ℂ Icc (-T) T ⊆ U := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have h8 : U ⊆ K := fun z hz =>
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have h9 : (MeromorphicOn.divisor Xi U).support.Finite := by
    refine h3.subset fun u hu => ?_
    rw [fmsu, divNe (aXi _) (fun z _ => aoXi z)] at hu ⊢
    exact ⟨h8 hu.1, hu.2⟩
  obtain ⟨g, hi, hj, hk⟩ := extZ h6 (aXi U) (fun z _ => aoXi z) h9
  let S : Finset ℂ := h9.toFinset
  have ha : ∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T := fun ρ => by
    rw [sfmt, fmsu,
      divNe (aXi U) (fun z _ => aoXi z)]
    constructor
    · rintro ⟨hρU, hρ0⟩
      refine ⟨hρ0, ?_⟩
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rcases abs_eq (by linarith : 0 ≤ T) |>.mp heq.symm with h1 | h2
        · exact (hno ρ hρ0).1 h1
        · exact (hno ρ hρ0).2 h2
      · have hρK : ρ ∈ h3.toFinset := by
          rw [sfmt, fmsu,
            divNe (aXi K) (fun z _ => aoXi z)]
          exact ⟨h8 hρU, hρ0⟩
        have hb : m ≤ |ρ.im| := Finset.min'_le F _ (fmi
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρK, hgt⟩))
        have hc : |ρ.im| < m := abs_lt.mpr ⟨hρU.2.1, hρU.2.2⟩
        linarith
    · rintro ⟨hρ0, hρT⟩
      have he := (Xiz0 ρ).mp hρ0
      refine ⟨⟨⟨by linarith [he.1], by linarith [he.2.1]⟩,
        ⟨by linarith [(abs_lt.mp hρT).1], by linarith [(abs_lt.mp hρT).2]⟩⟩, hρ0⟩
  have hf : DOn (logDeriv g) (Icc x₁ x₂ ×ℂ Icc (-T) T) :=
    ((hi.deriv.div hi hj).differentiableOn).mono h7
  refine ⟨S, g, ha, hf, fun z hz hz_ne => ?_⟩
  have hg : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => by
    rw [sez.mp h0] at hz_ne; exact hz_ne ((ha ρ).mp hρ).1
  have hh : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ ord Xi ρ) * g w := by
    filter_upwards [h6.mem_nhds (h7 hz)] with w hw; exact hk w hw
  rw [lda, hh.deriv_eq, hh.eq_of_nhds, ← lda,
    ldm (f := fun w => ∏ ρ ∈ S, (w - ρ) ^ ord Xi ρ) (g := g) z
      (fsp.mpr fun ρ hρ => pnz _ (hg ρ hρ)) (hj z (h7 hz))
      (dfp fun ρ _ => (da_id.sub_const ρ).fun_pow _) (hi z (h7 hz)).differentiableAt,
    ldProd S (f := fun ρ w => (w - ρ) ^ ord Xi ρ)
      (fun ρ _ => (da_id.sub_const ρ).fun_pow _)
      (fun ρ hρ => pnz _ (hg ρ hρ))]
  congr 1; refine fsc rfl fun ρ hρ => ?_
  have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ ord Xi ρ)
      ((ord Xi ρ : ℂ) * (z - ρ) ^ (ord Xi ρ - 1)) z := by
    simpa using ((hdid z).sub_const ρ).fun_pow (ord Xi ρ)
  rw [lda, hd.deriv]
  cases hm : ord Xi ρ with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one, pow_succ]; field_simp [hg ρ hρ, pnz k (hg ρ hρ)]

lemma rIldM {f : ℂ → ℂ} {x₁ x₂ T : ℝ} (hx1 : x₁ < 0) (hx2 : 1 < x₂) (hT : 0 < T)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T)
    (hf : DOn f (Icc x₁ x₂ ×ℂ Icc (-T) T)) :
    ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      rI (fun z => f z * logDeriv Xi z) x₁ x₂ (-T) T =
        2 * π * I * ∑ ρ ∈ S, (ord Xi ρ : ℂ) * f ρ := by
  obtain ⟨S, g, ha, hb, hc⟩ := extXiR hx1.le hx2.le hT hno
  refine ⟨S, ha, ?_⟩
  have hx : x₁ ≤ x₂ := by linarith
  have hy : -T ≤ T := by linarith
  have h5 : ∀ z ∈ Icc x₁ x₂ ×ℂ Icc (-T) T, (z.re = x₁ ∨ z.re = x₂ ∨ z.im = -T ∨ z.im = T) → Xi z ≠ 0 := by
    rintro z _ (h1 | h2 | h3 | h4) h0
    · exact Xine0 (by linarith) h0
    · exact Xine1 (by linarith) h0
    · exact (hno z h0).2 h3
    · exact (hno z h0).1 h4
  have h6 : rI (fun z => f z * logDeriv Xi z) x₁ x₂ (-T) T =
      rI (fun z => (∑ ρ ∈ S, (ord Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z) x₁ x₂ (-T) T := by
    have h7 (z : ℂ) (hz : z ∈ Icc x₁ x₂ ×ℂ Icc (-T) T) (hne : Xi z ≠ 0) :
        f z * logDeriv Xi z = (∑ ρ ∈ S, (ord Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z := by
      rw [hc z hz hne, mul_add, fms]; congr 1; exact fsc rfl fun ρ _ => by ring
    refine rIcg hx hy ?_ ?_ ?_ ?_
    · intro x hm; have hz : ((x : ℂ) + (-T : ℝ) * I) ∈ Icc x₁ x₂ ×ℂ Icc (-T) T := ⟨by simpa using hm, by simp [hy]⟩
      exact h7 _ hz (h5 _ hz (Or.inr (Or.inr (Or.inl (by simp)))))
    · intro x hm; have hz : ((x : ℂ) + (T : ℝ) * I) ∈ Icc x₁ x₂ ×ℂ Icc (-T) T := ⟨by simpa using hm, by simp [hy]⟩
      exact h7 _ hz (h5 _ hz (Or.inr (Or.inr (Or.inr (by simp)))))
    · intro y hm; have hz : ((x₂ : ℂ) + (y : ℝ) * I) ∈ Icc x₁ x₂ ×ℂ Icc (-T) T := ⟨by simp [hx], by simpa using hm⟩
      exact h7 _ hz (h5 _ hz (Or.inr (Or.inl (by simp))))
    · intro y hm; have hz : ((x₁ : ℂ) + (y : ℝ) * I) ∈ Icc x₁ x₂ ×ℂ Icc (-T) T := ⟨by simp [hx], by simpa using hm⟩
      exact h7 _ hz (h5 _ hz (Or.inl (by simp)))
  have v0 : ∀ ρ ∈ S, x₁ < ρ.re ∧ ρ.re < x₂ ∧ -T < ρ.im ∧ ρ.im < T := fun ρ hρ => by
    have hs := (ha ρ).mp hρ; have hst := (Xiz0 ρ).mp hs.1
    exact ⟨by linarith [hst.1], by linarith [hst.2.1], (abs_lt.mp hs.2).1, (abs_lt.mp hs.2).2⟩
  have h8 (ρ : ℂ) (hρ : ρ ∈ S) : RII (fun z => (ord Xi ρ : ℂ) * (f z / (z - ρ))) x₁ x₂ (-T) T :=
    have h9 := v0 ρ hρ; (RII.div_sub hx hy hf h9.1.ne h9.2.1.ne' h9.2.2.1.ne h9.2.2.2.ne').const_mul _
  rw [h6, rIadd (f := fun z => ∑ ρ ∈ S, (ord Xi ρ : ℂ) * (f z / (z - ρ)))
      (g := fun z => f z * logDeriv g z) (RII.finset_sum S h8) (RII.of_diffOn hx hy (fun z hz => (hf z hz).mul (hb z hz))),
    rI0 (f := fun z => f z * logDeriv g z) hx hy (fun z hz => (hf z hz).mul (hb z hz)), add_zero,
    rIsum S (f := fun ρ z => (ord Xi ρ : ℂ) * (f z / (z - ρ))) h8, fms]
  refine fsc rfl fun ρ hρ => ?_
  have h9 := v0 ρ hρ
  rw [rImul, rIhdiv h9.1 h9.2.1 h9.2.2.1 h9.2.2.2 hf]; ring

lemma rIldD {a : ℂ} {x₁ x₂ T : ℝ} (hx1 : x₁ < 0) (hx2 : 1 < x₂) (hT : 0 < T)
    (hax1 : x₁ < a.re) (hax2 : a.re < x₂) (hay1 : -T < a.im) (hay2 : a.im < T) (ha : Xi a ≠ 0)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      rI (fun z => logDeriv Xi z / (z - a)) x₁ x₂ (-T) T =
        2 * π * I * (logDeriv Xi a + ∑ ρ ∈ S, (ord Xi ρ : ℂ) / (ρ - a)) := by
  obtain ⟨S, g, hf, hg, hh⟩ := extXiR hx1.le hx2.le hT hno
  refine ⟨S, hf, ?_⟩
  have hx : x₁ ≤ x₂ := by linarith
  have hy : -T ≤ T := by linarith
  have v0 : ∀ ρ ∈ S, x₁ < ρ.re ∧ ρ.re < x₂ ∧ -T < ρ.im ∧ ρ.im < T ∧ ρ ≠ a := fun ρ hρ => by
    have hs := (hf ρ).mp hρ; have hst := (Xiz0 ρ).mp hs.1
    exact ⟨by linarith [hst.1], by linarith [hst.2.1], (abs_lt.mp hs.2).1, (abs_lt.mp hs.2).2, fun h => ha (h ▸ hs.1)⟩
  let tρ (ρ z : ℂ) : ℂ := ((ord Xi ρ : ℂ) / (ρ - a)) * ((z - ρ)⁻¹ + (-1 : ℂ) * (z - a)⁻¹)
  have h5 : rI (fun z => logDeriv Xi z / (z - a)) x₁ x₂ (-T) T =
      rI (fun z => (∑ ρ ∈ S, tρ ρ z) + logDeriv g z / (z - a)) x₁ x₂ (-T) T := by
    have h6 (z : ℂ) (hz : z ∈ Icc x₁ x₂ ×ℂ Icc (-T) T) (hside : z.re = x₁ ∨ z.re = x₂ ∨ z.im = -T ∨ z.im = T) :
        logDeriv Xi z / (z - a) = (∑ ρ ∈ S, tρ ρ z) + logDeriv g z / (z - a) := by
      have h7 : Xi z ≠ 0 := fun h0 => by
        rcases hside with h1 | h2 | h3 | h4
        · exact Xine0 (by linarith) h0
        · exact Xine1 (by linarith) h0
        · exact (hno z h0).2 h3
        · exact (hno z h0).1 h4
      have h8 : z - a ≠ 0 := szm fun h => by subst h; rcases hside with h1 | h2 | h3 | h4 <;> linarith
      dsimp [tρ]; rw [hh z hz h7, add_div, fsd]; congr 1
      refine fsc rfl fun ρ hρ => ?_
      have h9 := v0 ρ hρ
      have hb : z - ρ ≠ 0 := fun h => h7 (by rw [sez.mp h]; exact ((hf ρ).mp hρ).1)
      field_simp [hb, h8, szm h9.2.2.2.2]; ring
    refine rIcg hx hy ?_ ?_ ?_ ?_
    · intro x hm; exact h6 _ ⟨by simpa using hm, by simp [hy]⟩ (Or.inr (Or.inr (Or.inl (by simp))))
    · intro x hm; exact h6 _ ⟨by simpa using hm, by simp [hy]⟩ (Or.inr (Or.inr (Or.inr (by simp))))
    · intro y hm; exact h6 _ ⟨by simp [hx], by simpa using hm⟩ (Or.inr (Or.inl (by simp)))
    · intro y hm; exact h6 _ ⟨by simp [hx], by simpa using hm⟩ (Or.inl (by simp))
  have hc (ρ : ℂ) (hρ : ρ ∈ S) : RII (tρ ρ) x₁ x₂ (-T) T :=
    have h9 := v0 ρ hρ
    ((RII.inv_sub hx hy h9.1.ne h9.2.1.ne' h9.2.2.1.ne h9.2.2.2.1.ne').add
      ((RII.inv_sub hx hy hax1.ne hax2.ne' hay1.ne hay2.ne').const_mul _)).const_mul _
  have v1 (ρ : ℂ) (hρ : ρ ∈ S) : rI (tρ ρ) x₁ x₂ (-T) T = 0 := by
    have h9 := v0 ρ hρ; dsimp [tρ]
    rw [rImul,
      rIadd (f := fun z => (z - ρ)⁻¹) (g := fun z => (-1 : ℂ) * (z - a)⁻¹)
        (RII.inv_sub hx hy h9.1.ne h9.2.1.ne' h9.2.2.1.ne h9.2.2.2.1.ne')
        ((RII.inv_sub hx hy hax1.ne hax2.ne' hay1.ne hay2.ne').const_mul _),
      rImul, rIinv h9.1 h9.2.1 h9.2.2.1 h9.2.2.2.1,
      rIinv hax1 hax2 hay1 hay2]; ring
  rw [h5, rIadd (f := fun z => ∑ ρ ∈ S, tρ ρ z) (g := fun z => logDeriv g z / (z - a))
      (RII.finset_sum S hc) (RII.div_sub hx hy hg hax1.ne hax2.ne' hay1.ne hay2.ne'),
    rIsum S (f := tρ) hc, fs0 v1, zero_add,
    rIhdiv hax1 hax2 hay1 hay2 hg]
  congr 1
  have hd := hh a ⟨⟨hax1.le, hax2.le⟩, ⟨hay1.le, hay2.le⟩⟩ ha
  have he : ∑ ρ ∈ S, (ord Xi ρ : ℂ) / (a - ρ) = -(∑ ρ ∈ S, (ord Xi ρ : ℂ) / (ρ - a)) := by
    rw [← fsn]; exact fsc rfl fun ρ _ => by rw [← neg_sub ρ a, div_neg]
  rw [he] at hd; linear_combination -hd

lemma rIldDM {T : ℝ} (hT : 1 < T)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      rI (fun z => logDeriv Xi z / (z * (1 - z))) (-1) 2 (-T) T =
        2 * π * I * (2 * logDeriv Xi 0 + ∑ ρ ∈ S, (ord Xi ρ : ℂ) / (ρ * (1 - ρ))) := by
  obtain ⟨S, hc, hR0⟩ := rIldD (a := 0) (x₁ := -1) (x₂ := 2) (T := T)
    (by norm_num) (by norm_num) (by linarith) (by simp) (by simp) (by simp; linarith) (by simp; linarith) (by rw [Xi0]; norm_num) hno
  obtain ⟨S1, hd, hR1⟩ := rIldD (a := 1) (x₁ := -1) (x₂ := 2) (T := T)
    (by norm_num) (by norm_num) (by linarith) (by simp) (by simp) (by simp; linarith) (by simp; linarith) (by rw [Xi1]; norm_num) hno
  rw [show S1 = S from Finset.ext fun ρ => by rw [hd, hc]] at hR1
  refine ⟨S, hc, ?_⟩
  have hx : (-1 : ℝ) ≤ 2 := by norm_num
  have hy : -T ≤ T := by linarith
  have h5 : rI (fun z => logDeriv Xi z / (z * (1 - z))) (-1) 2 (-T) T =
      rI (fun z => logDeriv Xi z / (z - 0) + (-1 : ℂ) * (logDeriv Xi z / (z - 1))) (-1) 2 (-T) T := by
    have h6 (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
        logDeriv Xi z / (z * (1 - z)) = logDeriv Xi z / (z - 0) + (-1 : ℂ) * (logDeriv Xi z / (z - 1)) := by
      field_simp [hz0, szm hz1, szm hz1.symm]; ring
    refine rIcg hx hy
      (fun x _ => h6 _ (fun h => by have := ca im h; simp at this; linarith) (fun h => by have := ca im h; simp at this; linarith))
      (fun x _ => h6 _ (fun h => by have := ca im h; simp at this; linarith) (fun h => by have := ca im h; simp at this; linarith))
      (fun y _ => h6 _ (fun h => by have := ca re h; simp at this) (fun h => by have := ca re h; simp at this))
      (fun y _ => h6 _ (fun h => by have := ca re h; simp at this) (fun h => by have := ca re h; simp at this; norm_num at this))
  have h7 (a : ℂ) (hx1 : (-1 : ℝ) ≠ a.re) (hx2 : (2 : ℝ) ≠ a.re) (hy1 : -T ≠ a.im) (hy2 : T ≠ a.im) :
      RII (fun z => logDeriv Xi z / (z - a)) (-1) 2 (-T) T := by
    have h8 (z : ℂ) (hne : Xi z ≠ 0) : ContinuousAt (logDeriv Xi) z :=
      (((aXi univ).deriv z (mem_univ z)).differentiableAt.div (dXi z) hne).continuousAt
    have h1 : ContinuousOn (fun x : ℝ => logDeriv Xi ((x : ℂ) + (-T : ℝ) * I)) (Icc (-1) 2) := fun x _ =>
      ((h8 _ fun h0 => (hno _ h0).2 (by simp)).comp (f := fun t : ℝ => (t : ℂ) + (-T : ℝ) * I) (cofR.continuousAt.add cac)).continuousWithinAt
    have h2 : ContinuousOn (fun x : ℝ => logDeriv Xi ((x : ℂ) + (T : ℝ) * I)) (Icc (-1) 2) := fun x _ =>
      ((h8 _ fun h0 => (hno _ h0).1 (by simp)).comp (f := fun t : ℝ => (t : ℂ) + (T : ℝ) * I) (cofR.continuousAt.add cac)).continuousWithinAt
    have h3 : ContinuousOn (fun y : ℝ => logDeriv Xi (((2 : ℝ) : ℂ) + (y : ℂ) * I)) (Icc (-T) T) := fun y _ =>
      ((h8 _ (Xine1 (by simp))).comp (f := fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) (cac.add (cofR.continuousAt.mul cac))).continuousWithinAt
    have h4 : ContinuousOn (fun y : ℝ => logDeriv Xi (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) (Icc (-T) T) := fun y _ =>
      ((h8 _ (Xine0 (by simp))).comp (f := fun t : ℝ => ((-1 : ℝ) : ℂ) + (t : ℂ) * I) (cac.add (cofR.continuousAt.mul cac))).continuousWithinAt
    exact RII.of_contOn hx hy
      (h1.div (by fun_prop) fun x _ h => hy1 (by have := ca im (sez.mp h); simp at this; exact this))
      (h2.div (by fun_prop) fun x _ h => hy2 (by have := ca im (sez.mp h); simp at this; exact this))
      (h3.div (by fun_prop) fun y _ h => hx2 (by have := ca re (sez.mp h); simp at this; exact this))
      (h4.div (by fun_prop) fun y _ h => hx1 (by have := ca re (sez.mp h); simp at this; exact this))
  rw [h5, rIadd (f := fun z => logDeriv Xi z / (z - 0)) (g := fun z => (-1 : ℂ) * (logDeriv Xi z / (z - 1)))
      (h7 0 (by simp) (by simp) (by simp; linarith) (by simp; linarith))
      ((h7 1 (by simp; norm_num) (by simp) (by simp; linarith) (by simp; linarith)).const_mul _),
    rImul, hR0, hR1]
  have h9 : logDeriv Xi 0 = -logDeriv Xi 1 := by simpa using ldXi1s 1
  have ha : (∑ ρ ∈ S, (ord Xi ρ : ℂ) / (ρ - 0)) - (∑ ρ ∈ S, (ord Xi ρ : ℂ) / (ρ - 1)) =
      ∑ ρ ∈ S, (ord Xi ρ : ℂ) / (ρ * (1 - ρ)) := by
    rw [← fss]
    refine fsc rfl fun ρ hρ => ?_
    have hb := (Xiz0 ρ).mp ((hc ρ).mp hρ).1
    have v0 : ρ ≠ 0 := fun h => by rw [h, zero_re] at hb; linarith [hb.1]
    have v1 : ρ ≠ 1 := fun h => by rw [h, one_re] at hb; linarith [hb.2.1]
    field_simp [v0, szm v1, szm v1.symm]; ring
  linear_combination (2 * π * I) * (ha - h9)

lemma tlps (k : ℕ) :
    Tendsto (fun x : ℝ => (log (x + 4)) ^ k / x ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (log u) ^ k / u) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have h2 : Tendsto (fun x : ℝ => (x + 4) / x ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := tcn.div_atTop tendsto_id
    have h2' : Tendsto (fun x : ℝ => (1 : ℝ) / x + 4 * ((1 : ℝ) / x * ((1 : ℝ) / x))) atTop (𝓝 0) := by
      simpa using h0.add ((h0.mul h0).const_mul 4)
    refine h2'.congr' ?_
    filter_upwards [egat (0 : ℝ)] with x hx; field_simp [hx.ne']
  have h3 := (h1.comp (tendsto_id.atTop_add (tcn (x := (4 : ℝ))))).mul h2
  rw [zero_mul] at h3
  exact h3.congr' (by
    filter_upwards [egat (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]; field_simp [hx.ne', show x + 4 ≠ 0 by linarith])

lemma exRH (hRH : RiemannHypothesis) :
    HasSum (fun ρ : {z : ℂ // Xi z = 0} => (ord Xi ρ.1 : ℝ) / ‖ρ.1‖ ^ 2)
      (γ + 2 - log (4 * π)) := by
  obtain ⟨C_H, q0, q1⟩ := exGood
  obtain ⟨C_R, q2, q3⟩ := nldXi2
  choose T v0 v1 v2 v3 using q1
  let F (z : ℂ) : ℂ := logDeriv Xi z / (z * (1 - z))
  have h0 (z : ℂ) : F (1 - z) = -F z := by
    dsimp [F]; rw [ldXi1s]; ring
  have h4 : ∀ T0 : ℝ, 2 < T0 → DOn F (Icc 2 T0 ×ℂ Icc (-T0) T0) := fun T0 hT0 z hz => by
    have h5 : 2 ≤ z.re := hz.1.1
    have h6 : Xi z ≠ 0 := Xine1 (by linarith)
    have h7 : DAt (logDeriv Xi) z :=
      ((aXi univ).deriv z (mem_univ z)).differentiableAt.div (dXi z) h6
    have h8 : z * (1 - z) ≠ 0 := mnz
      (fun h => by rw [h, zero_re] at h5; linarith) (szm fun h => by rw [← h, one_re] at h5; linarith)
    exact (h7.div (da_id.mul (da_c 1 |>.sub da_id)) h8).differentiableWithinAt
  have h9 : Tendsto (fun n : ℕ => ∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I)) atTop (𝓝 0) := by
    rw [tznt]
    have ha : Tendsto (fun n : ℕ => (4 * C_R) * (log (2 * (T n) + 4) / (T n - 1))) atTop (𝓝 0) := by
      have hb : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => (v0 n).le) (tnaa _)
      have hc : Tendsto (fun x : ℝ => log (2 * x + 4) / (x - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ => log u / u) atTop (𝓝 0) := by
          simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 : Tendsto (fun x : ℝ => (2 * x + 4) / (x - 1)) atTop (𝓝 2) := by
          have hd : Tendsto (fun x : ℝ => (1 : ℝ) / (x - 1)) atTop (𝓝 0) :=
            tcn.div_atTop (tendsto_id.atTop_add tcn)
          have h2' : Tendsto (fun x : ℝ => (2 : ℝ) + 6 * ((1 : ℝ) / (x - 1))) atTop (𝓝 2) := by
            simpa using (tcn (x := (2 : ℝ))).add (hd.const_mul 6)
          refine h2'.congr' ?_
          filter_upwards [egat (1 : ℝ)] with x hx
          have h6 : x - 1 ≠ 0 := szm hx.ne'
          field_simp [h6]; ring
        have h3 := (h1.comp ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add (tcn (x := (4 : ℝ))))).mul h2
        rw [zero_mul] at h3
        refine h3.congr' ?_
        filter_upwards [egat (1 : ℝ)] with x hx
        simp only [Function.comp_apply, id_eq]; field_simp [show 2 * x + 4 ≠ 0 by linarith, show x - 1 ≠ 0 by linarith]
      simpa using (hc.comp hb).const_mul (4 * C_R)
    refine sqz (eof fun _ => nnn _) ?_ ha
    refine eof fun n => ?_
    have he : 4 < T n := by linarith [v0 n, ncnr n]
    have hf : 0 < T n - 1 := by linarith
    have hg : 0 ≤ log (2 * T n + 4) := log_nonneg (by linarith)
    have hh := rI0 (show (2 : ℝ) ≤ T n by linarith) (show -T n ≤ T n by linarith)
      (h4 (T n) (by linarith))
    have hi : I * ∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I) =
        (∫ x in (2 : ℝ)..(T n), F (x + (-T n : ℝ) * I)) - (∫ x in (2 : ℝ)..(T n), F (x + (T n : ℝ) * I)) +
          I * (∫ y in (-T n)..(T n), F ((T n : ℂ) + (y : ℂ) * I)) := by
      unfold rI at hh; push_cast at hh ⊢; linear_combination -hh
    have hj : ∀ z : ℂ, 2 ≤ z.re → ‖z‖ ≤ 2 * T n → T n ≤ ‖z‖ → ‖F z‖ ≤ C_R * log (2 * T n + 4) / (T n * (T n - 1)) := fun z hzr hp ho => by
      dsimp [F]; rw [nd, nm]
      have hk : ‖logDeriv Xi z‖ ≤ C_R * log (2 * T n + 4) :=
        (q3 z hzr).trans (mll (lll (by positivity) (by linarith)) q2.le)
      have hl : T n - 1 ≤ ‖1 - z‖ := by have := norm_sub_norm_le z 1; rw [norm_sub_rev, norm_one] at this; linarith
      exact dld0 (by positivity) hk (by positivity) (mlm ho hl (by linarith) (nnn z))
    have hm : ∀ y0 : ℝ, |y0| = T n → ‖∫ x in (2 : ℝ)..(T n), F (x + (y0 : ℂ) * I)‖ ≤
        C_R * log (2 * T n + 4) / (T n - 1) := fun y0 hy0 => by
      refine (niloc (C := C_R * log (2 * T n + 4) / (T n * (T n - 1))) fun x hx => ?_).trans ?_
      · rw [uIol (by linarith : (2 : ℝ) ≤ T n)] at hx
        have ho : T n ≤ ‖(x : ℂ) + (y0 : ℂ) * I‖ := by
          have := ailn ((x : ℂ) + (y0 : ℂ) * I); simp [hy0] at this; exact this
        have hp : ‖(x : ℂ) + (y0 : ℂ) * I‖ ≤ 2 * T n := by
          have := nlri ((x : ℂ) + (y0 : ℂ) * I)
          simp [aop (by linarith [hx.1] : 0 < x), hy0] at this; linarith [hx.2]
        exact hj _ (by simp; linarith [hx.1]) hp ho
      · rw [aon (by linarith : 0 ≤ T n - 2)]
        have : C_R * log (2 * T n + 4) / (T n * (T n - 1)) * (T n - 2) ≤ C_R * log (2 * T n + 4) / (T n * (T n - 1)) * T n :=
          mll (by linarith) (by positivity)
        exact this.trans_eq (by field_simp [show T n ≠ 0 by linarith, show T n - 1 ≠ 0 by linarith])
    have hq : ‖∫ y in (-T n)..(T n), F ((T n : ℂ) + (y : ℂ) * I)‖ ≤
        2 * C_R * log (2 * T n + 4) / (T n - 1) := by
      refine (niloc (C := C_R * log (2 * T n + 4) / (T n * (T n - 1))) fun y hy => ?_).trans ?_
      · rw [uIol (by linarith : -T n ≤ T n)] at hy
        have ho : T n ≤ ‖(T n : ℂ) + (y : ℂ) * I‖ := by
          have := re_le_norm ((T n : ℂ) + (y : ℂ) * I); simp at this; exact this
        have hp : ‖(T n : ℂ) + (y : ℂ) * I‖ ≤ 2 * T n := by
          have := nlri ((T n : ℂ) + (y : ℂ) * I)
          simp [aop (by linarith : 0 < T n)] at this; linarith [(abs_le.mpr ⟨by linarith [hy.1], hy.2⟩ : |y| ≤ T n)]
        exact hj _ (by simp; linarith) hp ho
      · rw [show T n - -T n = 2 * T n by ring, aop (by linarith : 0 < 2 * T n)]
        exact le_of_eq (by field_simp [show T n ≠ 0 by linarith, show T n - 1 ≠ 0 by linarith])
    have hr : ‖∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I)‖ = ‖I * ∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I)‖ := by
      rw [nm, Complex.norm_I, one_mul]
    rw [hr, hi]
    have t1 := nal ((∫ x in (2 : ℝ)..(T n), F (x + (-T n : ℝ) * I)) - (∫ x in (2 : ℝ)..(T n), F (x + (T n : ℝ) * I)))
      (I * ∫ y in (-T n)..(T n), F ((T n : ℂ) + (y : ℂ) * I))
    have t2 := nsl (∫ x in (2 : ℝ)..(T n), F (x + (-T n : ℝ) * I)) (∫ x in (2 : ℝ)..(T n), F (x + (T n : ℝ) * I))
    rw [nm, Complex.norm_I, one_mul] at t1
    have ht := hm (-T n) (by rw [abs_neg, aop (by linarith)])
    have hu := hm (T n) (aop (by linarith))
    have hs' : 2 * C_R * log (2 * T n + 4) / (T n - 1) = 2 * (C_R * log (2 * T n + 4) / (T n - 1)) := by ring
    linarith [show (4 * C_R) * (log (2 * T n + 4) / (T n - 1)) = 4 * (C_R * log (2 * T n + 4) / (T n - 1)) by ring]
  have hv : Tendsto (fun n : ℕ => rI F (-1) 2 (-T n) (T n)) atTop (𝓝 0) := by
    have hw (n : ℕ) : I * (∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I)) - I * (∫ y in (-T n)..(T n), F (-1 + (y : ℂ) * I)) =
        2 * I * (∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I)) := by
      have hA : ∫ y in (-T n)..(T n), F (-1 + (y : ℂ) * I) = -∫ y in (-T n)..(T n), F (2 + (y : ℂ) * I) := by
        have h1 := intervalIntegral.integral_comp_neg (f := fun y : ℝ => F (2 + (y : ℂ) * I)) (a := -T n) (b := T n)
        rw [neg_neg] at h1
        rw [← h1, ← intervalIntegral.integral_neg]
        refine iicg fun y _ => ?_
        have hB : -1 + (y : ℂ) * I = 1 - (2 + ((-y : ℝ) : ℂ) * I) := by apply Complex.ext <;> simp; ring
        rw [hB, h0]
      rw [hA]; ring
    have hC : Tendsto (fun n : ℕ => (∫ x in (-1 : ℝ)..2, F (x + (-T n : ℝ) * I)) - (∫ x in (-1 : ℝ)..2, F (x + (T n : ℝ) * I)))
        atTop (𝓝 0) := by
      rw [tznt]
      have hb : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => (v0 n).le) (tnaa _)
      have ha : Tendsto (fun n : ℕ => (6 * C_H) * ((log (T n + 4)) ^ 2 / (T n) ^ 2)) atTop (𝓝 0) := by
        simpa using ((tlps 2).comp hb).const_mul (6 * C_H)
      refine sqz (eof fun _ => nnn _) (eof fun n => ?_) ha
      have he : 4 < T n := by linarith [v0 n, ncnr n]
      have hD (s : ℝ) (hs : s = -T n ∨ s = T n) : ‖∫ x in (-1 : ℝ)..2, F (x + (s : ℂ) * I)‖ ≤
          3 * C_H * ((log (T n + 4)) ^ 2 / (T n) ^ 2) := by
        refine (niloc (C := C_H * (log (T n + 4)) ^ 2 / (T n) ^ 2) fun x hx => ?_).trans ?_
        · rw [uIol (by norm_num : (-1 : ℝ) ≤ 2)] at hx
          have hE : x ∈ Icc (-1 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
          dsimp [F]; rw [nd, nm]
          have hk : ‖logDeriv Xi ((x : ℂ) + (s : ℂ) * I)‖ ≤ C_H * (log (T n + 4)) ^ 2 := by
            rcases hs with rfl | rfl
            · simpa [sub_eq_add_neg, neg_mul] using (v3 n x hE).2
            · exact (v3 n x hE).1
          have hF : T n ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := by
            have := ailn ((x : ℂ) + (s : ℂ) * I); simp at this
            rcases hs with rfl | rfl <;> simpa [aop (by linarith : 0 < T n)] using this
          have hG : T n ≤ ‖1 - ((x : ℂ) + (s : ℂ) * I)‖ := by
            have := ailn (1 - ((x : ℂ) + (s : ℂ) * I)); simp at this
            rcases hs with rfl | rfl <;> simpa [aop (by linarith : 0 < T n)] using this
          exact dld0 (by positivity) hk (by positivity) (by nlinarith [nnn ((x : ℂ) + (s : ℂ) * I)])
        · rw [show (2 : ℝ) - -1 = 3 by norm_num, aop (by norm_num)]; ring_nf; rfl
      refine (nsl _ _).trans ?_
      linarith [hD (-T n) (Or.inl rfl), hD (T n) (Or.inr rfl)]
    have hH := hC.add (h9.const_mul (2 * I))
    rw [mul_zero, add_zero] at hH
    exact hH.congr fun n => by unfold rI; push_cast; rw [← hw n]; ring
  let Z := {z : ℂ // Xi z = 0}
  let fZ : Z → ℝ := fun ρ => (ord Xi ρ.1 : ℝ) / ‖ρ.1‖ ^ 2
  have hI : ∀ ρ : Z, 0 ≤ fZ ρ := fun _ => by positivity
  have hJ : ∀ ρ : Z, (ρ.1 : ℂ) * (1 - ρ.1) = ((‖ρ.1‖ ^ 2 : ℝ) : ℂ) := fun ρ => by
    have hK := (Xiz0 ρ.1).mp ρ.2
    have h5 : ρ.1.re = 1 / 2 := hRH ρ.1 hK.2.2 (fun ⟨n, hn⟩ => by have := ca re hn; simp at this; linarith [hK.1])
      (fun h => by rw [h, one_re] at hK; exact lt_irrefl 1 hK.2.1)
    have hL : 1 - ρ.1 = conj ρ.1 := Complex.ext (by simp [h5]; norm_num) (by simp)
    rw [hL, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hM (n : ℕ) := rIldDM (by linarith [v0 n, ncnr n]) (v2 n)
  choose S v4 v5 using hM
  have hO : Tendsto (fun n : ℕ => ∑ ρ ∈ S n, (ord Xi ρ : ℝ) / ‖ρ‖ ^ 2) atTop
      (𝓝 (γ + 2 - log (4 * π))) := by
    have hP : (2 * π * I : ℂ) ≠ 0 := mnz (mnz two_ne_zero (ozm pi_ne_zero)) I_ne_zero
    have hQ : Tendsto (fun n : ℕ => 2 * logDeriv Xi 0 + ∑ ρ ∈ S n, (ord Xi ρ : ℂ) / (ρ * (1 - ρ))) atTop (𝓝 0) := by
      have h := (hv.div_const (2 * π * I))
      rw [zero_div] at h
      exact h.congr fun n => by rw [v5 n, mul_div_cancel_left₀ _ hP]
    have hR : -(2 * logDeriv Xi 0) = ((γ + 2 - log (4 * π) : ℝ) : ℂ) := by
      have h := ldXi1s 1; simp at h; rw [h, ldXi1]; push_cast; ring
    have hS : Tendsto (fun n : ℕ => ∑ ρ ∈ S n, (ord Xi ρ : ℂ) / (ρ * (1 - ρ))) atTop
        (𝓝 ((γ + 2 - log (4 * π) : ℝ) : ℂ)) := by
      have h := hQ.sub_const (2 * logDeriv Xi 0)
      rw [zero_sub, hR] at h
      exact h.congr fun n => by ring
    have h5 := (cre.tendsto _).comp hS
    simp only [ofReal_re] at h5
    refine h5.congr fun n => ?_
    simp only [Function.comp_apply, Complex.re_sum]
    refine fsc rfl fun ρ hρ => ?_
    rw [hJ ⟨ρ, ((v4 n ρ).mp hρ).1⟩, show (ord Xi ρ : ℂ) / ((‖ρ‖ ^ 2 : ℝ) : ℂ) =
      (((ord Xi ρ : ℝ) / ‖ρ‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have hT : ∀ F : Finset Z, ∑ ρ ∈ F, fZ ρ ≤ γ + 2 - log (4 * π) := fun F => by
    let M : ℝ := if h : F.Nonempty then F.sup' h (fun ρ => |ρ.1.im|) else 0
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ge_of_tendsto hO ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hU : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S n := fun z hz => by
      rcases Finset.mem_map.mp hz with ⟨ρ, hρF, rfl⟩
      have hV : |ρ.1.im| ≤ M := by
        have h6 : F.Nonempty := ⟨ρ, hρF⟩
        simp only [M, h6, ↓reduceDIte]
        exact Finset.le_sup' (fun x : Z => |x.1.im|) hρF
      have he : |ρ.1.im| < T n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [v0 n]
      exact (v4 n ρ.1).mpr ⟨ρ.2, he⟩
    calc ∑ ρ ∈ F, fZ ρ = ∑ z ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩, (ord Xi z : ℝ) / ‖z‖ ^ 2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ z ∈ S n, (ord Xi z : ℝ) / ‖z‖ ^ 2 :=
          fslsn hU fun _ _ _ => by positivity
  have hW : Summable fZ := summable_of_sum_le hI hT
  have hX : ∑' ρ, fZ ρ ≤ γ + 2 - log (4 * π) :=
    le_of_tendsto hW.hasSum (eof hT)
  have hY : γ + 2 - log (4 * π) ≤ ∑' ρ, fZ ρ := by
    refine le_of_tendsto hO (eof fun n => ?_)
    let v6 : {z : ℂ // z ∈ S n} ↪ Z :=
      ⟨fun x => ⟨x.1, ((v4 n x.1).mp x.2).1⟩, fun a b h => Subtype.ext (ca (Subtype.val : Z → ℂ) h)⟩
    let Fn : Finset Z := (S n).attach.map v6
    calc ∑ z ∈ S n, (ord Xi z : ℝ) / ‖z‖ ^ 2 = ∑ ρ ∈ Fn, fZ ρ := by
          rw [Finset.sum_map, ← Finset.sum_attach (S n)]; rfl
      _ ≤ ∑' ρ, fZ ρ := hW.sum_le_tsum Fn fun ρ _ => hI ρ
  have hZ : ∑' ρ, fZ ρ = γ + 2 - log (4 * π) := le_antisymm hX hY
  simpa [hZ] using hW.hasSum

/- Section 5: Robin Kernel `w2`, `V`, `W`, `H`, IBP Master Formula, Bounds, Mellin Inversion, and Fubini -/

def w2 (t : ℝ) : ℝ := (2 * log t + 1) / (t ^ 3 * (log t) ^ 2)

def V (b u : ℝ) : ℝ := 1 / ((max b u) ^ 2 * log (max b u))

def W (b : ℝ) (s : ℂ) : ℂ := ∫ t in Ioi b, (w2 t : ℂ) * (t : ℂ) ^ s

def H (b : ℝ) (s : ℂ) : ℂ := W b s / s

lemma w2p {t : ℝ} (ht : 1 < t) : 0 < w2 t := by
  have h0 := lp ht
  unfold w2; positivity

lemma hdw2 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => -(1 / (x ^ 2 * log x))) (w2 t) t := by
  have h0 : 0 < t := by linarith
  have h1 := lp ht
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 * log x) (2 * t * log t + t) t := by
    refine ((hasDerivAt_pow 2 t).mul (hasDerivAt_log h0.ne')).congr_deriv ?_
    field_simp [h0.ne']; ring
  have h3 : t ^ 2 * log t ≠ 0 := by positivity
  refine (((hasDerivAt_const t (1 : ℝ)).div hd h3).neg).congr_deriv ?_
  unfold w2; field_simp [h0.ne', h1.ne']; ring

lemma iw2 {a : ℝ} (ha : 1 < a) :
    IntegrableOn w2 (Ioi a) ∧ ∫ t in Ioi a, w2 t = 1 / (a ^ 2 * log a) := by
  have h3 := lp ha
  have h4 : IntegrableOn w2 (Ioi a) := by
    have h5 : IntegrableOn (fun t : ℝ => (2 / log a + 1 / (log a) ^ 2) * t ^ (-(3 : ℝ))) (Ioi a) :=
      (iorp (by norm_num : -(3 : ℝ) < -1) (by linarith : 0 < a)).const_mul _
    have h6 : AEStronglyMeasurable w2 (volume.restrict (Ioi a)) := by
      have hc : ContinuousOn w2 (Ioi a) := fun t ht => by
        have h7 : 1 < t := lt_trans ha ht
        have h8 : 0 < t := by linarith
        have h9 := lp h7
        exact (((cac.mul (cal h8.ne')).add cac).div
          ((continuousAt_id.pow 3).mul ((cal h8.ne').pow 2)) (by dsimp; positivity)).continuousWithinAt
      exact hc.aestronglyMeasurable msIoi
    refine h5.mono' h6 ((aeri msIoi).mpr (eof fun t ht => ?_))
    have h7 : 1 < t := lt_trans ha ht
    have h8 : 0 < t := by linarith
    have h9 := lp h7
    have hb : log a ≤ log t := lll (by linarith) (le_of_lt ht)
    rw [norm_eq_abs, aop (w2p h7)]
    have hd : t ^ (-(3 : ℝ)) = (t ^ 3)⁻¹ := by rw [rpow_neg h8.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [hd]
    have h1 : 2 / log t ≤ 2 / log a := dldl (by norm_num) h3 hb
    have h2 : 1 / (log t) ^ 2 ≤ 1 / (log a) ^ 2 := odl (by positivity) (by nlinarith)
    have he : w2 t = (2 / log t + 1 / (log t) ^ 2) * (t ^ 3)⁻¹ := by
      unfold w2; field_simp [h9.ne', h8.ne']
    rw [he]; exact mlr (by linarith) (by positivity)
  refine ⟨h4, ?_⟩
  have hf : Tendsto (fun x : ℝ => -(1 / (x ^ 2 * log x))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => 1 / (x ^ 2 * log x)) atTop (𝓝 0) := by
      refine sqz ?_ ?_ (tcn (x := (1 : ℝ)).div_atTop tendsto_id)
      · filter_upwards [egat (1 : ℝ)] with x hx
        have h9 := lp hx; positivity
      · filter_upwards [egat (exp 1)] with x hx
        have h1 : 1 < log x := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hx
        have hg : 1 < x := lt_trans (by have := exp_one_gt_d9; linarith) hx
        have hh : x ≤ x ^ 2 * log x := by nlinarith
        simp only [id_eq]; exact odl (by linarith) hh
    simpa using h0.neg
  have hi := iifdt (fun t ht => hdw2 (lt_of_lt_of_le ha ht)) h4 hf
  simpa using hi

lemma iorlp {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 2) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k) (Ioi b) ∧
    ‖∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k‖ ≤ b ^ (s.re - 2) / ((2 - s.re) * (log b) ^ k) := by
  have h0 : 0 < b := by linarith
  have h1 : 0 < log b := lp (by linarith)
  have h3 : IntegrableOn (fun t : ℝ => ((log b) ^ k)⁻¹ * t ^ (s.re - 3)) (Ioi b) :=
    (iorp (by linarith : s.re - 3 < -1) h0).const_mul _
  have h4 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k) (volume.restrict (Ioi b)) := by
    have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k) (Ioi b) := fun t ht => by
      have h5 : 0 < t := lt_trans h0 ht
      have h6 : 0 < log t := lp (by linarith [ht.out])
      have h7 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 3)) t :=
        (cocc t (s - 3) (Or.inr (by intro h; linarith)))
      have h8 : ContinuousAt (fun x : ℝ => (log x : ℂ) ^ k) t :=
        (cofR.continuousAt.comp (cal h5.ne')).pow k
      exact (h7.div h8 (pnz k (ozm h6.ne'))).continuousWithinAt
    exact hc.aestronglyMeasurable msIoi
  have h9 : ∀ t ∈ Ioi b, ‖(t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k‖ ≤ ((log b) ^ k)⁻¹ * t ^ (s.re - 3) := fun t ht => by
    have h5 : 0 < t := lt_trans h0 ht
    have h6 : 0 < log t := lp (by linarith [ht.out])
    rw [nd, norm_pow, ncp h5, nr_eq, aop h6]
    simp only [sub_re, show (3 : ℂ).re = 3 by rfl]
    rw [div_eq_inv_mul]
    exact mlr (inv_anti₀ (by positivity) (pow_le_pow_left₀ h1.le (lll h0 (le_of_lt ht)) k))
      (rpn h5.le _)
  have ha : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k) (Ioi b) :=
    h3.mono' h4 ((aeri msIoi).mpr (eof h9))
  refine ⟨ha, ?_⟩
  calc ‖∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k‖
      ≤ ∫ t in Ioi b, ‖(t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k‖ := nilin _
    _ ≤ ∫ t in Ioi b, ((log b) ^ k)⁻¹ * t ^ (s.re - 3) :=
        setIntegral_mono_on ha.norm h3 msIoi h9
    _ = ((log b) ^ k)⁻¹ * ∫ t in Ioi b, t ^ (s.re - 3) := icm _ _
    _ = ((log b) ^ k)⁻¹ * (-(b ^ (s.re - 3 + 1)) / (s.re - 3 + 1)) := by
        rw [integral_Ioi_rpow_of_lt (by linarith : s.re - 3 < -1) h0]
    _ = b ^ (s.re - 2) / ((2 - s.re) * (log b) ^ k) := by
        rw [show s.re - 3 + 1 = s.re - 2 by ring]
        field_simp [show 2 - s.re ≠ 0 by linarith, show s.re - 2 ≠ 0 by linarith, pnz k h1.ne']; ring

lemma w2cp {t : ℝ} (ht : 1 < t) (s : ℂ) :
    (w2 t : ℂ) * (t : ℂ) ^ s = 2 * ((t : ℂ) ^ (s - 3) / (log t : ℂ)) + (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ 2 := by
  have h0 : 0 < t := by linarith
  have h1 := lp ht
  have h3 : (t : ℂ) ^ s = (t : ℂ) ^ (s - 3) * (t : ℂ) ^ 3 := by
    rw [show (t : ℂ) ^ 3 = (t : ℂ) ^ (3 : ℂ) by norm_cast, ← Complex.cpow_add _ _ (ozm h0.ne')]
    congr 1; ring
  rw [h3]; unfold w2; push_cast
  field_simp [ozm h0.ne', ozm h1.ne']

lemma iow2c {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 2) :
    IntegrableOn (fun t : ℝ => (w2 t : ℂ) * (t : ℂ) ^ s) (Ioi b) := by
  have h1 := ((iorlp hb hs 1).1.const_mul 2).add (iorlp hb hs 2).1
  refine IntegrableOn.congr_fun h1 (fun t ht => ?_) msIoi
  simpa [pow_one] using (w2cp (by linarith [ht.out]) s).symm

lemma W0 {b : ℝ} (hb : 2 ≤ b) : W b 0 = ((1 / (b ^ 2 * log b) : ℝ) : ℂ) := by
  unfold W
  have h1 : ∫ t in Ioi b, (w2 t : ℂ) * (t : ℂ) ^ (0 : ℂ) = ∫ t in Ioi b, ((w2 t : ℝ) : ℂ) :=
    sicf msIoi fun t _ => by simp
  rw [h1]
  exact integral_ofReal.trans (ca Complex.ofReal (iw2 (by linarith)).2)

lemma W1le {b : ℝ} (hb : 2 ≤ b) :
    (W b 1).re ≤ 2 * b ^ (-(1 : ℝ)) * (log b)⁻¹ := by
  have h3 : 0 < b := by linarith
  have h4 : 0 < log b := lp (by linarith)
  have h5 : W b 1 = ((∫ t in Ioi b, w2 t * t : ℝ) : ℂ) := by
    unfold W
    have h1 : ∫ t in Ioi b, (w2 t : ℂ) * (t : ℂ) ^ (1 : ℂ) = ∫ t in Ioi b, ((w2 t * t : ℝ) : ℂ) :=
      sicf msIoi fun t _ => by simp
    rw [h1]; exact integral_ofReal
  rw [h5, ofReal_re]
  let g (t : ℝ) : ℝ := (2 * log t + 2) / (t ^ 2 * (log t) ^ 2)
  have h6 : ∀ t ∈ Ici b, HasDerivAt (fun x : ℝ => -(2 / (x * log x))) (g t) t := fun t ht => by
    have h7 : 1 < t := by linarith [ht.out]
    have h8 : 0 < t := by linarith
    have h9 := lp h7
    have hd : HasDerivAt (fun x : ℝ => x * log x) (log t + 1) t := by
      refine ((hdid t).mul (hasDerivAt_log h8.ne')).congr_deriv ?_
      dsimp; field_simp [h8.ne']
    refine (((hasDerivAt_const t (2 : ℝ)).div hd (by positivity)).neg).congr_deriv ?_
    dsimp [g]; field_simp [h8.ne', h9.ne']; ring
  have ha : IntegrableOn g (Ioi b) := by
    have he : IntegrableOn (fun t : ℝ => (2 / log b + 2 / (log b) ^ 2) * t ^ (-(2 : ℝ))) (Ioi b) :=
      (iorp (by norm_num : -(2 : ℝ) < -1) h3).const_mul _
    have hf : AEStronglyMeasurable g (volume.restrict (Ioi b)) := by
      have hc : ContinuousOn g (Ioi b) := fun t ht => by
        have h7 : 1 < t := by linarith [ht.out]
        have h8 : 0 < t := by linarith
        have h9 := lp h7
        exact (((cac.mul (cal h8.ne')).add cac).div
          ((continuousAt_id.pow 2).mul ((cal h8.ne').pow 2)) (by dsimp; positivity)).continuousWithinAt
      exact hc.aestronglyMeasurable msIoi
    refine he.mono' hf ((aeri msIoi).mpr (eof fun t ht => ?_))
    have h7 : 1 < t := by linarith [ht.out]
    have h8 : 0 < t := by linarith
    have h9 := lp h7
    have hg := lll h3 (le_of_lt ht)
    rw [norm_eq_abs, aop (by dsimp [g]; positivity)]
    have hh : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by rw [rpow_neg h8.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [hh]
    have h1 : 2 / log t ≤ 2 / log b := dldl (by norm_num) h4 hg
    have h2 : 2 / (log t) ^ 2 ≤ 2 / (log b) ^ 2 := dldl (by norm_num) (by positivity) (by nlinarith)
    have hi : g t = (2 / log t + 2 / (log t) ^ 2) * (t ^ 2)⁻¹ := by
      dsimp [g]; field_simp [h9.ne', h8.ne']
    rw [hi]; exact mlr (by linarith) (by positivity)
  have hj : Tendsto (fun x : ℝ => -(2 / (x * log x))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => 2 / (x * log x)) atTop (𝓝 0) := by
      refine sqz ?_ ?_ ((tcn (x := (2 : ℝ))).div_atTop tendsto_id)
      · filter_upwards [egat (1 : ℝ)] with x hx; have := lp hx; positivity
      · filter_upwards [egat (exp 1)] with x hx
        have h1 : 1 < log x := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hx
        have hk : 0 < x := lt_trans (exp_pos 1) hx
        simp only [id_eq]; exact dldl (by norm_num) hk (by nlinarith)
    simpa using h0.neg
  have hl : ∫ t in Ioi b, g t = 2 / (b * log b) := by
    simpa using iifdt h6 ha hj
  have hm : IntegrableOn (fun t : ℝ => w2 t * t) (Ioi b) := by
    have hc := iow2c hb (s := 1) (by simp)
    exact IntegrableOn.congr_fun hc.re (fun t _ => by simp) msIoi
  have hg : ∫ t in Ioi b, w2 t * t ≤ ∫ t in Ioi b, g t := by
    refine setIntegral_mono_on hm ha msIoi fun t ht => ?_
    have h7 : 1 < t := by linarith [ht.out]
    have h9 := lp h7
    have hi : w2 t * t = (2 * log t + 1) / (t ^ 2 * (log t) ^ 2) := by
      unfold w2; field_simp [h9.ne', (show t ≠ 0 by linarith)]
    rw [hi]; exact dldr (by linarith) (by positivity)
  rw [hl] at hg
  rw [Real.rpow_neg_one]
  exact hg.trans_eq (by field_simp [h3.ne', h4.ne'])

lemma Wdiff {b : ℝ} (hb : 2 ≤ b) : DOn (W b) {s : ℂ | s.re < 2} := by
  intro s₀ h0
  have h0' : s₀.re < 2 := h0
  have h1 : 0 < b := by linarith
  have h3 : 0 < log b := lp (by linarith)
  let r : ℝ := (2 - s₀.re) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have h4 : s₀.re + r < 2 := by dsimp [r]; linarith
  let v0 (t : ℝ) : ℝ := (2 + 1 / log b) * t ^ (s₀.re + r - 3)
  have h5 : IntegrableOn v0 (Ioi b) :=
    (iorp (by linarith : s₀.re + r - 3 < -1) h1).const_mul _
  have h6 : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun t : ℝ => (w2 t : ℂ) * (t : ℂ) ^ s) (volume.restrict (Ioi b)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
    rw [mem_ball, den] at hs
    have h7 : s.re < 2 := by have := (arln (s - s₀)).trans hs.le; simp at this; linarith [(abs_le.mp this).2]
    exact (iow2c hb h7).aestronglyMeasurable
  have h8 : AEStronglyMeasurable (fun t : ℝ => (w2 t : ℂ) * ((t : ℂ) ^ s₀ * Complex.log (t : ℂ))) (volume.restrict (Ioi b)) := by
    have hc : ContinuousOn (fun t : ℝ => (w2 t : ℂ) * ((t : ℂ) ^ s₀ * (log t : ℂ))) (Ioi b) := fun t ht => by
      have h9 : 1 < t := by linarith [ht.out]
      have ha : 0 < t := by linarith
      have he := lp h9
      have hf : ContinuousAt (fun x : ℝ => (w2 x : ℂ)) t :=
        cofR.continuousAt.comp (((cac.mul (cal ha.ne')).add cac).div
          ((continuousAt_id.pow 3).mul ((cal ha.ne').pow 2)) (by dsimp; positivity))
      have hg : ContinuousAt (fun x : ℝ => (x : ℂ) ^ s₀) t :=
        cocc t s₀ (Or.inr (by intro h; linarith))
      have hh : ContinuousAt (fun x : ℝ => (log x : ℂ)) t :=
        cofR.continuousAt.comp (cal ha.ne')
      exact (hf.mul (hg.mul hh)).continuousWithinAt
    refine (hc.aestronglyMeasurable msIoi).congr ((aeri msIoi).mpr (eof fun t ht => ?_))
    dsimp only; rw [oal (by linarith [ht.out])]
  have hd : HasDerivAt (W b) (∫ t in Ioi b, (w2 t : ℂ) * ((t : ℂ) ^ s₀ * Complex.log (t : ℂ))) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t => (w2 t : ℂ) * (t : ℂ) ^ s)
      (F' := fun s t => (w2 t : ℂ) * ((t : ℂ) ^ s * Complex.log (t : ℂ)))
      (Metric.ball_mem_nhds s₀ hr)
      h6 (iow2c hb h0') h8 ?_ h5 ?_).2
    · exact (aeri msIoi).mpr (eof fun t ht s hs => by
        rw [mem_ball, den] at hs
        have h9 : 1 < t := by linarith [ht.out]
        have ha : 0 < t := by linarith
        have he := lp h9
        have h7 : s.re ≤ s₀.re + r := by
          have := (arln (s - s₀)).trans hs.le; simp at this; linarith [(abs_le.mp this).2]
        rw [nm, nm, nr_eq, aop (w2p h9),
          ncp ha, ← oal ha.le, norm_real,
          norm_eq_abs, aop he]
        have hi : w2 t * log t ≤ (2 + 1 / log b) * t ^ (-(3 : ℝ)) := by
          have hj : t ^ (-(3 : ℝ)) = (t ^ 3)⁻¹ := by rw [rpow_neg ha.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
          rw [hj, show w2 t * log t = (2 + 1 / log t) * (t ^ 3)⁻¹ by unfold w2; field_simp [ha.ne', he.ne']]
          exact mlr (ala le_rfl (odl h3 (lll h1 (le_of_lt ht)))) (by positivity)
        have hk : t ^ s.re ≤ t ^ (s₀.re + r) := rlre h9.le h7
        calc w2 t * (t ^ s.re * log t) = (w2 t * log t) * t ^ s.re := by ring
          _ ≤ ((2 + 1 / log b) * t ^ (-(3 : ℝ))) * t ^ (s₀.re + r) :=
              mlm hi hk (rpn ha.le _) (by positivity)
          _ = v0 t := by dsimp [v0]; rw [mul_assoc, ← rpow_add ha]; congr 2; ring)
    · exact (aeri msIoi).mpr (eof fun t ht s _ => by
        have ha : 0 < t := lt_trans h1 ht
        exact ((hdid s).const_cpow (Or.inl (ozm ha.ne'))).const_mul (w2 t : ℂ) |>.congr_deriv (by dsimp; ring))
  exact hd.differentiableAt.differentiableWithinAt

lemma hdcp {t : ℝ} (ht : 0 < t) (a : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ a) (a * (t : ℂ) ^ (a - 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ => cexp (a * (log x : ℂ))) (a * (t : ℂ) ^ (a - 1)) t := by
    have hd := ((hasDerivAt_log ht.ne').ofReal_comp.const_mul a).cexp
    refine hd.congr_deriv ?_
    rw [cdz (ozm ht.ne'), ← oal ht.le]
    have h0 : cexp ((log t : ℂ) * (a - 1)) = cexp (a * (log t : ℂ)) * (t : ℂ)⁻¹ := by
      rw [mul_sub, mul_one, Complex.exp_sub, ← ofReal_exp, exp_log ht, demi, mc (log t : ℂ)]
    rw [h0]; push_cast; ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  rw [cdz (ozm hx.ne'), ← oal hx.le, mc]

lemma tcpdl {s : ℂ} (hs : s.re < 2) (k : ℕ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (s - 2) / (log t : ℂ) ^ k) atTop (𝓝 0) := by
  rw [tznt]
  have h0 : Tendsto (fun t : ℝ => t ^ (s.re - 2)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 - s.re by linarith)
    exact h.congr fun t => by congr 1; ring
  refine sqz (eof fun _ => nnn _) ?_ h0
  filter_upwards [egat (exp 1)] with t ht
  have h1 : 0 < t := lt_trans (exp_pos 1) ht
  have h3 : 1 < log t := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) ht
  rw [nd, norm_pow, ncp h1, norm_real,
    norm_eq_abs, aop (by linarith)]
  simp only [sub_re, show (2 : ℂ).re = 2 by rfl]
  exact div_le_self (rpn h1.le _) (one_le_pow₀ h3.le)

lemma Wibp {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 2) :
    W b s = (b : ℂ) ^ (s - 2) / (log b : ℂ) + s * ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) := by
  have h0 : 0 < log b := lp (by linarith)
  have h3 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 3) / (log t : ℂ)) (Ioi b) := by
    simpa only [pow_one] using (iorlp hb hs 1).1
  let F (t : ℝ) : ℂ := -((t : ℂ) ^ (s - 2) / (log t : ℂ))
  let f' (t : ℝ) : ℂ := (w2 t : ℂ) * (t : ℂ) ^ s - s * ((t : ℂ) ^ (s - 3) / (log t : ℂ))
  have h4 : ∀ t ∈ Ici b, HasDerivAt F (f' t) t := fun t ht => by
    have h5 : 1 < t := by linarith [ht.out]
    have h6 : 0 < t := by linarith
    have h7 := lp h5
    have h1 := hdcp h6 (s - 2)
    have h2 := (hasDerivAt_log h6.ne').ofReal_comp
    have hq := (h1.div h2 (ozm h7.ne')).neg
    refine hq.congr_deriv ?_
    dsimp [f']
    rw [w2cp h5 s]
    have h8 : (t : ℂ) ^ (s - 2) = (t : ℂ) ^ (s - 3) * (t : ℂ) := by
      calc (t : ℂ) ^ (s - 2) = (t : ℂ) ^ ((s - 3) + 1) := by congr 1; ring
        _ = (t : ℂ) ^ (s - 3) * (t : ℂ) := by rw [Complex.cpow_add _ _ (ozm h6.ne'), Complex.cpow_one]
    have h9 : s - 2 - 1 = s - 3 := by ring
    rw [h9, h8]; push_cast
    field_simp [ozm h6.ne', ozm h7.ne']; ring
  have ha' : IntegrableOn f' (Ioi b) :=
    (iow2c hb hs).sub (h3.const_mul s)
  have hc : Tendsto F atTop (𝓝 0) := by
    have h := (tcpdl hs 1).neg
    simpa [F] using h
  have hd := iifdt h4 ha' hc
  dsimp [F, f'] at hd
  rw [integral_sub (iow2c hb hs) (h3.const_mul s), icm] at hd
  unfold W
  have he : (0 : ℂ) - -((b : ℂ) ^ (s - 2) / (log b : ℂ)) = (b : ℂ) ^ (s - 2) / (log b : ℂ) := by ring
  rw [he] at hd
  linear_combination hd

lemma rlpibp {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 2) (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k =
      -((b : ℂ) ^ (s - 2) / ((s - 2) * (log b : ℂ) ^ k)) +
        ((k : ℂ) / (s - 2)) * ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ (k + 1) := by
  have h0 : s - 2 ≠ 0 := fun h => by have := ca re h; simp at this; linarith
  let F (t : ℝ) : ℂ := (t : ℂ) ^ (s - 2) / ((s - 2) * (log t : ℂ) ^ k)
  let f' (t : ℝ) : ℂ := (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ k -
    ((k : ℂ) / (s - 2)) * ((t : ℂ) ^ (s - 3) / (log t : ℂ) ^ (k + 1))
  have h3 : ∀ t ∈ Ici b, HasDerivAt F (f' t) t := fun t ht => by
    have h4 : 1 < t := by linarith [ht.out]
    have h5 : 0 < t := by linarith
    have h6 := lp h4
    have h1 := hdcp h5 (s - 2)
    have h2 : HasDerivAt (fun x : ℝ => (s - 2) * (log x : ℂ) ^ k)
        ((s - 2) * ((k : ℂ) * (log t : ℂ) ^ (k - 1) * ((t : ℂ)⁻¹))) t := by
      have h7 := ((hasDerivAt_log h5.ne').ofReal_comp).fun_pow k
      refine (h7.const_mul (s - 2)).congr_deriv ?_; push_cast; ring
    have h8 : (s - 2) * (log t : ℂ) ^ k ≠ 0 := mnz h0 (pnz k (ozm h6.ne'))
    refine (h1.div h2 h8).congr_deriv ?_
    dsimp [f']
    have h9 : (t : ℂ) ^ (s - 2) = (t : ℂ) ^ (s - 3) * (t : ℂ) := by
      calc (t : ℂ) ^ (s - 2) = (t : ℂ) ^ ((s - 3) + 1) := by congr 1; ring
        _ = (t : ℂ) ^ (s - 3) * (t : ℂ) := by rw [Complex.cpow_add _ _ (ozm h5.ne'), Complex.cpow_one]
    have ha : s - 2 - 1 = s - 3 := by ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [ha, h9, Nat.succ_sub_one, pow_succ (log t : ℂ) (m + 1), pow_succ (log t : ℂ) m]
    field_simp [h0, ozm h5.ne', ozm h6.ne', pnz m (ozm h6.ne')]
  have hc' : IntegrableOn f' (Ioi b) :=
    (iorlp hb hs k).1.sub ((iorlp hb hs (k + 1)).1.const_mul _)
  have hd : Tendsto F atTop (𝓝 0) := by
    have h := (tcpdl hs k).div_const (s - 2)
    rw [zero_div] at h
    exact h.congr fun t => by dsimp [F]; rw [div_div, mc (s - 2)]
  have he := iifdt h3 hc' hd
  dsimp [F, f'] at he
  rw [integral_sub (iorlp hb hs k).1 ((iorlp hb hs (k + 1)).1.const_mul _),
    icm, zero_sub] at he
  linear_combination he

lemma Hmeq {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 2) (hs0 : s ≠ 0) :
    H b s = -2 * (b : ℂ) ^ (s - 2) / (s * (s - 2) * (log b : ℂ)) -
      (b : ℂ) ^ (s - 2) / ((s - 2) ^ 2 * (log b : ℂ) ^ 2) +
      (2 / (s - 2) ^ 2) * ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ 3 := by
  have h0 : s - 2 ≠ 0 := fun h => by have := ca re h; simp at this; linarith
  have h3 : (log b : ℂ) ≠ 0 := ozm (lp (by linarith)).ne'
  have h1 := rlpibp hb hs 1 le_rfl
  simp only [pow_one, nc1] at h1
  unfold H
  rw [Wibp hb hs, h1, rlpibp hb hs 2 (by norm_num)]
  push_cast
  field_simp [hs0, h0, h3]; ring

lemma nHle {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 2) (hs0 : s ≠ 0) :
    ‖H b s‖ ≤ b ^ (s.re - 2) * (2 / (‖s‖ * ‖s - 2‖ * log b) +
      1 / (‖s - 2‖ ^ 2 * (log b) ^ 2) + 2 / (‖s - 2‖ ^ 2 * (2 - s.re) * (log b) ^ 3)) := by
  have h0 : 0 < b := by linarith
  have h1 : 0 < log b := lp (by linarith)
  have h3 : 0 < ‖s - 2‖ := norm_pos_iff.mpr (fun h => by have := ca re h; simp at this; linarith)
  rw [Hmeq hb hs hs0]
  have h4 : ‖(b : ℂ) ^ (s - 2)‖ = b ^ (s.re - 2) := by
    rw [ncp h0]; simp
  have h5 : ‖-2 * (b : ℂ) ^ (s - 2) / (s * (s - 2) * (log b : ℂ))‖ =
      b ^ (s.re - 2) * (2 / (‖s‖ * ‖s - 2‖ * log b)) := by
    rw [nd, nm, nm, nm, nn, show ‖(2 : ℂ)‖ = 2 by simp, h4,
      nr_eq, aop h1]; ring
  have h6 : ‖(b : ℂ) ^ (s - 2) / ((s - 2) ^ 2 * (log b : ℂ) ^ 2)‖ =
      b ^ (s.re - 2) * (1 / (‖s - 2‖ ^ 2 * (log b) ^ 2)) := by
    rw [nd, nm, norm_pow, norm_pow, h4, nr_eq, aop h1]; ring
  have h7 : ‖(2 / (s - 2) ^ 2) * ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ 3‖ ≤
      b ^ (s.re - 2) * (2 / (‖s - 2‖ ^ 2 * (2 - s.re) * (log b) ^ 3)) := by
    rw [nm, nd, show ‖(2 : ℂ)‖ = 2 by simp, norm_pow]
    calc (2 / ‖s - 2‖ ^ 2) * ‖∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ 3‖
        ≤ (2 / ‖s - 2‖ ^ 2) * (b ^ (s.re - 2) / ((2 - s.re) * (log b) ^ 3)) :=
          mll (iorlp hb hs 3).2 (by positivity)
      _ = b ^ (s.re - 2) * (2 / (‖s - 2‖ ^ 2 * (2 - s.re) * (log b) ^ 3)) := by
          field_simp [h3.ne', show 2 - s.re ≠ 0 by linarith, h1.ne']
  have h8 := nal (-2 * (b : ℂ) ^ (s - 2) / (s * (s - 2) * (log b : ℂ)) -
      (b : ℂ) ^ (s - 2) / ((s - 2) ^ 2 * (log b : ℂ) ^ 2))
      ((2 / (s - 2) ^ 2) * ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) ^ 3)
  have h9 := nsl (-2 * (b : ℂ) ^ (s - 2) / (s * (s - 2) * (log b : ℂ)))
      ((b : ℂ) ^ (s - 2) / ((s - 2) ^ 2 * (log b : ℂ) ^ 2))
  linarith

lemma nHrh {b : ℝ} (hb : 2 ≤ b) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖H b ρ‖ ≤ (1 / ‖ρ‖ ^ 2) *
      (b ^ ((1 / 2 : ℝ) - 2) * (log b)⁻¹ * (2 + (log b)⁻¹ + 4 / (3 * (log b) ^ 2))) := by
  have h0 : 0 < b := by linarith
  have h4 : 0 < log b := lp (by linarith)
  have v0 : ρ ≠ 0 := fun h => by rw [h, zero_re] at hre; norm_num at hre
  have v1 : 0 < ‖ρ‖ := norm_pos_iff.mpr v0
  have h5 : ‖ρ‖ ^ 2 ≤ ‖ρ - 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [hre]; norm_num
  have h6 : ‖ρ‖ ≤ ‖ρ - 2‖ := by nlinarith [nnn ρ, nnn (ρ - 2)]
  have h1 : 2 / (‖ρ‖ * ‖ρ - 2‖ * log b) ≤ 2 / (‖ρ‖ ^ 2 * log b) :=
    dldl (by norm_num) (by positivity)
      (mlr (by rw [sq]; exact mll h6 v1.le) h4.le)
  have h2 : 1 / (‖ρ - 2‖ ^ 2 * (log b) ^ 2) ≤ 1 / (‖ρ‖ ^ 2 * (log b) ^ 2) :=
    dldl zero_le_one (by positivity) (mlr h5 (by positivity))
  have h3 : 2 / (‖ρ - 2‖ ^ 2 * (2 - (1 / 2 : ℝ)) * (log b) ^ 3) ≤ 4 / (3 * ‖ρ‖ ^ 2 * (log b) ^ 3) := by
    have h7 : 4 / (3 * ‖ρ‖ ^ 2 * (log b) ^ 3) = 2 / (‖ρ‖ ^ 2 * (2 - (1 / 2 : ℝ)) * (log b) ^ 3) := by
      field_simp [v1.ne', h4.ne']; ring
    rw [h7]
    exact dldl (by norm_num) (by positivity)
      (mlr (mlr h5 (by norm_num)) (by positivity))
  have h8 := nHle hb (by linarith : ρ.re < 2) v0
  rw [hre] at h8
  calc ‖H b ρ‖ ≤ b ^ ((1 / 2 : ℝ) - 2) * (2 / (‖ρ‖ * ‖ρ - 2‖ * log b) +
          1 / (‖ρ - 2‖ ^ 2 * (log b) ^ 2) + 2 / (‖ρ - 2‖ ^ 2 * (2 - (1 / 2 : ℝ)) * (log b) ^ 3)) := h8
    _ ≤ b ^ ((1 / 2 : ℝ) - 2) * (2 / (‖ρ‖ ^ 2 * log b) +
          1 / (‖ρ‖ ^ 2 * (log b) ^ 2) + 4 / (3 * ‖ρ‖ ^ 2 * (log b) ^ 3)) :=
        mll (by linarith) (rpn h0.le _)
    _ = (1 / ‖ρ‖ ^ 2) * (b ^ ((1 / 2 : ℝ) - 2) * (log b)⁻¹ * (2 + (log b)⁻¹ + 4 / (3 * (log b) ^ 2))) := by
        field_simp [v1.ne', h4.ne']

lemma nHh {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re ≤ 3 / 2) (hs0 : s ≠ 0) :
    ‖H b s‖ ≤ (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) *
      b ^ (s.re - 2) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) := by
  have h0 : 0 < b := by linarith
  have h5 : 0 < log b := lp (by linarith)
  have h6 := norm_pos_iff.mpr hs0
  have h7 : 0 < ‖s - 2‖ := norm_pos_iff.mpr (fun h => by have := ca re h; simp at this; linarith)
  have h8 : 0 < min ‖s‖ ‖s - 2‖ := lt_min h6 h7
  have h9 := nHle hb (by linarith : s.re < 2) hs0
  have h1 : 2 / (‖s‖ * ‖s - 2‖ * log b) ≤ (2 / log b) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) := by
    rw [div_div, mc (log b)]
    exact dldl (by norm_num) (by positivity)
      (mlr (mlr (min_le_left ‖s‖ ‖s - 2‖) h7.le) h5.le)
  have h2 : 1 / (‖s - 2‖ ^ 2 * (log b) ^ 2) ≤ (1 / (log b) ^ 2) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) := by
    rw [div_div, mc ((log b) ^ 2), sq]
    exact dldl zero_le_one (by positivity)
      (mlr (mlr (min_le_right ‖s‖ ‖s - 2‖) h7.le) (by positivity))
  have h3 : 2 / (‖s - 2‖ ^ 2 * (2 - s.re) * (log b) ^ 3) ≤ (4 / (log b) ^ 3) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) := by
    rw [div_div, mc ((log b) ^ 3)]
    have h4 : 2 / (‖s - 2‖ ^ 2 * (2 - s.re) * (log b) ^ 3) ≤ 2 / (‖s - 2‖ ^ 2 * (1 / 2) * (log b) ^ 3) :=
      dldl (by norm_num) (by positivity)
        (mlr (mll (by linarith) (sq_nonneg _)) (by positivity))
    have ha : 2 / (‖s - 2‖ ^ 2 * (1 / 2) * (log b) ^ 3) = 4 / (‖s - 2‖ * ‖s - 2‖ * (log b) ^ 3) := by
      field_simp [h7.ne', h5.ne']; ring
    rw [ha] at h4
    exact h4.trans (dldl (by norm_num) (by positivity)
      (mlr (mlr (min_le_right ‖s‖ ‖s - 2‖) h7.le) (by positivity)))
  calc ‖H b s‖ ≤ b ^ (s.re - 2) * ((2 / log b) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) +
          (1 / (log b) ^ 2) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) +
          (4 / (log b) ^ 3) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖)) :=
        h9.trans (mll (by linarith) (rpn h0.le _))
    _ = (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) *
          b ^ (s.re - 2) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) := by ring

lemma nHv {b : ℝ} (hb : 2 ≤ b) {σ : ℝ} (hσ : σ ≤ 3 / 2) (hσ0 : σ ≠ 0) (y : ℝ) :
    ‖H b ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      ((2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ (σ - 2) /
        min (min (σ ^ 2) ((σ - 2) ^ 2)) 1) * (1 + y ^ 2)⁻¹ := by
  let s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have h0 : s ≠ 0 := fun h => hσ0 (by have := ca re h; simp [s] at this; exact this)
  have h3 := nHh hb (by simp [s]; exact hσ) h0
  simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero] at h3
  let m : ℝ := min (min (σ ^ 2) ((σ - 2) ^ 2)) 1
  have h4 : 0 < m := lt_min (lt_min (sq_pos_of_ne_zero hσ0) (sq_pos_of_ne_zero (by linarith))) one_pos
  have h1 : m * (1 + y ^ 2) ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]
    have h5 : m ≤ σ ^ 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h6 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg y]
  have h2 : m * (1 + y ^ 2) ≤ ‖s - 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]
    have h7 : m ≤ (σ - 2) ^ 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have h8 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg y]
  have h9 : m * (1 + y ^ 2) ≤ min ‖s‖ ‖s - 2‖ * ‖s - 2‖ := by
    have ha : (m * (1 + y ^ 2)) ^ 2 ≤ (min ‖s‖ ‖s - 2‖ * ‖s - 2‖) ^ 2 := by
      rcases le_total ‖s‖ ‖s - 2‖ with hle | hle
      · rw [min_eq_left hle]
        calc (m * (1 + y ^ 2)) ^ 2 = (m * (1 + y ^ 2)) * (m * (1 + y ^ 2)) := sq _
          _ ≤ ‖s‖ ^ 2 * ‖s - 2‖ ^ 2 := mlm h1 h2 (by positivity) (sq_nonneg _)
          _ = (‖s‖ * ‖s - 2‖) ^ 2 := by ring
      · rw [min_eq_right hle]
        calc (m * (1 + y ^ 2)) ^ 2 = (m * (1 + y ^ 2)) * (m * (1 + y ^ 2)) := sq _
          _ ≤ ‖s - 2‖ ^ 2 * ‖s - 2‖ ^ 2 := mlm h2 h2 (by positivity) (sq_nonneg _)
          _ = (‖s - 2‖ * ‖s - 2‖) ^ 2 := by ring
    have hc : 0 ≤ m * (1 + y ^ 2) := by positivity
    have hd : 0 ≤ min ‖s‖ ‖s - 2‖ * ‖s - 2‖ := mnn (le_min (nnn s) (nnn (s - 2))) (nnn _)
    nlinarith [sq_nonneg (m * (1 + y ^ 2) - min ‖s‖ ‖s - 2‖ * ‖s - 2‖)]
  have hC : 0 ≤ (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ (σ - 2) := by
    have he : 0 < log b := lp (by linarith)
    exact mnn (by positivity) (rpn (by linarith) _)
  refine h3.trans ?_
  calc (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ (σ - 2) / (min ‖s‖ ‖s - 2‖ * ‖s - 2‖)
      ≤ (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ (σ - 2) / (m * (1 + y ^ 2)) :=
        dldl hC (by positivity) h9
    _ = ((2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ (σ - 2) / m) * (1 + y ^ 2)⁻¹ := by
        rw [div_mul_eq_div_div, demi]

lemma iHv {b : ℝ} (hb : 2 ≤ b) {σ : ℝ} (hσ : σ ≤ 3 / 2) (hσ0 : σ ≠ 0) :
    Integrable (fun y : ℝ => H b ((σ : ℂ) + (y : ℂ) * I)) := by
  have h0 : Continuous (fun y : ℝ => H b ((σ : ℂ) + (y : ℂ) * I)) := by
    have h1 : Continuous (fun y : ℝ => W b ((σ : ℂ) + (y : ℂ) * I)) := by
      rw [cica]; intro y
      have hd : DAt (W b) ((σ : ℂ) + (y : ℂ) * I) :=
        (Wdiff hb).differentiableAt (isOpen_lt cre cc |>.mem_nhds (by simp; linarith))
      exact hd.continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I)
        (cac.add (cofR.continuousAt.mul cac))
    exact h1.div (by fun_prop) fun y h => hσ0 (by have := ca re h; simp at this; exact this)
  exact (integrable_inv_one_add_sq.const_mul _).mono' h0.aestronglyMeasurable
    (eof fun y => nHv hb hσ hσ0 y)

lemma Vmi {b : ℝ} (hb : 2 ≤ b) {u : ℝ} (hu : 0 < u) :
    (V b u : ℂ) = (1 / (2 * π : ℂ)) * ∫ y : ℝ, H b (3 / 2 + (y : ℂ) * I) * (u : ℂ) ^ (-(3 / 2 + (y : ℂ) * I)) := by
  open scoped FourierTransform in
  have h4 : 0 < b := by linarith
  have h5 : 0 < log b := lp (by linarith)
  have h6 : Integrable (fun y : ℝ => H b (3 / 2 + (y : ℂ) * I)) := by
    simpa using iHv hb (σ := 3 / 2) (by norm_num) (by norm_num)
  let g : ℝ → ℂ := fun x => ((V b (exp x) * exp ((3 / 2 : ℝ) * x) : ℝ) : ℂ)
  have h7 : Continuous g := by
    have h8 : Continuous (fun x : ℝ => V b (exp x)) := by
      unfold V
      have hm : Continuous (fun x : ℝ => max b (exp x)) := cc.max Real.continuous_exp
      refine cc.div ((hm.pow 2).mul (hm.log fun x => (lt_of_lt_of_le h4 (le_max_left _ _)).ne')) fun x => ?_
      have h9 : 2 ≤ max b (exp x) := le_trans hb (le_max_left _ _)
      have ha : 0 < log (max b (exp x)) := lp (by linarith)
      positivity
    exact cofR.comp (h8.mul (Real.continuous_exp.comp (cc.mul continuous_id)))
  have hc : IntegrableOn g (Iic (log b)) := by
    have he : IntegrableOn (fun x : ℝ => (1 / (b ^ 2 * log b)) * exp ((3 / 2 : ℝ) * x)) (Iic (log b)) := by
      have h1 : IntegrableOn (fun y : ℝ => exp (-(3 / 2 : ℝ) * y)) (Ioi (-log b)) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -(3 / 2 : ℝ) < 0 by norm_num) (-log b)
      have h2 : IntegrableOn (fun x : ℝ => exp ((3 / 2 : ℝ) * x)) (Iic (log b)) := by
        have hf : IntegrableOn (fun x : ℝ => exp (-(3 / 2 : ℝ) * (-x))) (Ici (-log b) |>.preimage Neg.neg) := by
          have h1' : IntegrableOn (fun y : ℝ => exp (-(3 / 2 : ℝ) * y)) (Ici (-log b)) :=
            h1.congr_set_ae Ioi_ae_eq_Ici.symm
          exact h1'.comp_neg
        have hg : Neg.neg ⁻¹' Ici (-log b) = Iic (log b) := by ext x; simp
        rw [hg] at hf
        exact IntegrableOn.congr_fun hf (fun x _ => by congr 1; ring) measurableSet_Iic
      exact h2.const_mul _
    refine he.mono' h7.aestronglyMeasurable ((aeri measurableSet_Iic).mpr (eof fun x hx => ?_))
    have hh : exp x ≤ b := by rw [← exp_log h4]; exact exp_le_exp.mpr hx
    simp only [g, V, max_eq_left hh, nr_eq]
    rw [aop (by positivity)]
  have hi : IntegrableOn g (Ioi (log b)) := by
    have he : IntegrableOn (fun x : ℝ => (log b)⁻¹ * exp (-(1 / 2 : ℝ) * x)) (Ioi (log b)) :=
      (integrableOn_exp_mul_Ioi (show -(1 / 2 : ℝ) < 0 by norm_num) (log b)).const_mul _
    refine he.mono' h7.aestronglyMeasurable ((aeri msIoi).mpr (eof fun x hx => ?_))
    have hj : b ≤ exp x := by rw [← exp_log h4]; exact exp_le_exp.mpr (le_of_lt hx)
    have hk : 0 < x := lt_trans h5 hx
    simp only [g, V, max_eq_right hj, log_exp, nr_eq]
    rw [aop (by positivity)]
    have hl : exp x ^ 2 = exp (2 * x) := by rw [sq, ← exp_add]; ring_nf
    rw [hl, one_div, mul_inv, mc (exp (2 * x))⁻¹, mul_assoc, ← exp_neg, ← exp_add,
      show -(2 * x) + 3 / 2 * x = -(1 / 2 : ℝ) * x by ring]
    exact mlr (inv_anti₀ h5 (le_of_lt hx)) (exp_pos _).le
  have hn : Integrable g := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Iic (log b)), compl_Iic]
    exact hc.union hi
  have ho : ∀ ξ : ℝ, 𝓕 g ξ = H b (3 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) := fun ξ => by
    let s : ℂ := 3 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I
    have hp : s.re = 3 / 2 := by simp [s]
    have hq : s ≠ 0 := fun h => by have := ca re h; simp [s] at this
    rw [Real.fourier_eq']
    have hr : Integrable (fun x : ℝ => cexp ((-2 * π * (x * ξ) : ℝ) * I) • g x) := by
      refine hn.norm.mono' ((by fun_prop : Continuous fun x : ℝ => cexp ((-2 * π * (x * ξ) : ℝ) * I)).mul h7).aestronglyMeasurable
        (eof fun x => ?_)
      rw [smul_eq_mul, nm, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hs : (∫ x : ℝ, cexp ((-2 * π * (x * ξ) : ℝ) * I) • g x) =
        (∫ x in Iic (log b), (V b (exp x) : ℂ) * cexp (s * (x : ℂ))) +
        (∫ x in Ioi (log b), (V b (exp x) : ℂ) * cexp (s * (x : ℂ))) := by
      have hv (x : ℝ) : cexp ((-2 * π * (x * ξ) : ℝ) * I) • g x = (V b (exp x) : ℂ) * cexp (s * (x : ℂ)) := by
        dsimp [g, s]
        have hw : ((V b (exp x) * exp ((3 / 2 : ℝ) * x) : ℝ) : ℂ) =
            (V b (exp x) : ℂ) * cexp (((3 / 2 : ℝ) * x : ℝ) : ℂ) := by
          rw [ofReal_mul, ofReal_exp]
        rw [hw]
        calc cexp ((-2 * π * (x * ξ) : ℝ) * I) * ((V b (exp x) : ℂ) * cexp (((3 / 2 : ℝ) * x : ℝ) : ℂ))
            = (V b (exp x) : ℂ) * (cexp (((3 / 2 : ℝ) * x : ℝ) : ℂ) * cexp ((-2 * π * (x * ξ) : ℝ) * I)) := by ring
          _ = (V b (exp x) : ℂ) * cexp ((3 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) * (x : ℂ)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      have := (integral_add_compl (measurableSet_Iic (a := log b)) hr).symm
      rw [compl_Iic] at this
      rw [this]; congr 1
      · exact sicf measurableSet_Iic fun x _ => hv x
      · exact sicf msIoi fun x _ => hv x
    have hy : (∫ x in Iic (log b), (V b (exp x) : ℂ) * cexp (s * (x : ℂ))) =
        (b : ℂ) ^ (s - 2) / (s * (log b : ℂ)) := by
      have h1 : (∫ x in Iic (log b), (V b (exp x) : ℂ) * cexp (s * (x : ℂ))) =
          ((1 / (b ^ 2 * log b) : ℝ) : ℂ) * ∫ x in Iic (log b), cexp (s * (x : ℂ)) := by
        rw [← icm]
        refine sicf measurableSet_Iic fun x hx => ?_
        have hh : exp x ≤ b := by rw [← exp_log h4]; exact exp_le_exp.mpr hx
        simp [V, max_eq_left hh]
      have h2 : ∫ x in Iic (log b), cexp (s * (x : ℂ)) = (b : ℂ) ^ s / s := by
        have hf : ∫ x in Iic (log b), cexp (s * (x : ℂ)) = ∫ u in Ioi (-log b), cexp (-(s * (u : ℂ))) := by
          have hz := integral_comp_neg_Ioi (f := fun x : ℝ => cexp (s * (x : ℂ))) (-log b)
          rw [neg_neg] at hz
          rw [← hz]
          refine sicf msIoi fun u _ => by congr 1; push_cast; ring
        rw [hf]
        have hd : ∀ u ∈ Ici (-log b), HasDerivAt (fun t : ℝ => -cexp (-(s * (t : ℂ))) / s) (cexp (-(s * (u : ℂ)))) u := fun u _ => by
          have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul s).neg.cexp.neg.div_const s
          refine h.congr_deriv ?_; simp [Complex.ofRealCLM_apply]; field_simp [hq]
        have hA : IntegrableOn (fun u : ℝ => cexp (-(s * (u : ℂ)))) (Ioi (-log b)) := by
          have he := integrableOn_exp_mul_Ioi (show -(3 / 2 : ℝ) < 0 by norm_num) (-log b)
          refine he.mono' (by fun_prop : Continuous fun u : ℝ => cexp (-(s * (u : ℂ)))).aestronglyMeasurable
            (eof fun u => ?_)
          rw [norm_exp]; simp [hp, neg_mul]
        have hB : Tendsto (fun t : ℝ => -cexp (-(s * (t : ℂ))) / s) atTop (𝓝 0) := by
          rw [tznt]
          have h0 : Tendsto (fun t : ℝ => exp (-(3 / 2 : ℝ) * t) / ‖s‖) atTop (𝓝 0) := by
            simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(3 / 2 : ℝ) < 0))).div_const ‖s‖
          exact h0.congr fun t => by rw [nd, nn, norm_exp]; simp [hp, neg_mul]
        have hC := iifdt hd hA hB
        rw [hC, zero_sub, neg_div, neg_neg, cdz (ozm h4.ne'),
          ← oal h4.le]
        congr 2; push_cast; ring
      rw [h1, h2, show (b : ℂ) ^ (s - 2) = (b : ℂ) ^ s / (b : ℂ) ^ 2 by
        rw [Complex.cpow_sub _ _ (ozm h4.ne')]; norm_cast]
      push_cast; field_simp [hq, ozm h4.ne', ozm h5.ne']
    have hD : (∫ x in Ioi (log b), (V b (exp x) : ℂ) * cexp (s * (x : ℂ))) =
        ∫ t in Ioi b, (t : ℂ) ^ (s - 3) / (log t : ℂ) := by
      have hE : exp '' Ioi (log b) = Ioi b := by
        ext t; simp only [mem_image, mem_Ioi]
        constructor
        · rintro ⟨x, hx, rfl⟩; rw [← exp_log h4]; exact exp_lt_exp.mpr hx
        · intro ht; exact ⟨log t, log_lt_log h4 ht, exp_log (lt_trans h4 ht)⟩
      rw [← hE, integral_image_eq_integral_abs_deriv_smul msIoi
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn]
      refine sicf msIoi fun x hx => ?_
      have hj : b ≤ exp x := by rw [← exp_log h4]; exact exp_le_exp.mpr (le_of_lt hx)
      have hk : 0 < x := lt_trans h5 hx
      rw [aop (exp_pos x), Complex.real_smul, log_exp]
      simp only [V, max_eq_right hj, log_exp]
      rw [cdz (ozm (exp_pos x).ne'),
        ← oal (exp_pos x).le, log_exp]
      push_cast
      have hl : cexp (x : ℂ) ^ 2 = cexp (2 * (x : ℂ)) := by rw [sq, ← Complex.exp_add]; congr 1; ring
      have h3 : cexp (x : ℂ) * cexp ((x : ℂ) * (s - 3)) = cexp (s * (x : ℂ)) / cexp (2 * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
      rw [hl, ← mul_div_assoc, h3]; field_simp [ozm hk.ne', Complex.exp_ne_zero _]
    have hF : (∫ v : ℝ, cexp ((-2 * π * inner ℝ v ξ : ℝ) * I) • g v) =
        ∫ x : ℝ, cexp ((-2 * π * (x * ξ) : ℝ) * I) • g x :=
      ica (eof fun x => by simp [RCLike.inner_apply, mc])
    rw [hF, hs, hy, hD]
    change _ = H b s
    unfold H; rw [Wibp hb (by linarith [hp])]
    field_simp [hq, ozm h5.ne']
  have hG : Integrable (𝓕 g) := by
    have h1 : Integrable (fun ξ : ℝ => H b (3 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I)) :=
      h6.comp_mul_left' (show (-2 * π : ℝ) ≠ 0 by linarith [pi_pos])
    exact h1.congr (eof fun ξ => (ho ξ).symm)
  have hH := congrFun (h7.fourierInv_fourier_eq hn hG) (log u)
  rw [Real.fourierInv_eq'] at hH
  have hI : ∫ y : ℝ, H b (3 / 2 + (y : ℂ) * I) * cexp (-(y : ℂ) * I * (log u : ℂ)) =
      (2 * π : ℂ) * ∫ ξ : ℝ, cexp (((2 * π * (ξ * log u) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
    have hf := Measure.integral_comp_mul_left
      (fun y : ℝ => H b (3 / 2 + (y : ℂ) * I) * cexp (-(y : ℂ) * I * (log u : ℂ))) (-2 * π : ℝ)
    have hJ : |-2 * π| = 2 * π := by rw [abs_mul, abs_neg, aop (by norm_num : (0 : ℝ) < 2), aop pi_pos]
    rw [abs_inv, hJ] at hf
    have hK : (∫ ξ : ℝ, H b (3 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) * cexp (-((-2 * π * ξ : ℝ) : ℂ) * I * (log u : ℂ))) =
        ∫ ξ : ℝ, cexp (((2 * π * (ξ * log u) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
      refine ica (eof fun ξ => ?_)
      dsimp only; rw [ho, smul_eq_mul, mc]; congr 2; push_cast; ring
    rw [hK] at hf
    have hL : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    have hf' : ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, H b (3 / 2 + (y : ℂ) * I) * cexp (-(y : ℂ) * I * (log u : ℂ)) =
        ∫ ξ : ℝ, cexp (((2 * π * (ξ * log u) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
      simpa [Complex.real_smul] using hf.symm
    have hM := ca ((2 * π : ℂ) * ·) hf'
    push_cast at hM ⊢
    rwa [← mul_assoc, mul_inv_cancel₀ hL, one_mul] at hM
  have hH' : ∫ ξ : ℝ, cexp (((2 * π * (ξ * log u) : ℝ) : ℂ) * I) • 𝓕 g ξ = g (log u) := by
    refine Eq.trans (ica (eof fun ξ => ?_)) hH
    dsimp only; rw [RCLike.inner_apply]; simp only [conj_trivial]; congr 2; push_cast; ring
  have hN : ∫ y : ℝ, H b (3 / 2 + (y : ℂ) * I) * (u : ℂ) ^ (-(3 / 2 + (y : ℂ) * I)) =
      cexp (-(3 / 2 : ℂ) * (log u : ℂ)) *
        ∫ y : ℝ, H b (3 / 2 + (y : ℂ) * I) * cexp (-(y : ℂ) * I * (log u : ℂ)) := by
    rw [← icm]
    refine ica (eof fun y => ?_)
    dsimp only
    rw [cdz (ozm hu.ne'), ← oal hu.le]
    have hO : cexp ((log u : ℂ) * -(3 / 2 + (y : ℂ) * I)) =
        cexp (-(3 / 2 : ℂ) * (log u : ℂ)) * cexp (-(y : ℂ) * I * (log u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hO]; ring
  rw [hN, hI, hH']
  dsimp [g]; rw [exp_log hu, ofReal_mul, ofReal_exp]
  have hL : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  symm
  calc (1 / (2 * π : ℂ)) * (cexp (-(3 / 2 : ℂ) * (log u : ℂ)) *
        ((2 * π : ℂ) * ((V b u : ℂ) * cexp (((3 / 2 : ℝ) * log u : ℝ) : ℂ))))
      = ((1 / (2 * π : ℂ)) * (2 * π : ℂ)) * (V b u : ℂ) *
        (cexp (-(3 / 2 : ℂ) * (log u : ℂ)) * cexp (((3 / 2 : ℝ) * log u : ℝ) : ℂ)) := by ring
    _ = (V b u : ℂ) := by
        rw [one_div_mul_cancel hL, one_mul, ← Complex.exp_add]
        have h0 : -(3 / 2 : ℂ) * (log u : ℂ) + (((3 / 2 : ℝ) * log u : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero, mul_one]

lemma iw2psi {b : ℝ} (hb : 2 ≤ b) :
    IntegrableOn (fun t : ℝ => w2 t * Chebyshev.psi t) (Ioi b) ∧
    ((∫ t in Ioi b, w2 t * Chebyshev.psi t : ℝ) : ℂ) =
      (1 / (2 * π : ℂ)) * ∫ y : ℝ, (-logDeriv riemannZeta (3 / 2 + (y : ℂ) * I)) * H b (3 / 2 + (y : ℂ) * I) := by
  have h0 : 0 < b := by linarith
  have h3 : 0 < log b := lp (by linarith)
  have h4 : Integrable (fun y : ℝ => H b (3 / 2 + (y : ℂ) * I)) := by
    simpa using iHv hb (σ := 3 / 2) (by norm_num) (by norm_num)
  let fn (m : ℕ) (t : ℝ) : ℝ := if (m : ℝ) ≤ t then vM m * w2 t else 0
  have h5 (m : ℕ) : IntegrableOn (fn m) (Ioi b) := by
    have h1 : IntegrableOn (fun t : ℝ => vM m * w2 t) (Ioi b) :=
      (iw2 (by linarith)).1.const_mul _
    exact IntegrableOn.congr_fun (h1.indicator (measurableSet_Ici (a := (m : ℝ))))
      (fun t _ => by simp [fn, Set.indicator]) msIoi
  have h6 (m : ℕ) : ∫ t in Ioi b, fn m t = vM m * V b m := by
    by_cases hm : m = 0
    · subst hm; simp [fn]
    · have hset : ((Ioi b ∩ Ici (m : ℝ) : Set ℝ) : Set ℝ) =ᵐ[volume] Ioi (max b (m : ℝ)) := by
        have h1 : (Ioi b ∩ Ioi (m : ℝ) : Set ℝ) = Ioi (max b (m : ℝ)) := Ioi_inter_Ioi
        rw [← h1]
        exact MeasureTheory.ae_eq_set_inter Filter.EventuallyEq.rfl Ioi_ae_eq_Ici.symm
      have h7 : ∫ t in Ioi b, fn m t = ∫ t in (Ioi b ∩ Ici (m : ℝ) : Set ℝ), vM m * w2 t := by
        have h1 : ∫ t in Ioi b, fn m t = ∫ t in Ioi b, (Ici (m : ℝ)).indicator (fun t => vM m * w2 t) t :=
          sicf msIoi fun t _ => by simp [fn, Set.indicator]
        rw [h1, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, Set.inter_comm]
      rw [h7, setIntegral_congr_set hset, icm,
        (iw2 (by linarith [le_max_left b (m : ℝ)])).2]
      rfl
  have h8 (m : ℕ) : ∫ t in Ioi b, ‖fn m t‖ = vM m * V b m := by
    rw [← h6 m]
    refine sicf msIoi fun t ht => ?_
    dsimp [fn]
    split_ifs
    · exact aon (mnn vmn (w2p (by linarith [ht.out])).le)
    · simp
  have h9 : Summable (fun m : ℕ => vM m * V b m) := by
    have ha := (svM (by norm_num : (1 : ℝ) < 2)).mul_left (log 2)⁻¹
    refine sonl (fun m => mnn vmn (by
      unfold V; have := lp (by linarith [le_max_left b (m : ℝ)] : 1 < max b (m : ℝ)); positivity)) (fun m => ?_) ha
    by_cases hm : m = 0
    · subst hm; simp
    · have hw : (0 : ℝ) < (m : ℝ) := ncpm (npnz hm)
      have hd : (m : ℝ) ≤ max b (m : ℝ) := le_max_right _ _
      have he : (2 : ℝ) ≤ max b (m : ℝ) := le_trans hb (le_max_left _ _)
      have hf : V b m ≤ (log 2)⁻¹ * ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
        unfold V
        have hg := lp one_lt_two
        have hh : 0 < log (max b (m : ℝ)) := lp (by linarith)
        rw [show ((m : ℝ) ^ (2 : ℝ)) = (m : ℝ) ^ 2 by norm_cast, one_div, mul_inv, mc ((log 2)⁻¹)]
        exact mlm (inv_anti₀ (by positivity) (pow_le_pow_left₀ hw.le hd 2))
          (inv_anti₀ hg (lll (by norm_num) he)) (by positivity) (by positivity)
      calc vM m * V b m
          ≤ vM m * ((log 2)⁻¹ * ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
            mll hf vmn
        _ = (log 2)⁻¹ * (vM m / (m : ℝ) ^ (2 : ℝ)) := by ring
  have hi : ∀ t ∈ Ioi b, ∑' m : ℕ, fn m t = w2 t * Chebyshev.psi t := fun t ht => by
    have hj : 0 ≤ t := by linarith [ht.out]
    have hk : Function.support (fun m : ℕ => fn m t) ⊆ (Finset.Icc 0 ⌊t⌋₊ : Set ℕ) := fun m hm => by
      simp only [fmsu, fn] at hm
      split_ifs at hm with hl
      · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hl⟩)
      · exact (hm rfl).elim
    rw [tsum_eq_sum (s := Finset.Icc 0 ⌊t⌋₊) fun m hm => by
      by_contra hne; exact hm (Finset.mem_coe.mp (hk hne))]
    rw [Chebyshev.psi_eq_sum_Icc, fms]
    refine fsc rfl fun m hm => ?_
    have hl : (m : ℝ) ≤ t := (Nat.le_floor_iff hj).mp (Finset.mem_Icc.mp hm).2
    simp [fn, hl, mc]
  have hn : (∑' m : ℕ, ∫⁻ t in Ioi b, ‖fn m t‖ₑ) ≠ ⊤ := by
    have h7 (m : ℕ) : (∫⁻ t in Ioi b, ‖fn m t‖ₑ) = ENNReal.ofReal (vM m * V b m) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (h5 m), h8 m]
    simp_rw [h7]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mnn vmn (by
      unfold V; have := lp (by linarith [le_max_left b (m : ℝ)] : 1 < max b (m : ℝ)); positivity)) h9]
    exact ENNReal.ofReal_ne_top
  have ho : IntegrableOn (fun t : ℝ => w2 t * Chebyshev.psi t) (Ioi b) := by
    have hp : IntegrableOn (fun t : ℝ => (2 + 1 / log b) * t ^ (-(2 : ℝ))) (Ioi b) :=
      (iorp (by norm_num : -(2 : ℝ) < -1) h0).const_mul _
    have hq : AEStronglyMeasurable (fun t : ℝ => w2 t * Chebyshev.psi t) (volume.restrict (Ioi b)) :=
      (iw2 (by linarith)).1.aestronglyMeasurable.mul Chebyshev.psi_mono.measurable.aestronglyMeasurable
    refine hp.mono' hq ((aeri msIoi).mpr (eof fun t ht => ?_))
    have hr : 1 < t := by linarith [ht.out]
    have hj : 0 < t := by linarith
    have hs := lp hr
    have hu : Chebyshev.psi t ≤ t * log t := by
      rw [Chebyshev.psi_eq_sum_Icc]
      have hv : ∑ m ∈ Finset.Icc 0 ⌊t⌋₊, vM m =
          ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, vM m := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le 1) le_rfl) fun m hx hm2 => ?_
        have hw : m = 0 := by simp only [Finset.mem_Icc] at hx hm2; omega
        subst hw; simp
      rw [hv]
      calc ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, vM m
          ≤ ∑ _m ∈ Finset.Icc 1 ⌊t⌋₊, log t := fsl fun m hm => by
            have hx : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hy : (m : ℝ) ≤ t := (Nat.le_floor_iff hj.le).mp (Finset.mem_Icc.mp hm).2
            exact vonMangoldt_le_log.trans (lll (ncpm (by omega)) hy)
        _ = ((Finset.Icc 1 ⌊t⌋₊).card : ℝ) * log t := by simp
        _ ≤ t * log t := by
            rw [Nat.card_Icc]; simp only [add_tsub_cancel_right]
            exact mlr (Nat.floor_le hj.le) hs.le
    rw [norm_eq_abs, aon (mnn (w2p hr).le (Chebyshev.psi_nonneg t))]
    have hz : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by rw [rpow_neg hj.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [hz]
    calc w2 t * Chebyshev.psi t ≤ w2 t * (t * log t) := mll hu (w2p hr).le
      _ = (2 + 1 / log t) * (t ^ 2)⁻¹ := by unfold w2; field_simp [hj.ne', hs.ne']
      _ ≤ (2 + 1 / log b) * (t ^ 2)⁻¹ :=
          mlr (ala le_rfl (odl h3 (lll h0 (le_of_lt ht)))) (by positivity)
  have hA : ∫ t in Ioi b, w2 t * Chebyshev.psi t = ∑' m : ℕ, vM m * V b m := by
    rw [← sicf msIoi hi,
      integral_tsum (fun m => (h5 m).aestronglyMeasurable) hn]
    exact tsum_congr h6
  refine ⟨ho, ?_⟩
  rw [hA, Complex.ofReal_tsum]
  let gm (m : ℕ) (y : ℝ) : ℂ :=
    (vM m : ℂ) * (m : ℂ) ^ (-(3 / 2 + (y : ℂ) * I)) * H b (3 / 2 + (y : ℂ) * I)
  have hB (m : ℕ) : Integrable (gm m) := by
    by_cases hm : m = 0
    · subst hm; simp [gm]
    · have hw : (0 : ℝ) < (m : ℝ) := ncpm (npnz hm)
      have hq : AEStronglyMeasurable (gm m) volume := by
        have hc : Continuous (fun y : ℝ => (vM m : ℂ) * (m : ℂ) ^ (-(3 / 2 + (y : ℂ) * I))) :=
          cc.mul (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hm)))
        exact hc.aestronglyMeasurable.mul h4.aestronglyMeasurable
      refine (h4.norm.const_mul (vM m * (m : ℝ) ^ (-(3 / 2 : ℝ)))).mono' hq
        (eof fun y => ?_)
      dsimp [gm]
      rw [nm, nm, nr_eq, aon vmn,
        ← ofReal_natCast, ncp hw]
      simp
  have hC (m : ℕ) : (∫ y : ℝ, ‖gm m y‖) ≤
      (vM m / (m : ℝ) ^ (3 / 2 : ℝ)) * ∫ y : ℝ, ‖H b (3 / 2 + (y : ℂ) * I)‖ := by
    by_cases hm : m = 0
    · subst hm; simp [gm]
    · have hw : (0 : ℝ) < (m : ℝ) := ncpm (npnz hm)
      have h7 : (fun y : ℝ => ‖gm m y‖) = fun y : ℝ => (vM m / (m : ℝ) ^ (3 / 2 : ℝ)) * ‖H b (3 / 2 + (y : ℂ) * I)‖ := by
        ext y; dsimp [gm]
        rw [nm, nm, nr_eq, aon vmn,
          ← ofReal_natCast, ncp hw]
        simp [rpow_neg hw.le, demi]
      rw [h7, icm]
  have hD : (∑' m : ℕ, ∫⁻ y : ℝ, ‖gm m y‖ₑ) ≠ ⊤ := by
    have hE : Summable (fun m : ℕ => ∫ y : ℝ, ‖gm m y‖) :=
      sonl (fun m => integral_nonneg fun _ => nnn _) hC
        ((svM (by norm_num : (1 : ℝ) < 3 / 2)).mul_right _)
    have h7 (m : ℕ) : (∫⁻ y : ℝ, ‖gm m y‖ₑ) = ENNReal.ofReal (∫ y : ℝ, ‖gm m y‖) :=
      (ofReal_integral_norm_eq_lintegral_enorm (hB m)).symm
    simp_rw [h7]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg fun _ => nnn _) hE]
    exact ENNReal.ofReal_ne_top
  have hF : (∑' m : ℕ, ((vM m * V b m : ℝ) : ℂ)) =
      (1 / (2 * π : ℂ)) * ∑' m : ℕ, ∫ y : ℝ, gm m y := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · subst hm; simp [gm]
    · have hw : (0 : ℝ) < (m : ℝ) := ncpm (npnz hm)
      push_cast; rw [Vmi hb hw]
      simp only [ofReal_natCast]
      have hG : (vM m : ℂ) * ((1 / (2 * π : ℂ)) *
          ∫ y : ℝ, H b (3 / 2 + (y : ℂ) * I) * (m : ℂ) ^ (-(3 / 2 + (y : ℂ) * I))) =
          (1 / (2 * π : ℂ)) * ∫ y : ℝ, (vM m : ℂ) *
            (H b (3 / 2 + (y : ℂ) * I) * (m : ℂ) ^ (-(3 / 2 + (y : ℂ) * I))) := by
        rw [icm]; ring
      rw [hG]; congr 1; refine ica (eof fun y => by dsimp [gm]; ring)
  rw [hF, ← integral_tsum (fun m => (hB m).aestronglyMeasurable) hD]
  congr 1; refine ica (eof fun y => ?_)
  dsimp [gm]
  rw [tsum_mul_right, ldzSum (by simp; norm_num), neg_neg]
  congr 1; refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Complex.cpow_neg, ← demi]

/- Section 6: Explicit Formula via Two Rectangle Contour Shifts, Trivial Zero Tail, and Final Theorem `h2` -/

lemma dadg {w : ℂ} (hw : 0 < w.re) : DAt digamma w := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt cc cre
  have h0 : AOn Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    DifferentiableOn.analyticAt (fun u hu => (daG u fun m hm => by
      have := ca re hm; simp at this; linarith [hu.out, ncnr m]).differentiableWithinAt)
      (hU.mem_nhds hz)
  have h1 : Complex.Gamma w ≠ 0 := Gamma_ne_zero fun m hm => by
    have := ca re hm; simp at this; linarith [ncnr m]
  have h3 : digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := funext fun z => by
    rw [digamma_def, lda]
  rw [h3]
  exact ((h0.deriv w hw).differentiableAt).div (h0 w hw).differentiableAt h1

lemma nldzSh {s : ℂ} (hs1 : s ≠ 1)
    (hse : ∀ k : ℕ, s ≠ -2 * (k : ℂ)) (hXi : Xi s ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    -logDeriv riemannZeta s = -logDeriv Xi s + 1 / (s - 1) - (1 / 2 : ℂ) * (log π : ℂ) +
      (1 / 2 : ℂ) * digamma (s / 2 + (N : ℂ)) -
      ∑ j ∈ fr (N - 1), (1 : ℂ) / (s + 2 * ((j : ℂ) + 1)) := by
  have h1 : s ≠ 0 := by simpa using hse 0
  have h3 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm =>
    hse m (by linear_combination 2 * hm)
  have h4 : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero (ozm pi_ne_zero)]; exact Complex.exp_ne_zero _
  have h5 : Complex.Gamma (s / 2) ≠ 0 := Gamma_ne_zero h3
  have h6 : Gammaℝ s ≠ 0 := by rw [Gammaℝ_def]; exact mnz h4 h5
  have h7 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * (log π : ℂ) * (-1 / 2)) s := by
    have h8 := (by simpa using (hdid s).neg.div_const 2 : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s).const_cpow
      (c := (π : ℂ)) (Or.inl (ozm pi_ne_zero))
    rwa [← oal pi_pos.le] at h8
  have h9 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    (daG (s / 2) h3).hasDerivAt.comp s (by simpa using (hdid s).div_const 2)
  have ha : DAt Gammaℝ s := by
    have hb : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := funext Gammaℝ_def
    exact hb ▸ h7.differentiableAt.mul h9.differentiableAt
  have hc : logDeriv Gammaℝ s = (1 / 2 : ℂ) * (-(log π : ℂ) + digamma (s / 2)) := by
    rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def,
      ldm s h4 h5 h7.differentiableAt h9.differentiableAt,
      lda, lda, h7.deriv, h9.deriv, digamma_def, lda]
    field_simp [h4, h5]
  have hd : Xi =ᶠ[𝓝 s] fun w => (w * (w - 1) * Gammaℝ w) * riemannZeta w := by
    have hU : IsOpen ({(0 : ℂ), 1}ᶜ : Set ℂ) := (Set.finite_singleton (0 : ℂ) |>.union (Set.finite_singleton (1 : ℂ))).isClosed.isOpen_compl
    have he : s ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by simp [h1, hs1]
    have hf : ∀ᶠ w in 𝓝 s, Gammaℝ w ≠ 0 := ha.continuousAt.eventually_ne h6
    filter_upwards [hU.mem_nhds he, hf] with w hw hGw
    have hg : w ≠ 0 := fun h => hw (by simp [h])
    have hh : w ≠ 1 := fun h => hw (by simp [h])
    rw [Xicz hg hh, riemannZeta_def_of_ne_zero hg]
    field_simp [hGw]
  have v0 : riemannZeta s ≠ 0 := fun h0 => hXi (by rw [hd.eq_of_nhds, h0, mul_zero])
  have v1 : DAt riemannZeta s := differentiableAt_riemannZeta hs1
  have hi : s * (s - 1) * Gammaℝ s ≠ 0 := mnz (mnz h1 (szm hs1)) h6
  have hj : DAt (fun w : ℂ => w * (w - 1) * Gammaℝ w) s :=
    (da_id.mul (da_id.sub (da_c 1))).mul ha
  have hk : logDeriv Xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
    rw [lda, hd.deriv_eq, hd.eq_of_nhds, ← lda,
      ldm (f := fun w => w * (w - 1) * Gammaℝ w) (g := riemannZeta) s hi v0 hj v1,
      ldm (f := fun w => w * (w - 1)) (g := Gammaℝ) s (mnz h1 (szm hs1)) h6
        (da_id.mul (da_id.sub (da_c 1))) ha,
      ldm (f := fun w : ℂ => w) (g := fun w => w - 1) s h1 (szm hs1) da_id (da_id.sub (da_c 1)),
      show logDeriv (fun w : ℂ => w) s = 1 / s from logDeriv_id s]
    have hl : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
      rw [lda, ((hasDerivAt_id' s).sub_const 1).deriv]
    rw [hl]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn := dgSh (s / 2) h3 (M + 1)
  have ho : ∑ j ∈ fr (M + 1), (s / 2 + (j : ℂ))⁻¹ =
      2 / s + 2 * ∑ j ∈ fr M, (1 : ℂ) / (s + 2 * ((j : ℂ) + 1)) := by
    rw [Finset.sum_range_succ', nc0, add_zero, fms, add_comm]
    congr 1
    · field_simp [h1]
    · refine fsc rfl fun j _ => ?_
      have hp : s + 2 * ((j : ℂ) + 1) ≠ 0 := fun h => hse (j + 1) (by push_cast; linear_combination h)
      have hp' : s / 2 + ((j + 1 : ℕ) : ℂ) ≠ 0 := fun h => hp (by push_cast at h; linear_combination 2 * h)
      push_cast; field_simp [hp, hp']
  rw [ho] at hn
  rw [hc, hn] at hk
  change -logDeriv riemannZeta s = -logDeriv Xi s + 1 / (s - 1) - 1 / 2 * (log π : ℂ) +
    1 / 2 * digamma (s / 2 + ((M + 1 : ℕ) : ℂ)) - ∑ j ∈ fr M, (1 : ℂ) / (s + 2 * ((j : ℂ) + 1))
  linear_combination hk

lemma ndgH :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → ‖digamma w‖ ≤ C_D + log (‖w‖ + 4) := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := ndgLog
  refine ⟨C_ψ + 2, by linarith, fun w hw => ?_⟩
  have h0 : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h => by
    have := ca re h; simp at this; linarith [ncnr m]
  have h3 : 0 < (w + 1).re := by simp; linarith
  have h4 : 1 ≤ ‖w + 1‖ := by have := re_le_norm (w + 1); simp at this; linarith
  have h5 : 1 / 2 ≤ ‖w‖ := by have := re_le_norm w; linarith
  have h1 := hψ (w + 1) h3 h4
  have h6 := nal (digamma (w + 1) - (log ‖w + 1‖ : ℂ)) (log ‖w + 1‖ : ℂ)
  rw [sub_add_cancel, nr_eq, aon (log_nonneg h4)] at h6
  have h7 : log ‖w + 1‖ ≤ log (‖w‖ + 4) :=
    lll (by linarith) ((nal w 1).trans (by rw [norm_one]; linarith))
  have h8 := digamma_apply_add_one w h0
  have h9 : digamma w = digamma (w + 1) - w⁻¹ := by linear_combination -h8
  rw [h9]
  have ha := nsl (digamma (w + 1)) w⁻¹
  have hb : ‖w⁻¹‖ ≤ 2 := by rw [norm_inv]; exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  linarith

lemma il4sq :
    Integrable (fun y : ℝ => log (|y| + 4) * (1 + y ^ 2)⁻¹) := by
  have h0 : Continuous (fun y : ℝ => log (|y| + 4) * (1 + y ^ 2)⁻¹) :=
    (Continuous.log (continuous_abs.add cc) fun y => (by positivity : (0 : ℝ) < |y| + 4).ne').mul
      ((cc.add (continuous_id.pow 2)).inv₀ fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')
  have h1 : IntegrableOn (fun y : ℝ => log (|y| + 4) * (1 + y ^ 2)⁻¹) (Ioi 1) := by
    have h4 : IntegrableOn (fun y : ℝ => (2 * sqrt 5) * y ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (iorp (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul _
    refine h4.mono' h0.aestronglyMeasurable ((aeri msIoi).mpr (eof fun y hy => ?_))
    have h5 : 1 < y := hy
    have h6 : 0 < y := by linarith
    have h7 : log (y + 4) ≤ 2 * sqrt (y + 4) := by
      have h8 : sqrt (y + 4) ^ 2 = y + 4 := sq_sqrt (by linarith)
      have h9 : 0 < sqrt (y + 4) := sqrt_pos.mpr (by linarith)
      calc log (y + 4) = log (sqrt (y + 4) ^ 2) := by rw [h8]
        _ = 2 * log (sqrt (y + 4)) := by rw [log_pow]; norm_num
        _ ≤ 2 * sqrt (y + 4) := mll ((llso h9).trans (by linarith)) (by norm_num)
    have ha : sqrt (y + 4) ≤ sqrt 5 * y ^ (1 / 2 : ℝ) := by
      rw [← sqrt_eq_rpow, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
      exact sqrt_le_sqrt (by linarith)
    rw [norm_eq_abs, aop (mul_pos (lp (by linarith [abs_nonneg y])) (by positivity)), aop h6]
    have hb : (1 + y ^ 2)⁻¹ ≤ (y ^ (2 : ℝ))⁻¹ := by
      rw [show y ^ (2 : ℝ) = y ^ 2 by norm_cast]
      exact inv_anti₀ (by positivity) (by linarith)
    calc log (y + 4) * (1 + y ^ 2)⁻¹
        ≤ (2 * sqrt 5 * y ^ (1 / 2 : ℝ)) * (y ^ (2 : ℝ))⁻¹ :=
          mlm (h7.trans (by nlinarith)) hb (by positivity) (by positivity)
      _ = (2 * sqrt 5) * y ^ (-(3 / 2 : ℝ)) := by
          rw [mul_assoc, ← rpow_neg h6.le, ← rpow_add h6]; congr 2; norm_num
  have h2 : IntegrableOn (fun y : ℝ => log (|y| + 4) * (1 + y ^ 2)⁻¹) (Icc (-1) 1) :=
    h0.continuousOn.integrableOn_Icc
  have h3 : IntegrableOn (fun y : ℝ => log (|y| + 4) * (1 + y ^ 2)⁻¹) (Iio (-1)) := by
    have hc : IntegrableOn (fun y : ℝ => log (|-y| + 4) * (1 + (-y) ^ 2)⁻¹) (Neg.neg ⁻¹' Ioi 1) := h1.comp_neg
    have hd : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext y; simp
    rw [hd] at hc
    exact IntegrableOn.congr_fun hc (fun y _ => by simp) measurableSet_Iio
  have he : (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) = univ := by
    ext y; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge y (-1) with h | h
    · left; left; exact h
    · rcases le_or_gt y 1 with h' | h'
      · left; right; exact ⟨h, h'⟩
      · right; exact h'
  rw [← integrableOn_univ, ← he]
  exact (h3.union h2).union h1

lemma rIgzH {b T : ℝ} (hb : 2 ≤ b) (hT : 4 < T)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      rI (fun s => (-logDeriv riemannZeta s) * H b s) (-1) (3 / 2) (-T) T =
        2 * π * I * (W b 1 - (log (2 * π) : ℂ) * W b 0 - ∑ ρ ∈ S, (ord Xi ρ : ℂ) * H b ρ) := by
  let B₀ (s : ℂ) : ℂ := -(1 / 2 : ℂ) * (log π : ℂ) + (1 / 2 : ℂ) * digamma (s / 2 + 1)
  let Q (s : ℂ) : ℂ := dslope (W b) 0 s
  have h5 : ∀ s : ℂ, s ≠ 0 → H b s = Q s + W b 0 / s := fun s hs0 => by
    unfold H Q; rw [dslope_of_ne _ hs0, slope_def_field, sub_zero]; field_simp [hs0]; ring
  have hx : (-1 : ℝ) ≤ 3 / 2 := by norm_num
  have hy : -T ≤ T := by linarith
  have h6 : DOn Q (Icc (-1 : ℝ) (3 / 2) ×ℂ Icc (-T) T) :=
    ((differentiableOn_dslope (isOpen_lt cre cc |>.mem_nhds (by simp))).mpr (Wdiff hb)).mono
      fun z hz => by dsimp; linarith [hz.1.2]
  have h7 : DOn B₀ (Icc (-1 : ℝ) (3 / 2) ×ℂ Icc (-T) T) := fun s hs =>
    ((da_c _).add ((da_c _).mul
      ((dadg (by simp; linarith [hs.1.1])).comp s ((da_id.div_const 2).add (da_c 1))))).differentiableWithinAt
  obtain ⟨S1, hG, hR1⟩ := rIldM (f := Q) (x₁ := -1) (x₂ := 3 / 2) (T := T)
    (by norm_num) (by norm_num) (by linarith) hno h6
  obtain ⟨S2, hH, hR2⟩ := rIldD (a := 0) (x₁ := -1) (x₂ := 3 / 2) (T := T)
    (by norm_num) (by norm_num) (by linarith) (by simp) (by simp) (by simp; linarith) (by simp; linarith) (by rw [Xi0]; norm_num) hno
  rw [show S2 = S1 from Finset.ext fun ρ => by rw [hH, hG]] at hR2
  refine ⟨S1, hG, ?_⟩
  let q1 (z : ℂ) : ℂ := -(Q z * logDeriv Xi z)
  let q2 (z : ℂ) : ℂ := -(W b 0) * (logDeriv Xi z / (z - 0))
  let q3 (z : ℂ) : ℂ := (Q z + W b 0) / (z - 1)
  let F4 (z : ℂ) : ℂ := z * B₀ z * Q z + W b 0 * (B₀ z - 1)
  let q4 (z : ℂ) : ℂ := F4 z / (z - 0)
  have h8 : DOn F4 (Icc (-1 : ℝ) (3 / 2) ×ℂ Icc (-T) T) := fun z hz =>
    ((dwai.mul (h7 z hz)).mul (h6 z hz)).add
      ((dwac _).mul ((h7 z hz).sub (dwac _)))
  have h9 : rI (fun s => (-logDeriv riemannZeta s) * H b s) (-1) (3 / 2) (-T) T =
      rI (fun z => q1 z + q2 z + q3 z + q4 z) (-1) (3 / 2) (-T) T := by
    have ha : ∀ z ∈ Icc (-1 : ℝ) (3 / 2) ×ℂ Icc (-T) T,
        (z.re = -1 ∨ z.re = 3 / 2 ∨ z.im = -T ∨ z.im = T) →
        (-logDeriv riemannZeta z) * H b z = q1 z + q2 z + q3 z + q4 z := fun z hz hside => by
      have hc : z ≠ 0 := fun h => by rw [h] at hside; simp only [zero_re, zero_im] at hside; rcases hside with h1 | h2 | h3 | h4 <;> linarith
      have hd : z ≠ 1 := fun h => by rw [h] at hside; simp only [one_re, one_im] at hside; rcases hside with h1 | h2 | h3 | h4 <;> linarith
      have he : ∀ k : ℕ, z ≠ -2 * (k : ℂ) := fun k h => by
        have := ca re h; simp at this; rcases k with _ | k
        · exact hc (by simpa using h)
        · push_cast at this; linarith [hz.1.1, ncnr k]
      have hf : Xi z ≠ 0 := fun h0 => by
        rcases hside with h1 | h2 | h3 | h4
        · exact Xine0 (by linarith) h0
        · exact Xine1 (by linarith) h0
        · exact (hno z h0).2 h3
        · exact (hno z h0).1 h4
      have hg := nldzSh hd he hf (N := 1) le_rfl
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, nc1] at hg
      dsimp [q1, q2, q3, q4, F4]
      rw [h5 z hc, show -logDeriv riemannZeta z = -logDeriv Xi z + 1 / (z - 1) + B₀ z by dsimp [B₀]; linear_combination hg]
      field_simp [hc, szm hd]; ring
    refine rIcg hx hy ?_ ?_ ?_ ?_
    · intro x hm; exact ha _ ⟨by simpa using hm, by simp [hy]⟩ (Or.inr (Or.inr (Or.inl (by simp))))
    · intro x hm; exact ha _ ⟨by simpa using hm, by simp [hy]⟩ (Or.inr (Or.inr (Or.inr (by simp))))
    · intro y hm; exact ha _ ⟨by simp [hx], by simpa using hm⟩ (Or.inr (Or.inl (by simp)))
    · intro y hm; exact ha _ ⟨by simp [hx], by simpa using hm⟩ (Or.inl (by simp))
  have hh (z : ℂ) (hne : Xi z ≠ 0) : ContinuousAt (logDeriv Xi) z :=
    (((aXi univ).deriv z (mem_univ z)).differentiableAt.div (dXi z) hne).continuousAt
  have hi (y : ℝ) (hy_eq : y = -T ∨ y = T) : ContinuousOn (fun x : ℝ => logDeriv Xi ((x : ℂ) + (y : ℂ) * I)) (Icc (-1) (3 / 2)) := fun x _ =>
    ((hh _ fun h0 => by rcases hy_eq with rfl | rfl; exact (hno _ h0).2 (by simp); exact (hno _ h0).1 (by simp)).comp
      (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (cofR.continuousAt.add cac)).continuousWithinAt
  have hj (x : ℝ) (hx_eq : x = -1 ∨ x = 3 / 2) : ContinuousOn (fun y : ℝ => logDeriv Xi ((x : ℂ) + (y : ℂ) * I)) (Icc (-T) T) := fun y _ =>
    ((hh _ (by rcases hx_eq with rfl | rfl; exact Xine0 (by simp); exact Xine1 (by simp; norm_num))).comp
      (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (cac.add (cofR.continuousAt.mul cac))).continuousWithinAt
  have hk : RII q1 (-1) (3 / 2) (-T) T := RII.of_contOn hx hy
    ((h6.continuousOn.comp (by fun_prop) fun x hm => ⟨by simpa using hm, by simp [hy]⟩).mul (hi (-T) (Or.inl rfl))).neg
    ((h6.continuousOn.comp (by fun_prop) fun x hm => ⟨by simpa using hm, by simp [hy]⟩).mul (hi T (Or.inr rfl))).neg
    ((h6.continuousOn.comp (by fun_prop) fun y hm => ⟨by simp [hx], by simpa using hm⟩).mul (hj (3 / 2) (Or.inr rfl))).neg
    ((h6.continuousOn.comp (by fun_prop) fun y hm => ⟨by simp [hx], by simpa using hm⟩).mul (hj (-1) (Or.inl rfl))).neg
  have hl : RII q2 (-1) (3 / 2) (-T) T := (RII.of_contOn hx hy
    ((hi (-T) (Or.inl rfl)).div (by fun_prop) fun x _ h => by have := ca im (sez.mp h); simp at this; linarith)
    ((hi T (Or.inr rfl)).div (by fun_prop) fun x _ h => by have := ca im (sez.mp h); simp at this; linarith)
    ((hj (3 / 2) (Or.inr rfl)).div (by fun_prop) fun y _ h => by have := ca re (sez.mp h); simp at this)
    ((hj (-1) (Or.inl rfl)).div (by fun_prop) fun y _ h => by have := ca re (sez.mp h); simp at this)).const_mul _
  have hn : RII q3 (-1) (3 / 2) (-T) T := RII.div_sub hx hy (fun z hz => (h6 z hz).add (dwac _)) (by simp; norm_num) (by simp; norm_num) (by simp; linarith) (by simp; linarith)
  have ho : RII q4 (-1) (3 / 2) (-T) T := RII.div_sub hx hy h8 (by simp) (by simp) (by simp; linarith) (by simp; linarith)
  have hp : rI q1 (-1) (3 / 2) (-T) T = -(2 * π * I * ∑ ρ ∈ S1, (ord Xi ρ : ℂ) * Q ρ) := by
    rw [show q1 = fun z => (-1 : ℂ) * (Q z * logDeriv Xi z) by ext z; dsimp [q1]; ring, rImul, hR1]; ring
  have hq : rI q2 (-1) (3 / 2) (-T) T = -(W b 0) * (2 * π * I * (logDeriv Xi 0 + ∑ ρ ∈ S1, (ord Xi ρ : ℂ) / ρ)) := by
    dsimp [q2]; rw [rImul, hR2]; simp only [sub_zero]
  have hr : rI q3 (-1) (3 / 2) (-T) T = 2 * π * I * (Q 1 + W b 0) :=
    rIhdiv (f := fun z => Q z + W b 0) (a := 1) (by simp) (by simp; norm_num) (by simp; linarith) (by simp; linarith)
      (fun z hz => (h6 z hz).add (dwac _))
  have ht : rI q4 (-1) (3 / 2) (-T) T = 2 * π * I * F4 0 :=
    rIhdiv (f := F4) (a := 0) (by simp) (by simp) (by simp; linarith) (by simp; linarith) h8
  rw [h9, rIadd (f := fun z => q1 z + q2 z + q3 z) (g := q4) ((hk.add hl).add hn) ho,
    rIadd (f := fun z => q1 z + q2 z) (g := q3) (hk.add hl) hn,
    rIadd (f := q1) (g := q2) hk hl, hp, hq, hr, ht]
  have hu : Q 1 + W b 0 = W b 1 := by have := h5 1 one_ne_zero; unfold H at this; simpa using this.symm
  have hv : F4 0 = W b 0 * (B₀ 0 - 1) := by dsimp [F4]; ring
  have hw : ∑ ρ ∈ S1, (ord Xi ρ : ℂ) * H b ρ =
      (∑ ρ ∈ S1, (ord Xi ρ : ℂ) * Q ρ) + W b 0 * ∑ ρ ∈ S1, (ord Xi ρ : ℂ) / ρ := by
    rw [fms, ← fsa]
    refine fsc rfl fun ρ hρ => ?_
    have hA := (Xiz0 ρ).mp ((hG ρ).mp hρ).1
    rw [h5 ρ (fun h => by rw [h, zero_re] at hA; linarith [hA.1])]; ring
  have hB : -logDeriv Xi 0 + (B₀ 0 - 1) = -(log (2 * π) : ℂ) := by
    have hC : -logDeriv Xi 0 = logDeriv Xi 1 := by have := ldXi1s 1; simp at this; linear_combination -this
    have hD : B₀ 0 = -(1 / 2 : ℂ) * (log π : ℂ) - (1 / 2 : ℂ) * ↑γ := by
      dsimp [B₀]; rw [zero_div, zero_add, digamma_one]; ring
    have hE : log (4 * π) + log π = 2 * log (2 * π) := by
      rw [← log_mul (by positivity) pi_pos.ne', show 4 * π * π = (2 * π) ^ 2 by ring, log_pow]; norm_num
    have hF : ((log (4 * π) : ℂ) + (log π : ℂ)) = 2 * (log (2 * π) : ℂ) := by exact_mod_cast hE
    rw [hC, ldXi1, hD]; linear_combination -(1 / 2 : ℂ) * hF
  rw [hw, hv]
  linear_combination (2 * π * I) * (hu + W b 0 * hB)

lemma efSh1 (hRH : RiemannHypothesis) {b : ℝ} (hb : 2 ≤ b) :
    Integrable (fun y : ℝ => (-logDeriv riemannZeta (3 / 2 + (y : ℂ) * I)) * H b (3 / 2 + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ => (-logDeriv riemannZeta (-1 + (y : ℂ) * I)) * H b (-1 + (y : ℂ) * I)) ∧
    Summable (fun ρ : {z : ℂ // Xi z = 0} => (ord Xi ρ.1 : ℂ) * H b ρ.1) ∧
    (1 / (2 * π : ℂ)) * (∫ y : ℝ, (-logDeriv riemannZeta (3 / 2 + (y : ℂ) * I)) * H b (3 / 2 + (y : ℂ) * I)) -
    (1 / (2 * π : ℂ)) * (∫ y : ℝ, (-logDeriv riemannZeta (-1 + (y : ℂ) * I)) * H b (-1 + (y : ℂ) * I)) =
      W b 1 - (log (2 * π) : ℂ) * W b 0 - ∑' ρ : {z : ℂ // Xi z = 0}, (ord Xi ρ.1 : ℂ) * H b ρ.1 := by
  obtain ⟨C_H, qf, qg⟩ := exGood
  obtain ⟨C_R, qh, qi⟩ := nldXi2
  obtain ⟨C_D, qj, qk⟩ := ndgH
  choose T v2 v3 v4 v5 using qg
  let G (s : ℂ) : ℂ := (-logDeriv riemannZeta s) * H b s
  let B₀ (s : ℂ) : ℂ := -(1 / 2 : ℂ) * (log π : ℂ) + (1 / 2 : ℂ) * digamma (s / 2 + 1)
  have h4 : DOn B₀ {s : ℂ | -2 < s.re} := fun s hs => by
    have hd : DAt (fun z : ℂ => digamma (z / 2 + 1)) s :=
      (dadg (by simp; linarith [hs.out])).comp s ((da_id.div_const 2).add (da_c 1))
    exact ((da_c _).add ((da_c _).mul hd)).differentiableWithinAt
  have h5 : ∀ s : ℂ, -1 ≤ s.re → ‖B₀ s‖ ≤ |log π| / 2 + (C_D + log (‖s‖ + 6)) / 2 := fun s hs => by
    have hd := qk (s / 2 + 1) (by simp; linarith)
    have hn : ‖s / 2 + 1‖ + 4 ≤ ‖s‖ + 6 := by
      have h1 : ‖s / 2 + 1‖ ≤ ‖s / 2‖ + 1 := by simpa using nal (s / 2) 1
      rw [nd, cnon] at h1; linarith [nnn s]
    have h6 : log (‖s / 2 + 1‖ + 4) ≤ log (‖s‖ + 6) := lll (by positivity) hn
    dsimp [B₀]
    have h7 := nal (-(1 / 2 : ℂ) * (log π : ℂ)) ((1 / 2 : ℂ) * digamma (s / 2 + 1))
    rw [nm, nn, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, nr_eq,
      nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp] at h7
    linarith
  have h8 : Integrable (fun y : ℝ => G (3 / 2 + (y : ℂ) * I)) := by
    have h9 : Integrable (fun y : ℝ => H b (3 / 2 + (y : ℂ) * I)) := by
      simpa using iHv hb (σ := 3 / 2) (by norm_num) (by norm_num)
    have v0 : Continuous (fun y : ℝ => -logDeriv riemannZeta (3 / 2 + (y : ℂ) * I)) := by
      rw [cica]; intro y
      have h1 : 3 / 2 + (y : ℂ) * I ≠ 1 := fun h => by have := ca re h; simp at this; norm_num at this
      have ha : riemannZeta (3 / 2 + (y : ℂ) * I) ≠ 0 := znz1 (by simp; norm_num)
      have hc : AnalyticAt ℂ riemannZeta (3 / 2 + (y : ℂ) * I) := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds h1)
      have hd : DAt (logDeriv riemannZeta) (3 / 2 + (y : ℂ) * I) :=
        hc.deriv.differentiableAt.div hc.differentiableAt ha
      exact hd.continuousAt.neg.comp (f := fun t : ℝ => 3 / 2 + (t : ℂ) * I)
        (cac.add (cofR.continuousAt.mul cac))
    have hC : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖-logDeriv riemannZeta (3 / 2 + (y : ℂ) * I)‖ ≤ M := by
      refine ⟨∑' m : ℕ, vM m / (m : ℝ) ^ (3 / 2 : ℝ),
        tsum_nonneg fun m => by positivity, fun y => ?_⟩
      rw [nn, ldzSum (by simp; norm_num), nn]
      have he : Summable (fun m : ℕ => ‖(vM m : ℂ) / (m : ℂ) ^ (3 / 2 + (y : ℂ) * I)‖) := by
        refine (svM (by norm_num : (1 : ℝ) < 3 / 2)).congr fun m => ?_
        by_cases hm : m = 0
        · subst hm; simp
        · have hm0 : (0 : ℝ) < (m : ℝ) := ncpm (npnz hm)
          rw [nd, nr_eq, aon vmn,
            ← ofReal_natCast, ncp hm0]; simp
      refine (nttn he).trans_eq (tsum_congr fun m => ?_)
      by_cases hm : m = 0
      · subst hm; simp
      · have hm0 : (0 : ℝ) < (m : ℝ) := ncpm (npnz hm)
        rw [nd, nr_eq, aon vmn,
          ← ofReal_natCast, ncp hm0]; simp
    obtain ⟨M, hM, hMb⟩ := hC
    refine (h9.norm.const_mul M).mono' (v0.aestronglyMeasurable.mul h9.aestronglyMeasurable) (eof fun y => ?_)
    dsimp [G]; rw [nm]; exact mlr (hMb y) (nnn _)
  have hf : Integrable (fun y : ℝ => G (-1 + (y : ℂ) * I)) := by
    have hg : Integrable (fun y : ℝ => H b (-1 + (y : ℂ) * I)) := by
      simpa using iHv hb (σ := -1) (by norm_num) (by norm_num)
    have v0 : Continuous (fun y : ℝ => -logDeriv riemannZeta (-1 + (y : ℂ) * I)) := by
      have hh : (fun y : ℝ => -logDeriv riemannZeta (-1 + (y : ℂ) * I)) =
          fun y : ℝ => -logDeriv Xi (-1 + (y : ℂ) * I) + 1 / ((-1 + (y : ℂ) * I) - 1) + B₀ (-1 + (y : ℂ) * I) := by
        ext y
        have hi := nldzSh (s := -1 + (y : ℂ) * I) (N := 1)
          (fun h => by have := ca re h; simp at this; norm_num at this)
          (fun k h => by have := ca re h; simp at this; have h1 : (1 : ℤ) = 2 * (k : ℤ) := (by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))); omega)
          (Xine0 (by simp)) le_rfl
        simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, nc1] at hi
        dsimp [B₀]; linear_combination hi
      rw [hh]
      have h1 : Continuous (fun y : ℝ => -logDeriv Xi (-1 + (y : ℂ) * I)) := by
        rw [cica]; intro y
        have hd : DAt (logDeriv Xi) (-1 + (y : ℂ) * I) :=
          ((aXi univ).deriv _ (mem_univ _)).differentiableAt.div (dXi _) (Xine0 (by simp))
        exact hd.continuousAt.neg.comp (f := fun t : ℝ => -1 + (t : ℂ) * I)
          (cac.add (cofR.continuousAt.mul cac))
      have h2 : Continuous (fun y : ℝ => (1 : ℂ) / ((-1 + (y : ℂ) * I) - 1)) :=
        cc.div (by fun_prop) fun y h => by have := ca re h; simp at this; norm_num at this
      have h3 : Continuous (fun y : ℝ => B₀ (-1 + (y : ℂ) * I)) := by
        rw [cica]; intro y
        have hd : DAt B₀ (-1 + (y : ℂ) * I) :=
          h4.differentiableAt (isOpen_lt cc cre |>.mem_nhds (by simp))
        exact hd.continuousAt.comp (f := fun t : ℝ => -1 + (t : ℂ) * I)
          (cac.add (cofR.continuousAt.mul cac))
      exact (h1.add h2).add h3
    let C₁ : ℝ := C_R + 1 + |log π| / 2 + C_D / 2 + 1
    let C₂ : ℝ := (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ ((-1 : ℝ) - 2) /
      min (min ((-1 : ℝ) ^ 2) (((-1 : ℝ) - 2) ^ 2)) 1
    have hj (y : ℝ) : 1 ≤ log (|y| + 4) := by
      have := exp_one_lt_d9; rw [← log_exp 1]; exact lll (exp_pos 1) (by linarith [abs_nonneg y])
    have hk : Integrable (fun y : ℝ => (2 * C₁ * C₂) * (log (|y| + 4) * (1 + y ^ 2)⁻¹)) :=
      il4sq.const_mul _
    refine hk.mono' (v0.aestronglyMeasurable.mul hg.aestronglyMeasurable) (eof fun y => ?_)
    dsimp [G]; rw [nm]
    have hi := nldzSh (s := -1 + (y : ℂ) * I) (N := 1)
      (fun h => by have := ca re h; simp at this; norm_num at this)
      (fun k h => by have := ca re h; simp at this; have h1 : (1 : ℤ) = 2 * (k : ℤ) := (by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))); omega)
      (Xine0 (by simp)) le_rfl
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, nc1] at hi
    have ho : ‖-logDeriv Xi (-1 + (y : ℂ) * I)‖ ≤ C_R * log (|y| + 8) := by
      rw [nn, ← neg_neg (logDeriv Xi _), ← ldXi1s, nn]
      have h1 := qi (1 - (-1 + (y : ℂ) * I)) (by simp; norm_num)
      have hn : ‖1 - (-1 + (y : ℂ) * I)‖ + 4 ≤ |y| + 8 := by
        have := nlri (1 - (-1 + (y : ℂ) * I)); simp at this
        rw [show |(1 : ℝ) + 1| = 2 by norm_num] at this; linarith
      exact h1.trans (mll (lll (by positivity) hn) qh.le)
    have hp : ‖(1 : ℂ) / ((-1 + (y : ℂ) * I) - 1)‖ ≤ 1 := by
      rw [nd, norm_one]
      have : 2 ≤ ‖(-1 + (y : ℂ) * I) - 1‖ := by
        have := arln ((-1 + (y : ℂ) * I) - 1); simp at this
        rw [show |(-1 : ℝ) - 1| = 2 by norm_num] at this; linarith
      exact dlo (by linarith) (by positivity)
    have hq : ‖B₀ (-1 + (y : ℂ) * I)‖ ≤ |log π| / 2 + (C_D + log (|y| + 8)) / 2 := by
      have h1 := h5 (-1 + (y : ℂ) * I) (by simp)
      have hn : ‖-1 + (y : ℂ) * I‖ + 6 ≤ |y| + 8 := by
        have := nlri (-1 + (y : ℂ) * I); simp at this; linarith
      have hl : log (‖-1 + (y : ℂ) * I‖ + 6) ≤ log (|y| + 8) := lll (by positivity) hn
      linarith
    have hr : log (|y| + 8) ≤ 2 * log (|y| + 4) := by
      have h1 : |y| + 8 ≤ (|y| + 4) ^ 2 := by nlinarith [abs_nonneg y]
      calc log (|y| + 8) ≤ log ((|y| + 4) ^ 2) := lll (by positivity) h1
        _ = 2 * log (|y| + 4) := by rw [log_pow]; norm_num
    have v1 : ‖-logDeriv riemannZeta (-1 + (y : ℂ) * I)‖ ≤ 2 * C₁ * log (|y| + 4) := by
      rw [show -logDeriv riemannZeta (-1 + (y : ℂ) * I) =
        (-logDeriv Xi (-1 + (y : ℂ) * I) + 1 / ((-1 + (y : ℂ) * I) - 1)) + B₀ (-1 + (y : ℂ) * I) by
        dsimp [B₀]; linear_combination hi]
      have t1 := nal (-logDeriv Xi (-1 + (y : ℂ) * I) + 1 / ((-1 + (y : ℂ) * I) - 1)) (B₀ (-1 + (y : ℂ) * I))
      have t2 := nal (-logDeriv Xi (-1 + (y : ℂ) * I)) (1 / ((-1 + (y : ℂ) * I) - 1))
      dsimp [C₁]; nlinarith [hj y, abs_nonneg (log π)]
    have ht : ‖H b (-1 + (y : ℂ) * I)‖ ≤ C₂ * (1 + y ^ 2)⁻¹ := by
      simpa [C₂] using nHv hb (σ := -1) (by norm_num) (by norm_num) y
    have hu : 0 ≤ C₂ := by
      dsimp [C₂]; have q2 : 0 < log b := lp (by linarith)
      have hv : 0 < b := by linarith
      exact div_nonneg (mnn (by positivity) (rpn hv.le _)) (by norm_num)
    calc ‖-logDeriv riemannZeta (-1 + (y : ℂ) * I)‖ * ‖H b (-1 + (y : ℂ) * I)‖
        ≤ (2 * C₁ * log (|y| + 4)) * (C₂ * (1 + y ^ 2)⁻¹) :=
          mlm v1 ht (nnn _) (by dsimp [C₁]; nlinarith [hj y, abs_nonneg (log π)])
      _ = 2 * C₁ * C₂ * (log (|y| + 4) * (1 + y ^ 2)⁻¹) := by ring
  let Z := {z : ℂ // Xi z = 0}
  have hw : Summable (fun ρ : Z => ‖(ord Xi ρ.1 : ℂ) * H b ρ.1‖) := by
    have hy := (exRH hRH).summable
    let v8 : ℝ := b ^ ((1 / 2 : ℝ) - 2) * (log b)⁻¹ * (2 + (log b)⁻¹ + 4 / (3 * (log b) ^ 2))
    refine sonl (fun _ => nnn _) (fun ρ => ?_) (hy.mul_right v8)
    have hz := (Xiz0 ρ.1).mp ρ.2
    have hA : ρ.1.re = 1 / 2 := hRH ρ.1 hz.2.2 (fun ⟨n, hn⟩ => by have := ca re hn; simp at this; linarith [hz.1])
      (fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz.2.1)
    rw [nm, cnnc]
    calc (ord Xi ρ.1 : ℝ) * ‖H b ρ.1‖
        ≤ (ord Xi ρ.1 : ℝ) * ((1 / ‖ρ.1‖ ^ 2) * v8) :=
          mll (nHrh hb hA) (ncn _)
      _ = ((ord Xi ρ.1 : ℝ) / ‖ρ.1‖ ^ 2) * v8 := by ring
  have hB : Summable (fun ρ : Z => (ord Xi ρ.1 : ℂ) * H b ρ.1) := hw.of_norm
  refine ⟨h8, hf, hB, ?_⟩
  have hD (n : ℕ) : ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T n) ∧
      rI G (-1) (3 / 2) (-T n) (T n) =
        2 * π * I * (W b 1 - (log (2 * π) : ℂ) * W b 0 - ∑ ρ ∈ S, (ord Xi ρ : ℂ) * H b ρ) :=
    rIgzH hb (by linarith [v2 n, ncnr n]) (v4 n)
  choose S v6 v7 using hD
  have hE : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (v2 n).le) (tnaa _)
  have hF : Tendsto (fun n : ℕ => ∫ y in (-T n)..(T n), G (3 / 2 + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, G (3 / 2 + (y : ℂ) * I))) :=
    (iiti h8 tendsto_neg_atTop_atBot tendsto_id).comp hE
  have hG : Tendsto (fun n : ℕ => ∫ y in (-T n)..(T n), G (-1 + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, G (-1 + (y : ℂ) * I))) :=
    (iiti hf tendsto_neg_atTop_atBot tendsto_id).comp hE
  have hH : Tendsto (fun n : ℕ => (∫ x in (-1 : ℝ)..(3 / 2), G (x + (-T n : ℝ) * I)) -
      (∫ x in (-1 : ℝ)..(3 / 2), G (x + (T n : ℝ) * I))) atTop (𝓝 0) := by
    rw [tznt]
    let v8 : ℝ := (2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3) * b ^ ((3 / 2 : ℝ) - 2)
    let v9 : ℝ := C_H + 1 + |log π| / 2 + C_D / 2 + 1
    have hI : Tendsto (fun n : ℕ => (5 * (2 * v9 * v8)) * ((log (T n + 4)) ^ 2 / (T n) ^ 2)) atTop (𝓝 0) := by
      simpa using ((tlps 2).comp hE).const_mul (5 * (2 * v9 * v8))
    refine sqz (eof fun _ => nnn _) (eof fun n => ?_) hI
    have hJ : 4 < T n := by linarith [v2 n, ncnr n]
    have hj : 1 ≤ log (T n + 4) := by
      have := exp_one_lt_d9; rw [← log_exp 1]; exact lll (exp_pos 1) (by linarith)
    have hr : log (T n + 8) ≤ 2 * log (T n + 4) := by
      calc log (T n + 8) ≤ log ((T n + 4) ^ 2) := lll (by linarith) (by nlinarith)
        _ = 2 * log (T n + 4) := by rw [log_pow]; norm_num
    have hK : 0 ≤ v8 := by
      dsimp [v8]; have q2 : 0 < log b := lp (by linarith)
      exact mnn (by positivity) (rpn (by linarith) _)
    have hL (y0 : ℝ) (hy0 : y0 = -T n ∨ y0 = T n) :
        ‖∫ x in (-1 : ℝ)..(3 / 2), G ((x : ℂ) + (y0 : ℂ) * I)‖ ≤
          (5 / 2) * (2 * v9 * v8) * ((log (T n + 4)) ^ 2 / (T n) ^ 2) := by
      refine (niloc (C := (2 * v9 * v8) * ((log (T n + 4)) ^ 2 / (T n) ^ 2)) fun x hx => ?_).trans ?_
      · rw [uIol (by norm_num : (-1 : ℝ) ≤ 3 / 2)] at hx
        let z : ℂ := (x : ℂ) + (y0 : ℂ) * I
        have hO : |z.im| = T n := by simp [z]; rcases hy0 with rfl | rfl <;> simp [aop (by linarith : 0 < T n)]
        have hP : z ≠ 0 := fun h => by rw [h, zero_im, abs_zero] at hO; linarith
        have hQ : z ≠ 1 := fun h => by rw [h, one_im, abs_zero] at hO; linarith
        have hR : ∀ k : ℕ, z ≠ -2 * (k : ℂ) := fun k h => by have := ca im h; simp at this; rw [this, abs_zero] at hO; linarith
        have hS : Xi z ≠ 0 := fun h0 => by
          rcases hy0 with rfl | rfl
          · exact (v4 n z h0).2 (by simp [z])
          · exact (v4 n z h0).1 (by simp [z])
        have hi := nldzSh hQ hR hS (N := 1) le_rfl
        simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, nc1] at hi
        have ho : ‖-logDeriv Xi z‖ ≤ C_H * (log (T n + 4)) ^ 2 := by
          rw [nn]; rcases hy0 with rfl | rfl
          · simpa [z, sub_eq_add_neg, neg_mul] using (v5 n x ⟨hx.1.le, by linarith [hx.2]⟩).2
          · exact (v5 n x ⟨hx.1.le, by linarith [hx.2]⟩).1
        have hp : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
          rw [nd, norm_one]
          have : T n ≤ ‖z - 1‖ := by have := ailn (z - 1); simp only [sub_im, one_im, sub_zero, hO] at this; exact this
          exact dlo (by linarith) (by positivity)
        have hq : ‖B₀ z‖ ≤ |log π| / 2 + (C_D + log (T n + 8)) / 2 := by
          have h1 := h5 z (by simp [z]; linarith [hx.1])
          have hn : ‖z‖ + 6 ≤ T n + 8 := by
            have := nlri z
            have hT : |z.re| ≤ 3 / 2 := by simp [z]; exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
            linarith
          linarith [lll (by positivity) hn]
        have v1 : ‖-logDeriv riemannZeta z‖ ≤ 2 * v9 * (log (T n + 4)) ^ 2 := by
          rw [show -logDeriv riemannZeta z = (-logDeriv Xi z + 1 / (z - 1)) + B₀ z by dsimp [B₀]; linear_combination hi]
          have t1 := nal (-logDeriv Xi z + 1 / (z - 1)) (B₀ z)
          have t2 := nal (-logDeriv Xi z) (1 / (z - 1))
          have hU : 1 ≤ (log (T n + 4)) ^ 2 := one_le_pow₀ hj
          have hV : log (T n + 4) ≤ (log (T n + 4)) ^ 2 := by nlinarith only [hj]
          have h3 : (1 + |log π| / 2 + C_D / 2) * 1 ≤ (1 + |log π| / 2 + C_D / 2) * (log (T n + 4)) ^ 2 :=
            mll hU (by positivity)
          have hW : 0 ≤ C_H * (log (T n + 4)) ^ 2 := by positivity
          have hX : 0 ≤ (1 + |log π| / 2 + C_D / 2 + 1) * (log (T n + 4)) ^ 2 := by positivity
          dsimp [v9]
          linarith only [t1, t2, ho, hp, hq, hr, hV, h3, hW, hX]
        have ht : ‖H b z‖ ≤ v8 / (T n) ^ 2 := by
          have h1 := nHh hb (s := z) (by simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; exact hx.2) hP
          have hY : b ^ (z.re - 2) ≤ b ^ ((3 / 2 : ℝ) - 2) :=
            rlre (by linarith only [hb]) (by simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; linarith only [hx.2])
          have hZ : T n ≤ ‖z‖ := by have := ailn z; rwa [hO] at this
          have q0 : T n ≤ ‖z - 2‖ := by have := ailn (z - 2); simp only [sub_im, show (2 : ℂ).im = 0 by rfl, sub_zero, hO] at this; exact this
          have q1 : (T n) ^ 2 ≤ min ‖z‖ ‖z - 2‖ * ‖z - 2‖ := by
            have hm : T n ≤ min ‖z‖ ‖z - 2‖ := le_min hZ q0
            nlinarith only [hm, hZ, q0, hJ]
          have q2 : 0 < log b := lp (by linarith only [hb])
          have q3 : 0 ≤ 2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3 := by positivity
          have q4 : 0 < (T n) ^ 2 := sq_pos_of_pos (by linarith only [hJ])
          exact h1.trans (dld0 hK (mll hY q3) q4 q1)
        dsimp [G]; rw [nm]
        calc ‖-logDeriv riemannZeta z‖ * ‖H b z‖
            ≤ (2 * v9 * (log (T n + 4)) ^ 2) * (v8 / (T n) ^ 2) :=
              mlm v1 ht (nnn _) (by dsimp [v9]; positivity)
          _ = (2 * v9 * v8) * ((log (T n + 4)) ^ 2 / (T n) ^ 2) := by ring
      · rw [show (3 / 2 : ℝ) - -1 = 5 / 2 by norm_num, aop (by norm_num)]; ring_nf; rfl
    refine (nsl _ _).trans ?_
    linarith only [hL (-T n) (Or.inl rfl), hL (T n) (Or.inr rfl)]
  have q5 : Tendsto (fun n : ℕ => ∑ ρ ∈ S n, (ord Xi ρ : ℂ) * H b ρ) atTop
      (𝓝 (∑' ρ : Z, (ord Xi ρ.1 : ℂ) * H b ρ.1)) := by
    rw [mtat]
    intro ε hε
    have q6 : Tendsto (fun s : Finset Z => ∑ ρ ∈ s, (ord Xi ρ.1 : ℂ) * H b ρ.1) atTop
        (𝓝 (∑' ρ : Z, (ord Xi ρ.1 : ℂ) * H b ρ.1)) := hB.hasSum
    rw [mtat] at q6
    obtain ⟨F₀, hF₀⟩ := q6 ε hε
    let M : ℝ := if h : F₀.Nonempty then F₀.sup' h (fun ρ => |ρ.1.im|) else 0
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, fun n hn => ?_⟩
    let va : {z : ℂ // z ∈ S n} ↪ Z :=
      ⟨fun x => ⟨x.1, ((v6 n x.1).mp x.2).1⟩, fun a b h => Subtype.ext (ca (Subtype.val : Z → ℂ) h)⟩
    let Fn : Finset Z := (S n).attach.map va
    have q7 : F₀ ⊆ Fn := fun ρ hρ => by
      have q8 : |ρ.1.im| ≤ M := by
        have ha : F₀.Nonempty := ⟨ρ, hρ⟩
        simp only [M, ha, ↓reduceDIte]
        exact Finset.le_sup' (fun x : Z => |x.1.im|) hρ
      have hJ : |ρ.1.im| < T n := by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith [v2 n]
      have q9 : ρ.1 ∈ S n := (v6 n ρ.1).mpr ⟨ρ.2, hJ⟩
      exact Finset.mem_map.mpr ⟨⟨ρ.1, q9⟩, Finset.mem_attach _ _, rfl⟩
    have qa : ∑ ρ ∈ S n, (ord Xi ρ : ℂ) * H b ρ = ∑ ρ ∈ Fn, (ord Xi ρ.1 : ℂ) * H b ρ.1 := by
      rw [Finset.sum_map, ← Finset.sum_attach (S n)]; rfl
    rw [qa]
    exact hF₀ Fn q7
  have qb : (2 * π * I : ℂ) ≠ 0 := mnz (mnz two_ne_zero (ozm pi_ne_zero)) I_ne_zero
  have qc : Tendsto (fun n : ℕ => rI G (-1) (3 / 2) (-T n) (T n) / (2 * π * I)) atTop
      (𝓝 ((1 / (2 * π : ℂ)) * (∫ y : ℝ, G (3 / 2 + (y : ℂ) * I)) - (1 / (2 * π : ℂ)) * (∫ y : ℝ, G (-1 + (y : ℂ) * I)))) := by
    have h1 := ((hH.add (hF.const_mul I)).sub (hG.const_mul I)).div_const (2 * π * I)
    have qd : ((0 + I * (∫ y : ℝ, G (3 / 2 + (y : ℂ) * I))) - I * (∫ y : ℝ, G (-1 + (y : ℂ) * I))) / (2 * π * I) =
        (1 / (2 * π : ℂ)) * (∫ y : ℝ, G (3 / 2 + (y : ℂ) * I)) - (1 / (2 * π : ℂ)) * (∫ y : ℝ, G (-1 + (y : ℂ) * I)) := by
      field_simp [qb, ozm pi_ne_zero, I_ne_zero]; ring
    rw [qd] at h1
    exact h1.congr fun n => by unfold rI; push_cast; ring
  have qe : Tendsto (fun n : ℕ => rI G (-1) (3 / 2) (-T n) (T n) / (2 * π * I)) atTop
      (𝓝 (W b 1 - (log (2 * π) : ℂ) * W b 0 - ∑' ρ : Z, (ord Xi ρ.1 : ℂ) * H b ρ.1)) := by
    have h1 := (tcn (x := W b 1 - (log (2 * π) : ℂ) * W b 0)).sub q5
    exact h1.congr fun n => by rw [v7 n, mul_div_cancel_left₀ _ qb]
  exact tnu qc qe

lemma nWne {b : ℝ} (hb : 2 ≤ b) (j : ℕ) :
    ‖W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))‖ ≤
      ((1 / (b ^ 2 * log b)) / 2) * (1 / 4 : ℝ) ^ (j + 1) := by
  have h0 : 0 < b := by linarith
  have h3 : 0 < log b := lp (by linarith)
  rw [nd, show ‖(2 * ((j : ℂ) + 1))‖ = 2 * ((j : ℝ) + 1) by
    rw [show (2 * ((j : ℂ) + 1)) = ((2 * ((j : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
      nr_eq, aop (by positivity)]]
  have h4 : ‖W b (-(2 * ((j : ℂ) + 1)))‖ ≤ (1 / (b ^ 2 * log b)) * (1 / 4 : ℝ) ^ (j + 1) := by
    unfold W
    calc ‖∫ t in Ioi b, (w2 t : ℂ) * (t : ℂ) ^ (-(2 * ((j : ℂ) + 1)))‖
        ≤ ∫ t in Ioi b, ‖(w2 t : ℂ) * (t : ℂ) ^ (-(2 * ((j : ℂ) + 1)))‖ := nilin _
      _ ≤ ∫ t in Ioi b, (1 / 4 : ℝ) ^ (j + 1) * w2 t := by
          refine setIntegral_mono_on (iow2c hb (by simp; linarith [ncnr j])).norm
            ((iw2 (by linarith)).1.const_mul _) msIoi fun t ht => ?_
          have h5 : 0 < t := lt_trans h0 ht
          rw [nm, nr_eq, aop (w2p (by linarith [ht.out])),
            ncp h5]
          have h6 : (-(2 * ((j : ℂ) + 1))).re = -(2 * ((j : ℝ) + 1)) := by simp
          rw [h6, mc]
          refine mlr ?_ (w2p (by linarith [ht.out])).le
          have h1 : t ^ (-(2 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1))) :=
            rpow_le_rpow_of_nonpos zero_lt_two (by linarith [ht.out]) (by linarith [ncnr j])
          refine h1.trans_eq ?_
          rw [rpow_neg two_pos.le, show (2 : ℝ) * ((j : ℝ) + 1) = ((2 * (j + 1) : ℕ) : ℝ) by push_cast; ring,
            rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div, inv_pow]
      _ = (1 / 4 : ℝ) ^ (j + 1) * ∫ t in Ioi b, w2 t := icm _ _
      _ = (1 / (b ^ 2 * log b)) * (1 / 4 : ℝ) ^ (j + 1) := by rw [(iw2 (by linarith)).2]; ring
  calc ‖W b (-(2 * ((j : ℂ) + 1)))‖ / (2 * ((j : ℝ) + 1))
      ≤ ((1 / (b ^ 2 * log b)) * (1 / 4 : ℝ) ^ (j + 1)) / 2 :=
        dld0 (by positivity) h4 two_pos (by linarith [ncnr j])
    _ = ((1 / (b ^ 2 * log b)) / 2) * (1 / 4 : ℝ) ^ (j + 1) := by ring

lemma efLT {b : ℝ} (hb : 2 ≤ b) :
    HasSum (fun j : ℕ => W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1)))
      ((1 / (2 * π : ℂ)) * ∫ y : ℝ, (-logDeriv riemannZeta (-1 + (y : ℂ) * I)) * H b (-1 + (y : ℂ) * I)) := by
  obtain ⟨C_R, q4, q5⟩ := nldXi2
  obtain ⟨C_D, q6, q7⟩ := ndgH
  have h0 : 0 < b := by linarith
  have h3 : 0 < log b := lp (by linarith)
  let G (s : ℂ) : ℂ := (-logDeriv riemannZeta s) * H b s
  let v4 : ℝ := 2 / log b + 1 / (log b) ^ 2 + 4 / (log b) ^ 3
  have h4 : 0 < v4 := by dsimp [v4]; positivity
  let v5 : ℝ := 2 * C_R + 3 + |log π| + C_D
  let AK (K : ℕ) (s : ℂ) : ℂ := -logDeriv Xi s + 1 / (s - 1) - (1 / 2 : ℂ) * (log π : ℂ) +
    (1 / 2 : ℂ) * digamma (s / 2 + ((K : ℂ) + 1))
  have h5 (K : ℕ) {z : ℂ} (hzl : -(2 * (K : ℝ) + 1) ≤ z.re) (hzr : z.re ≤ -1) : DAt (AK K) z :=
    ((((((aXi univ).deriv z (mem_univ z)).differentiableAt.div (dXi z)
      (Xine0 (by linarith))).neg.add
      ((da_c 1).div (da_id.sub (da_c 1))
        (szm fun h => by have := ca re h; simp at this; linarith))).sub (da_c _)).add
      ((da_c _).mul ((dadg (by simp; linarith)).comp z
        ((da_id.div_const 2).add (da_c _)))))
  have h6 {z : ℂ} (hzr : z.re ≤ -1) : DAt (H b) z :=
    ((Wdiff hb).differentiableAt (isOpen_lt cre cc |>.mem_nhds (by simp; linarith))).div
      da_id (fun h => by rw [h, zero_re] at hzr; linarith)
  have h7 (K : ℕ) {z : ℂ} (hzr : z.re ≤ -1) (hze : ∀ k : ℕ, z ≠ -2 * (k : ℂ)) :
      G z = AK K z * H b z - ∑ j ∈ fr K, H b z / (z - (-(2 * ((j : ℂ) + 1)))) := by
    have h8 := nldzSh (fun h => by rw [h, one_re] at hzr; linarith)
      hze (Xine0 (by linarith)) (N := K + 1) (by omega)
    simp only [Nat.add_sub_cancel, nca, nc1] at h8
    dsimp [G, AK]; rw [h8, sub_mul, Finset.sum_mul]; congr 1; exact fsc rfl fun j _ => by ring
  have v0 (K : ℕ) {z : ℂ} (hzl : -(2 * (K : ℝ) + 1) ≤ z.re) (hzr : z.re ≤ -1)
      (hze : ∀ k : ℕ, z ≠ -2 * (k : ℂ)) (hdist : ∀ j ∈ fr K, 1 ≤ ‖z + 2 * ((j : ℂ) + 1)‖) :
      ‖-logDeriv riemannZeta z‖ ≤ v5 * ((K : ℝ) + 2) * log (|z.im| + 4) := by
    have h8 := nldzSh (fun h => by rw [h, one_re] at hzr; linarith)
      hze (Xine0 (by linarith)) (N := K + 1) (by omega)
    simp only [Nat.add_sub_cancel, nca, nc1] at h8
    have h9 : ‖-logDeriv Xi z‖ ≤ C_R * log (2 * (K : ℝ) + |z.im| + 6) := by
      rw [nn, ← neg_neg (logDeriv Xi z), ← ldXi1s, nn]
      have h1 := q5 (1 - z) (by simp; linarith)
      have hn : ‖1 - z‖ + 4 ≤ 2 * (K : ℝ) + |z.im| + 6 := by
        have := nlri (1 - z); simp at this; rw [aop (by linarith : 0 < 1 - z.re)] at this; linarith
      exact h1.trans (mll (lll (by positivity) hn) q4.le)
    have ha : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
      rw [nd, norm_one]
      have : 2 ≤ ‖z - 1‖ := by have := arln (z - 1); simp at this; rw [abs_of_neg (by linarith : z.re - 1 < 0)] at this; linarith
      exact dlo (by linarith) (by positivity)
    have hc : ‖digamma (z / 2 + ((K : ℂ) + 1))‖ ≤ C_D + log ((K : ℝ) + |z.im| + 6) := by
      have h1 := q7 (z / 2 + ((K : ℂ) + 1)) (by simp; linarith)
      have hn : ‖z / 2 + ((K : ℂ) + 1)‖ + 4 ≤ (K : ℝ) + |z.im| + 6 := by
        have := nlri (z / 2 + ((K : ℂ) + 1)); simp at this
        have hr : |z.re / 2 + ((K : ℝ) + 1)| ≤ (K : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hi : |z.im / 2| ≤ |z.im| := by rw [abs_div, aop (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg z.im]
        linarith
      exact h1.trans (ala le_rfl (lll (by positivity) hn))
    have hA : ‖AK K z‖ ≤ C_R * log (2 * (K : ℝ) + |z.im| + 6) + 1 + |log π| / 2 + (C_D + log ((K : ℝ) + |z.im| + 6)) / 2 := by
      dsimp [AK]
      have t1 := nal (-logDeriv Xi z + 1 / (z - 1) - (1 / 2 : ℂ) * (log π : ℂ)) ((1 / 2 : ℂ) * digamma (z / 2 + ((K : ℂ) + 1)))
      have t2 := nsl (-logDeriv Xi z + 1 / (z - 1)) ((1 / 2 : ℂ) * (log π : ℂ))
      have t3 := nal (-logDeriv Xi z) (1 / (z - 1))
      rw [nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp] at t1
      rw [nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, nr_eq] at t2
      linarith
    have hd : ‖∑ j ∈ fr K, (1 : ℂ) / (z + 2 * ((j : ℂ) + 1))‖ ≤ (K : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ fr K, ‖(1 : ℂ) / (z + 2 * ((j : ℂ) + 1))‖
          ≤ ∑ _j ∈ fr K, (1 : ℝ) := fsl fun j hj => by
            rw [nd, norm_one]; exact dlo (hdist j hj) (by positivity)
        _ = (K : ℝ) := by simp
    have he : 1 ≤ log (|z.im| + 4) := by
      have := exp_one_lt_d9; rw [← log_exp 1]; exact lll (exp_pos 1) (by linarith [abs_nonneg z.im])
    have hf : (0 : ℝ) ≤ (K : ℝ) := ncn K
    have hg : log (2 * (K : ℝ) + |z.im| + 6) ≤ ((K : ℝ) + 2) * log (|z.im| + 4) := by
      calc log (2 * (K : ℝ) + |z.im| + 6) ≤ log (((K : ℝ) + 2) * (|z.im| + 4)) :=
            lll (by positivity) (by nlinarith only [hf, abs_nonneg z.im])
        _ = log ((K : ℝ) + 2) + log (|z.im| + 4) := log_mul (by positivity) (by positivity)
        _ ≤ ((K : ℝ) + 1) + log (|z.im| + 4) := by linarith [llso (show (0 : ℝ) < (K : ℝ) + 2 by positivity)]
        _ ≤ ((K : ℝ) + 2) * log (|z.im| + 4) := by nlinarith only [he, hf]
    have hg' : log ((K : ℝ) + |z.im| + 6) ≤ log (2 * (K : ℝ) + |z.im| + 6) :=
      lll (by positivity) (by linarith)
    have hh : ‖-logDeriv riemannZeta z‖ ≤ ‖AK K z‖ + ‖∑ j ∈ fr K, (1 : ℂ) / (z + 2 * ((j : ℂ) + 1))‖ := by
      rw [show -logDeriv riemannZeta z = AK K z - ∑ j ∈ fr K, (1 : ℂ) / (z + 2 * ((j : ℂ) + 1)) by dsimp [AK]; exact h8]
      exact nsl _ _
    have hk : 1 ≤ ((K : ℝ) + 2) * log (|z.im| + 4) := by nlinarith only [he, hf]
    have hl : (K : ℝ) ≤ ((K : ℝ) + 2) * log (|z.im| + 4) := by nlinarith only [he, hf]
    dsimp [v5]; nlinarith only [hh, hA, hd, hg, hg', hk, hl, q4, q6, abs_nonneg (log π)]
  have ho (K : ℕ) : Integrable (fun y : ℝ => G ((-(2 * (K : ℝ) + 1) : ℝ) + (y : ℂ) * I)) ∧
      ‖∫ y : ℝ, G ((-(2 * (K : ℝ) + 1) : ℝ) + (y : ℂ) * I)‖ ≤
        (v4 * v5 * ((K : ℝ) + 2) * (1 / 4 : ℝ) ^ K) * ∫ y : ℝ, log (|y| + 4) * (1 + y ^ 2)⁻¹ := by
    let σ : ℝ := -(2 * (K : ℝ) + 1)
    have v1 : σ ≤ -1 := by dsimp [σ]; linarith [ncnr K]
    have v2 (k : ℕ) (y : ℝ) : ((σ : ℂ) + (y : ℂ) * I) ≠ -2 * (k : ℂ) := fun h => by
      have hp := ca re h; simp [σ] at hp
      have : (2 * K + 1 : ℤ) = (2 * k : ℤ) := by exact_mod_cast (by linarith : (2 * (K : ℝ) + 1) = 2 * (k : ℝ))
      omega
    have hq (y : ℝ) : ‖G ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        (v4 * v5 * ((K : ℝ) + 2) * (1 / 4 : ℝ) ^ K) * (log (|y| + 4) * (1 + y ^ 2)⁻¹) := by
      let z : ℂ := (σ : ℂ) + (y : ℂ) * I
      have v3 : ‖-logDeriv riemannZeta z‖ ≤ v5 * ((K : ℝ) + 2) * log (|y| + 4) := by
        simpa [z] using v0 K (z := z) (by simp [z, σ]) (by simp [z]; exact v1) (fun k => v2 k y) fun j hj => by
          have hp := arln (z + 2 * ((j : ℂ) + 1))
          have hs : (z + 2 * ((j : ℂ) + 1)).re = -(2 * (K : ℝ) + 1) + 2 * ((j : ℝ) + 1) := by simp [z, σ]
          have ht : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast fmr.mp hj
          rw [hs, abs_of_neg (by linarith)] at hp; linarith
      have hu : ‖H b z‖ ≤ v4 * (1 / 4 : ℝ) ^ K * (1 + y ^ 2)⁻¹ := by
        have h1 := nHv hb (σ := σ) (by linarith) (by linarith) y
        rw [min_eq_right (le_min (by nlinarith) (by nlinarith)), div_one] at h1
        have hv : b ^ (σ - 2) ≤ (1 / 4 : ℝ) ^ K := (rpow_le_rpow_of_nonpos zero_lt_two hb (by linarith)).trans (by
          rw [show σ - 2 = -(2 * (K : ℝ) + 3) by dsimp [σ]; ring, rpow_neg two_pos.le,
            show (2 : ℝ) ^ (2 * (K : ℝ) + 3) = (4 : ℝ) ^ K * 8 by
              rw [rpow_add two_pos, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
                show (2 : ℝ) * (K : ℝ) = ((2 * K : ℕ) : ℝ) by push_cast; ring, rpow_natCast, pow_mul]; norm_num,
            one_div, inv_pow]
          exact inv_anti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) K]))
        exact h1.trans (mlr (mll hv h4.le) (by positivity))
      dsimp [G]; rw [nm]
      have hw : 0 ≤ log (|y| + 4) := log_nonneg (by linarith [abs_nonneg y])
      calc ‖-logDeriv riemannZeta z‖ * ‖H b z‖
          ≤ (v5 * ((K : ℝ) + 2) * log (|y| + 4)) * (v4 * (1 / 4 : ℝ) ^ K * (1 + y ^ 2)⁻¹) :=
            mlm v3 hu (nnn _) (by dsimp [v5]; positivity)
        _ = (v4 * v5 * ((K : ℝ) + 2) * (1 / 4 : ℝ) ^ K) * (log (|y| + 4) * (1 + y ^ 2)⁻¹) := by ring
    have hB : Continuous (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) := by
      rw [show (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) = fun y : ℝ => AK K ((σ : ℂ) + (y : ℂ) * I) * H b ((σ : ℂ) + (y : ℂ) * I) -
        ∑ j ∈ fr K, H b ((σ : ℂ) + (y : ℂ) * I) / (((σ : ℂ) + (y : ℂ) * I) - (-(2 * ((j : ℂ) + 1)))) from
        funext fun y => h7 K (by simp; exact v1) (fun k => v2 k y)]
      have hC : Continuous (fun y : ℝ => H b ((σ : ℂ) + (y : ℂ) * I)) := cica.mpr fun y =>
        (h6 (by simp; exact v1)).continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I)
          (cac.add (cofR.continuousAt.mul cac))
      have hD : Continuous (fun y : ℝ => AK K ((σ : ℂ) + (y : ℂ) * I)) := cica.mpr fun y =>
        (h5 K (by simp [σ]) (by simp; exact v1)).continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I)
          (cac.add (cofR.continuousAt.mul cac))
      refine (hD.mul hC).sub (continuous_finsetSum _ fun j _ => hC.div (by fun_prop) fun y h => ?_)
      apply v2 (j + 1) y; push_cast; linear_combination h
    have hE : Integrable (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) :=
      (il4sq.const_mul _).mono' hB.aestronglyMeasurable (eof hq)
    refine ⟨hE, (nilin _).trans ((integral_mono hE.norm
      (il4sq.const_mul _) hq).trans_eq (icm _ _))⟩
  have hF (K : ℕ) : (1 / (2 * π : ℂ)) * (∫ y : ℝ, G (-1 + (y : ℂ) * I)) -
      (1 / (2 * π : ℂ)) * (∫ y : ℝ, G ((-(2 * (K : ℝ) + 1) : ℝ) + (y : ℂ) * I)) =
      ∑ j ∈ fr K, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1)) := by
    let σ : ℝ := -(2 * (K : ℝ) + 1)
    have v1 : σ ≤ -1 := by dsimp [σ]; linarith [ncnr K]
    have hG (R : ℝ) (hR : 4 < R) : rI G σ (-1) (-R) R =
        2 * π * I * ∑ j ∈ fr K, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1)) := by
      have hy : -R ≤ R := by linarith
      have hH : rI G σ (-1) (-R) R =
          rI (fun z => AK K z * H b z + ∑ j ∈ fr K, -(H b z / (z - (-(2 * ((j : ℂ) + 1)))))) σ (-1) (-R) R := by
        refine rIcg v1 hy ?_ ?_ ?_ ?_
        · intro x hm; rw [h7 K (by simp; exact hm.2) (fun k h => by have := ca im h; simp at this; linarith), sub_eq_add_neg, ← fsn]
        · intro x hm; rw [h7 K (by simp; exact hm.2) (fun k h => by have := ca im h; simp at this; linarith), sub_eq_add_neg, ← fsn]
        · intro y _; rw [h7 K (by simp) (fun k h => by have := ca re h; simp at this; have h1 : (1 : ℤ) = 2 * (k : ℤ) := (by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))); omega), sub_eq_add_neg, ← fsn]
        · intro y _; rw [h7 K (by simp; exact v1) (fun k h => by have := ca re h; simp [σ] at this; have h1 : (2 * K + 1 : ℤ) = (2 * k : ℤ) := (by exact_mod_cast (by linarith : (2 * (K : ℝ) + 1) = 2 * (k : ℝ))); omega), sub_eq_add_neg, ← fsn]
      have hI : DOn (H b) (Icc σ (-1) ×ℂ Icc (-R) R) := fun z hz => (h6 hz.1.2).differentiableWithinAt
      have hJ : DOn (fun z => AK K z * H b z) (Icc σ (-1) ×ℂ Icc (-R) R) :=
        fun z hz => ((h5 K hz.1.1 hz.1.2).mul (h6 hz.1.2)).differentiableWithinAt
      have hK (j : ℕ) (hj : j ∈ fr K) : RII (fun z => -(H b z / (z - (-(2 * ((j : ℂ) + 1)))))) σ (-1) (-R) R := by
        have hL : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast fmr.mp hj
        exact (RII.div_sub v1 hy hI (by simp [σ]; linarith) (by simp; linarith [ncnr j]) (by simp; linarith) (by simp; linarith)).neg
      rw [hH, rIadd (f := fun z => AK K z * H b z) (g := fun z => ∑ j ∈ fr K, -(H b z / (z - (-(2 * ((j : ℂ) + 1))))))
            (RII.of_diffOn v1 hy hJ) (RII.finset_sum (fr K) hK),
          rI0 v1 hy hJ, zero_add,
          rIsum (fr K) (f := fun (j : ℕ) (z : ℂ) => -(H b z / (z - (-(2 * ((j : ℂ) + 1)))))) hK, fms]
      refine fsc rfl fun j hj => ?_
      have hL : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast fmr.mp hj
      rw [show (fun z : ℂ => -(H b z / (z - (-(2 * ((j : ℂ) + 1)))))) = fun z => (-1 : ℂ) * (H b z / (z - (-(2 * ((j : ℂ) + 1))))) by ext z; ring,
        rImul, rIhdiv (f := H b) (a := -(2 * ((j : ℂ) + 1)))
          (by simp [σ]; linarith) (by simp; linarith [ncnr j]) (by simp; linarith) (by simp; linarith) hI]
      unfold H; rw [div_neg]; ring
    have hM : Tendsto (fun R : ℝ => (∫ x in σ..(-1), G ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x in σ..(-1), G ((x : ℂ) + (R : ℝ) * I))) atTop (𝓝 0) := by
      rw [tznt]
      let v6 : ℝ := (2 * (K : ℝ)) * v4 * b ^ ((-1 : ℝ) - 2) * v5 * ((K : ℝ) + 2)
      have hN : Tendsto (fun R : ℝ => (2 * v6) * (log (R + 4) / R ^ 2)) atTop (𝓝 0) := by
        simpa using (tlps 1).const_mul (2 * v6)
      refine sqz (eof fun _ => nnn _) ?_ hN
      filter_upwards [egat (4 : ℝ)] with R hR
      have hO (y0 : ℝ) (hy0 : y0 = -R ∨ y0 = R) :
          ‖∫ x in σ..(-1), G ((x : ℂ) + (y0 : ℂ) * I)‖ ≤ v6 * (log (R + 4) / R ^ 2) := by
        refine (niloc
          (C := v4 * b ^ ((-1 : ℝ) - 2) * v5 * ((K : ℝ) + 2) * (log (R + 4) / R ^ 2)) fun x hx => ?_).trans ?_
        · rw [uIol v1] at hx
          let z : ℂ := (x : ℂ) + (y0 : ℂ) * I
          have hP : |z.im| = R := by
            have hQ : z.im = y0 := by simp [z]
            rw [hQ]; rcases hy0 with rfl | rfl; exact (abs_neg R).trans (aop (by linarith)); exact aop (by linarith)
          have hS : z ≠ 0 := fun h => by rw [h, zero_im, abs_zero] at hP; linarith
          have v3 : ‖-logDeriv riemannZeta z‖ ≤ v5 * ((K : ℝ) + 2) * log (R + 4) := by
            simpa [hP] using v0 K (z := z) (by simp [z]; linarith [hx.1]) (by simp [z]; exact hx.2)
              (fun k h => by have := ca im h; simp at this; rw [this, abs_zero] at hP; linarith)
              fun j _ => by have := ailn (z + 2 * ((j : ℂ) + 1)); simp [hP] at this; linarith
          have hu : ‖H b z‖ ≤ v4 * b ^ ((-1 : ℝ) - 2) / R ^ 2 := by
            have h1 := nHh hb (s := z) (by simp [z]; linarith [hx.2]) hS
            have hv : b ^ (z.re - 2) ≤ b ^ ((-1 : ℝ) - 2) := rlre (by linarith) (by simp [z]; linarith [hx.2])
            have hT : R ≤ ‖z‖ := by have := ailn z; rwa [hP] at this
            have hU : R ≤ ‖z - 2‖ := by have := ailn (z - 2); simp only [sub_im, show (2 : ℂ).im = 0 by rfl, sub_zero, hP] at this; exact this
            exact h1.trans (dld0 (mnn h4.le (rpn h0.le _))
              (mll hv h4.le) (by positivity) (by have hm := le_min hT hU; nlinarith only [hm, hT, hU, hR]))
          dsimp [G]; rw [nm]
          have hw : 0 ≤ log (R + 4) := log_nonneg (by linarith)
          calc ‖-logDeriv riemannZeta z‖ * ‖H b z‖
              ≤ (v5 * ((K : ℝ) + 2) * log (R + 4)) * (v4 * b ^ ((-1 : ℝ) - 2) / R ^ 2) :=
                mlm v3 hu (nnn _) (by dsimp [v5]; positivity)
            _ = v4 * b ^ ((-1 : ℝ) - 2) * v5 * ((K : ℝ) + 2) * (log (R + 4) / R ^ 2) := by ring
        · have habs : |(-1 : ℝ) - σ| = 2 * (K : ℝ) := by rw [show (-1 : ℝ) - σ = 2 * (K : ℝ) by dsimp [σ]; ring, aon (by positivity)]
          rw [habs]; dsimp [v6]; apply le_of_eq; ring
      exact (nsl _ _).trans (by linarith only [hO (-R) (Or.inl rfl), hO R (Or.inr rfl)])
    have hV : (2 * π * I : ℂ) ≠ 0 := mnz (mnz two_ne_zero (ozm pi_ne_zero)) I_ne_zero
    have hW : Tendsto (fun R : ℝ => ∫ y in (-R)..R, G (-1 + (y : ℂ) * I)) atTop (𝓝 (∫ y : ℝ, G (-1 + (y : ℂ) * I))) :=
      iiti (by simpa using (ho 0).1) tendsto_neg_atTop_atBot tendsto_id
    have hX : Tendsto (fun R : ℝ => ∫ y in (-R)..R, G ((σ : ℂ) + (y : ℂ) * I)) atTop (𝓝 (∫ y : ℝ, G ((σ : ℂ) + (y : ℂ) * I))) :=
      iiti (ho K).1 tendsto_neg_atTop_atBot tendsto_id
    have hY : Tendsto (fun R : ℝ => rI G σ (-1) (-R) R / (2 * π * I)) atTop
        (𝓝 ((1 / (2 * π : ℂ)) * (∫ y : ℝ, G (-1 + (y : ℂ) * I)) - (1 / (2 * π : ℂ)) * (∫ y : ℝ, G ((σ : ℂ) + (y : ℂ) * I)))) := by
      have h1 := ((hM.add (hW.const_mul I)).sub (hX.const_mul I)).div_const (2 * π * I)
      have hZ : ((0 + I * (∫ y : ℝ, G (-1 + (y : ℂ) * I))) - I * (∫ y : ℝ, G ((σ : ℂ) + (y : ℂ) * I))) / (2 * π * I) =
          (1 / (2 * π : ℂ)) * (∫ y : ℝ, G (-1 + (y : ℂ) * I)) - (1 / (2 * π : ℂ)) * (∫ y : ℝ, G ((σ : ℂ) + (y : ℂ) * I)) := by
        field_simp [hV, ozm pi_ne_zero, I_ne_zero]; ring
      rw [hZ] at h1; exact h1.congr fun R => by unfold rI; push_cast; ring
    have q0 : Tendsto (fun R : ℝ => rI G σ (-1) (-R) R / (2 * π * I)) atTop
        (𝓝 (∑ j ∈ fr K, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1)))) :=
      tcn.congr' (by filter_upwards [egat (4 : ℝ)] with R hR; rw [hG R hR, mul_div_cancel_left₀ _ hV])
    exact tnu hY q0
  have q1 : Tendsto (fun K : ℕ => (1 / (2 * π : ℂ)) * ∫ y : ℝ, G ((-(2 * (K : ℝ) + 1) : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    rw [tznt]
    let A : ℝ := (1 / (2 * π)) * (v4 * v5 * ∫ y : ℝ, log (|y| + 4) * (1 + y ^ 2)⁻¹)
    have hN : Tendsto (fun K : ℕ => A * (((K : ℝ) + 2) * (1 / 4 : ℝ) ^ K)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => (K : ℝ) * (1 / 4 : ℝ) ^ K) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      have h2 : Tendsto (fun K : ℕ => 2 * (1 / 4 : ℝ) ^ K) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 2
      simpa [add_mul] using (h1.add h2).const_mul A
    refine sqz (eof fun _ => nnn _) (eof fun K => ?_) hN
    rw [nm, nd, norm_one, show ‖(2 * π : ℂ)‖ = 2 * π by rw [nm, cnon, nr_eq, aop pi_pos]]
    exact (mll (ho K).2 (by positivity)).trans_eq (by dsimp [A]; ring)
  have q2 : Summable (fun j : ℕ => ‖W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))‖) :=
    sonl (fun _ => nnn _) (nWne hb)
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).comp_injective Nat.succ_injective)
  have q3 : Tendsto (fun K : ℕ => ∑ j ∈ fr K, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))) atTop
      (𝓝 ((1 / (2 * π : ℂ)) * ∫ y : ℝ, G (-1 + (y : ℂ) * I))) := by
    have h1 := (tcn (x := (1 / (2 * π : ℂ)) * ∫ y : ℝ, G (-1 + (y : ℂ) * I))).sub q1
    rw [sub_zero] at h1; exact h1.congr fun K => hF K
  exact (tnu q2.of_norm.hasSum.tendsto_sum_nat q3) ▸ q2.of_norm.hasSum

lemma trivLe {b : ℝ} (hb : 2 ≤ b) :
    -(log (2 * π)) * (W b 0).re +
      (∑' j : ℕ, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))).re ≤ 0 := by
  have h0 : 0 < b := by linarith
  have h3 : 0 < log b := lp (by linarith)
  have h4 : (W b 0).re = 1 / (b ^ 2 * log b) := by rw [W0 hb, ofReal_re]
  have h5 : HasSum (fun j : ℕ => ((1 / (b ^ 2 * log b)) / 2) * (1 / 4 : ℝ) ^ (j + 1))
      ((1 / 6) * (1 / (b ^ 2 * log b))) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (((1 / (b ^ 2 * log b)) / 2) * (1 / 4 : ℝ))
    have h6 : ((1 / (b ^ 2 * log b)) / 2) * (1 / 4 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ = (1 / 6) * (1 / (b ^ 2 * log b)) := by ring
    rw [h6] at h1
    exact h1.congr_fun fun j => by rw [pow_succ]; ring
  have h7 : Summable (fun j : ℕ => ‖W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))‖) :=
    sonl (fun _ => nnn _) (nWne hb) h5.summable
  have h8 : (∑' j : ℕ, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))).re ≤ (1 / 6) * (1 / (b ^ 2 * log b)) :=
    (re_le_norm _).trans ((nttn h7).trans
      ((h7.tsum_le_tsum (nWne hb) h5.summable).trans_eq h5.tsum_eq))
  have h9 : (1 : ℝ) < log (2 * π) := by
    have h1 := exp_one_lt_d9; have h2 := pi_gt_three
    rw [← log_exp 1]; exact log_lt_log (exp_pos 1) (by linarith)
  rw [h4]; nlinarith [show (0 : ℝ) < 1 / (b ^ 2 * log b) by positivity]

theorem h2 : RiemannHypothesis → ∀ b : ℝ, 2 ≤ b →
    (∫ t in Set.Ioi b, ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)) * Chebyshev.theta t) ≤
      2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ +
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ * (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2))) := by
  intro hRH b hb
  have h0 : 0 < b := by linarith
  have h1 : 0 < log b := lp (by linarith)
  obtain ⟨hj, hk⟩ := iw2psi hb
  obtain ⟨_, _, hl, hm⟩ := efSh1 hRH hb
  have h3 := (efLT hb).tsum_eq
  have h4 : ((∫ t in Ioi b, w2 t * Chebyshev.psi t : ℝ) : ℂ) =
      W b 1 - (log (2 * π) : ℂ) * W b 0 +
      (∑' j : ℕ, W b (-(2 * ((j : ℂ) + 1))) / (2 * ((j : ℂ) + 1))) -
      (∑' ρ : {z : ℂ // Xi z = 0}, (ord Xi ρ.1 : ℂ) * H b ρ.1) := by
    linear_combination hk + hm - h3
  have h5 := ca Complex.re h4
  simp only [ofReal_re, Complex.sub_re, Complex.add_re, Complex.mul_re, ofReal_im, zero_mul, sub_zero] at h5
  let v0 : ℝ := b ^ ((1 / 2 : ℝ) - 2) * (log b)⁻¹ * (2 + (log b)⁻¹ + 4 / (3 * (log b) ^ 2))
  have h6 : -(∑' ρ : {z : ℂ // Xi z = 0}, (ord Xi ρ.1 : ℂ) * H b ρ.1).re ≤
      (γ + 2 - log (4 * π)) * v0 := by
    have h7 := exRH hRH
    have h8 : Summable (fun ρ : {z : ℂ // Xi z = 0} => ‖(ord Xi ρ.1 : ℂ) * H b ρ.1‖) := by
      refine sonl (fun _ => nnn _) (fun ρ => ?_) (h7.summable.mul_right v0)
      have h9 := (Xiz0 ρ.1).mp ρ.2
      have ha : ρ.1.re = 1 / 2 := hRH ρ.1 h9.2.2 (fun ⟨n, hn⟩ => by have := ca re hn; simp at this; linarith [h9.1])
        (fun h => by rw [h, one_re] at h9; exact lt_irrefl 1 h9.2.1)
      rw [nm, cnnc]
      calc (ord Xi ρ.1 : ℝ) * ‖H b ρ.1‖
          ≤ (ord Xi ρ.1 : ℝ) * ((1 / ‖ρ.1‖ ^ 2) * v0) :=
            mll (nHrh hb ha) (ncn _)
        _ = ((ord Xi ρ.1 : ℝ) / ‖ρ.1‖ ^ 2) * v0 := by ring
    have hc : -(∑' ρ : {z : ℂ // Xi z = 0}, (ord Xi ρ.1 : ℂ) * H b ρ.1).re ≤
        ‖∑' ρ : {z : ℂ // Xi z = 0}, (ord Xi ρ.1 : ℂ) * H b ρ.1‖ := by
      have := re_le_norm (-(∑' ρ : {z : ℂ // Xi z = 0}, (ord Xi ρ.1 : ℂ) * H b ρ.1))
      simpa [nn] using this
    refine hc.trans ((nttn h8).trans ?_)
    have hd := h8.tsum_le_tsum (fun ρ => by
      have h9 := (Xiz0 ρ.1).mp ρ.2
      have ha : ρ.1.re = 1 / 2 := hRH ρ.1 h9.2.2 (fun ⟨n, hn⟩ => by have := ca re hn; simp at this; linarith [h9.1])
        (fun h => by rw [h, one_re] at h9; exact lt_irrefl 1 h9.2.1)
      rw [nm, cnnc]
      calc (ord Xi ρ.1 : ℝ) * ‖H b ρ.1‖
          ≤ (ord Xi ρ.1 : ℝ) * ((1 / ‖ρ.1‖ ^ 2) * v0) :=
            mll (nHrh hb ha) (ncn _)
        _ = ((ord Xi ρ.1 : ℝ) / ‖ρ.1‖ ^ 2) * v0 := by ring) (h7.summable.mul_right v0)
    exact hd.trans_eq (by rw [tsum_mul_right, h7.tsum_eq])
  have he : IntegrableOn (fun t : ℝ => w2 t * Chebyshev.theta t) (Ioi b) := by
    have hf : AEStronglyMeasurable (fun t : ℝ => w2 t * Chebyshev.theta t) (volume.restrict (Ioi b)) :=
      (iw2 (by linarith)).1.aestronglyMeasurable.mul Chebyshev.theta_mono.measurable.aestronglyMeasurable
    refine hj.mono' hf ((aeri msIoi).mpr (eof fun t ht => ?_))
    rw [norm_eq_abs, aon (mnn (w2p (by linarith [ht.out])).le (Chebyshev.theta_nonneg t))]
    exact mll (Chebyshev.theta_le_psi t) (w2p (by linarith [ht.out])).le
  have hg : ∫ t in Ioi b, w2 t * Chebyshev.theta t ≤ ∫ t in Ioi b, w2 t * Chebyshev.psi t :=
    setIntegral_mono_on he hj msIoi fun t ht =>
      mll (Chebyshev.theta_le_psi t) (w2p (by linarith [ht.out])).le
  have hh := trivLe hb
  have hi := W1le hb
  change ∫ t in Ioi b, w2 t * Chebyshev.theta t ≤ 2 * b ^ (-(1 : ℝ)) * (log b)⁻¹ +
    (γ + 2 - log (4 * π)) * v0
  linarith

end

end OMA_RobinH2






theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA_RobinH2.h2
