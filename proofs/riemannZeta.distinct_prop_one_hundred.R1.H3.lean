import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1
import Mathlib

/-!
Ultra-compact proof of the Riemann-von Mangoldt asymptotic N(0, T) = (T / (2π)) log T + O(T),
yielding both distinct_prop_one_hundred.R1.H3 and distinct_prop_lt.R1.H3.
-/

namespace OMA_RvM

open Real MeasureTheory Complex Filter Topology Set ZetaZeros Metric
open scoped BigOperators ComplexConjugate

noncomputable section


/- Section 1: Entire Completed Zeta `Xi`, Symmetries, and `N` Properties -/

def Xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_Xi : Differentiable ℂ Xi :=
  ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma analyticOnNhd_Xi (U : Set ℂ) : AnalyticOnNhd ℂ Xi U :=
  fun z _ => differentiable_Xi.analyticAt z

lemma Xi_one_sub (s : ℂ) : Xi (1 - s) = Xi s := by
  unfold Xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Xi_eq_completedZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq s, Xi]; field_simp [hs0, sub_ne_zero.mpr hs1]; ring

lemma Xi_eq_zeta {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  rw [Xi_eq_completedZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hre]

lemma Xi_ne_zero_of_one_le_re {s : ℂ} (hre : 1 ≤ s.re) : Xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [Xi]
  · rw [Xi_eq_zeta (by linarith) hs1]
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (Gammaℝ_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_le_re hre)

lemma Xi_ne_zero_of_re_le_zero {s : ℂ} (hre : s.re ≤ 0) : Xi s ≠ 0 := by
  rw [← Xi_one_sub]; exact Xi_ne_zero_of_one_le_re (by simp; linarith)

lemma Xi_eq_zero_iff (s : ℂ) :
    Xi s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    have hre0 : 0 < s.re := by by_contra h; exact Xi_ne_zero_of_re_le_zero (not_lt.mp h) h0
    have hre1 : s.re < 1 := by by_contra h; exact Xi_ne_zero_of_one_le_re (not_lt.mp h) h0
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0
    rw [Xi_eq_zeta hre0 hs1] at h0
    have hpre : s * (s - 1) * Gammaℝ s ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hre0)
    exact ⟨hre0, hre1, (mul_eq_zero.mp h0).resolve_left hpre⟩
  · rintro ⟨hre0, hre1, hζ⟩
    rw [Xi_eq_zeta hre0 (fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1), hζ, mul_zero]

lemma analyticOrderAt_Xi_ne_top (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro htop
  have hzero : EqOn Xi 0 univ :=
    (analyticOnNhd_Xi univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact Xi_ne_zero_of_one_le_re (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (hzero (mem_univ 1))

lemma ord_Xi_eq {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    analyticOrderNatAt Xi s = analyticOrderNatAt riemannZeta s := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have heq : Xi =ᶠ[𝓝 s] fun z => (z * (z - 1) * Gammaℝ z) * riemannZeta z := by
    filter_upwards [hU.mem_nhds ⟨hre0, hre1⟩] with z hz
    exact Xi_eq_zeta hz.1 (fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz.2)
  have hΓ : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := fun z hz => by
    have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
      Complex.differentiableAt_Gamma _ fun m hm => by
        have := congrArg re hm; simp at this; linarith [show (0 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
    have hcp : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) z :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast pi_ne_zero)))
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) z :=
      hcp.mul (hG.comp z (differentiableAt_id.div_const 2))
    have heqΓ : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
      funext Gammaℝ_def
    exact (heqΓ ▸ h1).differentiableWithinAt
  have hfac_an : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) * Gammaℝ z) s :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
      (hΓ.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hre0))
  have hfac_ne : s * (s - 1) * Gammaℝ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0)
      (sub_ne_zero.mpr (fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1)))
      (Gammaℝ_ne_zero_of_re_pos hre0)
  have hζ_an : AnalyticAt ℂ riemannZeta s :=
    differentiableOn_riemannZeta.analyticAt
      (isOpen_ne.mem_nhds (fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1))
  have hord : analyticOrderAt Xi s = analyticOrderAt riemannZeta s := by
    have hmul : analyticOrderAt ((fun z : ℂ => z * (z - 1) * Gammaℝ z) * riemannZeta) s =
        analyticOrderAt (fun z : ℂ => z * (z - 1) * Gammaℝ z) s + analyticOrderAt riemannZeta s :=
      analyticOrderAt_mul hfac_an hζ_an
    rw [analyticOrderAt_congr heq]
    change analyticOrderAt ((fun z : ℂ => z * (z - 1) * Gammaℝ z) * riemannZeta) s = _
    rw [hmul, hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne, zero_add]
  unfold analyticOrderNatAt; rw [hord]

lemma hasDerivAt_conj_conj {g : ℂ → ℂ} {d z₀ : ℂ} (h : HasDerivAt g d (conj z₀)) :
    HasDerivAt (fun z => conj (g (conj z))) (conj d) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hcont : Tendsto (fun z : ℂ => conj z) (𝓝[≠] z₀) (𝓝[≠] (conj z₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz he => hz (by simpa using congrArg conj he)⟩
  refine (Complex.continuous_conj.continuousAt.tendsto.comp (h.comp hcont)).congr fun z => ?_
  simp [slope_def_field]

lemma Xi_conj (s : ℂ) : Xi (conj s) = conj (Xi s) := by
  let f : ℂ → ℂ := fun z => conj (Xi (conj z))
  have hf_diff : Differentiable ℂ f := fun z =>
    (hasDerivAt_conj_conj (differentiable_Xi (conj z)).hasDerivAt).differentiableAt
  have hreal : ∀ x : ℝ, 2 < x → f (x : ℂ) = Xi (x : ℂ) := fun x hx => by
    have hζ : riemannZeta (x : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [ofReal_div, ofReal_one, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
    have hΓ : Gammaℝ (x : ℂ) = ((π ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
      rw [Gammaℝ_def, ofReal_mul,
        show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
        show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; rfl,
        Gamma_ofReal, ofReal_cpow pi_pos.le]
    have hXi_real : Xi (x : ℂ) = (((x * (x - 1) * (π ^ (-x / 2) * Real.Gamma (x / 2)) *
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ)) := by
      rw [Xi_eq_zeta (by simp; linarith) (fun h => by have := congrArg re h; simp at this; linarith), hζ, hΓ]
      push_cast; ring
    dsimp only [f]; rw [conj_ofReal, hXi_real, conj_ofReal]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), f z = Xi z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((3 + δ : ℝ) : ℂ), ?_, hreal (3 + δ) (by linarith), ?_⟩
    · rw [mem_ball, dist_eq_norm, show ((3 + δ : ℝ) : ℂ) - 3 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (1 / 2)]
    · intro h; have := congrArg re h; simp at this; linarith
  have heq : EqOn f Xi univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ => hf_diff.analyticAt z) (analyticOnNhd_Xi univ) isPreconnected_univ (mem_univ 3) hfreq
  simpa [f] using congrArg conj (heq (mem_univ s))

lemma ord_Xi_conj (s : ℂ) :
    analyticOrderNatAt Xi (conj s) = analyticOrderNatAt Xi s := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_Xi_ne_top s)
  obtain ⟨g, hgan, hgne, hfac⟩ := (differentiable_Xi.analyticAt s).analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff.mp hgan.eventually_analyticAt
  let g' : ℂ → ℂ := fun z => conj (g (conj z))
  have hg'_an : AnalyticAt ℂ g' (conj s) := by
    refine DifferentiableOn.analyticAt (s := ball (conj s) r) (fun z hz => ?_) (ball_mem_nhds _ hr)
    have hcz : dist (conj z) s < r := by
      rw [mem_ball] at hz; rw [← Complex.dist_conj_conj, conj_conj]; exact hz
    exact (hasDerivAt_conj_conj (hdiff hcz).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
  have hfac' : ∀ᶠ z in 𝓝 (conj s), Xi z = (z - conj s) ^ n * g' z := by
    have hcont : Tendsto (fun z : ℂ => conj z) (𝓝 (conj s)) (𝓝 s) := by
      simpa [conj_conj] using (Complex.continuous_conj.continuousAt (x := conj s)).tendsto
    filter_upwards [hcont.eventually hfac] with z hz
    have h2 := congrArg conj hz
    rw [← Xi_conj, conj_conj, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj] at h2
    exact h2
  have hn' := (differentiable_Xi.analyticAt (conj s)).analyticOrderAt_eq_natCast.mpr
    ⟨g', hg'_an, by simp [g', hgne], hfac'⟩
  unfold analyticOrderNatAt; rw [hn', ← hn]

lemma nontrivialZeros_finite (a b : ℝ) : (nontrivialZeros riemannZeta a b).Finite := by
  let R : ℝ := max |a| |b| + 2
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).finite_riemannZeta_zeros.subset fun z hz => ?_
  refine ⟨?_, hz.1⟩
  rw [mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2.1.le⟩
  have him : |z.im| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hz.2.2.2.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hz.2.2.2.2]⟩
  calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
    _ ≤ R := by linarith

lemma N_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    N riemannZeta 0 b = N riemannZeta 0 a + N riemannZeta a b := by
  unfold N Complex.zeroCountOn
  have hunion : nontrivialZeros riemannZeta 0 b =
      nontrivialZeros riemannZeta 0 a ∪ nontrivialZeros riemannZeta a b := by
    ext z; simp only [nontrivialZeros, mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hr0, hr1, hi0, hib⟩
      by_cases hia : z.im ≤ a
      · exact Or.inl ⟨h0, hr0, hr1, hi0, hia⟩
      · exact Or.inr ⟨h0, hr0, hr1, not_le.mp hia, hib⟩
    · rintro (⟨h0, hr0, hr1, hi0, hia⟩ | ⟨h0, hr0, hr1, hia, hib⟩)
      · exact ⟨h0, hr0, hr1, hi0, hia.trans hab⟩
      · exact ⟨h0, hr0, hr1, ha.trans_lt hia, hib⟩
  have hdisj : Disjoint (nontrivialZeros riemannZeta 0 a) (nontrivialZeros riemannZeta a b) :=
    disjoint_left.mpr fun z h1 h2 => not_lt_of_ge h1.2.2.2.2 h2.2.2.2.1
  rw [hunion, finsum_mem_union hdisj (nontrivialZeros_finite 0 a) (nontrivialZeros_finite a b)]

lemma N_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    N riemannZeta 0 a ≤ N riemannZeta 0 b := by
  rw [N_add ha hab]; exact Nat.le_add_right _ _

/- Section 2: Abel Summation Bound for `riemannZeta` and `Re(s) = 2` Bounds -/

lemma isPreconnected_rhp_sub_one : IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let dN : ℂ → ℂ := fun w => ((Real.exp w.re : ℝ) : ℂ) + (w.im : ℂ) * I
  have hdN_re : ∀ w, (dN w).re = Real.exp w.re := fun w => by
    simp only [dN, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have hdN_im : ∀ w, (dN w).im = w.im := fun w => by simp [dN]
  have hdN_inj : Function.Injective dN := fun w v h => Complex.ext
    (Real.exp_injective (by have := congrArg re h; rwa [hdN_re, hdN_re] at this))
    (by have := congrArg im h; rwa [hdN_im, hdN_im] at this)
  have hconn : IsConnected (dN ⁻¹' {(1 : ℂ)})ᶜ :=
    ((Set.countable_singleton (1 : ℂ)).preimage hdN_inj).isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])
  have himg : dN '' (dN ⁻¹' {(1 : ℂ)})ᶜ = {s : ℂ | 0 < s.re} \ {(1 : ℂ)} := by
    ext s; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [Set.mem_ofPred_eq, hdN_re]; exact Real.exp_pos _, hw⟩
    · rintro ⟨hs, hs1⟩
      have heq : dN ((Real.log s.re : ℂ) + (s.im : ℂ) * I) = s :=
        Complex.ext (by rw [hdN_re]; simp [Real.exp_log hs]) (by rw [hdN_im]; simp)
      exact ⟨_, by show dN _ ∉ ({(1 : ℂ)} : Set ℂ); rw [heq]; exact hs1, heq⟩
  rw [← himg]
  exact hconn.isPreconnected.image _ (by dsimp [dN]; fun_prop : Continuous dN).continuousOn

lemma measurable_ofReal_cpow (w : ℂ) : Measurable (fun x : ℝ => (x : ℂ) ^ w) :=
  Complex.measurable_ofReal.pow_const w

lemma riemannZeta_eq_abel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) -
      s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  let frac (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)
  have hfm : Measurable frac := measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor)
  have hfb : ∀ x, 0 ≤ frac x ∧ frac x ≤ 1 := fun x => ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  let J (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)
  let F (z : ℂ) : ℂ := z / (z - 1) - z * J z
  have hJi : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun x : ℝ => (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi 1) := fun z hz =>
    (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) one_pos).mono'
      ((Complex.measurable_ofReal.comp hfm).mul (measurable_ofReal_cpow _)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfb x).1, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simpa using mul_le_of_le_one_left (rpow_nonneg hx0.le _) (hfb x).2))
  have hJd : ∀ z₀ : ℂ, 0 < z₀.re → DifferentiableAt ℂ J z₀ := fun z₀ hz₀ => by
    let σ := z₀.re
    have hball : ∀ z ∈ ball z₀ (σ / 2), σ / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < σ / 2 := (abs_re_le_norm (z - z₀) |> fun h => by simpa using h : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.1 h1).1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun z x => (frac x : ℂ) * (x : ℂ) ^ (-z - 1))
      (F' := fun z x => (frac x : ℂ) * (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-z - 1)))
      (bound := fun x : ℝ => (4 / σ) * x ^ (-(σ / 4) - 1)) (ball_mem_nhds z₀ (by positivity : (0 : ℝ) < σ / 2))
      (Eventually.of_forall fun _ => ((Complex.measurable_ofReal.comp hfm).mul (measurable_ofReal_cpow _)).aestronglyMeasurable)
      (hJi z₀ hz₀)
      (((Complex.measurable_ofReal.comp hfm).mul ((Complex.measurable_log.comp Complex.measurable_ofReal).neg.mul (measurable_ofReal_cpow _))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z hz => by
        have hx1 : 1 < x := hx; have hx0 : 0 < x := by linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfb x).1,
          ← ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1.le),
          Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp only [sub_re, neg_re, one_re]
        have hlog : Real.log x ≤ (4 / σ) * x ^ (σ / 4) := by
          have h1 : (σ / 4) * Real.log x ≤ Real.exp ((σ / 4) * Real.log x) := (Real.add_one_le_exp _).trans' (by linarith)
          rw [mul_comm (σ / 4), ← rpow_def_of_pos hx0] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ hz₀]; linarith
        have hpow : x ^ (-z.re - 1) ≤ x ^ (-(σ / 2) - 1) := rpow_le_rpow_of_exponent_le hx1.le (by linarith [hball z hz])
        calc frac x * (Real.log x * x ^ (-z.re - 1))
            ≤ Real.log x * x ^ (-z.re - 1) := mul_le_of_le_one_left (mul_nonneg (Real.log_nonneg hx1.le) (rpow_nonneg hx0.le _)) (hfb x).2
          _ ≤ (4 / σ) * x ^ (σ / 4) * x ^ (-(σ / 2) - 1) := mul_le_mul hlog hpow (rpow_nonneg hx0.le _) (by positivity)
          _ = (4 / σ) * x ^ (-(σ / 4) - 1) := by rw [mul_assoc, ← rpow_add hx0]; congr 2; ring))
      ((integrableOn_Ioi_rpow_of_lt (a := -(σ / 4) - 1) (by linarith) one_pos).const_mul (4 / σ))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z _ => by
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          ((by simpa using (hasDerivAt_id z).neg.sub_const 1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) z).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx0.ne'))).const_mul (frac x : ℂ)))).2.differentiableAt
  have hFeq : ∀ z : ℂ, 1 < z.re → riemannZeta z = F z := fun z hz => by
    have hz0 : 0 < z.re := by linarith
    have hz_ne0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
    have hz_ne1 : z - 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have hc_cp : ∀ (a b : ℝ) (w : ℂ), 0 < a → a ≤ b → ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (uIcc a b) :=
      fun a b w ha hab x hx => by rw [uIcc_of_le hab] at hx; exact (Complex.continuousAt_ofReal_cpow_const x w (Or.inr (by linarith [hx.1]))).continuousWithinAt
    have hd_cp : ∀ (x : ℝ) (w : ℂ), 0 < x → HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x :=
      fun x w hx => by simpa using (Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := w) (Or.inl (by simp [hx]))).hasDerivAt.comp_ofReal
    have hstep : ∀ n : ℕ, 1 ≤ n → z * (∫ x in (n : ℝ)..((n : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) =
        (∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-z)) - ((n : ℂ) + 1) ^ (-z) := fun n hn => by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcg : ∫ x in (n : ℝ)..((n : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1) =
          ∫ x in (n : ℝ)..((n : ℝ) + 1), (((x - n : ℝ) : ℂ)) * (x : ℂ) ^ (-z - 1) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
        simp only [frac, Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩]; push_cast; rfl
      rw [hcg]
      have hd : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-z))
          ((x : ℂ) ^ (-z) - z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))) x := fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        have hm := (by simpa using (ofRealCLM.hasDerivAt (x := x)).sub_const (n : ℂ) : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) 1 x).mul
          (hd_cp x (-z) (by linarith [hx.1]))
        rwa [show (1 : ℂ) * (x : ℂ) ^ (-z) + ((x - n : ℝ) : ℂ) * (-z * (x : ℂ) ^ (-z - 1)) =
          (x : ℂ) ^ (-z) - z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) by ring] at hm
      have hc1 := hc_cp n (n + 1) (-z) hn0 (by linarith)
      have hc2 : ContinuousOn (fun x : ℝ => z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))) (uIcc (n : ℝ) ((n : ℝ) + 1)) :=
        continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul (hc_cp n (n + 1) (-z - 1) hn0 (by linarith)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.sub hc2).intervalIntegrable
      rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable, intervalIntegral.integral_const_mul] at hftc
      simp only [add_sub_cancel_left, ofReal_one, one_mul, sub_self, ofReal_zero, zero_mul, sub_zero, ofReal_add, ofReal_natCast] at hftc
      linear_combination -hftc
    have hpow : ∀ N : ℕ, ∫ x in (1 : ℝ)..((N : ℝ) + 1), (x : ℂ) ^ (-z) = (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) := fun N => by
      have hne : (1 - z) ≠ 0 := fun h => hz_ne1 (by linear_combination -h)
      have hd : ∀ x ∈ uIcc (1 : ℝ) ((N : ℝ) + 1), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - z) / (1 - z)) ((x : ℂ) ^ (-z)) x := fun x hx => by
        rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hx
        have h1 := (hd_cp x (1 - z) (by linarith [hx.1])).div_const (1 - z)
        rwa [mul_div_cancel_left₀ _ hne, show (1 - z) - 1 = -z by ring] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_cp 1 (N + 1) (-z) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).intervalIntegrable]
      simp only [ofReal_one, one_cpow, ofReal_add, ofReal_natCast]; field_simp [hne, hz_ne1]; ring
    have hsum_N : ∀ N : ℕ, z * (∫ x in (1 : ℝ)..((N : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) =
        (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) - (∑ k ∈ Finset.range N, ((k : ℂ) + 2) ^ (-z)) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        have hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun x : ℝ => (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) volume a b :=
          fun a b ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hJi z hz0).mono_set fun x hx => by simp only [mem_Ioi]; linarith [hx.1])
        rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
            (hi 1 ((N : ℝ) + 1) le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) N]))
            (hi ((N : ℝ) + 1) ((N : ℝ) + 1 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)),
          mul_add, ih, Finset.sum_range_succ]
        have hs := hstep (N + 1) (by omega); simp only [Nat.cast_add, Nat.cast_one] at hs
        rw [hs, ← hpow N, ← hpow (N + 1), Nat.cast_add, Nat.cast_one,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hc_cp 1 (N + 1) (-z) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).intervalIntegrable
            (hc_cp (N + 1) (N + 1 + 1) (-z) (by positivity) (by linarith)).intervalIntegrable,
          show ((N : ℂ) + 1 + 1) = (N : ℂ) + 2 by ring]; ring
    have hL : Tendsto (fun N : ℕ => z * ∫ x in (1 : ℝ)..((N : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) atTop (𝓝 (z * J z)) :=
      (intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) (hJi z hz0) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul z
    have hR1 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      rw [show (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - z)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - z.re) from funext fun N => by
        rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - z.re))).congr (fun _ => by rw [neg_neg]) |>.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hR2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℂ) + 2) ^ (-z)) atTop (𝓝 (riemannZeta z - 1)) := by
      have hhas : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ z) (riemannZeta z) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hz]
        exact (Summable.of_norm_bounded (summable_nat_rpow_inv.mpr hz) fun n => by
          rcases eq_or_ne n 0 with rfl | hn0
          · rw [Nat.cast_zero, zero_cpow hz_ne0, div_zero, norm_zero]; positivity
          · rw [norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div]).hasSum
      rw [show (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℂ) + 2) ^ (-z)) = fun N => (∑ n ∈ Finset.range (N + 2), 1 / (n : ℂ) ^ z) - 1 from funext fun N => by
        rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_cpow hz_ne0, div_zero, Nat.cast_one, one_cpow, div_one, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k _ => by rw [cpow_neg, one_div]; push_cast; ring_nf]
      exact (hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).sub_const 1
    have heq_lim := tendsto_nhds_unique (hL.congr hsum_N) (((tendsto_const_nhds.sub hR1).div_const (z - 1)).sub hR2)
    rw [show (1 - 0) / (z - 1) - (riemannZeta z - 1) = z / (z - 1) - riemannZeta z by field_simp [hz_ne1]; ring] at heq_lim
    dsimp only [F]; linear_combination heq_lim
  have hUo : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hζa : AnalyticOnNhd ℂ riemannZeta ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz => differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hz.2)
  have hFa : AnalyticOnNhd ℂ F ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz =>
    DifferentiableOn.analyticAt (fun w hw => (((differentiableAt_id (𝕜 := ℂ)).div ((differentiableAt_id (𝕜 := ℂ)).sub_const 1) (sub_ne_zero.mpr hw.2)).sub
      ((differentiableAt_id (𝕜 := ℂ)).mul (hJd w hw.1))).differentiableWithinAt) (hUo.mem_nhds hz)
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] F :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) hFeq
  exact (hζa.eqOn_of_preconnected_of_eventuallyEq hFa isPreconnected_rhp_sub_one ⟨by norm_num, by norm_num⟩ hev) ⟨hs, hs1⟩

lemma norm_riemannZeta_strip_le {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 4) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * (|s.im| + 4) := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at him; linarith
  rw [riemannZeta_eq_abel (by linarith) hs1]
  have hnorm_s : ‖s‖ ≤ |s.im| + 4 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
      _ ≤ 4 + |s.im| := by linarith [abs_le.mpr ⟨by linarith, hhi⟩]
      _ = |s.im| + 4 := by ring
  have hden : 1 ≤ ‖s - 1‖ := by
    calc (1 : ℝ) ≤ |s.im| := him
      _ = |(s - 1).im| := by simp
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  have hint_bd : ‖∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 := by
    have hfrac_m : Measurable (fun x : ℝ => ((x - ⌊x⌋ : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        (measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor))
    have hpt : ∀ x ∈ Ioi (1 : ℝ), ‖((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-(5 / 4 : ℝ)) := fun x hx => by
      have hx1 : 1 < x := hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x)),
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, one_re]
      calc (x - ⌊x⌋) * x ^ (-s.re - 1) ≤ 1 * x ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right (by linarith [Int.lt_floor_add_one x]) (rpow_nonneg (by linarith) _)
        _ ≤ x ^ (-(5 / 4 : ℝ)) := by rw [one_mul]; exact rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have hint_n : IntegrableOn (fun x : ℝ => ‖((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(5 / 4 : ℝ)) (by norm_num) one_pos).mono'
        (hfrac_m.mul (measurable_ofReal_cpow _)).norm.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt x hx))
    have hle := setIntegral_mono_on hint_n (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos) measurableSet_Ioi hpt
    have hval : ∫ x in Ioi (1 : ℝ), x ^ (-(5 / 4 : ℝ)) = 4 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
    exact (norm_integral_le_integral_norm _).trans (hle.trans hval.le)
  calc ‖s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ + ‖s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + 4 * ‖s‖ := by
        rw [norm_div, norm_mul]
        have h1 : ‖s‖ / ‖s - 1‖ ≤ ‖s‖ := div_le_self (norm_nonneg _) hden
        have h2 : ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 * ‖s‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hint_bd (norm_nonneg _)
        linarith
    _ ≤ 5 * (|s.im| + 4) := by linarith

lemma re_riemannZeta_two_ge (t : ℝ) : 1 / 4 ≤ (riemannZeta (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s]
  have hs_ne : s ≠ 0 := fun h => by have := congrArg re h; simp [s] at this
  rw [zeta_eq_tsum_one_div_nat_cpow hs_re]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := summable_nat_rpow_inv.mpr (by norm_num)
    refine Summable.of_norm_bounded h2 fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [Nat.cast_zero, zero_cpow hs_ne, div_zero, norm_zero]; positivity
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), one_div]; simp [s]
  have hsplit : ∑' n : ℕ, 1 / (n : ℂ) ^ s = 1 + ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s := by
    have h1 := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at h1
    rw [hsum.tsum_eq_zero_add, h1]; simp [zero_cpow hs_ne, add_assoc]
  have htail_le : ‖∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s‖ ≤ 3 / 4 := by
    have hst : Summable (fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹) :=
      ((summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        (fun a b (h : a + 2 = b + 2) => by omega)).congr fun k => by simp
    have htele : HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3))) (1 / 2) := by
      have h1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) =
          1 / 2 - 1 / ((N : ℝ) + 2) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]
          field_simp [show (N : ℝ) + 2 ≠ 0 by positivity, show (N : ℝ) + 1 + 2 ≠ 0 by positivity]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
      simp_rw [h1]
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have htail_real : ∑' k : ℕ, (((k : ℝ) + 2) ^ 2)⁻¹ ≤ 3 / 4 := by
      rw [hst.tsum_eq_zero_add]
      have hle : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹ ≤
          ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        refine (hst.comp_injective Nat.succ_injective).tsum_le_tsum (fun k => ?_) htele.summable
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [htele.tsum_eq] at hle; norm_num at hle ⊢; linarith
    have heq : (fun k : ℕ => ‖1 / ((k + 2 : ℕ) : ℂ) ^ s‖) = fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹ := by
      ext k; rw [norm_div, norm_one, norm_natCast_cpow_of_pos (by omega), one_div]; simp [s]
    calc ‖∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s‖
        ≤ ∑' k : ℕ, ‖1 / ((k + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm (by rw [heq]; exact hst)
      _ ≤ 3 / 4 := by rw [heq]; exact htail_real
  rw [hsplit]
  have hre := (abs_re_le_norm (∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s)).trans htail_le
  simp only [add_re, one_re]; linarith [(abs_le.mp hre).1]

lemma norm_logDeriv_riemannZeta_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  have hsum_L : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    have h32 : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_rpow.mpr (by norm_num)).mul_left 2
    refine h32.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog_le : Real.log n ≤ 2 * Real.sqrt n := by
      have h1 := Real.log_le_sub_one_of_pos (sqrt_pos.mpr hn_pos)
      rw [Real.log_sqrt hn_pos.le] at h1; linarith
    have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt n / (n : ℝ) ^ 2 := by
      rw [sqrt_eq_rpow, ← rpow_natCast (n : ℝ) 2, ← rpow_sub hn_pos]; congr 1; norm_num
    rw [hrpow, mul_div_assoc']
    exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans hlog_le) (sq_nonneg _)
  have hnn : 0 ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 :=
    tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg (n : ℝ))
  refine ⟨(∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) + 1, by linarith, fun t => ?_⟩
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (show 1 < ((2 : ℂ) + (t : ℂ) * I).re by simp)
  have heq : logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) =
      -∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
    rw [logDeriv_apply]
    rw [neg_div] at hL
    rw [← neg_neg (deriv riemannZeta _ / _), ← hL]
    congr 1; unfold LSeries
    refine tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn, LSeries.term]
  rw [heq, norm_neg]
  have hbd : ∀ n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
  have hle := (norm_tsum_le_tsum_norm (hsum_L.congr fun n => (hbd n).symm)).trans_eq (tsum_congr hbd)
  linarith

/- Section 3: Divisor Helpers and Backlund Argument-Change Bound -/

lemma divisor_eq_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor f U u = (analyticOrderNatAt f u : ℤ) := by
  rw [hf.meromorphicOn.divisor_apply hu, (hf u hu).meromorphicOrderAt_eq]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hnt u hu)
  unfold analyticOrderNatAt; rw [← hn]; simp

lemma divisor_ne_zero_iff_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) {u : ℂ} :
    MeromorphicOn.divisor f U u ≠ 0 ↔ u ∈ U ∧ f u = 0 := by
  by_cases hu : u ∈ U
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hnt u hu)
    have heq : analyticOrderNatAt f u = n := by unfold analyticOrderNatAt; rw [← hn]; simp
    rw [divisor_eq_of_analyticOnNhd hf hnt hu, Int.natCast_ne_zero, heq]
    have h0 : n = 0 ↔ f u ≠ 0 := by
      rw [← (hf u hu).analyticOrderAt_eq_zero, ← hn]
      exact ⟨fun h => by subst h; rfl, fun h => by exact_mod_cast h⟩
    rw [ne_eq, h0, not_not]; exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have h0 : MeromorphicOn.divisor f U u = 0 := by
      by_contra hne; exact hu ((MeromorphicOn.divisor f U).supportWithinDomain hne)
    simp [h0, hu]

lemma extract_zeros_on_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) (hfin : (MeromorphicOn.divisor f U).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, f z = (∏ ρ ∈ hfin.toFinset, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
    hf.meromorphicOn.extract_zeros_poles (fun ⟨u, hu⟩ => by
      rw [(hf u hu).meromorphicOrderAt_eq]; intro htop; exact hnt u hu (by simpa using htop)) hfin
  refine ⟨g₀, hg₀_an, fun z hz => hg₀_ne ⟨z, hz⟩, fun z hz => ?_⟩
  let S := hfin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ U ∧ f ρ = 0 := fun ρ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_ne_zero_iff_of_analyticOnNhd hf hnt]
  have hRHS_cont : ContinuousAt (fun w : ℂ => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt f ρ) * g₀ w) z :=
    (continuous_finsetProd S fun ρ _ => (continuous_id.sub continuous_const).pow _).continuousAt.mul
      (hg₀_an z hz).continuousAt
  have hev_nhds : ∀ᶠ w in 𝓝[≠] z, f w = (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt f ρ) * g₀ w := by
    have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg₀_eq) z hz
    filter_upwards [hmem, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hwU
    rcases hw with hw | hw
    · change f w = _ at hw
      rw [hw, Pi.smul_apply', smul_eq_mul]; congr 1
      have hmul_sub : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) ⊆ S := by
        intro u hu; rw [Function.mem_mulSupport] at hu; rw [Finset.mem_coe, hS_spec]
        by_contra hnot
        have h0 : MeromorphicOn.divisor f U u = 0 := by
          by_contra hne; exact hnot ((divisor_ne_zero_iff_of_analyticOnNhd hf hnt).mp hne)
        rw [h0, zpow_zero] at hu; exact hu rfl
      rw [finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply]
      refine Finset.prod_congr rfl fun ρ hρ => by simp [divisor_eq_of_analyticOnNhd hf hnt ((hS_spec ρ).mp hρ).1]
    · exact False.elim (hw hwU)
  exact tendsto_nhds_unique ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_nhds.mono fun _ h => h.symm))

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv]
  | @insert a t ha ih =>
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    have hdt : DifferentiableAt ℂ (fun w => ∏ i ∈ t, f i w) z :=
      DifferentiableAt.fun_finsetProd fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hnet : (∏ i ∈ t, f i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [heq, logDeriv_mul z (hne a (Finset.mem_insert_self a t)) hnet (hd a (Finset.mem_insert_self a t)) hdt,
      ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)) (fun i hi => hne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma backlund_interval_bound {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (Z : Finset ℝ) (hseg : ∀ u v, a ≤ u → u < v → v ≤ b → (∀ x ∈ Ioo u v, x ∉ Z) → |∫ x in u..v, h x| ≤ π) :
    |∫ x in a..b, h x| ≤ (((Z.filter (fun x => x ∈ Ioo a b)).card : ℝ) + 1) * π := by
  classical
  generalize hk : (Z.filter (fun x => x ∈ Ioo a b)).card = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_add, one_mul]
      rcases eq_or_lt_of_le hab with rfl | hab'
      · simp [pi_pos.le]
      · refine hseg a b le_rfl hab' le_rfl fun x hx hxZ => ?_
        have hpos : 0 < (Z.filter (fun x => x ∈ Ioo a b)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxZ, hx⟩⟩
        omega
    · let S := Z.filter (fun x => x ∈ Ioo a b)
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; omega)
      let c := S.min' hS_ne
      have hc_mem : c ∈ S := Finset.min'_mem S hS_ne
      have hc_Ioo : c ∈ Ioo a b := (Finset.mem_filter.mp hc_mem).2
      have h_ac : |∫ x in a..c, h x| ≤ π :=
        hseg a c le_rfl hc_Ioo.1 hc_Ioo.2.le fun x hx hxZ =>
          not_le.mpr hx.2 (Finset.min'_le S x (Finset.mem_filter.mpr ⟨hxZ, ⟨hx.1, hx.2.trans hc_Ioo.2⟩⟩))
      let S' := Z.filter (fun x => x ∈ Ioo c b)
      have hsub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          ⟨hc_Ioo.1.trans (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2⟩⟩,
        fun heq => by have := heq ▸ hc_mem; exact lt_irrefl c (Finset.mem_filter.mp this).2.1⟩
      have hcard_lt : S'.card < k := hk ▸ Finset.card_lt_card hsub
      have h_cb : |∫ x in c..b, h x| ≤ ((S'.card : ℝ) + 1) * π :=
        ih S'.card hcard_lt hc_Ioo.2.le (hc.mono fun x hx => ⟨hc_Ioo.1.le.trans hx.1, hx.2⟩)
          (fun u v hu huv hv => hseg u v (hc_Ioo.1.le.trans hu) huv hv) rfl
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono fun x hx => by rw [uIcc_of_le hc_Ioo.1.le] at hx; exact ⟨hx.1, hx.2.trans hc_Ioo.2.le⟩).intervalIntegrable (μ := volume))
        ((hc.mono fun x hx => by rw [uIcc_of_le hc_Ioo.2.le] at hx; exact ⟨hc_Ioo.1.le.trans hx.1, hx.2⟩).intervalIntegrable (μ := volume))
      rw [← h_add]
      have hcard_le : (S'.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hcard_lt
      calc |(∫ x in a..c, h x) + ∫ x in c..b, h x|
          ≤ |∫ x in a..c, h x| + |∫ x in c..b, h x| := abs_add_le _ _
        _ ≤ π + ((S'.card : ℝ) + 1) * π := add_le_add h_ac h_cb
        _ ≤ π + (k : ℝ) * π := by nlinarith [pi_pos]
        _ = ((k : ℝ) + 1) * π := by ring

lemma backlund_subinterval_le {T u v : ℝ} (hT : 3 ≤ T) (hu : 1 / 2 ≤ u) (huv : u < v) (hv : v ≤ 2)
    (hne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (hre_ne : ∀ x ∈ Ioo u v, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re ≠ 0) :
    |∫ x in u..v, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤ π := by
  let ζt (x : ℝ) : ℂ := riemannZeta ((x : ℂ) + (T : ℂ) * I)
  let φ (x : ℝ) : ℝ := (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
  have hne1 : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
  have hζc : Continuous ζt := hζ_an.continuousOn.comp_continuous (by fun_prop) hne1
  have hldc : ContinuousOn (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) (Icc (1 / 2) 2) :=
    (hζ_an.deriv.continuousOn.comp (by fun_prop) fun x _ => hne1 x).div hζc.continuousOn hne
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let sgn : ℝ := if 0 < (ζt m).re then 1 else -1
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  let g (x : ℝ) : ℂ := (sgn : ℂ) * ζt x
  have hgm : 0 < (g m).re := by
    dsimp only [g, sgn, ζt]; split_ifs with h0
    · simpa using h0
    · have := lt_of_le_of_ne (not_lt.mp h0) (hre_ne m hm); simp; linarith
  have hg_pos : ∀ x ∈ Ioo u v, 0 < (g x).re := fun x hx => by
    by_contra hle; push Not at hle
    have hsub : uIcc x m ⊆ Ioo u v := fun y hy => by
      rcases le_total x m with h | h
      · rw [uIcc_of_le h] at hy; exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt hm.2⟩
      · rw [uIcc_of_ge h] at hy; exact ⟨hm.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
    have hgc : Continuous (fun t => (g t).re) := continuous_re.comp (continuous_const.mul hζc)
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hgc.continuousOn (show (0 : ℝ) ∈ uIcc _ _ from by
      rw [uIcc_of_le (hle.trans hgm.le)]; exact ⟨hle, hgm.le⟩)
    have hne0 : (g y).re ≠ 0 := by dsimp only [g, sgn, ζt]; split_ifs <;> simp [hre_ne y (hsub hy)]
    exact hne0 hy0
  have hinner : ∀ δ : ℝ, 0 < δ → u + δ < v - δ → |∫ x in (u + δ)..(v - δ), φ x| ≤ π := fun δ hδ hlt => by
    have hftc : ∀ x ∈ uIcc (u + δ) (v - δ), HasDerivAt (fun t => Complex.log (g t))
        (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) x := fun x hx => by
      rw [uIcc_of_le hlt.le] at hx
      have h1 : HasDerivAt g ((sgn : ℂ) * deriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) x := by
        simpa using (((differentiableAt_riemannZeta (hne1 x)).hasDerivAt.comp (x : ℂ)
          ((hasDerivAt_id (x : ℂ)).add_const ((T : ℂ) * I))).comp_ofReal).const_mul (sgn : ℂ)
      have h2 := ((hasDerivAt_log (Or.inl (hg_pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      change HasDerivAt _ (((sgn : ℂ) * deriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) * (g x)⁻¹) x at h2
      rwa [show ((sgn : ℂ) * deriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) * (g x)⁻¹ =
        logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I) by dsimp only [g, ζt]; rw [logDeriv_apply]; field_simp [hsgn_ne]] at h2
    have hc : IntervalIntegrable (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) volume (u + δ) (v - δ) :=
      (hldc.mono fun x hx => by rw [uIcc_of_le hlt.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩).intervalIntegrable
    have hcomm := imCLM.intervalIntegral_comp_comm hc; simp only [imCLM_apply] at hcomm
    have him : ∫ x in (u + δ)..(v - δ), φ x = (g (v - δ)).arg - (g (u + δ)).arg := by
      dsimp only [φ]; rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hc]; simp [Complex.log_im]
    rw [him]
    linarith [abs_sub (g (v - δ)).arg (g (u + δ)).arg,
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_pos (v - δ) ⟨by linarith, by linarith⟩)),
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_pos (u + δ) ⟨by linarith, by linarith⟩))]
  have himc : ContinuousOn φ (Icc u v) := continuous_im.comp_continuousOn (hldc.mono fun x hx => ⟨hu.trans hx.1, hx.2.trans hv⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn himc
  let M' : ℝ := max M 0
  have hM' : ∀ x ∈ Icc u v, |φ x| ≤ M' := fun x hx => (hM x hx).trans (le_max_left M 0)
  have hseg : ∀ a b, u ≤ a → a ≤ b → b ≤ v → |∫ x in a..b, φ x| ≤ M' * (b - a) := fun a b ha hab hb => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M') (f := φ)
        fun x hx => by rw [uIoc_of_le hab] at hx; rw [Real.norm_eq_abs]; exact hM' x ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have hint : ∀ a b, u ≤ a → a ≤ b → b ≤ v → IntervalIntegrable φ volume a b := fun a b ha hab hb =>
    (himc.mono fun x hx => by rw [uIcc_of_le hab] at hx; exact ⟨ha.trans hx.1, hx.2.trans hb⟩).intervalIntegrable (μ := volume)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := min ((v - u) / 4) (ε / (4 * (M' + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hlt : u + δ < v - δ := by linarith [min_le_left ((v - u) / 4) (ε / (4 * (M' + 1)))]
  have hMδ : M' * δ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_right M 0)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [le_max_right M 0]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint u (v - δ) le_rfl (by linarith) (by linarith)) (hint (v - δ) v (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u (u + δ) le_rfl (by linarith) (by linarith)) (hint (u + δ) (v - δ) (by linarith) hlt.le (by linarith))]
  have hbl := hseg u (u + δ) le_rfl (by linarith) (by linarith); rw [add_sub_cancel_left] at hbl
  have hbr := hseg (v - δ) v (by linarith) (by linarith) le_rfl; rw [sub_sub_cancel] at hbr
  linarith [abs_add_le ((∫ x in u..(u + δ), φ x) + ∫ x in (u + δ)..(v - δ), φ x) (∫ x in (v - δ)..v, φ x),
    abs_add_le (∫ x in u..(u + δ), φ x) (∫ x in (u + δ)..(v - δ), φ x), hinner δ hδ hlt]

lemma backlund_horiz_bound :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ T : ℝ, 3 ≤ T →
      (∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
      |∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤ C_B * Real.log (T + 2) := by
  classical
  let L : ℝ := Real.log ((7 / 4 : ℝ) / (3 / 2))
  have hL : 0 < L := Real.log_pos (by norm_num)
  refine ⟨(4 / L + 1) * π, by positivity, fun T hT hne => ?_⟩
  let B : Set ℂ := closedBall (2 : ℂ) (7 / 4)
  let f : ℂ → ℂ := fun z => (riemannZeta (z + (T : ℂ) * I) + riemannZeta (z - (T : ℂ) * I)) / 2
  have hR : (0 : ℝ) < 7 / 4 := by norm_num
  have hne1 : ∀ z ∈ ball (2 : ℂ) (15 / 8), z + (T : ℂ) * I ≠ 1 ∧ z - (T : ℂ) * I ≠ 1 := fun z hz => by
    have him : |z.im| < 15 / 8 := by simpa [mem_ball, dist_eq_norm] using (abs_im_le_norm (z - 2)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
    exact ⟨fun h => by have := congrArg im h; simp at this; linarith [(abs_lt.mp him).1],
      fun h => by have := congrArg im h; simp at this; linarith [(abs_lt.mp him).2]⟩
  have hf15 : AnalyticOnNhd ℂ f (ball (2 : ℂ) (15 / 8)) :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (((differentiableAt_riemannZeta (hne1 z hz).1).comp z (differentiableAt_id.add_const _)).add
       ((differentiableAt_riemannZeta (hne1 z hz).2).comp z (differentiableAt_id.sub_const _))).div_const 2 |>.differentiableWithinAt) isOpen_ball
  have hf_an : AnalyticOnNhd ℂ f B := hf15.mono (closedBall_subset_ball (by norm_num))
  have hf_real : ∀ x : ℝ, 0 < x → f (x : ℂ) = ((riemannZeta ((x : ℂ) + (T : ℂ) * I)).re : ℂ) := fun x hx => by
    let s : ℂ := (x : ℂ) + (T : ℂ) * I
    have hconj : (x : ℂ) - (T : ℂ) * I = conj s := by apply Complex.ext <;> simp [s]
    have hs1 : s ≠ 1 := fun h => by have := congrArg im h; simp [s] at this; linarith
    have hcs1 : conj s ≠ 1 := fun h => hs1 (by simpa using congrArg conj h)
    have hΓc : Gammaℝ (conj s) = conj (Gammaℝ s) := by
      rw [Gammaℝ_def, Gammaℝ_def, map_mul, show conj s / 2 = conj (s / 2) by simp [map_ofNat], Gamma_conj,
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero), cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero),
        ← Complex.exp_conj, ← ofReal_log pi_pos.le]; congr 2; simp [map_ofNat]
    have hXc := Xi_conj s
    rw [Xi_eq_zeta (by simp [s, hx]) hcs1, Xi_eq_zeta (by simp [s, hx]) hs1, map_mul, map_mul, map_mul, map_sub, map_one, ← hΓc] at hXc
    have hζc : riemannZeta (conj s) = conj (riemannZeta s) := mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (fun h => by have := congrArg re h; simp [s] at this; linarith) (sub_ne_zero.mpr hcs1))
        (Gammaℝ_ne_zero_of_re_pos (by simp [s, hx]))) hXc
    dsimp only [f]; change (riemannZeta s + riemannZeta ((x : ℂ) - (T : ℂ) * I)) / 2 = _
    rw [hconj, hζc, add_conj]; simp [s]
  have hf2_ge : 1 / 4 ≤ ‖f 2‖ := by
    rw [show f 2 = ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) by simpa using hf_real 2 (by norm_num),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [re_riemannZeta_two_ge T])]
    exact re_riemannZeta_two_ge T
  have hf2_ne : f 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf_nt : ∀ u ∈ B, analyticOrderAt f u ≠ ⊤ := fun u hu htop =>
    hf2_ne (hf15.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (2 : ℂ) (15 / 8)).isPreconnected
      (closedBall_subset_ball (by norm_num) hu) (analyticOrderAt_eq_top.mp htop) (mem_ball_self (by norm_num)))
  let g : ℂ → ℂ := fun z => f z / f 2
  have hg_an : AnalyticOnNhd ℂ g B := hf_an.div analyticOnNhd_const fun _ _ => hf2_ne
  have hg_mero : MeromorphicOn g B := hg_an.meromorphicOn
  have hJ := (by rw [abs_of_pos hR]; exact hg_mero : MeromorphicOn g (closedBall (2 : ℂ) |(7 / 4 : ℝ)|)).circleAverage_log_norm (by norm_num : (7 / 4 : ℝ) ≠ 0)
  have hg2 : MeromorphicOn.divisor g B 2 = 0 := by
    rw [hg_mero.divisor_apply (mem_closedBall_self hR.le), (hg_an 2 (mem_closedBall_self hR.le)).meromorphicOrderAt_eq,
      (hg_an 2 (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.mpr (by simp [g, hf2_ne])]; rfl
  have hval0 : Real.log ‖meromorphicTrailingCoeffAt g 2‖ = 0 := by
    rw [(hg_an 2 (mem_closedBall_self hR.le)).meromorphicTrailingCoeffAt_of_ne_zero (by simp [g, hf2_ne])]; simp [g, hf2_ne]
  have hlog1 : 1 ≤ Real.log (T + 2) := by
    have := exp_one_lt_d9; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have havg_le : circleAverage (fun z => Real.log ‖g z‖) 2 (7 / 4) ≤ 4 * Real.log (T + 2) :=
    circleAverage_mono_on_of_le_circle
      ((show MeromorphicOn g (sphere (2 : ℂ) |(7 / 4 : ℝ)|) from fun z hz => hg_mero z (sphere_subset_closedBall (abs_of_pos hR ▸ hz))).circleIntegrable_log_norm)
      fun z hz => by
        by_cases hgz : g z = 0
        · rw [hgz, norm_zero, Real.log_zero]; linarith
        · have hd : ‖z - 2‖ ≤ 7 / 4 := by
            have := sphere_subset_closedBall (abs_of_pos hR ▸ hz); simpa [mem_closedBall, dist_eq_norm] using this
          have hre := abs_le.mp (show |z.re - 2| ≤ 7 / 4 by simpa using (abs_re_le_norm _).trans hd)
          have him := abs_le.mp (show |z.im| ≤ 7 / 4 by simpa using (abs_im_le_norm (z - 2)).trans hd)
          have hz1 : ‖riemannZeta (z + (T : ℂ) * I)‖ ≤ 5 * (T + 6) :=
            (norm_riemannZeta_strip_le (by simp; linarith) (by simp; linarith) (by simp; rw [abs_of_pos (by linarith)]; linarith)).trans
              (by simp; rw [abs_of_pos (by linarith)]; linarith)
          have hz2 : ‖riemannZeta (z - (T : ℂ) * I)‖ ≤ 5 * (T + 6) :=
            (norm_riemannZeta_strip_le (by simp; linarith) (by simp; linarith) (by simp; rw [abs_of_neg (by linarith)]; linarith)).trans
              (by simp; rw [abs_of_neg (by linarith)]; linarith)
          have hf_bd : ‖f z‖ ≤ 5 * (T + 6) := by
            dsimp only [f]; rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le (riemannZeta (z + (T : ℂ) * I)) (riemannZeta (z - (T : ℂ) * I))]
          have hg_bd : ‖g z‖ ≤ (T + 2) ^ 4 := by
            have h1 : ‖g z‖ ≤ 20 * (T + 6) := by dsimp only [g]; rw [norm_div]; exact (div_le_div₀ (by positivity) hf_bd (by norm_num) hf2_ge).trans_eq (by ring)
            have hsq : 25 ≤ (T + 2) ^ 2 := by nlinarith
            have h4 : 25 * (T + 2) ^ 2 ≤ (T + 2) ^ 4 := by nlinarith
            nlinarith
          exact (Real.log_le_log (norm_pos_iff.mpr hgz) hg_bd).trans_eq (by rw [Real.log_pow]; ring)
  have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor g B u = MeromorphicOn.divisor f B u := fun u => by
    by_cases hu : u ∈ B
    · rw [hg_mero.divisor_apply hu, hf_an.meromorphicOn.divisor_apply hu,
        show g = (fun _ : ℂ => (f 2)⁻¹) * f by ext z; simp [g, div_eq_inv_mul],
        meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hf_an u hu).meromorphicAt,
        analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hf2_ne)]; simp
    · rw [show MeromorphicOn.divisor g B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor g B).supportWithinDomain h),
        show MeromorphicOn.divisor f B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor f B).supportWithinDomain h)]
  let S74 := ((MeromorphicOn.divisor f B).finiteSupport (isCompact_closedBall _ _)).toFinset
  let S32 := S74.filter (fun u => u ∈ closedBall (2 : ℂ) (3 / 2))
  let w (u : ℂ) : ℝ := (MeromorphicOn.divisor g B u : ℝ) * Real.log ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹)
  have hS32_card : (S32.card : ℝ) ≤ (4 / L) * Real.log (T + 2) := by
    have hsup : Function.support w ⊆ S74 := fun u hu => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro h0; exact hu (by simp [w, hdiv_eq u, h0])
    rw [abs_of_pos hR, hg2, Int.cast_zero, zero_mul, hval0, add_zero, add_zero, finsum_eq_sum_of_support_subset _ hsup] at hJ
    have hinfo : ∀ u ∈ S74, u ∈ B ∧ 0 < ‖(2 : ℂ) - u‖ ∧ ‖(2 : ℂ) - u‖ ≤ 7 / 4 ∧ (1 : ℝ) ≤ (MeromorphicOn.divisor g B u : ℝ) := fun u hu => by
      have hd : MeromorphicOn.divisor f B u ≠ 0 := Function.mem_support.mp ((Set.Finite.mem_toFinset _).mp hu)
      have hm := (divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mp hd
      have hpos : 0 < ‖(2 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm fun h => hf2_ne (h ▸ hm.2)))
      have hle : ‖(2 : ℂ) - u‖ ≤ 7 / 4 := by rw [norm_sub_rev]; simpa [B, mem_closedBall, dist_eq_norm] using hm.1
      rw [hdiv_eq, divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1, Int.cast_natCast]
      rw [divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1] at hd
      exact ⟨hm.1, hpos, hle, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natCast_ne_zero.mp hd)⟩
    have hsum_ge : L * (S32.card : ℝ) ≤ ∑ u ∈ S74, w u := calc
      L * (S32.card : ℝ) = ∑ _u ∈ S32, L := by simp [mul_comm]
      _ ≤ ∑ u ∈ S32, w u := Finset.sum_le_sum fun u hu => by
          obtain ⟨hu74, hu32⟩ := Finset.mem_filter.mp hu; obtain ⟨_, hpos, _, h1⟩ := hinfo u hu74
          have hle : ‖(2 : ℂ) - u‖ ≤ 3 / 2 := by rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hu32
          have hlg : L ≤ Real.log ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹) := by
            rw [← div_eq_mul_inv]; exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR.le hpos hle)
          dsimp only [w]; nlinarith
      _ ≤ ∑ u ∈ S74, w u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => by
          obtain ⟨_, hpos, hle, h1⟩ := hinfo u hu
          exact mul_nonneg (by linarith) (Real.log_nonneg (by rw [← div_eq_mul_inv, one_le_div hpos]; exact hle))
    exact ((le_div_iff₀' hL).mpr (hsum_ge.trans (hJ.symm.le.trans havg_le))).trans_eq (by ring)
  let Z : Finset ℝ := S32.image Complex.re
  have hZ_card : (Z.card : ℝ) ≤ (4 / L) * Real.log (T + 2) :=
    (by exact_mod_cast Finset.card_image_le : (Z.card : ℝ) ≤ (S32.card : ℝ)).trans hS32_card
  have hζ_an' : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
  have hpt : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
  have hcont_im : ContinuousOn (fun x : ℝ => (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) (Icc (1 / 2) 2) :=
    continuous_im.comp_continuousOn ((hζ_an'.deriv.continuousOn.comp (by fun_prop) fun x _ => hpt x).div
      (hζ_an'.continuousOn.comp (by fun_prop) fun x _ => hpt x) hne)
  have hbd := backlund_interval_bound (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont_im Z fun u v hu huv hv hnoZ =>
    backlund_subinterval_le hT hu huv hv hne fun x hx hre0 => by
      have hx_mem : x ∈ Icc (1 / 2 : ℝ) 2 := ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
      have hx32 : (x : ℂ) ∈ closedBall (2 : ℂ) (3 / 2) := by
        rw [mem_closedBall, dist_eq_norm, show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx_mem.1, hx_mem.2]
      have hx74 : (x : ℂ) ∈ S74 := (Set.Finite.mem_toFinset _).mpr ((divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mpr
        ⟨closedBall_subset_closedBall (by norm_num) hx32, by rw [hf_real x (by linarith [hx_mem.1]), hre0, ofReal_zero]⟩)
      exact hnoZ x hx (Finset.mem_image.mpr ⟨(x : ℂ), Finset.mem_filter.mpr ⟨hx74, hx32⟩, by simp⟩)
  have hfil : ((Z.filter (fun x => x ∈ Ioo (1 / 2 : ℝ) 2)).card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_filter_le Z _
  nlinarith [pi_pos]

lemma exists_zero_free_height {a : ℝ} (ha : 0 < a) :
    ∃ T' ∈ Icc a (a + 1), (∀ z : ℂ, z.im = T' → Xi z ≠ 0) ∧ (∀ z : ℂ, z.im = -T' → Xi z ≠ 0) := by
  let B : Set ℝ := Complex.im '' nontrivialZeros riemannZeta 0 (a + 1)
  have hB_fin : B.Finite := (nontrivialZeros_finite 0 (a + 1)).image Complex.im
  obtain ⟨T', hT'_Ioo, hT'_nB⟩ := ((Ioo_infinite (by linarith : a < a + 1)).sdiff hB_fin).nonempty
  refine ⟨T', ⟨hT'_Ioo.1.le, hT'_Ioo.2.le⟩, fun z hz hXi => ?_, fun z hz hXi => ?_⟩
  · have h0 := (Xi_eq_zero_iff z).mp hXi
    exact hT'_nB ⟨z, ⟨h0.2.2, h0.1, h0.2.1, by linarith [hT'_Ioo.1], by linarith [hT'_Ioo.2]⟩, hz⟩
  · have hconj : Xi (conj z) = 0 := by rw [Xi_conj, hXi, map_zero]
    have h0 := (Xi_eq_zero_iff (conj z)).mp hconj
    exact hT'_nB ⟨conj z, ⟨h0.2.2, h0.1, h0.2.1, by simp; linarith [hT'_Ioo.1], by simp; linarith [hT'_Ioo.2]⟩, by simp [hz]⟩

/- Section 4: Digamma O(1) Asymptotic and Gammaℝ Integral -/

lemma digamma_weierstrass {w : ℂ} (hw : 0 < w.re) :
    digamma w = -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hGne : ∀ z ∈ U, Complex.Gamma z ≠ 0 := fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGa : AnalyticOnNhd ℂ Complex.Gamma U := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hUo
  have hWa : AnalyticOnNhd ℂ W U := DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => by
    have hz₀' : 0 < z₀.re := hz₀
    let B : Set ℂ := ball z₀ (z₀.re / 2)
    have hBre : ∀ z ∈ B, z₀.re / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < z₀.re / 2 := (by simpa [sub_re] using abs_re_le_norm (z - z₀) : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [B, mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp h1).1]
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast, sq, mul_inv,
        ← mul_assoc, mul_comm (max 1 (2 / z₀.re)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 / z₀.re)) (by positivity : (0 : ℝ) ≤ z₀.re / 2)
        rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [hz₀'.ne']] at this
      have hlow : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by nlinarith [le_max_left (1 : ℝ) (2 / z₀.re), Nat.cast_nonneg (α := ℝ) n]
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at this; rw [mul_assoc, mul_left_comm]; exact this
    have hdt : DifferentiableOn ℂ (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B :=
      differentiableOn_tsum_of_summable_norm (hu := hsum_inv.mul_left (‖z₀‖ + z₀.re / 2 + 1))
        (fun n => (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => by
          have := hBre z hz; have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]))
        isOpen_ball fun n z hz => by
          have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, mem_ball, dist_eq_norm] using hz
          have hz_re := hBre z hz
          have hzn : z + (n : ℂ) ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [show 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) by field_simp [hn1, hzn]; ring, norm_div, norm_mul,
            show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
            div_eq_mul_inv, mul_inv]
          have hnum : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by have := norm_sub_norm_le z z₀; have := norm_sub_le z 1; simp at this; linarith
          have hd2 : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by have := re_le_norm (z + (n : ℂ)); simp at this; linarith
          exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity)) (by positivity) (by positivity)
    exact ((differentiableAt_const _).add (hdt.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith))))).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → digamma (x : ℂ) = W (x : ℂ) := fun x hx0 hx1 => by
    let f : ℝ → ℝ := Real.log ∘ Real.Gamma
    have hfd : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).log (Gamma_pos_of_pos hy).ne'
    have hfm : MonotoneOn (deriv f) (Ioi 0) := convexOn_log_Gamma.monotoneOn_deriv fun y hy => hfd y hy
    have hfr : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hev : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + Real.log t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, Function.comp_apply, Gamma_add_one ht.ne', Real.log_mul ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hev.deriv_eq, deriv_fun_add (hfd y hy) (differentiableAt_log hy.ne'), Real.deriv_log, one_div]
    have hft : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ), deriv f (y + N) = deriv f y + ∑ n ∈ Finset.range N, 1 / (y + n) := fun y hy N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Nat.cast_succ, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring, hfr (y + N) (by positivity), ih, Finset.sum_range_succ]; ring
    have hf1 : deriv f 1 = -eulerMascheroniConstant := by
      have hG1 : DifferentiableAt ℝ Real.Gamma 1 := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd : deriv f 1 = deriv Real.Gamma 1 / Real.Gamma 1 := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos zero_lt_one).ne').comp 1 hG1.hasDerivAt).deriv
      rw [hd, Real.Gamma_one, div_one]; linarith [eulerMascheroniConstant_eq_neg_deriv]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
        (-deriv f x - eulerMascheroniConstant) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      rw [Finset.sum_sub_distrib, show ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) =
        ∑ n ∈ Finset.range N, (1 / (1 + (n : ℝ))) from Finset.sum_congr rfl fun _ _ => by ring_nf]
      linarith [hft x hx0 N, hft 1 zero_lt_one N]
    have herr : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hle1 := hfm (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
        have hle2 := hfm hNp (show 0 < x + N by positivity) (by linarith)
        have hgap : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by rw [add_comm (1 : ℝ) N, hfr N hNp, one_div]; ring
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hhas : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1)) (-deriv f x - eulerMascheroniConstant) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by linarith [one_div_le_one_div_of_le (show 0 < x + n by positivity) (by linarith : x + n ≤ (n : ℝ) + 1)]]
      have hlim := (tendsto_const_nhds (x := -deriv f x - eulerMascheroniConstant)).add herr
      rw [add_zero] at hlim; exact hlim.congr fun N => (hpart N).symm
    have htr : deriv f x = -eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hn := hhas.neg.tsum_eq
      rw [show (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) = fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) from funext fun _ => by ring] at hn
      linarith
    have hdr : digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hcG : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma (x : ℂ) fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrG : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hde : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
        have h1 := hcG.hasDerivAt.comp_ofReal; rw [show (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) from funext Gamma_ofReal] at h1
        exact h1.unique hrG.hasDerivAt.ofReal_comp
      have hdf : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos hx0).ne').comp x hrG.hasDerivAt).deriv
      rw [digamma_def, logDeriv_apply, hde, Gamma_ofReal, hdf, ofReal_div]
    rw [hdr, htr]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((hGa.deriv.div hGa hGne).eqOn_of_preconnected_of_frequently_eq hWa (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, dist_eq_norm, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := congrArg re h0; simp at this; linarith⟩,
      hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw

lemma harmonic_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - Real.log N| ≤ 1 := by
  have hlo : ∀ k : ℕ, Real.log ((k : ℝ) + 1) ≤ ∑ n ∈ Finset.range k, (1 : ℝ) / ((n : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity), show ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) by field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  have hhi : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 + Real.log ((k : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity), show ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) - 1 = -(1 / ((k : ℝ) + 1 + 1)) by field_simp [show ((k : ℝ) + 1 + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 := hlo (m + 1); have h2 := hhi m
  have h3 : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
  rw [Nat.cast_add, Nat.cast_one] at h1 h3 ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma norm_digamma_sub_log_le :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ w : ℂ, 0 < w.re → 1 ≤ ‖w‖ →
      ‖digamma w - (Real.log ‖w‖ : ℂ)‖ ≤ C_ψ := by
  refine ⟨|eulerMascheroniConstant| + 6, by positivity, fun w hw hwn => ?_⟩
  let N : ℕ := Nat.ceil ‖w‖
  have hN_ge : ‖w‖ ≤ (N : ℝ) := Nat.le_ceil ‖w‖
  have hN_pos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hN_lt : (N : ℝ) < ‖w‖ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  let a : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) - 1 / (w + n)
  have htele : HasSum (fun k : ℕ => 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by linarith [one_div_le_one_div_of_le (show 0 < (k : ℝ) + N by positivity) (by linarith : (k : ℝ) + N ≤ (k : ℝ) + N + 1)]]
    have hps : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) = 1 / (N : ℝ) - 1 / ((M : ℝ) + N) := fun M => by
      induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hps, one_div]
    simpa using tendsto_const_nhds.sub (show Tendsto (fun M : ℕ => ((M : ℝ) + N)⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htail_bd : ∀ k : ℕ, ‖a (k + N)‖ ≤ (‖w‖ + 1) * (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) := fun k => by
    have hn1 : ((k + N : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + N)
    have hwn' : w + ((k + N : ℕ) : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) (k + N)]
    rw [show a (k + N) = (w - 1) / ((((k + N : ℕ) : ℂ) + 1) * (w + ((k + N : ℕ) : ℂ))) by dsimp [a]; field_simp [hn1, hwn']; ring,
      norm_div, norm_mul,
      show 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1) = 1 / (((k : ℝ) + N + 1) * ((k : ℝ) + N)) by
        field_simp [show (k : ℝ) + N ≠ 0 by positivity, show (k : ℝ) + N + 1 ≠ 0 by positivity]; ring, mul_one_div]
    have hd1 : ‖((k + N : ℕ) : ℂ) + 1‖ = (k : ℝ) + N + 1 := by
      rw [show ((k + N : ℕ) : ℂ) + 1 = ((((k : ℝ) + N + 1 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd2 : (k : ℝ) + N ≤ ‖w + ((k + N : ℕ) : ℂ)‖ := by have := re_le_norm (w + ((k + N : ℕ) : ℂ)); rw [Nat.cast_add]; simp at this; linarith
    exact div_le_div₀ (by positivity) (by simpa using norm_sub_le w 1) (by positivity) (by rw [hd1]; exact mul_le_mul_of_nonneg_left hd2 (by positivity))
  have hsn : Summable (fun k : ℕ => ‖a (k + N)‖) := (htele.summable.mul_left (‖w‖ + 1)).of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd
  have hsum_a : Summable a := (summable_nat_add_iff N).mp hsn.of_norm
  have htail : ‖∑' k : ℕ, a (k + N)‖ ≤ 2 := by
    refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum htail_bd (htele.summable.mul_left (‖w‖ + 1))).trans ?_)
    rw [tsum_mul_left, htele.tsum_eq, mul_one_div, div_le_iff₀ hN_posR]; linarith
  let wS : ℂ := ∑ n ∈ Finset.range N, (1 : ℂ) / (w + (n : ℂ))
  let hS : ℂ := (∑ n ∈ Finset.range N, (1 : ℂ) / ((n : ℂ) + 1)) - (Real.log ‖w‖ : ℂ)
  have hwS : ‖wS‖ ≤ 2 := (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ => (1 : ℝ) / ‖w‖) fun n _ => by
    rw [norm_div, norm_one]
    have hnorm : ‖w‖ ≤ ‖w + (n : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def]; refine sqrt_le_sqrt ?_
      simp only [normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by linarith) hnorm).trans (by simp [div_eq_mul_inv]; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
  have hhS : ‖hS‖ ≤ 2 := by
    rw [show hS = (((∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - Real.log ‖w‖ : ℝ) : ℂ) by dsimp [hS]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hld : |Real.log (N : ℝ) - Real.log ‖w‖| ≤ 1 := by
      rw [← Real.log_div hN_posR.ne' (by linarith), abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hN_ge))]
      exact (Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith : (N : ℝ) ≤ 2 * ‖w‖))).trans
        ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have htr := abs_add_le ((∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - Real.log N) (Real.log N - Real.log ‖w‖)
    rw [sub_add_sub_cancel] at htr; linarith [harmonic_sub_log_le hN_pos]
  rw [digamma_weierstrass hw, ← hsum_a.sum_add_tsum_nat_add N,
    show -(eulerMascheroniConstant : ℂ) + ((∑ n ∈ Finset.range N, a n) + ∑' k : ℕ, a (k + N)) - (Real.log ‖w‖ : ℂ) =
      (-(eulerMascheroniConstant : ℂ) + hS) + (-wS) + ∑' k : ℕ, a (k + N) by simp only [a, hS, wS, Finset.sum_sub_distrib]; ring]
  have h1 := norm_add_le ((-(eulerMascheroniConstant : ℂ) + hS) + (-wS)) (∑' k : ℕ, a (k + N))
  have h2 := norm_add_le (-(eulerMascheroniConstant : ℂ) + hS) (-wS)
  have h3 := norm_add_le (-(eulerMascheroniConstant : ℂ)) hS
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h3; rw [norm_neg] at h2; linarith

lemma logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (s / 2)) := by
  have h1_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)]; exact Complex.exp_ne_zero _
  have h2_ne : Complex.Gamma (s / 2) ≠ 0 := Gamma_ne_zero fun m h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * (Real.log π : ℂ) * (-1 / 2)) s := by
    have hcp := (by simpa using (hasDerivAt_id s).neg.div_const 2 : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s).const_cpow
      (c := (π : ℂ)) (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    rwa [← ofReal_log pi_pos.le] at hcp
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) fun m h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt.comp s
      (by simpa using (hasDerivAt_id s).div_const 2)
  rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def,
    logDeriv_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt, logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv, digamma_def, logDeriv_apply]
  field_simp [h1_ne, h2_ne]

lemma norm_logDeriv_Gammaℝ_sub_le :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ s : ℂ, 0 < s.re → 2 ≤ ‖s‖ →
      ‖logDeriv Gammaℝ s - (1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ)‖ ≤ C_G := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := norm_digamma_sub_log_le
  refine ⟨(C_ψ + |Real.log π|) / 2, by positivity, fun s hs hsn => ?_⟩
  rw [logDeriv_Gammaℝ_eq hs,
    show (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (s / 2)) - (1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ) =
      (1 / 2 : ℂ) * (-(Real.log π : ℂ) + (digamma (s / 2) - (Real.log ‖s / 2‖ : ℂ))) by rw [norm_div, Complex.norm_ofNat]; ring,
    norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have h1 := hψ (s / 2) (by simp; linarith) (by rw [norm_div, Complex.norm_ofNat]; linarith)
  have h2 := norm_add_le (-(Real.log π : ℂ)) (digamma (s / 2) - (Real.log ‖s / 2‖ : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2; linarith

lemma norm_logDeriv_Gammaℝ_top_le :
    ∃ C_Gt : ℝ, 0 < C_Gt ∧ ∀ T : ℝ, 5 ≤ T → ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      ‖logDeriv Gammaℝ ((x : ℂ) + (T : ℂ) * I)‖ ≤ C_Gt * Real.log (T + 2) := by
  obtain ⟨C_G, hC_G, hG⟩ := norm_logDeriv_Gammaℝ_sub_le
  refine ⟨C_G + 1, by positivity, fun T hT x hx => ?_⟩
  let s : ℂ := (x : ℂ) + (T : ℂ) * I
  have hsn : 2 ≤ ‖s‖ := by have := abs_im_le_norm s; simp [s] at this; rw [abs_of_pos (by linarith)] at this; linarith
  have hsub := hG s (by simp [s]; linarith [hx.1]) hsn
  have hle : ‖s‖ / 2 ≤ T + 2 := by
    have := norm_le_abs_re_add_abs_im s; simp [s] at this
    rw [abs_of_pos (by linarith [hx.1]), abs_of_pos (by linarith)] at this; linarith [hx.2]
  have hlog_nn : 0 ≤ Real.log (‖s‖ / 2) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (‖s‖ / 2) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) hle
  have h1 : 1 ≤ Real.log (T + 2) := by have := exp_one_lt_d9; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have htri := norm_add_le (logDeriv Gammaℝ s - (1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ)) ((1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ))
  rw [sub_add_cancel, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at htri
  nlinarith

lemma continuous_logDeriv_Gammaℝ_vert :
    Continuous (fun y : ℝ => logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)) := by
  have hGa : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)
  have hdc : ContinuousOn digamma {z : ℂ | 0 < z.re} := (hGa.deriv.div hGa fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousOn
  rw [show (fun y : ℝ => logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)) =
    fun y : ℝ => (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (((2 : ℂ) + (y : ℂ) * I) / 2)) from funext fun _ => logDeriv_Gammaℝ_eq (by simp)]
  exact continuous_const.mul (continuous_const.add (hdc.comp_continuous (by fun_prop) fun _ => by simp))

lemma integral_re_logDeriv_Gammaℝ :
    ∃ C_Gi : ℝ, 0 < C_Gi ∧ ∀ T : ℝ, 2 ≤ T →
      |(∫ y in (0 : ℝ)..T, (logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)).re) - (1 / 2) * T * Real.log T| ≤ C_Gi * T := by
  obtain ⟨C_G, hC_G, hG⟩ := norm_logDeriv_Gammaℝ_sub_le
  refine ⟨C_G + 3, by positivity, fun T hT => ?_⟩
  let z (y : ℝ) : ℂ := (2 : ℂ) + (y : ℂ) * I
  let g (y : ℝ) : ℝ := (logDeriv Gammaℝ (z y)).re
  have hg_cont : Continuous g := continuous_re.comp continuous_logDeriv_Gammaℝ_vert
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 1) (hg_cont.intervalIntegrable (μ := volume) 1 T)
  have hge2 : ∀ y : ℝ, 2 ≤ ‖z y‖ := fun y => by simpa [z] using re_le_norm (z y)
  have hgG : ∀ y : ℝ, |g y - 1 / 2 * Real.log (‖z y‖ / 2)| ≤ C_G := fun y => by
    have h1 := (abs_re_le_norm _).trans (hG (z y) (by simp [z]) (hge2 y))
    simp only [sub_re, mul_re, one_div, ofReal_re, ofReal_im, mul_zero, sub_zero] at h1
    rwa [show ((2 : ℂ)⁻¹).re = 1 / 2 by simp] at h1
  have h01 : |∫ y in (0 : ℝ)..1, g y| ≤ C_G + 1 := (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
    (intervalIntegral.integral_mono_on (g := fun _ => C_G + 1) (by norm_num) (hg_cont.abs.intervalIntegrable 0 1) intervalIntegrable_const fun y hy => by
      have hn : ‖z y‖ / 2 ≤ 2 := by have := norm_le_abs_re_add_abs_im (z y); simp [z] at this; rw [abs_of_nonneg hy.1] at this; linarith [hy.2]
      have hl : |Real.log (‖z y‖ / 2)| ≤ 1 := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith [hge2 y]))]
        exact (Real.log_le_log (by linarith [hge2 y]) hn).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      have hsub := abs_sub_abs_le_abs_sub (g y) (1 / 2 * Real.log (‖z y‖ / 2))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsub; linarith [hgG y]).trans_eq (by simp)
  have hci : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.log y) volume 1 T :=
    (continuousOn_const.mul (continuousOn_log.mono fun y hy => by rw [uIcc_of_le (by linarith)] at hy; exact ne_of_gt (by linarith [hy.1]))).intervalIntegrable
  have hlog_int : ∫ y in (1 : ℝ)..T, (1 / 2 : ℝ) * Real.log y = (1 / 2) * (T * Real.log T - T + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (1 / 2 : ℝ) * (x * Real.log x - x)) (fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy; have hy0 : y ≠ 0 := by linarith [hy.1]
      simpa [mul_inv_cancel₀ hy0] using (((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0)).sub (hasDerivAt_id y)).const_mul (1 / 2 : ℝ)) hci]
    simp; ring
  have h1T : |(∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * Real.log T - T + 1)| ≤ (C_G + 1) * (T - 1) := by
    rw [← hlog_int, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable 1 T) hci]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans <|
      (intervalIntegral.integral_mono_on (g := fun _ => C_G + 1) (by linarith) ((hg_cont.intervalIntegrable 1 T).sub hci).abs intervalIntegrable_const fun y hy => ?_).trans_eq (by simp; ring)
    have hlo : y / 2 ≤ ‖z y‖ / 2 := by have := abs_im_le_norm (z y); simp [z] at this; rw [abs_of_pos (by linarith [hy.1])] at this; linarith
    have hhi : ‖z y‖ / 2 ≤ 2 * y := by have := norm_le_abs_re_add_abs_im (z y); simp [z] at this; rw [abs_of_pos (by linarith [hy.1])] at this; linarith [hy.1]
    have hld : |Real.log (‖z y‖ / 2) - Real.log y| ≤ 1 := by
      rw [← Real.log_div (by linarith [hge2 y]) (by linarith [hy.1]), abs_le]
      have hd1 : 1 / 2 ≤ (‖z y‖ / 2) / y := (le_div_iff₀ (by linarith [hy.1])).mpr (by linarith)
      have hd2 : (‖z y‖ / 2) / y ≤ 2 := (div_le_iff₀ (by linarith [hy.1])).mpr (by linarith)
      have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      refine ⟨?_, (Real.log_le_log (by linarith) hd2).trans hl2⟩
      have : -Real.log 2 = Real.log (1 / 2) := by rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      linarith [Real.log_le_log (by norm_num) hd1]
    have htr := abs_add_le (g y - 1 / 2 * Real.log (‖z y‖ / 2)) (1 / 2 * (Real.log (‖z y‖ / 2) - Real.log y))
    rw [show (g y - 1 / 2 * Real.log (‖z y‖ / 2)) + 1 / 2 * (Real.log (‖z y‖ / 2) - Real.log y) = g y - 1 / 2 * Real.log y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htr
    linarith [hgG y]
  rw [show (∫ y in (0 : ℝ)..T, g y) - (1 / 2) * T * Real.log T =
    (∫ y in (0 : ℝ)..1, g y) + ((∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * Real.log T - T + 1)) + (1 / 2 - T / 2) by rw [← hsplit]; ring]
  have ha1 := abs_add_le ((∫ y in (0 : ℝ)..1, g y) + ((∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * Real.log T - T + 1))) (1 / 2 - T / 2)
  have ha2 := abs_add_le (∫ y in (0 : ℝ)..1, g y) ((∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * Real.log T - T + 1))
  have ha3 : |1 / 2 - T / 2| = T / 2 - 1 / 2 := by rw [abs_of_nonpos (by linarith)]; ring
  nlinarith

/- Section 5: Rectangle Contour Integral, Argument Principle for Xi, and RvM O(T) -/

def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I))) +
    I * ((∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) - (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I)))

def rectEdge (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z | (z.re ∈ uIcc x₁ x₂ ∧ (z.im = y₁ ∨ z.im = y₂)) ∨ ((z.re = x₁ ∨ z.re = x₂) ∧ z.im ∈ uIcc y₁ y₂)}

lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (by simpa using hf)
  simp only [smul_eq_mul, add_re, ofReal_re, mul_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero, add_im, zero_add] at h
  unfold rectInt; linear_combination h

lemma rectInt_congr {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : EqOn f g (rectEdge x₁ x₂ y₁ y₂)) : rectInt f x₁ x₂ y₁ y₂ = rectInt g x₁ x₂ y₁ y₂ := by
  unfold rectInt
  have hb : ∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y₁ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => h (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have ht : ∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y₂ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => h (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hr : ∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x₂ : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => h (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  have hl : ∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x₁ : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => h (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
  rw [hb, ht, hr, hl]

lemma rectInt_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ContinuousOn f (rectEdge x₁ x₂ y₁ y₂)) (hg : ContinuousOn g (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun s => f s + g s) x₁ x₂ y₁ y₂ = rectInt f x₁ x₂ y₁ y₂ + rectInt g x₁ x₂ y₁ y₂ := by
  have h1 : ∀ y, (y = y₁ ∨ y = y₂) → IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hf.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h2 : ∀ y, (y = y₁ ∨ y = y₂) → IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hg.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h3 : ∀ x, (x = x₁ ∨ x = x₂) → IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hf.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h4 : ∀ x, (x = x₁ ∨ x = x₂) → IntervalIntegrable (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hg.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  unfold rectInt
  rw [intervalIntegral.integral_add (h1 y₁ (Or.inl rfl)) (h2 y₁ (Or.inl rfl)),
    intervalIntegral.integral_add (h1 y₂ (Or.inr rfl)) (h2 y₂ (Or.inr rfl)),
    intervalIntegral.integral_add (h3 x₂ (Or.inr rfl)) (h4 x₂ (Or.inr rfl)),
    intervalIntegral.integral_add (h3 x₁ (Or.inl rfl)) (h4 x₁ (Or.inl rfl))]; ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectInt (fun s => c * f s) x₁ x₂ y₁ y₂ = c * rectInt f x₁ x₂ y₁ y₂ := by
  unfold rectInt; simp only [intervalIntegral.integral_const_mul]; ring

lemma rectInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rectInt (f i) x₁ x₂ y₁ y₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectInt]
  | @insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    have hct : ContinuousOn (fun z => ∑ i ∈ t, f i z) (rectEdge x₁ x₂ y₁ y₂) :=
      continuousOn_finsetSum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [heq, rectInt_add (hf a (Finset.mem_insert_self a t)) hct,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma log_sub_log_rot {w : ℂ} (hre : 0 < w.re) (him : w.im < 0) :
    Complex.log (w * I) - Complex.log w = (π / 2 : ℂ) * I := by
  rw [Complex.log, Complex.log]
  have hnorm : ‖w * I‖ = ‖w‖ := by rw [norm_mul, norm_I, mul_one]
  have harg_lt0 : w.arg < 0 := arg_neg_iff.mpr him
  have harg_gt : -(π / 2) < w.arg := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1
  have harg_mul : (w * I).arg = w.arg + π / 2 := by
    have hw_ne : w ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hprod : w * I = (‖w * I‖ : ℂ) * cexp (((w.arg + π / 2 : ℝ) : ℂ) * I) := by
      rw [hnorm, show (((w.arg + π / 2 : ℝ) : ℂ) * I) = (w.arg : ℂ) * I + (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, norm_mul_exp_arg_mul_I]
    have h2 := arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hw_ne I_ne_zero))
      (show w.arg + π / 2 ∈ Ioc (-π) π from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    rw [← Complex.exp_mul_I, ← hprod] at h2; exact h2
  rw [hnorm, harg_mul]; push_cast; ring

lemma rectInt_inv_sub {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => (s - a)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  have hftc : ∀ (c d z₀ : ℂ) (t₁ t₂ : ℝ), (∀ t ∈ uIcc t₁ t₂, 0 < (c * (z₀ + d * (t : ℂ) - a)).re) →
      d * ∫ t in t₁..t₂, (z₀ + d * (t : ℂ) - a)⁻¹ =
        Complex.log (c * (z₀ + d * (t₂ : ℂ) - a)) - Complex.log (c * (z₀ + d * (t₁ : ℂ) - a)) := fun c d z₀ t₁ t₂ hpos => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Complex.log (c * (z₀ + d * (t : ℂ) - a))) (fun t ht => ?_)
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht h0 => by
        have := hpos t ht; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this)).intervalIntegrable
    have h1 : HasDerivAt (fun s : ℝ => c * (z₀ + d * (s : ℂ) - a)) (c * d) t := by
      simpa using ((((ofRealCLM.hasDerivAt (x := t)).const_mul d).const_add z₀).sub_const a).const_mul c
    have h2 := ((hasDerivAt_log (Or.inl (hpos t ht))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    change HasDerivAt _ ((c * d) * (c * (z₀ + d * (t : ℂ) - a))⁻¹) t at h2
    have hc0 : c ≠ 0 := fun h0 => by have := hpos t ht; simp [h0] at this
    rwa [mul_inv, mul_comm c d, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0, one_mul] at h2
  have hx : ∀ (c : ℂ) (y : ℝ), (∀ x ∈ uIcc x₁ x₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ = Complex.log (c * ((x₂ : ℂ) + (y : ℂ) * I - a)) - Complex.log (c * ((x₁ : ℂ) + (y : ℂ) * I - a)) :=
    fun c y h => by simpa [add_comm] using hftc c 1 ((y : ℂ) * I) x₁ x₂ (by simpa [add_comm] using h)
  have hy : ∀ (c : ℂ) (x : ℝ), (∀ y ∈ uIcc y₁ y₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      I * ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ = Complex.log (c * ((x : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (c * ((x : ℂ) + (y₁ : ℂ) * I - a)) :=
    fun c x h => by simpa [mul_comm I] using hftc c I (x : ℂ) y₁ y₂ (by simpa [mul_comm I] using h)
  unfold rectInt
  rw [mul_sub, hx I y₁ (fun _ _ => by simp; linarith), hx (-I) y₂ (fun _ _ => by simp; linarith),
    hy 1 x₂ (fun _ _ => by simp; linarith), hy (-1) x₁ (fun _ _ => by simp; linarith)]
  have h1 := log_sub_log_rot (w := -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h2 := log_sub_log_rot (w := -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h3 := log_sub_log_rot (w := I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h4 := log_sub_log_rot (w := 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  rw [show -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) * I = 1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) by ring_nf; simp [I_sq]; ring] at h1
  rw [show -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) * I = -I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) by ring] at h2
  rw [show I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) * I = -1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) by ring_nf; simp [I_sq]; ring] at h3
  rw [show 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) * I = I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) by ring] at h4
  linear_combination h1 + h2 + h3 + h4

lemma logDeriv_Xi_one_sub (s : ℂ) : logDeriv Xi (1 - s) = -logDeriv Xi s := by
  have h1 : HasDerivAt (Xi ∘ fun z => 1 - z) (-deriv Xi (1 - s)) s := by
    simpa using (differentiable_Xi (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)
  rw [show (Xi ∘ fun z => 1 - z) = Xi from funext Xi_one_sub] at h1
  rw [logDeriv_apply, logDeriv_apply, Xi_one_sub s,
    show deriv Xi (1 - s) = -deriv Xi s by linear_combination h1.deriv, neg_div]

lemma logDeriv_Xi_conj (s : ℂ) : logDeriv Xi (conj s) = conj (logDeriv Xi s) := by
  have h0 : HasDerivAt Xi (deriv Xi s) (conj (conj s)) := by
    rw [conj_conj]; exact (differentiable_Xi s).hasDerivAt
  have h1 := hasDerivAt_conj_conj h0
  rw [show (fun z => conj (Xi (conj z))) = Xi from funext fun z => by rw [Xi_conj, conj_conj]] at h1
  rw [logDeriv_apply, logDeriv_apply, h1.deriv, Xi_conj, map_div₀]

lemma logDeriv_Xi_eq {s : ℂ} (hre : 0 < s.re) (h1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv Xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hΓ_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hΓ_d : DifferentiableAt ℂ Gammaℝ s := by
    have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
      Complex.differentiableAt_Gamma (s / 2) fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcp : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) s :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast pi_ne_zero)))
    rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def]
    exact hcp.mul (hG.comp s (differentiableAt_id.div_const 2))
  have hζ_d : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta h1
  have hev : Xi =ᶠ[𝓝 s] fun w => (w * (w - 1) * Gammaℝ w) * riemannZeta w := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter isOpen_ne).mem_nhds ⟨hre, h1⟩] with w hw
    exact Xi_eq_zeta hw.1 hw.2
  have hld : logDeriv Xi s = logDeriv (fun w => (w * (w - 1) * Gammaℝ w) * riemannZeta w) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hm1 := logDeriv_mul (f := fun w : ℂ => w * (w - 1) * Gammaℝ w) (g := riemannZeta) s
    (mul_ne_zero (mul_ne_zero hs0 hs1) hΓ_ne) hζ
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hΓ_d) hζ_d
  have hm2 := logDeriv_mul (f := fun w : ℂ => w * (w - 1)) (g := Gammaℝ) s
    (mul_ne_zero hs0 hs1) hΓ_ne (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) hΓ_d
  have hm3 := logDeriv_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1) s
    hs0 hs1 differentiableAt_id (differentiableAt_id.sub_const 1)
  rw [hld, hm1, hm2, hm3]
  simp only [logDeriv_apply, deriv_id'', deriv_sub_const_fun, one_div]

lemma rectInt_logDeriv_Xi {T : ℝ} (hT : 0 < T)
    (hnoT : ∀ z : ℂ, z.im = T → Xi z ≠ 0) (hnoNT : ∀ z : ℂ, z.im = -T → Xi z ≠ 0) :
    rectInt (logDeriv Xi) (-1) 2 (-T) T =
      2 * π * I * ((2 * N riemannZeta 0 T +
        Complex.zeroCountOn riemannZeta {s | 0 < s.re ∧ s.re < 1 ∧ s.im = 0} : ℕ) : ℂ) := by
  classical
  let U : Set ℂ := {z : ℂ | -2 < z.re ∧ z.re < 3 ∧ -(T + 1) < z.im ∧ z.im < T + 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  let K : Set ℂ := Icc (-2 : ℝ) 3 ×ℂ Icc (-(T + 1)) (T + 1)
  have hUK : U ⊆ K := fun _ h => ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩
  have hXa : AnalyticOnNhd ℂ Xi K := fun z _ => differentiable_Xi.analyticAt z
  have hdi : ∀ {u}, MeromorphicOn.divisor Xi U u ≠ 0 ↔ u ∈ U ∧ Xi u = 0 :=
    divisor_ne_zero_iff_of_analyticOnNhd (hXa.mono hUK) (fun u _ => analyticOrderAt_Xi_ne_top u)
  have hfinU : (MeromorphicOn.divisor Xi U).support.Finite :=
    ((MeromorphicOn.divisor Xi K).finiteSupport (isCompact_Icc.reProdIm isCompact_Icc)).subset fun _ hz =>
      (divisor_ne_zero_iff_of_analyticOnNhd hXa (fun u _ => analyticOrderAt_Xi_ne_top u)).mpr ⟨hUK (hdi.mp hz).1, (hdi.mp hz).2⟩
  obtain ⟨g, hg_an, hg_ne, hfac⟩ := extract_zeros_on_open hUo (hXa.mono hUK) (fun u _ => analyticOrderAt_Xi_ne_top u) hfinU
  let S := hfinU.toFinset
  let S_in := S.filter (fun ρ => |ρ.im| < T)
  let S_out := S.filter (fun ρ => ¬ |ρ.im| < T)
  let E := rectEdge (-1) 2 (-T) T
  let Rbox : Set ℂ := uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T
  let m := analyticOrderNatAt Xi
  have hS0 : ∀ ρ ∈ S, ρ ∈ U ∧ Xi ρ = 0 := fun _ h => hdi.mp (hfinU.mem_toFinset.mp h)
  have hRU : Rbox ⊆ U := fun z hz => by
    have hx : z.re ∈ Icc (-1 : ℝ) 2 := by simpa [Rbox, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] using hz.1
    have hy : z.im ∈ Icc (-T) T := by simpa [Rbox, uIcc_of_le (by linarith : -T ≤ T)] using hz.2
    exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2]⟩
  have hER : E ⊆ Rbox := fun z hz => by
    rcases hz with ⟨hx, h | h⟩ | ⟨h | h, hy⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact left_mem_uIcc⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact right_mem_uIcc⟩
    · exact ⟨by simp only [mem_preimage, h]; exact left_mem_uIcc, hy⟩
    · exact ⟨by simp only [mem_preimage, h]; exact right_mem_uIcc, hy⟩
  have hEn : ∀ z ∈ E, Xi z ≠ 0 := fun z hz => by
    rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
    · exact hnoNT z h
    · exact hnoT z h
    · exact Xi_ne_zero_of_re_le_zero (by linarith)
    · exact Xi_ne_zero_of_one_le_re (by linarith)
  let h_holo : ℂ → ℂ := fun z => logDeriv g z + ∑ ρ ∈ S_out, (m ρ : ℂ) * (z - ρ)⁻¹
  have hhd : DifferentiableOn ℂ h_holo Rbox :=
    DifferentiableOn.add (fun z hz => ((hg_an.deriv z (hRU hz)).differentiableAt.div (hg_an z (hRU hz)).differentiableAt (hg_ne z (hRU hz))).differentiableWithinAt)
      (DifferentiableOn.fun_sum fun ρ hρ => (differentiableOn_const _).mul ((differentiableOn_id.sub_const ρ).inv fun z hz h0 => by
        have hρ0 := (hS0 ρ (Finset.mem_filter.mp hρ).1).2
        have hρge : T ≤ |ρ.im| := not_lt.mp (Finset.mem_filter.mp hρ).2
        have hy : z.im ∈ Icc (-T) T := by simpa [Rbox, uIcc_of_le (by linarith : -T ≤ T)] using hz.2
        have hzr : z = ρ := sub_eq_zero.mp h0; rw [hzr] at hy
        rcases le_or_gt 0 ρ.im with h | h
        · rw [abs_of_nonneg h] at hρge; exact hnoT ρ (by linarith [hy.2]) hρ0
        · rw [abs_of_neg h] at hρge; exact hnoNT ρ (by linarith [hy.1]) hρ0))
  have hcongr : EqOn (logDeriv Xi) (fun z => h_holo z + ∑ ρ ∈ S_in, (m ρ : ℂ) * (z - ρ)⁻¹) E := fun z hz => by
    have hzU := hRU (hER hz)
    have hzr : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => hEn z hz (sub_eq_zero.mp h0 ▸ (hS0 ρ hρ).2)
    have hev : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ m ρ) * g w := by filter_upwards [hUo.mem_nhds hzU] with w hw; exact hfac w hw
    have hld1 : logDeriv Xi z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ m ρ) * g w) z := by rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hldP : logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, (m ρ : ℂ) * (z - ρ)⁻¹ := by
      rw [show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ m ρ) z from
        logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _) (fun ρ hρ => pow_ne_zero _ (hzr ρ hρ))]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ m ρ) ((m ρ : ℂ) * (z - ρ) ^ (m ρ - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (m ρ)
      rw [logDeriv_apply, hd.deriv]; cases hm : m ρ with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; field_simp [hzr ρ hρ, pow_ne_zero k (hzr ρ hρ)]
    have hPd : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ => (differentiableAt_id.sub_const ρ).pow _
    rw [hld1, logDeriv_mul z (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr ρ hρ)) (hg_ne z hzU)
      hPd (hg_an z hzU).differentiableAt, hldP, ← Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im| < T)]
    dsimp only [h_holo, S_in, S_out]; ring
  have hSc : ∀ ρ ∈ S_in, ContinuousOn (fun z : ℂ => (m ρ : ℂ) * (z - ρ)⁻¹) E := fun ρ hρ =>
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz h0 =>
      hEn z hz (sub_eq_zero.mp h0 ▸ (hS0 ρ (Finset.mem_filter.mp hρ).1).2))
  have hrect : rectInt (logDeriv Xi) (-1) 2 (-T) T = 2 * π * I * ((∑ ρ ∈ S_in, m ρ : ℕ) : ℂ) := by
    rw [rectInt_congr hcongr, rectInt_add (hhd.continuousOn.mono hER) (continuousOn_finsetSum S_in hSc),
      rectInt_eq_zero_of_differentiableOn hhd, zero_add, rectInt_finset_sum S_in hSc,
      Finset.sum_congr rfl fun ρ hρ => show rectInt (fun z => (m ρ : ℂ) * (z - ρ)⁻¹) (-1) 2 (-T) T = 2 * π * I * (m ρ : ℂ) from by
        have hρ0 := (Xi_eq_zero_iff ρ).mp (hS0 ρ (Finset.mem_filter.mp hρ).1).2
        have hρim := abs_lt.mp (Finset.mem_filter.mp hρ).2
        rw [rectInt_const_mul, rectInt_inv_sub (by linarith [hρ0.1]) (by linarith [hρ0.2.1]) hρim.1 hρim.2]; ring,
      ← Finset.mul_sum, Nat.cast_sum]
  rw [hrect]; congr 1; norm_cast
  let S_pos := S_in.filter (fun ρ => 0 < ρ.im)
  let S_neg := S_in.filter (fun ρ => ρ.im < 0)
  let S_zero := S_in.filter (fun ρ => ρ.im = 0)
  have hpart : ∑ ρ ∈ S_in, m ρ = (∑ ρ ∈ S_pos, m ρ) + (∑ ρ ∈ S_neg, m ρ) + (∑ ρ ∈ S_zero, m ρ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_in (fun ρ => 0 < ρ.im) m,
      ← Finset.sum_filter_add_sum_filter_not (S_in.filter (fun ρ => ¬ 0 < ρ.im)) (fun ρ => ρ.im < 0) m,
      show (S_in.filter (fun ρ => ¬ 0 < ρ.im)).filter (fun ρ => ρ.im < 0) = S_neg from by
        ext ρ; simp only [S_neg, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, not_lt.mpr h.2.le⟩, h.2⟩⟩,
      show (S_in.filter (fun ρ => ¬ 0 < ρ.im)).filter (fun ρ => ¬ ρ.im < 0) = S_zero from by
        ext ρ; simp only [S_zero, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, le_antisymm (not_lt.mp h.1.2) (not_lt.mp h.2)⟩,
          fun h => ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.2]⟩⟩]; ring
  have hS_in_iff : ∀ ρ : ℂ, ρ ∈ S_in ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ riemannZeta ρ = 0 := fun ρ => by
    simp only [S_in, S, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨hd, hi⟩ => let h0 := (Xi_eq_zero_iff ρ).mp (hdi.mp hd).2; ⟨h0.1, h0.2.1, hi, h0.2.2⟩,
      fun ⟨hr0, hr1, hi, hζ0⟩ => ⟨hdi.mpr ⟨⟨by linarith, by linarith, by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩,
        (Xi_eq_zero_iff ρ).mpr ⟨hr0, hr1, hζ0⟩⟩, hi⟩⟩
  have hpos_eq : ∑ ρ ∈ S_pos, m ρ = N riemannZeta 0 T := by
    unfold N Complex.zeroCountOn
    have hsup : Function.support ((nontrivialZeros riemannZeta 0 T).indicator (analyticOrderNatAt riemannZeta)) ⊆ S_pos := fun ρ hρ => by
      have hmem : ρ ∈ nontrivialZeros riemannZeta 0 T := by by_contra h; exact hρ (indicator_of_notMem h _)
      obtain ⟨hζ0, hr0, hr1, hi0, hi1⟩ := hmem
      have hilt : ρ.im < T := lt_of_le_of_ne hi1 fun h => hnoT ρ h ((Xi_eq_zero_iff ρ).mpr ⟨hr0, hr1, hζ0⟩)
      rw [Finset.mem_coe, Finset.mem_filter, hS_in_iff]; exact ⟨⟨hr0, hr1, abs_lt.mpr ⟨by linarith, hilt⟩, hζ0⟩, hi0⟩
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsup]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h1, hi0⟩ := Finset.mem_filter.mp hρ; obtain ⟨hr0, hr1, him, hζ0⟩ := (hS_in_iff ρ).mp h1
    have hmem : ρ ∈ nontrivialZeros riemannZeta 0 T := ⟨hζ0, hr0, hr1, hi0, (abs_lt.mp him).2.le⟩
    rw [indicator_of_mem hmem]; exact ord_Xi_eq hr0 hr1
  have hneg_eq : ∑ ρ ∈ S_neg, m ρ = ∑ ρ ∈ S_pos, m ρ := by
    have hcm : ∀ ρ ∈ S_in, conj ρ ∈ S_in := fun ρ hρ => by
      obtain ⟨hr0, hr1, him, hζ0⟩ := (hS_in_iff ρ).mp hρ
      have hc := (Xi_eq_zero_iff (conj ρ)).mp (by rw [Xi_conj, (Xi_eq_zero_iff ρ).mpr ⟨hr0, hr1, hζ0⟩, map_zero])
      exact (hS_in_iff (conj ρ)).mpr ⟨hc.1, hc.2.1, by simpa using him, hc.2.2⟩
    refine Finset.sum_bij (fun ρ _ => conj ρ)
      (fun ρ hρ => Finset.mem_filter.mpr ⟨hcm ρ (Finset.mem_filter.mp hρ).1, by simp; linarith [(Finset.mem_filter.mp hρ).2]⟩)
      (fun _ _ _ _ h => by simpa using congrArg conj h)
      (fun ρ hρ => ⟨conj ρ, Finset.mem_filter.mpr ⟨hcm ρ (Finset.mem_filter.mp hρ).1, by simp; linarith [(Finset.mem_filter.mp hρ).2]⟩, conj_conj ρ⟩)
      (fun ρ _ => (ord_Xi_conj ρ).symm)
  have hzero_eq : ∑ ρ ∈ S_zero, m ρ = Complex.zeroCountOn riemannZeta {s | 0 < s.re ∧ s.re < 1 ∧ s.im = 0} := by
    unfold Complex.zeroCountOn
    let Z0 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ s.im = 0}
    have hsup : Function.support (Z0.indicator (analyticOrderNatAt riemannZeta)) ⊆ S_zero := fun ρ hρ => by
      have hmem : ρ ∈ Z0 := by by_contra h; exact hρ (indicator_of_notMem h _)
      have hζ0 : riemannZeta ρ = 0 := by
        by_contra hnz
        have han : AnalyticAt ℂ riemannZeta ρ := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds fun h => by
          have := hmem.2.1; rw [h, one_re] at this; exact lt_irrefl 1 this)
        exact hρ (by rw [indicator_of_mem hmem]; unfold analyticOrderNatAt; rw [han.analyticOrderAt_eq_zero.mpr hnz]; rfl)
      rw [Finset.mem_coe, Finset.mem_filter, hS_in_iff]
      exact ⟨⟨hmem.1, hmem.2.1, by rw [hmem.2.2, abs_zero]; exact hT, hζ0⟩, hmem.2.2⟩
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsup]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h1, hi0⟩ := Finset.mem_filter.mp hρ; obtain ⟨hr0, hr1, _, _⟩ := (hS_in_iff ρ).mp h1
    have hmem : ρ ∈ Z0 := ⟨hr0, hr1, hi0⟩
    rw [indicator_of_mem hmem]; exact ord_Xi_eq hr0 hr1
  rw [hpart, hneg_eq, hpos_eq, hzero_eq]; ring

lemma rvm_good_height :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T' : ℝ, 5 ≤ T' →
      (∀ z : ℂ, z.im = T' → Xi z ≠ 0) → (∀ z : ℂ, z.im = -T' → Xi z ≠ 0) →
      |((N riemannZeta 0 T' : ℝ) - T' * (Real.log T' / (2 * π)))| ≤ C₁ * T' := by
  obtain ⟨C_ζ2, hC_ζ2, hζ2⟩ := norm_logDeriv_riemannZeta_two_le
  obtain ⟨C_Gi, hC_Gi, hGi⟩ := integral_re_logDeriv_Gammaℝ
  obtain ⟨C_Gt, hC_Gt, hGt⟩ := norm_logDeriv_Gammaℝ_top_le
  obtain ⟨C_B, hC_B, hB⟩ := backlund_horiz_bound
  let N₀ : ℕ := Complex.zeroCountOn riemannZeta {s | 0 < s.re ∧ s.re < 1 ∧ s.im = 0}
  let C_hor : ℝ := 24 + 12 * C_Gt + 8 * C_B
  let C₁ : ℝ := (C_Gi + C_ζ2 + 2) / π + C_hor / π + (N₀ : ℝ) + 1
  refine ⟨C₁, by positivity, fun T' hT' hnoT hnoNT => ?_⟩
  let v (y : ℝ) : ℝ := (logDeriv Xi ((2 : ℂ) + (y : ℂ) * I)).re
  let vG (y : ℝ) : ℝ := (logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)).re
  let w (x : ℝ) : ℝ := (logDeriv Xi ((x : ℂ) + (T' : ℂ) * I)).im
  let r (x : ℝ) : ℝ := (logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im
  let IV : ℝ := ∫ y in (0 : ℝ)..T', v y
  let H : ℝ := ((∫ x in (-1 : ℝ)..2, logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
    (∫ x in (-1 : ℝ)..2, logDeriv Xi ((x : ℂ) + (T' : ℂ) * I))).im
  have hrect := congrArg Complex.im (rectInt_logDeriv_Xi (by linarith) hnoT hnoNT)
  rw [show (2 * π * I * ((2 * N riemannZeta 0 T' + N₀ : ℕ) : ℂ)).im =
      4 * π * (N riemannZeta 0 T' : ℝ) + 2 * π * (N₀ : ℝ) by simp [N₀]; ring] at hrect
  have hcv : ∀ x : ℝ, (x = -1 ∨ x = 2) → Continuous (fun y : ℝ => logDeriv Xi ((x : ℂ) + (y : ℂ) * I)) := fun x hx =>
    (differentiable_Xi.deriv.continuous.comp (by fun_prop)).div (differentiable_Xi.continuous.comp (by fun_prop))
      fun y => by rcases hx with rfl | rfl; exact Xi_ne_zero_of_re_le_zero (by simp); exact Xi_ne_zero_of_one_le_re (by simp)
  have hc2 : Continuous (fun y : ℝ => logDeriv Xi ((2 : ℂ) + (y : ℂ) * I)) := by simpa using hcv 2 (Or.inr rfl)
  have hcm1 : Continuous (fun y : ℝ => logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I)) := by simpa using hcv (-1) (Or.inl rfl)
  have hcre : Continuous v := continuous_re.comp hc2
  have hvert : ((∫ y in (-T')..T', logDeriv Xi ((2 : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-T')..T', logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I))).re = 4 * IV := by
    rw [← intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hcm1.intervalIntegrable _ _)]
    have hrc := reCLM.intervalIntegral_comp_comm ((hc2.sub hcm1).intervalIntegrable (μ := volume) (-T') T')
    simp only [Pi.sub_apply] at hrc
    change reCLM (∫ y in (-T')..T', (logDeriv Xi ((2 : ℂ) + (y : ℂ) * I) - logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I))) = _
    rw [← hrc]
    have hsym : ∀ y : ℝ, (logDeriv Xi ((2 : ℂ) + (y : ℂ) * I) - logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I)).re = 2 * v y := fun y => by
      rw [show (-1 : ℂ) + (y : ℂ) * I = 1 - conj ((2 : ℂ) + (y : ℂ) * I) by apply Complex.ext <;> simp; norm_num,
        logDeriv_Xi_one_sub, logDeriv_Xi_conj]; simp [v]; ring
    have heven : ∀ y : ℝ, v (-y) = v y := fun y => by
      dsimp only [v]
      rw [show (2 : ℂ) + ((-y : ℝ) : ℂ) * I = conj ((2 : ℂ) + (y : ℂ) * I) by apply Complex.ext <;> simp, logDeriv_Xi_conj]; simp
    simp only [reCLM_apply, hsym, intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcre.intervalIntegrable (-T') 0) (hcre.intervalIntegrable 0 T'),
      show (∫ y in (-T')..0, v y) = ∫ y in (-T')..0, v (-y) from intervalIntegral.integral_congr fun y _ => (heven y).symm]
    have hn : ∫ y in (-T')..0, v (-y) = IV := by simp [IV, intervalIntegral.integral_comp_neg]
    rw [hn]; dsimp only [IV]; ring
  have hvert_est : |IV - (1 / 2) * T' * Real.log T'| ≤ (C_Gi + C_ζ2 + 2) * T' := by
    have hcont_G : Continuous vG := continuous_re.comp continuous_logDeriv_Gammaℝ_vert
    have hrem_bd : ∀ y ∈ Icc (0 : ℝ) T', |v y - vG y| ≤ C_ζ2 + 2 := fun y _ => by
      let z : ℂ := (2 : ℂ) + (y : ℂ) * I
      have heq : v y - vG y = (1 / z).re + (1 / (z - 1)).re + (logDeriv riemannZeta z).re := by
        dsimp only [v, vG]
        rw [logDeriv_Xi_eq (s := z) (by simp [z]) (fun h => by have := congrArg re h; simp [z] at this)
          (riemannZeta_ne_zero_of_one_le_re (by simp [z]))]; simp; ring
      rw [heq]
      have hb1 : |(1 / z).re| ≤ 1 := (abs_re_le_norm _).trans (by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z‖ := by have := re_le_norm z; simp [z] at this; linarith
        exact (div_le_one (by linarith)).mpr hn)
      have hb2 : |(1 / (z - 1)).re| ≤ 1 := (abs_re_le_norm _).trans (by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z - 1‖ := by have := re_le_norm (z - 1); simp [z] at this; linarith
        exact (div_le_one (by linarith)).mpr hn)
      have hb3 : |(logDeriv riemannZeta z).re| ≤ C_ζ2 := (abs_re_le_norm _).trans (hζ2 y)
      linarith [abs_add_le ((1 / z).re + (1 / (z - 1)).re) (logDeriv riemannZeta z).re,
        abs_add_le (1 / z).re (1 / (z - 1)).re]
    have hrem_int : |IV - ∫ y in (0 : ℝ)..T', vG y| ≤ (C_ζ2 + 2) * T' := by
      rw [← intervalIntegral.integral_sub (hcre.intervalIntegrable _ _) (hcont_G.intervalIntegrable _ _)]
      exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans <|
        (intervalIntegral.integral_mono_on (by linarith) ((hcre.sub hcont_G).abs.intervalIntegrable _ _)
          intervalIntegrable_const hrem_bd).trans_eq (by simp; ring)
    have hG' : |(∫ y in (0 : ℝ)..T', vG y) - 1 / 2 * T' * Real.log T'| ≤ C_Gi * T' := hGi T' (by linarith)
    have htr := abs_add_le (IV - ∫ y in (0 : ℝ)..T', vG y) ((∫ y in (0 : ℝ)..T', vG y) - 1 / 2 * T' * Real.log T')
    rw [sub_add_sub_cancel] at htr; linarith
  have hctop : Continuous (fun x : ℝ => logDeriv Xi ((x : ℂ) + (T' : ℂ) * I)) :=
    (differentiable_Xi.deriv.continuous.comp (by fun_prop)).div (differentiable_Xi.continuous.comp (by fun_prop)) fun x => hnoT _ (by simp)
  have hcbot : Continuous (fun x : ℝ => logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) :=
    (differentiable_Xi.deriv.continuous.comp (by fun_prop)).div (differentiable_Xi.continuous.comp (by fun_prop)) fun x => hnoNT _ (by simp)
  have hhor_sym : H = -4 * ∫ x in (1 / 2 : ℝ)..2, w x := by
    dsimp only [H]
    rw [← intervalIntegral.integral_sub (hcbot.intervalIntegrable _ _) (hctop.intervalIntegrable _ _)]
    have hic := imCLM.intervalIntegral_comp_comm ((hcbot.sub hctop).intervalIntegrable (μ := volume) (-1) 2)
    simp only [Pi.sub_apply] at hic
    change imCLM (∫ x in (-1 : ℝ)..2, (logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) - logDeriv Xi ((x : ℂ) + (T' : ℂ) * I))) = _
    rw [← hic]
    have hbot : ∀ x : ℝ, (logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) - logDeriv Xi ((x : ℂ) + (T' : ℂ) * I)).im = -2 * w x := fun x => by
      rw [show (x : ℂ) + ((-T' : ℝ) : ℂ) * I = conj ((x : ℂ) + (T' : ℂ) * I) by apply Complex.ext <;> simp, logDeriv_Xi_conj]; simp [w]; ring
    simp only [imCLM_apply, hbot, intervalIntegral.integral_const_mul]
    have hcw : Continuous w := continuous_im.comp hctop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable (-1) (1 / 2)) (hcw.intervalIntegrable (1 / 2) 2)]
    have hleft : ∫ x in (-1 : ℝ)..(1 / 2), w x = ∫ x in (1 / 2 : ℝ)..2, w x := by
      have hsym_x : ∀ x : ℝ, w x = w (1 - x) := fun x => by
        dsimp only [w]
        rw [show (x : ℂ) + (T' : ℂ) * I = 1 - conj (((1 - x : ℝ) : ℂ) + (T' : ℂ) * I) by apply Complex.ext <;> simp,
          logDeriv_Xi_one_sub, logDeriv_Xi_conj]; simp
      rw [show (∫ x in (-1 : ℝ)..(1 / 2), w x) = ∫ x in (-1 : ℝ)..(1 / 2), w (1 - x) from
        intervalIntegral.integral_congr fun x _ => hsym_x x]
      have hsub := intervalIntegral.integral_comp_sub_left w (1 : ℝ) (a := (-1 : ℝ)) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at hsub; exact hsub
    rw [hleft]; ring
  have hhor_abs : |H| ≤ C_hor * T' := by
    rw [hhor_sym, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hζ_ne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := fun x hx h0 =>
      hnoT _ (by simp) ((Xi_eq_zero_iff _).mpr ⟨by simp; linarith [hx.1],
        by by_contra h1; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) h0, h0⟩)
    have hne1 : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
    have hζ_an' : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
    have hr_int : IntervalIntegrable r volume (1 / 2) 2 :=
      ((continuous_im.comp_continuousOn ((hζ_an'.deriv.continuousOn.comp (by fun_prop) fun x _ => hne1 x).div
        (hζ_an'.continuousOn.comp (by fun_prop) fun x _ => hne1 x) hζ_ne)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hw_int : IntervalIntegrable w volume (1 / 2) 2 := (continuous_im.comp hctop).intervalIntegrable _ _
    have hlog1 : 1 ≤ Real.log (T' + 2) := by
      have := exp_one_lt_d9; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlog_le : Real.log (T' + 2) ≤ 2 * T' := by linarith [Real.log_le_sub_one_of_pos (show 0 < T' + 2 by linarith)]
    have hrem_bd : ∀ x ∈ Icc (1 / 2 : ℝ) 2, |w x - r x| ≤ (2 + C_Gt) * Real.log (T' + 2) := fun x hx => by
      let z : ℂ := (x : ℂ) + (T' : ℂ) * I
      have heq : w x - r x = (1 / z + 1 / (z - 1) + logDeriv Gammaℝ z).im := by
        change (logDeriv Xi z).im - (logDeriv riemannZeta z).im = _
        rw [logDeriv_Xi_eq (s := z) (by simp [z]; linarith [hx.1]) (hne1 x) (hζ_ne x hx)]
        simp only [add_im, add_sub_cancel_right]
      rw [heq]; refine (abs_im_le_norm _).trans ?_
      have hb1 : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z‖ := by have := abs_im_le_norm z; simp [z] at this; rw [abs_of_pos (by linarith)] at this; linarith
        exact (div_le_one (by linarith)).mpr hn
      have hb2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z - 1‖ := by have := abs_im_le_norm (z - 1); simp [z] at this; rw [abs_of_pos (by linarith)] at this; linarith
        exact (div_le_one (by linarith)).mpr hn
      have hb3 := hGt T' hT' x hx
      have ht1 := norm_add_le (1 / z + 1 / (z - 1)) (logDeriv Gammaℝ z)
      have ht2 := norm_add_le ((1 : ℂ) / z) (1 / (z - 1))
      nlinarith
    have hrem_int : |(∫ x in (1 / 2 : ℝ)..2, w x) - ∫ x in (1 / 2 : ℝ)..2, r x| ≤ (3 / 2) * (2 + C_Gt) * Real.log (T' + 2) := by
      rw [← intervalIntegral.integral_sub hw_int hr_int]
      exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
        (intervalIntegral.integral_mono_on (by norm_num) (hw_int.sub hr_int).abs intervalIntegrable_const hrem_bd).trans_eq (by simp; ring)
    have hB' : |∫ x in (1 / 2 : ℝ)..2, r x| ≤ C_B * Real.log (T' + 2) := hB T' (by linarith) hζ_ne
    have htr := abs_add_le ((∫ x in (1 / 2 : ℝ)..2, w x) - ∫ x in (1 / 2 : ℝ)..2, r x) (∫ x in (1 / 2 : ℝ)..2, r x)
    rw [sub_add_cancel] at htr; dsimp only [C_hor]; nlinarith
  have hrect_im : (rectInt (logDeriv Xi) (-1) 2 (-T') T').im = H + 4 * IV := by
    unfold rectInt; simp only [add_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add, ofReal_ofNat, ofReal_neg, ofReal_one]
    dsimp only [H]; rw [hvert]; simp only [ofReal_neg]
  rw [hrect_im] at hrect
  have hdiff : 4 * π * ((N riemannZeta 0 T' : ℝ) - T' * (Real.log T' / (2 * π))) =
      4 * (IV - (1 / 2) * T' * Real.log T') + H - 2 * π * (N₀ : ℝ) := by
    have : 4 * π * (T' * (Real.log T' / (2 * π))) = 2 * T' * Real.log T' := by field_simp [pi_ne_zero]; ring
    linarith
  have h4pi : 0 < 4 * π := by positivity
  have habs : 4 * π * |(N riemannZeta 0 T' : ℝ) - T' * (Real.log T' / (2 * π))| ≤
      4 * ((C_Gi + C_ζ2 + 2) * T') + C_hor * T' + 2 * π * (N₀ : ℝ) := by
    rw [← abs_of_pos h4pi, ← abs_mul, hdiff]
    have ha1 := abs_sub (4 * (IV - 1 / 2 * T' * Real.log T') + H) (2 * π * (N₀ : ℝ))
    have ha2 := abs_add_le (4 * (IV - 1 / 2 * T' * Real.log T')) H
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ha2
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * (N₀ : ℝ))] at ha1; linarith
  have hfin : 4 * ((C_Gi + C_ζ2 + 2) * T') + C_hor * T' + 2 * π * (N₀ : ℝ) ≤ 4 * π * (C₁ * T') := by
    have : 4 * π * (C₁ * T') = 4 * (C_Gi + C_ζ2 + 2) * T' + 4 * C_hor * T' + 4 * π * (N₀ : ℝ) * T' + 4 * π * T' := by
      dsimp only [C₁]; field_simp [pi_ne_zero]
    have : 2 * π * (N₀ : ℝ) ≤ 4 * π * (N₀ : ℝ) * T' := by nlinarith [show (0 : ℝ) ≤ 2 * π * (N₀ : ℝ) by positivity]
    nlinarith [show (0 : ℝ) ≤ C_hor * T' by positivity, show (0 : ℝ) ≤ 4 * π * T' by positivity]
  exact le_of_mul_le_mul_left (habs.trans hfin) h4pi

lemma rvm_O_T :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 6 ≤ T →
      |((N riemannZeta 0 T : ℝ) - T * (Real.log T / (2 * π)))| ≤ C * T := by
  obtain ⟨C₁, hC₁, hgood_est⟩ := rvm_good_height
  refine ⟨2 * C₁ + 2, by positivity, fun T hT => ?_⟩
  obtain ⟨T₁, hT₁_mem, h1a, h1b⟩ := exists_zero_free_height (a := T - 1) (by linarith)
  obtain ⟨T₂, hT₂_mem, h2a, h2b⟩ := exists_zero_free_height (a := T) (by linarith)
  have hE1 := abs_le.mp (hgood_est T₁ (by linarith [hT₁_mem.1]) h1a h1b)
  have hE2 := abs_le.mp (hgood_est T₂ (by linarith [hT₂_mem.1]) h2a h2b)
  have hmono1 : (N riemannZeta 0 T₁ : ℝ) ≤ (N riemannZeta 0 T : ℝ) := by
    exact_mod_cast N_mono (by linarith [hT₁_mem.1]) (by linarith [hT₁_mem.2])
  have hmono2 : (N riemannZeta 0 T : ℝ) ≤ (N riemannZeta 0 T₂ : ℝ) := by
    exact_mod_cast N_mono (by linarith) hT₂_mem.1
  have hdiff1 : T * Real.log T - T₁ * Real.log T₁ ≤ 2 * T := by
    have hlog_m : (T - 1) * Real.log (T - 1) ≤ T₁ * Real.log T₁ :=
      mul_le_mul hT₁_mem.1 (Real.log_le_log (by linarith) hT₁_mem.1) (Real.log_nonneg (by linarith)) (by linarith [hT₁_mem.1])
    have hgap : Real.log T - Real.log (T - 1) ≤ 1 / (T - 1) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans_eq
        (by field_simp [show T - 1 ≠ 0 by linarith]; ring)
    have hTgap : T * (Real.log T - Real.log (T - 1)) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left hgap (by linarith)).trans ?_
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have hlog_le : Real.log (T - 1) ≤ T - 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < T - 1 by linarith)]
    nlinarith
  have hdiff2 : T₂ * Real.log T₂ - T * Real.log T ≤ 2 * T := by
    have hlog_m : T₂ * Real.log T₂ ≤ (T + 1) * Real.log (T + 1) :=
      mul_le_mul hT₂_mem.2 (Real.log_le_log (by linarith [hT₂_mem.1]) hT₂_mem.2) (Real.log_nonneg (by linarith [hT₂_mem.1])) (by linarith)
    have hgap : Real.log (T + 1) - Real.log T ≤ 1 / T := by
      rw [← Real.log_div (by linarith) (by linarith)]
      exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans_eq
        (by field_simp [show T ≠ 0 by linarith]; ring)
    have hTgap : T * (Real.log (T + 1) - Real.log T) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hgap (by linarith)).trans ?_
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have hlog_le : Real.log (T + 1) ≤ T := by linarith [Real.log_le_sub_one_of_pos (show 0 < T + 1 by linarith)]
    nlinarith
  have h2pi : 2 < 2 * π := by linarith [pi_gt_three]
  have hpi_d1 : T * (Real.log T / (2 * π)) - T₁ * (Real.log T₁ / (2 * π)) ≤ T := by
    rw [show T * (Real.log T / (2 * π)) - T₁ * (Real.log T₁ / (2 * π)) = (T * Real.log T - T₁ * Real.log T₁) / (2 * π) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hpi_d2 : T₂ * (Real.log T₂ / (2 * π)) - T * (Real.log T / (2 * π)) ≤ T := by
    rw [show T₂ * (Real.log T₂ / (2 * π)) - T * (Real.log T / (2 * π)) = (T₂ * Real.log T₂ - T * Real.log T) / (2 * π) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hC1_T1 : C₁ * T₁ ≤ 2 * C₁ * T := by nlinarith [hT₁_mem.2]
  have hC1_T2 : C₁ * T₂ ≤ 2 * C₁ * T := by nlinarith [hT₂_mem.2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- Section 6: Final Exports -/

theorem rvm_one_hundred :
    Tendsto (fun T : ℝ => (N riemannZeta 0 T : ℝ) / (T * (Real.log T / (2 * Real.pi))))
      atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := rvm_O_T
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 6 (Real.exp (2 * π * C / ε + 1)), fun T hT => ?_⟩
  have hT6 : 6 ≤ T := le_trans (le_max_left _ _) hT
  have hTexp : Real.exp (2 * π * C / ε + 1) ≤ T := le_trans (le_max_right _ _) hT
  have hlog_ge : 2 * π * C / ε + 1 ≤ Real.log T := by
    rw [← Real.log_exp (2 * π * C / ε + 1)]
    exact Real.log_le_log (Real.exp_pos _) hTexp
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hden_pos : 0 < T * (Real.log T / (2 * π)) := by positivity
  rw [Real.dist_eq, show (N riemannZeta 0 T : ℝ) / (T * (Real.log T / (2 * π))) - 1 =
      ((N riemannZeta 0 T : ℝ) - T * (Real.log T / (2 * π))) / (T * (Real.log T / (2 * π))) by
    field_simp [hden_pos.ne'], abs_div, abs_of_pos hden_pos]
  calc |(N riemannZeta 0 T : ℝ) - T * (Real.log T / (2 * π))| / (T * (Real.log T / (2 * π)))
      ≤ (C * T) / (T * (Real.log T / (2 * π))) := div_le_div_of_nonneg_right (hbd T hT6) hden_pos.le
    _ = (2 * π * C) / Real.log T := by field_simp [show T ≠ 0 by linarith, pi_ne_zero]
    _ < ε := (div_lt_iff₀ hlog_pos).mpr (by
        have : 2 * π * C < ε * (2 * π * C / ε + 1) := by
          have : ε * (2 * π * C / ε + 1) = 2 * π * C + ε := by field_simp [hε.ne']
          linarith
        nlinarith)

theorem rvm_dyadic :
    ∀ B : ℝ, ∀ᶠ T : ℝ in atTop, B ≤ N riemannZeta T (2 * T) ∧
      T * (Real.log T / (2 * Real.pi)) ≤ 3 / 2 * N riemannZeta T (2 * T) := by
  intro B
  obtain ⟨C, hC, hbd⟩ := rvm_O_T
  filter_upwards [eventually_ge_atTop (max 6 (max (3 * π * B) (Real.exp (18 * π * C + 1))))] with T hT
  have hT6 : 6 ≤ T := le_trans (le_max_left _ _) hT
  have hTB : 3 * π * B ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hTexp : Real.exp (18 * π * C + 1) ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hlog_ge : 18 * π * C + 1 ≤ Real.log T := by
    rw [← Real.log_exp (18 * π * C + 1)]
    exact Real.log_le_log (Real.exp_pos _) hTexp
  have hadd : (N riemannZeta 0 (2 * T) : ℝ) = (N riemannZeta 0 T : ℝ) + (N riemannZeta T (2 * T) : ℝ) := by
    exact_mod_cast N_add (by linarith) (by linarith)
  have h1 := (abs_le.mp (hbd T hT6)).2
  have h2 := (abs_le.mp (hbd (2 * T) (by linarith))).1
  have hlog2T : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_ge : (2 / 3 : ℝ) * (T * (Real.log T / (2 * π))) ≤ (N riemannZeta T (2 * T) : ℝ) := by
    have hmain : 2 * T * (Real.log (2 * T) / (2 * π)) - T * (Real.log T / (2 * π)) =
        T * (Real.log T / (2 * π)) + T * (Real.log 2 / π) := by rw [hlog2T]; ring
    have herr : 3 * C * T ≤ (1 / 3 : ℝ) * (T * (Real.log T / (2 * π))) := by
      have : 18 * π * C * T ≤ T * Real.log T := by nlinarith
      rw [show (1 / 3 : ℝ) * (T * (Real.log T / (2 * π))) = (T * Real.log T) / (6 * π) by ring,
        le_div_iff₀ (by positivity)]; linarith
    have hpos2 : 0 ≤ T * (Real.log 2 / π) := by positivity
    linarith
  have hB_le : B ≤ (2 / 3 : ℝ) * (T * (Real.log T / (2 * π))) := by
    have hlog1 : 1 ≤ Real.log T := by linarith [mul_pos pi_pos hC]
    rw [show (2 / 3 : ℝ) * (T * (Real.log T / (2 * π))) = (T * Real.log T) / (3 * π) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith [pi_pos]
  exact ⟨hB_le.trans hN_ge, by linarith⟩

end
end OMA_RvM

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R1.H3 :=
  OMA_RvM.rvm_one_hundred
