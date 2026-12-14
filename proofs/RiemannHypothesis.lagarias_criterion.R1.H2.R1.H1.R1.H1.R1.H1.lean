import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1
import Mathlib
abbrev Fs := Finset
abbrev Zm := ZMod
abbrev Ms := Multiset
namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1
open Real Filter MeasureTheory Set
open scoped Topology
def H1 : Prop :=
  let J : ℝ -> ℝ := fun x : ℝ => ∫ t in Ioi x,
    (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t)^2) / t^2)
  let M : ℂ -> ℂ := fun z : ℂ => ∫ x in Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (J x : ℂ)
  ∀ b : ℝ, 0 < b -> b < 1 / 2 -> (∀ᶠ x : ℝ in atTop, 0 ≤ J x + x ^ (-b)) ->
    ∃ F : ℂ -> ℂ, (∀ z : ℂ, z.re < b -> AnalyticAt ℂ F z) /\
      (∀ z : ℂ, z.re < 0 -> F z = M z)
def H2 : Prop :=
  let J : ℝ -> ℝ := fun x : ℝ => ∫ t in Ioi x,
    (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t)^2) / t^2)
  let M : ℂ -> ℂ := fun z : ℂ => ∫ x in Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (J x : ℂ)
  ∀ ρ : ℂ, riemannZeta ρ = 0 -> 1 / 2 < ρ.re -> ρ.re < 1 ->
    (∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) ->
    ∃ G : ℝ -> ℂ, AnalyticOnNhd ℝ G (Ioi 0) /\
      (∀ e : ℝ, 1 < e -> G e = M (1 - ρ - (e : ℂ))) /\
      Tendsto (fun e => ‖G e‖) (𝓝[>] 0) atTop
theorem cv
    {s : Complex} (hz : riemannZeta s = 0)
    (hNontrivial : Not (Exists fun n : Nat => s = -2 * (n + 1)))
    (hOne : Not (s = 1)) :
    riemannZeta (1 - s) = 0 := by
  have xd : Not (s = 0) := by
    intro hs
    subst s
    norm_num [riemannZeta_zero] at hz
  have kn : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero xd] at hz
    rcases div_eq_zero_iff.mp hz with kn | hGammaFactor
    . exact kn
    . change
        (Real.pi : Complex) ^ (-s / 2) * Complex.Gamma (s / 2) = 0 at hGammaFactor
      rcases mul_eq_zero.mp hGammaFactor with hPiPower | hGamma
      . have hPi : Not ((Real.pi : Complex) = 0) :=
          Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hPi) hPiPower).elim
      . choose m hm using (Complex.Gamma_eq_zero_iff (s / 2)).mp hGamma
        have hsEq : s = -2 * (m : Complex) := by
          calc
            s = 2 * (s / 2) := by ring
            _ = 2 * (-(m : Complex)) := by rw [hm]
            _ = -2 * (m : Complex) := by ring
        cases m with
        | zero => exact (xd (by simpa using hsEq)).elim
        | succ n =>
            exact (hNontrivial (Exists.intro n (by
              simpa [Nat.cast_add, Nat.cast_one] using hsEq))).elim
  have mc : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact kn
  have oj : Not (1 - s = 0) :=
    sub_ne_zero.mpr (Ne.symm hOne)
  rw [riemannZeta_def_of_ne_zero oj, mc, zero_div]
theorem bw
    (hNotRH : Not RiemannHypothesis) :
    Exists fun rho : Complex =>
      And (riemannZeta rho = 0)
        (And ((1 / 2 : Real) < rho.re) (rho.re < 1)) := by
  unfold RiemannHypothesis at hNotRH
  push Not at hNotRH
  choose z hz hNontrivial hzOne hzOff using hNotRH
  have ld :
      Not (Exists fun n : Nat => z = -2 * (n + 1)) := by
    intro hExists
    choose n hn using hExists
    exact hNontrivial n hn
  have hzLt : z.re < 1 := by
    by_contra hNotLt
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hNotLt) hz
  have mk : riemannZeta (1 - z) = 0 :=
    cv hz ld hzOne
  have hzPos : 0 < z.re := by
    by_contra hNotPos
    have wb : 1 <= (1 - z).re := by
      change 1 <= 1 - z.re
      linarith
    exact riemannZeta_ne_zero_of_one_le_re wb mk
  by_cases hRight : (1 / 2 : Real) < z.re
  . exact Exists.intro z (And.intro hz (And.intro hRight hzLt))
  . have hzLeft : z.re < (1 / 2 : Real) :=
      lt_of_le_of_ne (le_of_not_gt hRight) hzOff
    refine Exists.intro (1 - z) (And.intro mk (And.intro ?_ ?_))
    . change (1 / 2 : Real) < 1 - z.re
      linarith
    . change 1 - z.re < (1 : Real)
      linarith
theorem mr {z : ℂ} (hz : riemannZeta z = 0)
    (hh : 1 / 2 < z.re) (h1 : z.re < 1) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 /\ 1 / 2 < ρ.re /\ ρ.re < 1 /\
      ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0 := by
  let ray := fun t : ℝ => z + (t : ℂ)
  let S := Icc (0 : ℝ) (1 - z.re) ∩ ray ⁻¹' riemannZetaZeros
  have hc : Continuous ray := by dsimp [ray]; fun_prop
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_riemannZetaZeros.preimage hc)
  have de : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
    simpa [ray, mem_riemannZetaZeros] using hz
  obtain ⟨t, ht⟩ := hs.exists_isGreatest ⟨0, de⟩
  obtain ⟨⟨ht0, ht1⟩, hzt⟩ := ht.1
  have ok : riemannZeta (ray t) = 0 := hzt
  have hr : (ray t).re = z.re + t := by simp [ray]
  have hlt : (ray t).re < 1 := by
    by_contra! hn
    exact riemannZeta_ne_zero_of_one_le_re hn ok
  refine ⟨ray t, ok, by linarith, hlt, ?_⟩
  intro v hv kg
  have heq : ray (t + v) = ray t + (v : ℂ) := by simp [ray, add_assoc]
  have wr : (ray t + (v : ℂ)).re < 1 := by
    by_contra! hn
    exact riemannZeta_ne_zero_of_one_le_re hn kg
  rw [Complex.add_re, Complex.ofReal_re, hr] at wr
  have hm : t + v ∈ S := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change riemannZeta (ray (t + v)) = 0
    rwa [heq]
  have := ht.2 hm
  linarith
theorem main : H1 -> H2 -> OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro qa hPole hRH
  obtain ⟨z, hz, hh, hlt⟩ := bw hRH
  obtain ⟨ρ, hρ, hhalf, hone, hray⟩ := mr hz hh hlt
  let b := ((1 - ρ.re) + 1 / 2) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have zj : b < 1 / 2 := by dsimp [b]; linarith
  have hbρ : 1 - ρ.re < b := by dsimp [b]; linarith
  refine ⟨b, 1, hb, zj, zero_lt_one, ?_⟩
  by_contra h
  have he := not_frequently.mp h
  have hp : ∀ᶠ x : ℝ in atTop, 0 ≤ (∫ t in Ioi x, (Chebyshev.psi t - t) *
        ((1 / log t + 1 / (log t)^2) / t^2)) + x ^ (-b) := by
    filter_upwards [he] with x hx
    rw [one_mul, not_le] at hx
    linarith
  obtain ⟨F, hF, hFM⟩ := qa b hb zj hp
  obtain ⟨G, hG, hGM, hInf⟩ := hPole ρ hρ hhalf hone hray
  let s := fun e : ℝ => 1 - ρ - (e : ℂ)
  have hs : ∀ e : ℝ, AnalyticAt ℝ s e :=
    fun e => analyticAt_const.sub (Complex.ofRealCLM.analyticAt e)
  have hA (e : ℝ) (he : 0 ≤ e) : AnalyticAt ℝ (F ∘ s) e := by
    have hsre : (s e).re < b := by
      simp only [s, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith
    exact (hF _ hsre).restrictScalars.comp_of_eq (hs e) rfl
  have hAon : AnalyticOnNhd ℝ (F ∘ s) (Ioi 0) := fun e he => hA e (mem_Ioi.mp he).le
  have hstart : F ∘ s =ᶠ[𝓝 (2 : ℝ)] G := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with e he
    have he' := mem_Ioi.mp he
    have qs : (s e).re < 0 := by
      simp only [s, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith
    exact (hFM _ qs).trans (hGM _ he').symm
  have hagree : EqOn (F ∘ s) G (Ioi 0) :=
    hAon.eqOn_of_preconnected_of_eventuallyEq hG
      (convex_Ioi (0 : ℝ)).isPreconnected (by norm_num) hstart
  have vt : Tendsto (fun e => ‖G e‖) (𝓝[>] 0) (𝓝 ‖(F ∘ s) 0‖) := by
    apply ((hA 0 le_rfl).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact congrArg norm (hagree he)
  exact not_tendsto_nhds_of_tendsto_atTop hInf _ vt
end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1
namespace OMACombCase1
namespace LagariasLandauH1
open Real Complex Filter MeasureTheory Set Topology
open scoped BigOperators
lemma aa (w : ℂ) : Measurable (fun t : ℝ => (t : ℂ) ^ w) := by
  have heq : (fun t : ℝ => (t : ℂ) ^ w) =
      Set.piecewise {t : ℝ | t = 0} (fun _ => if w = 0 then (1 : ℂ) else 0)
        (fun t => Complex.exp (Complex.log (t : ℂ) * w)) := by
    ext t
    by_cases ht : t = 0
    · simp [Set.piecewise, ht, Complex.cpow_def]
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      simp [Set.piecewise, ht, Complex.cpow_def_of_ne_zero htc]
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton 0)
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))
noncomputable def etaPair (k : ℕ) (z : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-z) - ((2 * k + 2 : ℕ) : ℂ) ^ (-z)
lemma dk (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖etaPair k z‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := by
  have h1 : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  let f : ℝ -> ℂ := fun x => (x : ℂ) ^ (-z)
  let f' : ℝ -> ℂ := fun x => (-z) * (x : ℂ) ^ (-z - 1)
  have gt : ∀ x ∈ Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ), HasDerivWithinAt f (f' x) (Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ)) x := by
    intro x hx
    have mv : 0 < x := lt_of_lt_of_le h1 hx.1
    have nc : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using mv)
    have da : HasDerivAt (fun w : ℂ => w ^ (-z)) ((-z) * (x : ℂ) ^ (-z - 1)) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := -z) nc
    exact (da.comp_ofReal).hasDerivWithinAt
  have bp : ∀ x ∈ Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ), ‖f' x‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := by
    intro x hx
    have mv : 0 < x := lt_of_lt_of_le h1 hx.1
    dsimp only [f']
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos mv]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    exact Real.rpow_le_rpow_of_nonpos h1 hx.1 (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le gt bp
    (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have cx : f (2 * k + 2 : ℝ) - f (2 * k + 1 : ℝ) = -etaPair k z := by
    dsimp only [f, etaPair]
    push_cast
    ring
  rw [cx, norm_neg] at hmv
  have kd : ‖(2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1)‖ = 1 := by
    rw [show (2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1) = 1 by ring, norm_one]
  rw [kd, mul_one] at hmv
  exact hmv
lemma fg {z : ℂ} (hz : 0 < z.re) : Summable (fun k => etaPair k z) := by
  have lo : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-z.re - 1)) := by
    have h := (Real.summable_nat_rpow_inv (p := z.re + 1)).mpr (by linarith)
    have kg := h.comp_injective (Nat.succ_injective)
    refine kg.congr fun k => ?_
    rw [Function.comp_apply, Nat.cast_succ, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ * ((k : ℝ) + 1) ^ (-z.re - 1))
    (lo.mul_left _) fun k => ?_
  refine (dk k hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
lemma cf :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, etaPair k z) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set ε : ℝ := z₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ey : Metric.closedBall z₀ ε ⊆ {z : ℂ | ε ≤ z.re} := by
    intro z hz
    have h1 : |z.re - z₀.re| ≤ ε := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
        _ = dist z z₀ := (Complex.dist_eq z z₀).symm
        _ ≤ ε := Metric.mem_closedBall.mp hz
    show ε ≤ z.re
    dsimp [ε] at h1 ⊢
    linarith [(abs_le.mp h1).1]
  have hM : ∀ k : ℕ, ∀ z ∈ Metric.closedBall z₀ ε,
      ‖etaPair k z‖ ≤ (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1) := by
    intro k z hz
    have rv : ε ≤ z.re := ey hz
    have rx : ‖z‖ ≤ ‖z₀‖ + ε := by
      have h1 := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le z z₀]
    calc ‖etaPair k z‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := dk k (lt_of_lt_of_le hε rv)
      _ ≤ (‖z₀‖ + ε) * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) :=
          mul_le_mul_of_nonneg_right rx (Real.rpow_nonneg (by positivity) _)
      _ ≤ (‖z₀‖ + ε) * ((2 * k + 1 : ℝ) ^ (-ε - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
      _ ≤ (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have sd : Summable (fun k : ℕ => (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1)) := by
    have h := (Real.summable_nat_rpow_inv (p := ε + 1)).mpr (by linarith)
    refine (h.comp_injective Nat.succ_injective).congr (fun k => ?_) |>.mul_left _
    rw [Function.comp_apply, Nat.cast_succ, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have ps : ∀ k : ℕ, Differentiable ℂ (fun z => etaPair k z) := fun k => by
    have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (differentiable_id.neg.const_cpow (Or.inl h1)).sub (differentiable_id.neg.const_cpow (Or.inl h2))
  have ws := tendstoUniformlyOn_tsum sd hM
  have np : DifferentiableOn ℂ (fun z => ∑' k : ℕ, etaPair k z) (Metric.ball z₀ ε) := by
    have hseq : ∀ᶠ s : Fs ℕ in atTop,
        DifferentiableOn ℂ (fun z => ∑ k ∈ s, etaPair k z) (Metric.ball z₀ ε) :=
      Filter.Eventually.of_forall fun s => (Differentiable.fun_sum fun k _ => ps k).differentiableOn
    exact (ws.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      hseq Metric.isOpen_ball
  exact (np.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).differentiableWithinAt
lemma az {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z = ∑' k : ℕ, etaPair k z := by
  let S : Set ℂ := {w : ℂ | 0 < w.re} \ {1}
  have cc : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have px : IsPreconnected S := by
    have hpc : IsPathConnected S := by
      refine ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro w hw
      have mw : 0 < w.re := hw.1
      have wq : w ≠ 1 := hw.2
      by_cases him : w.im = 0
      · have h1 : JoinedIn S 2 (2 + Complex.I) := by
          refine JoinedIn.ofLine (f := fun t : ℝ => 2 + (t : ℂ) * Complex.I) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, _, rfl⟩
            refine ⟨by simp, fun h => ?_⟩
            have hre := congrArg Complex.re h
            simp at hre
        have h2 : JoinedIn S (2 + Complex.I) (w + Complex.I) := by
          refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * (2 + Complex.I) + (t : ℂ) * (w + Complex.I)) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, fun h => ?_⟩
            · change 0 < (((1 - t : ℝ) : ℂ) * (2 + Complex.I) + (t : ℂ) * (w + Complex.I)).re
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, zero_mul, sub_zero, add_zero, Complex.re_ofNat]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0
              · linarith
              · nlinarith [ht.2, mw]
            · have him' := congrArg Complex.im h
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_im, add_zero, zero_mul, Complex.im_ofNat, Complex.one_im, him] at him'
              linarith
        have h3 : JoinedIn S (w + Complex.I) w := by
          refine JoinedIn.ofLine (f := fun t : ℝ => w + ((1 - t : ℝ) : ℂ) * Complex.I) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, _, rfl⟩
            refine ⟨by simp [mw], fun h => ?_⟩
            have hre := congrArg Complex.re h
            have hre' : w.re = (1 : ℂ).re := by simpa using hre
            exact wq (Complex.ext hre' him)
        exact (h1.trans h2).trans h3
      · refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * 2 + (t : ℂ) * w) ?_ ?_ ?_ ?_
        · fun_prop
        · simp
        · simp
        · rintro _ ⟨t, ht, rfl⟩
          refine ⟨?_, fun h => ?_⟩
          · change 0 < (((1 - t : ℝ) : ℂ) * 2 + (t : ℂ) * w).re
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.re_ofNat]
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · linarith
            · nlinarith [ht.2, mw]
          · have him' := congrArg Complex.im h
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, add_zero, zero_mul, zero_add, Complex.im_ofNat, Complex.one_im] at him'
            have ht0 : t = 0 := (mul_eq_zero.mp him').resolve_right him
            have hre := congrArg Complex.re h
            simp [ht0] at hre
    exact hpc.isConnected.isPreconnected
  let LHS : ℂ -> ℂ := fun w => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w
  let RHS : ℂ -> ℂ := fun w => ∑' k : ℕ, etaPair k w
  have lf : AnalyticOnNhd ℂ LHS S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) cc
    have h1 : DifferentiableAt ℂ (fun u : ℂ => 1 - (2 : ℂ) ^ (1 - u)) w :=
      (differentiableAt_const 1).sub ((differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow (Or.inl (by norm_num)))
    exact (h1.mul (differentiableAt_riemannZeta hw.2)).differentiableWithinAt
  have lc : AnalyticOnNhd ℂ RHS S :=
    (cf.mono Set.sdiff_subset).analyticOnNhd cc
  have tc : ∀ w : ℂ, 1 < w.re -> LHS w = RHS w := by
    intro w hw
    have mt : riemannZeta w = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
      refine tsum_congr fun n => ?_
      rw [Complex.cpow_neg, one_div]; push_cast; rfl
    have gp : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      have hr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-w.re)) := by
        have h := ((Real.summable_nat_rpow_inv (p := w.re)).mpr hw).comp_injective Nat.succ_injective
        refine h.congr fun n => ?_
        rw [Function.comp_apply, ← Real.rpow_neg (by positivity)]
      refine Summable.of_norm_bounded hr fun n => ?_
      have jt : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [jt, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    have is : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-w)) := by
      have sz : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp at h; omega
      exact (gp.comp_injective sz).congr fun k => by
        simp only [Function.comp_apply]
    have jl : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-w)) := by
      have sz : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
      exact (gp.comp_injective sz).congr fun k => by
        simp only [Function.comp_apply]
    have dr : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) =
        (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-w)) + ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
      have h := tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w))
        (by simpa [Function.comp_def] using jl)
        (by
          refine is.congr fun k => ?_
          congr 1)
      rw [← h]
    have tr : (2 : ℂ) ^ (1 - w) * riemannZeta w = 2 * ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
      rw [mt, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have jr : ((2 * k + 2 : ℕ) : ℂ) ^ (-w) = (2 : ℂ) ^ (-w) * ((k + 1 : ℕ) : ℂ) ^ (-w) := by
        have hnat : ((2 * k + 2 : ℕ) : ℂ) = (((2 : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hnat, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
        norm_num
      rw [jr]
      have h21 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
      rw [h21]; ring
    dsimp only [LHS, RHS, etaPair]
    rw [sub_mul, one_mul, tr, mt, dr, jl.tsum_sub is]
    ring
  have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have de : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [de] with w hw using tc w hw
  exact lf.eqOn_of_preconnected_of_eventuallyEq lc px ⟨by norm_num, by norm_num⟩ hev ⟨hz, hz1⟩
lemma ba {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  have h1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs1.ne
  have heq := az (z := (s : ℂ)) (by simpa using hs0) h1
  intro hz
  rw [hz, mul_zero] at heq
  let a : ℕ -> ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) ^ (-s) - ((2 * k + 2 : ℕ) : ℝ) ^ (-s)
  have nw (k : ℕ) : 0 < a k := by
    dsimp only [a]
    have hlt : ((2 * k + 2 : ℕ) : ℝ) ^ (-s) < ((2 * k + 1 : ℕ) : ℝ) ^ (-s) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast (show 2 * k + 1 < 2 * k + 2 by omega)) (by linarith)
    linarith
  have la (k : ℕ) : etaPair k (s : ℂ) = (a k : ℂ) := by
    dsimp only [etaPair, a]
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow (by positivity)]
    simp
  have se : Summable a := by
    have nb := fg (z := (s : ℂ)) (by simpa using hs0)
    simp_rw [la] at nb
    exact Complex.summable_ofReal.mp nb
  have ln : 0 < ∑' k : ℕ, a k :=
    se.tsum_pos (fun k => (nw k).le) 0 (nw 0)
  have kf : ((∑' k : ℕ, a k : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_tsum]
    simpa [la] using heq.symm
  exact ln.ne' (Complex.ofReal_eq_zero.mp kf)
noncomputable def zetaTimesSubOne : ℂ -> ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma al : Differentiable ℂ zetaTimesSubOne := by
  have ft : DifferentiableOn ℂ zetaTimesSubOne ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hs' : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    have h1 : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs')
    have hev : zetaTimesSubOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs'] with w hw
      exact Function.update_of_ne hw _ _
    exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
  have dp : ContinuousAt zetaTimesSubOne 1 := by
    rw [ContinuousAt, zetaTimesSubOne, Function.update_self, Metric.tendsto_nhds]
    intro ε hε
    have qj := Metric.tendsto_nhds.mp riemannZeta_residue_one ε hε
    rw [eventually_nhdsWithin_iff] at qj
    filter_upwards [qj] with s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [hε]
    · rw [Function.update_of_ne hs1]
      exact hs hs1
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := Set.univ) (c := 1)
    Filter.univ_mem).mp ⟨by simpa [Set.compl_eq_univ_diff] using ft, dp⟩
  exact differentiableOn_univ.mp h
lemma ar {s : ℂ} (hs : s ≠ 1) :
    zetaTimesSubOne s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _
lemma eg : zetaTimesSubOne 1 = 1 :=
  Function.update_self _ _ _
lemma cm {s : ℝ} (hs : 0 < s) :
    zetaTimesSubOne (s : ℂ) ≠ 0 := by
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · rw [ar (by exact_mod_cast hlt.ne)]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hlt.ne))
      (ba hs hlt)
  · simp [eg]
  · rw [ar (by exact_mod_cast hgt.ne')]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hgt.ne'))
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hgt))
noncomputable def E_ext (z : ℂ) : ℂ :=
  -(deriv zetaTimesSubOne (1 - z)) / ((1 - z) * zetaTimesSubOne (1 - z)) - 1 / (1 - z) -
    ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
lemma bs {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hζ : riemannZeta (1 - z) ≠ 0) :
    E_ext z = -deriv riemannZeta (1 - z) / ((1 - z) * riemannZeta (1 - z)) + 1 / z -
      ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) := by
  have hs1 : 1 - z ≠ 1 := by intro h; apply hz0; linear_combination -h
  have hs0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hgs : zetaTimesSubOne (1 - z) = (-z) * riemannZeta (1 - z) := by
    rw [ar hs1]; ring
  have nq : deriv zetaTimesSubOne (1 - z) =
      riemannZeta (1 - z) + (-z) * deriv riemannZeta (1 - z) := by
    have hev : zetaTimesSubOne =ᶠ[𝓝 (1 - z)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact Function.update_of_ne hw _ _
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 (1 - z) := (hasDerivAt_id (1 - z)).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta (1 - z)) (1 - z) :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have h3 := h1.fun_mul h2
    rw [h3.deriv]
    ring
  dsimp only [E_ext]
  rw [hgs, nq]
  have ig : (1 - z) * ((-z) * riemannZeta (1 - z)) ≠ 0 :=
    mul_ne_zero hs0 (mul_ne_zero (neg_ne_zero.mpr hz0) hζ)
  field_simp [hs0, hz0, hζ, ig]
  ring
lemma bl :
    Differentiable ℂ (fun z : ℂ => ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) := by
  intro z₀
  let F : ℂ -> ℝ -> ℂ := fun z t => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
  let F' : ℂ -> ℝ -> ℂ := fun z t => ((Chebyshev.psi t - t : ℝ) : ℂ) * ((t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
  have aq (z : ℂ) : AEStronglyMeasurable (F z) (volume.restrict (Set.Ioc (1 : ℝ) 3)) := by
    have hψ : Measurable (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
    exact (hψ.mul (aa _)).aestronglyMeasurable
  have hCψ : ∃ C : ℝ, 0 ≤ C /\ ∀ t ∈ Set.Ioc (1 : ℝ) 3, |Chebyshev.psi t - t| ≤ C := by
    refine ⟨Chebyshev.psi 3 + 3, by linarith [Chebyshev.psi_nonneg 3], fun t ht => ?_⟩
    have h1 := Chebyshev.psi_nonneg t
    have h2 := Chebyshev.psi_mono ht.2
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC0, hC⟩ := hCψ
  have ax : IntegrableOn (fun _ : ℝ => C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3) (Set.Ioc (1 : ℝ) 3) :=
    integrableOn_const (by simp)
  have ma : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (1 : ℝ) 3)), ∀ z ∈ Metric.ball z₀ 1,
      ‖F' z t‖ ≤ C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have rv : z.re - 2 ≤ |z₀.re| + 3 := by
      have h1 : |z.re - z₀.re| < 1 := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ = dist z z₀ := (Complex.dist_eq z z₀).symm
          _ < 1 := Metric.mem_ball.mp hz
      linarith [(abs_lt.mp h1).2, le_abs_self z₀.re]
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have gj : t ^ (z - 2).re ≤ (3 : ℝ) ^ (|z₀.re| + 3) := by
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      calc t ^ (z.re - 2) ≤ t ^ (|z₀.re| + 3) := Real.rpow_le_rpow_of_exponent_le ht1.le rv
        _ ≤ (3 : ℝ) ^ (|z₀.re| + 3) := Real.rpow_le_rpow ht0.le ht.2 (by positivity)
    have er : Real.log t ≤ Real.log 3 := Real.log_le_log ht0 ht.2
    calc |Chebyshev.psi t - t| * (t ^ (z - 2).re * Real.log t)
        ≤ C * ((3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3) :=
          mul_le_mul (hC t ht) (mul_le_mul gj er (Real.log_nonneg ht1.le) (by positivity))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le)) hC0
      _ = C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3 := by ring
  have dy : IntegrableOn (F z₀) (Set.Ioc (1 : ℝ) 3) := by
    refine Integrable.mono' (integrableOn_const (C := C * (3 : ℝ) ^ (|z₀.re| + 3)) (by simp))
      (aq z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have gj : t ^ (z₀ - 2).re ≤ (3 : ℝ) ^ (|z₀.re| + 3) := by
      have hre : (z₀ - 2).re = z₀.re - 2 := by simp
      rw [hre]
      calc t ^ (z₀.re - 2) ≤ t ^ (|z₀.re| + 3) :=
            Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [le_abs_self z₀.re])
        _ ≤ (3 : ℝ) ^ (|z₀.re| + 3) := Real.rpow_le_rpow ht0.le ht.2 (by positivity)
    exact mul_le_mul (hC t ht) gj (Real.rpow_nonneg ht0.le _) hC0
  have aq' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioc (1 : ℝ) 3)) := by
    have hψ : Measurable (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
    have da : Measurable (fun t : ℝ => (t : ℂ) ^ (z₀ - 2) * Complex.log (t : ℂ)) :=
      (aa _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)
    exact (hψ.mul da).aestronglyMeasurable
  have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (1 : ℝ) 3)), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [ht.1]).ne'
    have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w - 2)) ((t : ℂ) ^ (z - 2) * Complex.log (t : ℂ)) z := by
      have := ((hasDerivAt_id z).sub_const 2).const_cpow (Or.inl ht0)
      simpa [mul_comm] using this
    exact h1.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall aq) dy aq' ma ax aw).2.differentiableAt
lemma eo {b : ℝ} (hb : b < 1) :
    ∃ δ : ℝ, 0 < δ /\ DifferentiableOn ℂ E_ext {z : ℂ | z.re < b /\ |z.im| < δ} := by
  have qz (z : ℂ) (hz1 : z ≠ 1) (hg : zetaTimesSubOne (1 - z) ≠ 0) :
      DifferentiableAt ℂ E_ext z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := (differentiableAt_const 1).sub differentiableAt_id
    have hgd : Differentiable ℂ (deriv zetaTimesSubOne) :=
      al.deriv
    have ng : DifferentiableAt ℂ (fun w => -(deriv zetaTimesSubOne (1 - w))) z :=
      (hgd.differentiableAt.comp z h1).neg
    have fz : DifferentiableAt ℂ (fun w => (1 - w) * zetaTimesSubOne (1 - w)) z :=
      h1.mul (al.differentiableAt.comp z h1)
    have ec : (1 - z) * zetaTimesSubOne (1 - z) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hz1.symm) hg
    have na := ng.div fz ec
    have mz := (differentiableAt_const (1 : ℂ)).div h1 (sub_ne_zero.mpr hz1.symm)
    exact (na.sub mz).sub (bl z)
  have dp : Continuous (fun z : ℂ => zetaTimesSubOne (1 - z)) :=
    al.continuous.comp (continuous_const.sub continuous_id)
  have kb : IsOpen {z : ℂ | zetaTimesSubOne (1 - z) ≠ 0} :=
    isOpen_ne.preimage dp
  let K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Icc (0 : ℝ) b
  have cx : K ⊆ {z : ℂ | zetaTimesSubOne (1 - z) ≠ 0} := by
    rintro z ⟨x, hx, rfl⟩
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have heq : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    change zetaTimesSubOne (1 - (x : ℂ)) ≠ 0
    rw [heq]
    exact cm h1x
  classical
  have iw : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have rb : ∀ z ∈ K, ∃ r > 0, Metric.ball z r ⊆ {w : ℂ | zetaTimesSubOne (1 - w) ≠ 0} :=
    fun z hz => Metric.isOpen_iff.mp kb z (cx hz)
  choose r id hr_sub using rb
  let U : ℂ -> Set ℂ := fun z => if hz : z ∈ K then Metric.ball z (r z hz / 2) else ∅
  have jx : ∀ z ∈ K, IsOpen (U z) := fun z hz => by simp [U, hz, Metric.isOpen_ball]
  have hU_cov : K ⊆ ⋃ z ∈ K, U z := fun z hz =>
    Set.mem_biUnion hz (by simp only [U, hz, dite_true]; exact Metric.mem_ball_self (by linarith [id z hz]))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := iw.elim_finite_subcover_image jx hU_cov
  have hne : t.Nonempty \/ b < 0 := by
    by_cases hb0 : 0 ≤ b
    · left
      have h0 : (0 : ℂ) ∈ K := ⟨0, ⟨le_rfl, hb0⟩, by simp⟩
      have de := ht_cov h0
      rw [Set.mem_iUnion₂] at de
      obtain ⟨w, hw, _⟩ := de
      exact ⟨w, hw⟩
    · right; linarith
  rcases hne with ht_ne | hb_neg
  · let tfin : Fs ℂ := ht_fin.toFinset
    have ww : tfin.Nonempty := by
      obtain ⟨w, hw⟩ := ht_ne
      exact ⟨w, ht_fin.mem_toFinset.mpr hw⟩
    let δ : ℝ := tfin.inf' ww (fun z => if hz : z ∈ K then r z hz / 2 else 1)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff]
      intro z hz
      split_ifs with h
      · linarith [id z h]
      · norm_num
    refine ⟨δ, hδ_pos, fun z hz => ?_⟩
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz; linarith
    have hg : zetaTimesSubOne (1 - z) ≠ 0 := by
      by_cases hre : z.re < 0
      · have h1re : 1 < (1 - z).re := by simp; linarith
        rw [ar (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
        exact mul_ne_zero (sub_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp at this; linarith))
          (riemannZeta_ne_zero_of_one_lt_re h1re)
      · have aaq : (z.re : ℂ) ∈ K := ⟨z.re, ⟨not_lt.mp hre, hz.1.le⟩, rfl⟩
        have de := ht_cov aaq
        rw [Set.mem_iUnion₂] at de
        obtain ⟨w, hwt, hball_w⟩ := de
        have kt : w ∈ K := ht_sub hwt
        simp only [U, kt, dite_true] at hball_w
        have hδ_le : δ ≤ r w kt / 2 := by
          have := Finset.inf'_le (f := fun u => if hu : u ∈ K then r u hu / 2 else 1) (ht_fin.mem_toFinset.mpr hwt)
          exact this.trans_eq (by simp [kt])
        have yu : dist z w < r w kt := by
          calc dist z w ≤ dist z (z.re : ℂ) + dist (z.re : ℂ) w := dist_triangle _ _ _
            _ = |z.im| + dist (z.re : ℂ) w := by
                congr 1
                rw [Complex.dist_eq]
                have cx : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
                  apply Complex.ext <;> simp
                rw [cx, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
            _ < δ + r w kt / 2 := add_lt_add hz.2 (Metric.mem_ball.mp hball_w)
            _ ≤ r w kt / 2 + r w kt / 2 := by linarith
            _ = r w kt := by ring
        exact hr_sub w kt yu
    exact (qz z hz1 hg).differentiableWithinAt
  · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
    have hre : z.re < 0 := lt_trans hz.1 hb_neg
    have hz1 : z ≠ 1 := by intro h; rw [h] at hre; norm_num at hre
    have h1re : 1 < (1 - z).re := by simp; linarith
    have hg : zetaTimesSubOne (1 - z) ≠ 0 := by
      rw [ar (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
      exact mul_ne_zero (sub_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp at this; linarith))
        (riemannZeta_ne_zero_of_one_lt_re h1re)
    exact (qz z hz1 hg).differentiableWithinAt
lemma ef {b δ : ℝ} (hδ : 0 < δ) {f : ℂ -> ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | z.re < b /\ |z.im| < δ})
    {x₀ : ℝ} (hx₀ : x₀ < b) :
    ∃ P : ℂ -> ℂ, P (x₀ : ℂ) = 0 /\
      ∀ z : ℂ, z.re < b -> |z.im| < δ -> HasDerivAt P (f z) z := by
  let S : Set ℂ := {z : ℂ | z.re < b /\ |z.im| < δ}
  have cc : IsOpen S :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have qy : ∀ z ∈ S, DifferentiableAt ℂ f z := fun z hz => hf.differentiableAt (cc.mem_nhds hz)
  have kz : ContinuousOn f S := hf.continuousOn
  have hf'_cont : ContinuousOn (deriv f) S :=
    (hf.analyticOnNhd cc).deriv.continuousOn
  let P : ℂ -> ℂ := fun z =>
    (∫ t in x₀..z.re, f (t : ℂ)) + Complex.I * (∫ s in (0 : ℝ)..z.im, f ((z.re : ℂ) + (s : ℂ) * Complex.I))
  refine ⟨P, by simp [P], fun z hzb hzim => ?_⟩
  have hzS : z ∈ S := ⟨hzb, hzim⟩
  have hA : HasDerivAt (fun x : ℝ => ∫ t in x₀..x, f (t : ℂ)) (f (z.re : ℂ)) z.re := by
    have pt : ContinuousOn (fun t : ℝ => f (t : ℂ)) (Set.Iio b) :=
      kz.comp Complex.continuous_ofReal.continuousOn (fun t ht => ⟨by simpa using ht, by simpa using hδ⟩)
    have de : Set.Iio b ∈ 𝓝 z.re := isOpen_Iio.mem_nhds hzb
    have lv : IntervalIntegrable (fun t : ℝ => f (t : ℂ)) volume x₀ z.re := by
      refine (pt.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.mem_Iio]
      have nk : t ≤ max x₀ z.re := (Set.mem_uIcc.mp ht).elim (fun h => h.2.trans (le_max_right _ _))
        (fun h => h.2.trans (le_max_left _ _))
      exact lt_of_le_of_lt nk (max_lt hx₀ hzb)
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => f (t : ℂ)) (𝓝 z.re) volume :=
      pt.stronglyMeasurableAtFilter isOpen_Iio z.re hzb
    exact intervalIntegral.integral_hasDerivAt_right lv hsm (pt.continuousAt de)
  have hB : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..z.im, f ((x : ℂ) + (s : ℂ) * Complex.I))
      (∫ s in (0 : ℝ)..z.im, deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I)) z.re := by
    set ε : ℝ := (b - z.re) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have ju : ∀ x ∈ Metric.closedBall z.re ε, ∀ s ∈ Set.uIcc (0 : ℝ) z.im,
        ((x : ℂ) + (s : ℂ) * Complex.I) ∈ S := by
      intro x hx s hs
      have hxre : x < b := by
        have h1 : |x - z.re| ≤ ε := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx
        dsimp [ε] at h1
        linarith [(abs_le.mp h1).2]
      have sh : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      refine ⟨by simpa using hxre, by simpa using sh⟩
    have wa : IsCompact (Metric.closedBall z.re ε ×ˢ Set.uIcc (0 : ℝ) z.im) :=
      (isCompact_closedBall _ _).prod isCompact_uIcc
    have acg : ContinuousOn (fun p : ℝ × ℝ => ‖deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
        (Metric.closedBall z.re ε ×ˢ Set.uIcc (0 : ℝ) z.im) := by
      refine continuous_norm.comp_continuousOn ?_
      refine hf'_cont.comp (by fun_prop) fun p hp => ju p.1 hp.1 p.2 hp.2
    obtain ⟨M, hM⟩ := wa.exists_bound_of_continuousOn acg
    have aax : ∀ᶠ (x : ℝ) in 𝓝 z.re, AEStronglyMeasurable (fun s : ℝ => f ((x : ℂ) + (s : ℂ) * Complex.I))
        (volume.restrict (Set.uIoc 0 z.im)) := by
      filter_upwards [Metric.ball_mem_nhds z.re hε] with x hx
      have hc : ContinuousOn (fun s : ℝ => f ((x : ℂ) + (s : ℂ) * Complex.I)) (Set.uIcc 0 z.im) :=
        kz.comp (by fun_prop) fun s hs => ju x (Metric.ball_subset_closedBall hx) s hs
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have hint_z : IntervalIntegrable (fun s : ℝ => f ((z.re : ℂ) + (s : ℂ) * Complex.I)) volume 0 z.im :=
      (kz.comp (by fun_prop) fun s hs => ju z.re (Metric.mem_closedBall_self hε.le) s hs).intervalIntegrable
    have aay : AEStronglyMeasurable (fun s : ℝ => deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I))
        (volume.restrict (Set.uIoc 0 z.im)) :=
      ((hf'_cont.comp (by fun_prop) fun s hs => ju z.re (Metric.mem_closedBall_self hε.le) s hs).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have bp : ∀ᵐ (s : ℝ) ∂volume, s ∈ Set.uIoc 0 z.im -> ∀ x ∈ Metric.ball z.re ε,
        ‖deriv f ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M := by
      refine Filter.Eventually.of_forall fun s hs x hx => ?_
      have h1 := hM (x, s) ⟨Metric.ball_subset_closedBall hx, Set.uIoc_subset_uIcc hs⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h1
    have yy : ∀ᵐ (s : ℝ) ∂volume, s ∈ Set.uIoc 0 z.im -> ∀ x ∈ Metric.ball z.re ε,
        HasDerivAt (fun u : ℝ => f ((u : ℂ) + (s : ℂ) * Complex.I))
          (deriv f ((x : ℂ) + (s : ℂ) * Complex.I)) x := by
      refine Filter.Eventually.of_forall fun s hs x hx => ?_
      have hxs : ((x : ℂ) + (s : ℂ) * Complex.I) ∈ S :=
        ju x (Metric.ball_subset_closedBall hx) s (Set.uIoc_subset_uIcc hs)
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + (s : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((s : ℂ) * Complex.I)
      have h2 := ((qy _ hxs).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      simpa [Function.comp_def] using h2
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z.re hε) aax hint_z aay bp intervalIntegrable_const yy).2
  have hFTC : Complex.I * (∫ s in (0 : ℝ)..z.im, deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I)) =
      f z - f (z.re : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have nr : ∀ s ∈ Set.uIcc (0 : ℝ) z.im,
        HasDerivAt (fun u : ℝ => f ((z.re : ℂ) + (u : ℂ) * Complex.I))
          (Complex.I * deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I)) s := by
      intro s hs
      have sh : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      have hzs : ((z.re : ℂ) + (s : ℂ) * Complex.I) ∈ S := ⟨by simpa using hzb, by simpa using sh⟩
      have h1 : HasDerivAt (fun u : ℝ => (z.re : ℂ) + (u : ℂ) * Complex.I) Complex.I s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (z.re : ℂ)
      have h2 := ((qy _ hzs).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
      simpa [Function.comp_def, mul_comm] using h2
    have hint_d : IntervalIntegrable (fun s : ℝ => Complex.I * deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I))
        volume 0 z.im := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (hf'_cont.comp (by fun_prop) fun s hs => ?_)
      have sh : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      exact ⟨by simpa using hzb, by simpa using sh⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt nr hint_d]
    have xg : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    simp [xg]
  rw [hasDerivAt_iff_isLittleO]
  have hB' : HasDerivAt (fun x : ℝ => P ((x : ℂ) + (z.im : ℂ) * Complex.I)) (f z) z.re := by
    have h1 := hA.fun_add (hB.const_mul Complex.I)
    have lw : (fun x : ℝ => P ((x : ℂ) + (z.im : ℂ) * Complex.I)) =
        fun x : ℝ => (∫ t in x₀..x, f (t : ℂ)) + Complex.I * (∫ s in (0 : ℝ)..z.im, f ((x : ℂ) + (s : ℂ) * Complex.I)) := by
      ext x; simp [P]
    rw [lw]
    exact h1.congr_deriv (by rw [hFTC]; ring)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have vw : ContinuousAt f z := (qy z hzS).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp vw (c / 2) (by linarith)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp cc z hzS
  have hB_lo := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hB') (by linarith : 0 < c / 2)
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp hB_lo
  set r : ℝ := min r₁ (min r₂ r₃)
  have id : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  filter_upwards [Metric.ball_mem_nhds z id] with w hw
  have nn : ‖w - z‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
  have hdx : |w.re - z.re| ≤ ‖w - z‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
  have hdy : |w.im - z.im| ≤ ‖w - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  let m : ℂ := (w.re : ℂ) + (z.im : ℂ) * Complex.I
  have hvert : ‖P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z‖ ≤ (c / 2) * |w.im - z.im| := by
    have hhint (s : ℝ) (hs : s ∈ Set.uIcc z.im w.im) : ((w.re : ℂ) + (s : ℂ) * Complex.I) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have h2 : |s - z.im| ≤ |w.im - z.im| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have h3 : ‖((w.re : ℂ) + (s : ℂ) * Complex.I) - z‖ ≤ ‖w - z‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, add_zero, mul_one, zero_add]
        have hsq : (s - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := sq_le_sq.mpr h2
        nlinarith
      exact lt_of_le_of_lt h3 nn
    have gr : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume 0 z.im := by
      refine ContinuousOn.intervalIntegrable (kz.comp (by fun_prop) fun s hs => ?_)
      have hw_r2 : w ∈ Metric.ball z r₂ := by
        rw [Metric.mem_ball, Complex.dist_eq]
        exact lt_of_lt_of_le nn (min_le_right _ _ |>.trans (min_le_left _ _))
      have hre_w : w.re < b := (hr₂ hw_r2).1
      have sh : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      exact ⟨by simpa using hre_w, by simpa using sh⟩
    have hq : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume z.im w.im :=
      ContinuousOn.intervalIntegrable (kz.comp (by fun_prop) fun s hs =>
        hr₂ (lt_of_lt_of_le (Metric.mem_ball.mp (hhint s hs)) (min_le_right _ _ |>.trans (min_le_left _ _))))
    have abw : P w - P m = Complex.I * (∫ s in z.im..w.im, f ((w.re : ℂ) + (s : ℂ) * Complex.I)) := by
      have hm_re : m.re = w.re := by simp [m]
      have hm_im : m.im = z.im := by simp [m]
      dsimp only [P]
      rw [hm_re, hm_im, ← intervalIntegral.integral_add_adjacent_intervals gr hq]
      ring
    have te : ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z =
        Complex.I * (∫ _s in z.im..w.im, f z) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]; ring
    rw [abw, te, ← mul_sub, ← intervalIntegral.integral_sub hq intervalIntegrable_const,
      norm_mul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2) fun s hs => ?_
    have de := hhint s (Set.uIoc_subset_uIcc hs)
    have hlt : dist ((w.re : ℂ) + (s : ℂ) * Complex.I) z < r₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp de) (min_le_left _ _)
    exact (by simpa [Complex.dist_eq] using hr₁ hlt : ‖f ((w.re : ℂ) + (s : ℂ) * Complex.I) - f z‖ < c / 2).le
  have ta : ‖P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z‖ ≤ (c / 2) * |w.re - z.re| := by
    have yv : dist w.re z.re < r₃ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hdx (lt_of_lt_of_le nn (min_le_right _ _ |>.trans (min_le_right _ _)))
    have h1 := hr₃ yv
    have xg : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    simpa [m, xg, Real.norm_eq_abs, Complex.real_smul] using h1
  have dr : P w - P z - (w - z) • f z =
      (P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z) +
      (P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z) := by
    rw [smul_eq_mul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + ((w.im - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  rw [dr]
  calc ‖(P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z) +
        (P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z)‖
      ≤ ‖P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z‖ +
        ‖P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z‖ := norm_add_le _ _
    _ ≤ (c / 2) * |w.im - z.im| + (c / 2) * |w.re - z.re| := add_le_add hvert ta
    _ ≤ (c / 2) * ‖w - z‖ + (c / 2) * ‖w - z‖ := by
        nlinarith [hdx, hdy]
    _ = c * ‖w - z‖ := by ring
noncomputable def nicolasK (t : ℝ) : ℝ :=
  (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
noncomputable def nicolasJ (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, nicolasK t
noncomputable def nicolasM (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)
noncomputable def nicolasT (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (nicolasK t : ℂ)
noncomputable def nicolasE (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
lemma bi {x : ℝ} (hx : 3 ≤ x) :
    IntegrableOn nicolasK (Set.Ioc (3 : ℝ) x) := by
  have hψ : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume 3 x :=
    (Chebyshev.psi_mono.intervalIntegrable).sub (continuous_id.intervalIntegrable _ _)
  have pe : ContinuousOn (fun t : ℝ => (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2) (Set.uIcc 3 x) := by
    intro t ht
    have ht3 : 3 ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have jp : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : ContinuousAt (fun u : ℝ => (1 / Real.log u + 1 / (Real.log u) ^ 2) / u ^ 2) t := by
      have eb : ContinuousAt Real.log t := Real.continuousAt_log ht0
      exact (((continuousAt_const.div eb jp).add
        (continuousAt_const.div (eb.pow 2) (pow_ne_zero 2 jp))).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht0))
    exact h1.continuousWithinAt
  have ig := hψ.mul_continuousOn pe
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp ig
lemma cn (jn : ¬ IntegrableOn nicolasK (Set.Ioi (3 : ℝ)))
    {x : ℝ} (hx : 3 ≤ x) : nicolasJ x = 0 := by
  have sr : ¬ IntegrableOn nicolasK (Set.Ioi x) := by
    intro dx
    apply jn
    have sa : Set.Ioc (3 : ℝ) x ∪ Set.Ioi x = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hx
    rw [← sa]
    exact (bi hx).union dx
  exact MeasureTheory.integral_undef sr
lemma ay (t : ℝ) (ht : 1 ≤ t) :
    |Chebyshev.psi t - t| ≤ (Real.log 4 + 5) * t := by
  have h1 := Chebyshev.psi_nonneg t
  have h2 := Chebyshev.psi_le_const_mul_self (by linarith : 0 ≤ t)
  rw [abs_le]
  constructor
  · linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  · linarith
lemma ch (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C /\ ∀ t : ℝ, 1 ≤ t -> (Real.log t) ^ n ≤ C * t ^ α := by
  refine ⟨(n.factorial : ℝ) / α ^ n, by positivity, fun t ht => ?_⟩
  have jp : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : (α * Real.log t) ^ n / (n.factorial : ℝ) ≤ Real.exp (α * Real.log t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have ii : Real.exp (α * Real.log t) = t ^ α := by
    rw [mul_comm, Real.rpow_def_of_pos (by linarith)]
  rw [ii, mul_pow, div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith
lemma bn (f : ℝ -> ℝ) (μ : Measure ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)
lemma au : Measurable nicolasK := by
  have h1 : Measurable (fun t : ℝ => Chebyshev.psi t - t) :=
    Chebyshev.psi_mono.measurable.sub measurable_id
  have eb : Measurable (fun t : ℝ => Real.log t) := Real.measurable_log
  have ot : Measurable (fun t : ℝ => (Real.log t) ^ 2) := eb.pow_const 2
  have ng : Measurable (fun t : ℝ => 1 / Real.log t + 1 / (Real.log t) ^ 2) :=
    (measurable_const.div eb).add (measurable_const.div ot)
  have fz : Measurable (fun t : ℝ => t ^ 2) := (continuous_pow 2 : Continuous (fun t : ℝ => t ^ 2)).measurable
  exact h1.mul (ng.div fz)
lemma af (n : ℕ) {σ : ℝ} (hσ : σ < 0) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => (Real.log t) ^ n * t ^ (σ - 1)) (Set.Ioi a) := by
  obtain ⟨C, hC, eb⟩ := ch n (α := -σ / 2) (by linarith)
  have lt : IntegrableOn (fun t : ℝ => C * t ^ (σ / 2 - 1)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : σ / 2 - 1 < -1) (by linarith : 0 < a)).const_mul C
  refine lt.mono' ?_ ?_
  · have h0 : Measurable (fun t : ℝ => (Real.log t) ^ n) := Real.measurable_log.pow_const n
    have h1 : Measurable (fun t : ℝ => t ^ (σ - 1)) := measurable_id.pow_const (σ - 1)
    exact (h0.mul h1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (ha.trans ht).le
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg ht1) n) (Real.rpow_nonneg ht0.le _))]
    calc (Real.log t) ^ n * t ^ (σ - 1)
        ≤ (C * t ^ (-σ / 2)) * t ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (eb t ht1) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ (-σ / 2) * t ^ (σ - 1)) := by ring
      _ = C * t ^ (σ / 2 - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
lemma ct {z : ℂ} (hz : z.re < 0) : nicolasE z = E_ext z := by
  let s : ℂ := 1 - z
  have gq : 1 < s.re := by simp [s]; linarith
  have si : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_ne1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log 4 + 4, Filter.eventually_ge_atTop 1 |>.mono fun n hn => ?_⟩
    have ka : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun k hk jn => ?_
      have hk0 : k = 0 := by simp only [Finset.mem_Icc] at hk jn; omega
      simp [hk0]
    rw [ka, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n)
    (r := 1) zero_le_one gq hO (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  have qb : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s := by
    simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div gq
  have hψ_int : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) =
      -deriv riemannZeta s / (s * riemannZeta s) := by
    have pr : (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
        (t : ℂ) ^ (-(s + 1))) = ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ka : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi t := by
        rw [Chebyshev.psi_eq_sum_Icc]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn jn => ?_
        have hn0 : n = 0 := by simp only [Finset.mem_Icc] at hn jn; omega
        simp [hn0]
      rw [← Complex.ofReal_sum, ka, show -(s + 1) = z - 2 by dsimp [s]; ring]
    rw [pr] at hL
    have hL' : -deriv riemannZeta s / riemannZeta s =
        s * ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) := by
      simpa [qb] using hL
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re gq
    rw [eq_div_iff (mul_ne_zero si hζ)]
    have h1 := congrArg (fun w => w * riemannZeta s) hL'
    rw [div_mul_cancel₀ _ hζ] at h1
    linear_combination -h1
  have sb : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (z - 2) = -(1 / z) := by
    have heq : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : (t : ℂ) * (t : ℂ) ^ (z - 2) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (z - 2) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ ht0]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have h1 := integral_Ioi_cpow_of_lt (a := z - 1) (c := (1 : ℝ)) (by simp; linarith) zero_lt_one
    simpa [sub_add_cancel, neg_div, one_div] using h1
  have hint_ψ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) zero_lt_one).const_mul (Real.log 4 + 4)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp Chebyshev.psi_mono.measurable).mul
        (aa _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg t),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      calc Chebyshev.psi t * t ^ (z.re - 2)
          ≤ ((Real.log 4 + 4) * t) * t ^ (z.re - 2) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht0.le) (Real.rpow_nonneg ht0.le _)
        _ = (Real.log 4 + 4) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
        _ = (Real.log 4 + 4) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have nl : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) zero_lt_one).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.mul
        (aa _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      exact le_of_eq (by rw [← Real.rpow_one_add' ht0.le (by linarith : (1 : ℝ) + (z.re - 2) ≠ 0)]; congr 1; ring)
  have iv : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    have heq : (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
        (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2)) - (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) := by
      ext t; simp [Pi.sub_apply, sub_mul]
    rw [heq]
    exact hint_ψ.sub nl
  have dr : (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
      (∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) +
      nicolasE z := by
    have hu : Set.Ioc (1 : ℝ) 3 ∪ Set.Ioi (3 : ℝ) = Set.Ioi (1 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    have no : Disjoint (Set.Ioc (1 : ℝ) 3) (Set.Ioi (3 : ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [← hu, setIntegral_union no measurableSet_Ioi
      (iv.mono_set (Set.Ioc_subset_Ioi_self)) (iv.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    rfl
  have yp : ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) =
      -deriv riemannZeta s / (s * riemannZeta s) + 1 / z := by
    have heq : (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
        fun t => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) - (t : ℂ) * (t : ℂ) ^ (z - 2) := by
      ext t; push_cast; ring
    rw [heq, integral_sub hint_ψ nl, hψ_int, sb]; ring
  rw [bs hz0 hz1 (riemannZeta_ne_zero_of_one_lt_re gq)]
  change nicolasE z = -deriv riemannZeta s / (s * riemannZeta s) + 1 / z -
    ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
  linear_combination yp - dr
lemma cz {z : ℂ} (hz : z.re < 0) :
    HasDerivAt nicolasE (∫ t in Set.Ioi (3 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) *
      (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ)) z := by
  set ε : ℝ := -z.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have aq (w : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2)) (volume.restrict (Set.Ioi (3 : ℝ))) :=
    ((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
      (aa _)).aestronglyMeasurable
  have dy : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul
      (Real.log 4 + 5)).mono' (aq z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (z - 2).re = z.re - 2 := by simp
    rw [hre]
    calc |Chebyshev.psi t - t| * t ^ (z.re - 2)
        ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) :=
          mul_le_mul_of_nonneg_right (ay t (by linarith [Set.mem_Ioi.mp ht])) (Real.rpow_nonneg ht0.le _)
      _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have aq' : AEStronglyMeasurable
      (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
      (volume.restrict (Set.Ioi (3 : ℝ))) :=
    (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
      (aa _)).mul
      (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  have ax : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * (Real.log t ^ 1 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
      (af 1 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul (Real.log 4 + 5)
    simpa only [pow_one] using h1
  have bp : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
      ‖((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)‖ ≤
      (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    have lm : w.re ≤ -ε := by
      have h1 : |w.re - z.re| < ε := by
        calc |w.re - z.re| = |(w - z).re| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
          _ = dist w z := (Complex.dist_eq w z).symm
          _ < ε := Metric.mem_ball.mp hw
      dsimp [ε] at h1 ⊢
      linarith [(abs_lt.mp h1).2]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have hre : (w - 2).re = w.re - 2 := by simp
    rw [hre]
    calc |Chebyshev.psi t - t| * t ^ (w.re - 2) * Real.log t
        ≤ ((Real.log 4 + 5) * t) * t ^ (-ε - 2) * Real.log t := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg ht1.le)
          exact mul_le_mul (ay t ht1.le)
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = (Real.log 4 + 5) * (Real.log t * (t ^ (1 : ℝ) * t ^ (-ε - 2))) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3; ring
  have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
      HasDerivAt (fun u : ℂ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (u - 2))
        (((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
    have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ (u - 2)) ((t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)) w := by
      have := ((hasDerivAt_id w).sub_const 2).const_cpow (Or.inl ht0)
      simpa [mul_comm] using this
    simpa [mul_assoc] using h1.const_mul (((Chebyshev.psi t - t : ℝ) : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2
lemma aj {z : ℂ} (hz : z.re < 0) :
    HasDerivAt nicolasT (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) z /\
    HasDerivAt (fun w => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
      (deriv nicolasE z + nicolasE z) z := by
  set ε : ℝ := -z.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have fb (t : ℝ) (ht : 3 < t) : |nicolasK t| ≤ (Real.log 4 + 5) * (2 / (Real.log 3 * t)) := by
    have ht0 : 0 < t := by linarith
    have qq : 1 < Real.log 3 := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) this
    have kw : Real.log 3 < Real.log t := Real.log_lt_log (by norm_num) ht
    have xy : 1 < Real.log t := qq.trans kw
    have mx : 0 ≤ (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2 := by positivity
    dsimp only [nicolasK]
    rw [abs_mul, abs_of_nonneg mx]
    have og : 1 / Real.log t + 1 / (Real.log t) ^ 2 ≤ 2 / Real.log 3 := by
      have h1 : 1 / Real.log t ≤ 1 / Real.log 3 := one_div_le_one_div_of_le (by linarith) kw.le
      have h2 : 1 / (Real.log t) ^ 2 ≤ 1 / Real.log 3 := by
        refine one_div_le_one_div_of_le (by linarith) ?_
        nlinarith
      have h3 : 1 / Real.log 3 + 1 / Real.log 3 = 2 / Real.log 3 := by ring
      linarith
    calc |Chebyshev.psi t - t| * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
        ≤ ((Real.log 4 + 5) * t) * ((2 / Real.log 3) / t ^ 2) :=
          mul_le_mul (ay t (by linarith))
            (div_le_div_of_nonneg_right og (sq_nonneg t)) mx (by positivity)
      _ = (Real.log 4 + 5) * (2 / (Real.log 3 * t)) := by field_simp [ht0.ne']
  have di : Measurable nicolasK := au
  have hT1 : HasDerivAt nicolasT
      (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) z := by
    have aq (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      ((aa _).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    let hC : ℝ := (Real.log 4 + 5) * (2 / Real.log 3)
    have dy : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul hC).mono'
        (aq z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      calc t ^ z.re * |nicolasK t|
          ≤ t ^ z.re * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) :=
            mul_le_mul_of_nonneg_left (fb t ht) (Real.rpow_nonneg ht0.le _)
        _ = hC * (t ^ z.re * t ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2
    have aq' : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((aa _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    have ax : IntegrableOn (fun t : ℝ => hC * (Real.log t * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => hC * (Real.log t ^ 1 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
        (af 1 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul hC
      simpa only [pow_one] using h1
    have bp : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        ‖(t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ)‖ ≤ hC * (Real.log t * t ^ (-ε - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      have lm : w.re ≤ -ε := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        dsimp [ε] at h1 ⊢
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ w.re * Real.log t * |nicolasK t|
          ≤ t ^ (-ε) * Real.log t * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) := by
            refine mul_le_mul ?_ (fb t ht) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le))
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1.le lm) (Real.log_nonneg ht1.le)
        _ = hC * (Real.log t * (t ^ (-ε) * t ^ (-1 : ℝ))) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (t : ℂ) ^ u * (nicolasK t : ℂ))
          ((t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ u) ((t : ℂ) ^ w * Complex.log (t : ℂ)) w := by
        simpa [mul_comm] using (hasDerivAt_id w).const_cpow (Or.inl ht0)
      exact h1.mul_const _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2
  have hT2 : HasDerivAt (fun w => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
      (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)) z := by
    let hC : ℝ := (Real.log 4 + 5) * (2 / Real.log 3)
    have aq (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((aa _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    have dy : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine ((af 1 (σ := z.re) hz (a := 3) (by norm_num)).const_mul hC).mono'
        (aq z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ z.re * Real.log t * |nicolasK t|
          ≤ t ^ z.re * Real.log t * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) :=
            mul_le_mul_of_nonneg_left (fb t ht) (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le))
        _ = hC * (Real.log t ^ 1 * (t ^ z.re * t ^ (-1 : ℝ))) := by
            rw [pow_one, Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t ^ 1 * t ^ (z.re - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have aq' : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((aa _).mul
        ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const 2)).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    have ax : IntegrableOn (fun t : ℝ => hC * (Real.log t ^ 2 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
      (af 2 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul hC
    have bp : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        ‖(t : ℂ) ^ w * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)‖ ≤ hC * (Real.log t ^ 2 * t ^ (-ε - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      have lm : w.re ≤ -ε := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        dsimp [ε] at h1 ⊢
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ w.re * Real.log t ^ 2 * |nicolasK t|
          ≤ t ^ (-ε) * Real.log t ^ 2 * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) := by
            refine mul_le_mul ?_ (fb t ht) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (sq_nonneg _))
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1.le lm) (sq_nonneg _)
        _ = hC * (Real.log t ^ 2 * (t ^ (-ε) * t ^ (-1 : ℝ))) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t ^ 2 * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ))
          ((t : ℂ) ^ w * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ u) ((t : ℂ) ^ w * Complex.log (t : ℂ)) w := by
        simpa [mul_comm] using (hasDerivAt_id w).const_cpow (Or.inl ht0)
      have h2 := (h1.mul_const (Complex.log (t : ℂ))).mul_const (nicolasK t : ℂ)
      exact h2.congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2
  have halg : ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ) =
      deriv nicolasE z + nicolasE z := by
    rw [(cz hz).deriv]
    have heq : EqOn (fun t : ℝ => (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ))
        (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ) +
          ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
      have sc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have jp : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])).ne'
      have da : (t : ℂ) ^ z = (t : ℂ) ^ (z - 2) * (t : ℂ) ^ 2 := by
        rw [← Complex.cpow_natCast (t : ℂ) 2, ← Complex.cpow_add _ _ sc]
        congr 1; ring
      dsimp only [nicolasK]
      rw [← Complex.ofReal_log ht0.le, da]
      push_cast
      field_simp [sc, jp]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have gr : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
        (Set.Ioi (3 : ℝ)) := by
      refine ((af 1 (σ := z.re) hz (a := 3) (by norm_num)).const_mul (Real.log 4 + 5)).mono' ?_ ?_
      · exact (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
          (aa _)).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
        have hre : (z - 2).re = z.re - 2 := by simp
        rw [hre]
        calc |Chebyshev.psi t - t| * t ^ (z.re - 2) * Real.log t
            ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) * Real.log t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ay t ht1.le)
                (Real.rpow_nonneg ht0.le _)) (Real.log_nonneg ht1.le)
          _ = (Real.log 4 + 5) * (Real.log t ^ 1 * (t ^ (1 : ℝ) * t ^ (z.re - 2))) := by
              rw [pow_one, Real.rpow_one]; ring
          _ = (Real.log 4 + 5) * (Real.log t ^ 1 * t ^ (z.re - 1)) := by
              rw [← Real.rpow_add ht0]; congr 3; ring
    have hq : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul
        (Real.log 4 + 5)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
          (aa _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (z - 2).re = z.re - 2 := by simp
        rw [hre]
        calc |Chebyshev.psi t - t| * t ^ (z.re - 2)
            ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) :=
              mul_le_mul_of_nonneg_right (ay t (by linarith [Set.mem_Ioi.mp ht])) (Real.rpow_nonneg ht0.le _)
          _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
          _ = (Real.log 4 + 5) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
    exact integral_add gr hq
  exact ⟨hT1, halg ▸ hT2⟩
lemma gb (hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))) {z : ℂ} (hz : z.re < 0) :
    z * nicolasM z = nicolasT z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  let μ : Measure ℝ := volume.restrict (Set.Ioi (3 : ℝ))
  let F : ℝ × ℝ -> ℂ := fun p => if p.1 < p.2 then z * (p.1 : ℂ) ^ (z - 1) * (nicolasK p.2 : ℂ) else 0
  have ed' : Measurable F := by
    have di : Measurable nicolasK := au
    have nd : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd |>.measurableSet
    have hg : Measurable (fun p : ℝ × ℝ => z * (p.1 : ℂ) ^ (z - 1) * (nicolasK p.2 : ℂ)) :=
      (measurable_const.mul ((aa _).comp measurable_fst)).mul
        ((Complex.continuous_ofReal.measurable.comp di).comp measurable_snd)
    exact hg.piecewise nd measurable_const
  have ed : AEStronglyMeasurable F (μ.prod μ) := ed'.aestronglyMeasurable
  have nz : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff ed]
    have bp (x : ℝ) (hx : 3 < x) :
        ∫ t, ‖F (x, t)‖ ∂μ ≤ ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
      have hx0 : 0 < x := by linarith
      have dx : Integrable (fun t => ‖z‖ * x ^ (z.re - 1) * |nicolasK t|) μ :=
        hk_int.norm.const_mul (‖z‖ * x ^ (z.re - 1))
      calc ∫ t, ‖F (x, t)‖ ∂μ
          ≤ ∫ t, ‖z‖ * x ^ (z.re - 1) * |nicolasK t| ∂μ := by
            refine integral_mono_ae ?_ dx ?_
            · refine dx.mono' ((ed'.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              dsimp only [F]
              split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
                  Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
                simp [Complex.sub_re]
              · simp; positivity
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              dsimp only [F]
              split_ifs
              · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
                  Complex.norm_real, Real.norm_eq_abs]
                simp [Complex.sub_re]
              · simp; positivity
        _ = ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
            rw [integral_const_mul]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have dx : Integrable (fun t => ‖z‖ * x ^ (z.re - 1) * |nicolasK t|) μ :=
        hk_int.norm.const_mul (‖z‖ * x ^ (z.re - 1))
      refine dx.mono' ((ed'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      dsimp only [F]
      split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.norm_real, Real.norm_eq_abs]
        simp [Complex.sub_re]
      · simp; positivity
    · have ki : Integrable (fun x : ℝ => ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|) μ :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul ‖z‖).mul_const _
      refine ki.mono' ?_ ?_
      · exact ed.norm.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact bp x hx
  have qd : ∫ x, (∫ t, F (x, t) ∂μ) ∂μ = z * nicolasM z := by
    rw [nicolasM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have gs : ∫ t, F (x, t) ∂μ = z * (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
      have h1 : (fun t : ℝ => F (x, t)) = (Set.Ioi x).indicator (fun t => z * (x : ℂ) ^ (z - 1) * (nicolasK t : ℂ)) := by
        ext t; simp [F, Set.indicator, Set.mem_Ioi]
      rw [h1, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp hx).le),
        integral_const_mul, bn]
      rfl
    rw [gs]; ring
  have tl : ∫ t, (∫ x, F (x, t) ∂μ) ∂μ = nicolasT z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ) := by
    have gs (t : ℝ) (ht : 3 < t) :
        ∫ x, F (x, t) ∂μ = ((t : ℂ) ^ z - (3 : ℂ) ^ z) * (nicolasK t : ℂ) := by
      have h1 : (fun x : ℝ => F (x, t)) = (Set.Iio t).indicator (fun x => z * (x : ℂ) ^ (z - 1) * (nicolasK t : ℂ)) := by
        ext x; simp [F, Set.indicator, Set.mem_Iio]
      rw [h1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi, integral_mul_const]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      have nr : ∀ x ∈ Set.uIcc (3 : ℝ) t, HasDerivAt (fun u : ℝ => (u : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
        intro x hx
        have hx0 : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have nc : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx0)
        simpa using ((hasDerivAt_id (x : ℂ)).cpow_const (c := z) nc).comp_ofReal
      have dx : IntervalIntegrable (fun x : ℝ => z * (x : ℂ) ^ (z - 1)) volume 3 t := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx => ?_)
        have hx0 : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        exact Or.inl (by simpa using hx0)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt nr dx
    have ca : ∫ t, (∫ x, F (x, t) ∂μ) ∂μ =
        ∫ t in Set.Ioi (3 : ℝ), ((t : ℂ) ^ z * (nicolasK t : ℂ) - (3 : ℂ) ^ z * (nicolasK t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [gs t ht]; ring
    rw [ca]
    have gr : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine hk_int.norm.mono' ?_ ?_
      · exact ((aa _).mul
          (Complex.continuous_ofReal.measurable.comp au)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
        have hle : t ^ z.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 hz.le
        simpa using mul_le_mul_of_nonneg_right hle (abs_nonneg (nicolasK t))
    have hq : IntegrableOn (fun t : ℝ => (3 : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) :=
      (hk_int.ofReal).const_mul ((3 : ℂ) ^ z)
    rw [integral_sub gr hq, integral_const_mul, bn]
    rfl
  rw [← qd, ← tl]
  exact MeasureTheory.integral_integral_swap nz
lemma jg (hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))) :
    Tendsto (fun x : ℝ => nicolasT (x : ℂ)) (𝓝[<] 0) (𝓝 (nicolasJ 3 : ℂ)) := by
  have h1 : (nicolasJ 3 : ℂ) = ∫ t in Set.Ioi (3 : ℝ), (nicolasK t : ℂ) := by
    rw [nicolasJ, ← bn]
  rw [h1]
  have di : Measurable nicolasK := au
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |nicolasK t|) ?_ ?_ hk_int.norm ?_
  · exact Filter.Eventually.of_forall fun x =>
      ((aa _).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    have hle : t ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (Set.mem_Iio.mp hx).le
    simpa using mul_le_mul_of_nonneg_right hle (abs_nonneg (nicolasK t))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
    have sc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have dp : Continuous (fun x : ℝ => (t : ℂ) ^ (x : ℂ) * (nicolasK t : ℂ)) :=
      (Complex.continuous_ofReal.const_cpow (Or.inl sc)).mul continuous_const
    simpa [Complex.cpow_zero] using (dp.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
lemma io {X c' : ℝ} (hX : 1 < X) {g : ℝ -> ℝ}
    (hg_meas : Measurable g) (ew : ∀ x : ℝ, X < x -> 0 ≤ g x)
    (hg_int : IntegrableOn (fun x : ℝ => x ^ (c' - 1) * g x) (Set.Ioi X)) :
    ∀ (n : ℕ) (z : ℂ), z.re < c' ->
      iteratedDeriv n (fun w : ℂ => ∫ x in Set.Ioi X, (x : ℂ) ^ (w - 1) * (g x : ℂ)) z =
      ∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (z - 1) * (g x : ℂ) := by
  have yi (n : ℕ) {r : ℝ} (hr : r < c') :
      IntegrableOn (fun x : ℝ => (Real.log x) ^ n * x ^ (r - 1) * g x) (Set.Ioi X) := by
    obtain ⟨C, hC, eb⟩ := ch n (α := c' - r) (by linarith)
    refine (hg_int.const_mul C).mono' ?_ ?_
    · have h0 : Measurable (fun x : ℝ => (Real.log x) ^ n) := Real.measurable_log.pow_const n
      have h1 : Measurable (fun x : ℝ => x ^ (r - 1)) := measurable_id.pow_const (r - 1)
      exact ((h0.mul h1).mul hg_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := (hX.trans hx).le
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1) n)
        (Real.rpow_nonneg hx0.le _)) (ew x hx))]
      calc (Real.log x) ^ n * x ^ (r - 1) * g x
          ≤ (C * x ^ (c' - r)) * x ^ (r - 1) * g x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (eb x hx1) (Real.rpow_nonneg hx0.le _)) (ew x hx)
        _ = C * ((x ^ (c' - r) * x ^ (r - 1)) * g x) := by ring
        _ = C * (x ^ (c' - 1) * g x) := by rw [← Real.rpow_add hx0]; congr 3; ring
  have ra (n : ℕ) {z : ℂ} (hz : z.re < c') :
      HasDerivAt (fun w : ℂ => ∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (w - 1) * (g x : ℂ))
        (∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (z - 1) * (g x : ℂ)) z := by
    set ε : ℝ := (c' - z.re) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    set r : ℝ := z.re + ε
    have hr : r < c' := by dsimp [r, ε]; linarith
    have aq (w : ℂ) : AEStronglyMeasurable
        (fun x : ℝ => (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (w - 1) * (g x : ℂ))
        (volume.restrict (Set.Ioi X)) :=
      ((((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const n).mul
        (aa _)).mul
        (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
    have dy : IntegrableOn (fun x : ℝ => (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (z - 1) * (g x : ℂ)) (Set.Ioi X) := by
      refine (yi n hz).mono' (aq z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hX.trans hx
      have hx0 : 0 < x := by linarith
      rw [norm_mul, norm_mul, norm_pow, ← Complex.ofReal_log hx0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (ew x hx),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp [Complex.sub_re]
    have aq' : AEStronglyMeasurable
        (fun x : ℝ => (Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (z - 1) * (g x : ℂ))
        (volume.restrict (Set.Ioi X)) :=
      ((((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const (n + 1)).mul
        (aa _)).mul
        (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
    have bp : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ w ∈ Metric.ball z ε,
        ‖(Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (w - 1) * (g x : ℂ)‖ ≤
        (Real.log x) ^ (n + 1) * x ^ (r - 1) * g x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
      have hx1 : 1 < x := hX.trans hx
      have hx0 : 0 < x := by linarith
      have lm : w.re ≤ r := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, norm_pow, ← Complex.ofReal_log hx0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (ew x hx),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (w - 1).re = w.re - 1 := by simp
      rw [hre]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (pow_nonneg (Real.log_nonneg hx1.le) _))
        (ew x hx)
    have aw : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (u - 1) * (g x : ℂ))
          ((Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (w - 1) * (g x : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w _
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [hX.trans hx]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).sub_const 1).const_cpow (Or.inl hx0)
      have h2 := (h1.const_mul ((Complex.log (x : ℂ)) ^ n)).mul_const (g x : ℂ)
      exact h2.congr_deriv (by rw [pow_succ]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall aq) dy aq' bp (yi (n + 1) hr) aw).2
  intro n
  induction n with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun w : ℂ => ∫ x in Set.Ioi X, (x : ℂ) ^ (w - 1) * (g x : ℂ)) =ᶠ[𝓝 z]
        fun w : ℂ => ∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (w - 1) * (g x : ℂ) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    exact (ra n hz).deriv
lemma go {X b δ : ℝ} (hX : 1 < X) (hb : 0 < b) (hδ : 0 < δ)
    {g : ℝ -> ℝ} (hg_meas : Measurable g) (ew : ∀ x : ℝ, X < x -> 0 ≤ g x)
    (hg_int_neg : ∀ r : ℝ, r < 0 -> IntegrableOn (fun x : ℝ => x ^ (r - 1) * g x) (Set.Ioi X))
    {gy : ℂ -> ℂ} (hL_diff : DifferentiableOn ℂ gy {z : ℂ | z.re < b /\ |z.im| < δ})
    (zp : ∀ z : ℂ, z.re < 0 -> |z.im| < δ ->
      gy z = ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (g x : ℂ)) :
    ∀ r : ℝ, r < b -> IntegrableOn (fun x : ℝ => x ^ (r - 1) * g x) (Set.Ioi X) := by
  let A : Set ℝ := {r : ℝ | r < b /\ IntegrableOn (fun x : ℝ => x ^ (r - 1) * g x) (Set.Ioi X)}
  have zw : ∀ r : ℝ, r < 0 -> r ∈ A := fun r hr => ⟨lt_trans hr hb, hg_int_neg r hr⟩
  have zx : A.Nonempty := ⟨-1, zw (-1) (by norm_num)⟩
  have zy : BddAbove A := ⟨b, fun r hr => hr.1.le⟩
  set σ : ℝ := sSup A
  have hσ_nonneg : 0 ≤ σ := by
    by_contra hlt
    push_neg at hlt
    have de : σ / 2 ∈ A := zw (σ / 2) (by linarith)
    have hle : σ / 2 ≤ σ := le_csSup zy de
    linarith
  have hσ_le : σ ≤ b := csSup_le zx (fun r hr => hr.1.le)
  have hσ_eq : σ = b := by
    by_contra hne
    have hσ_lt : σ < b := lt_of_le_of_ne hσ_le hne
    set ρ : ℝ := min δ (b - σ)
    have hρ : 0 < ρ := lt_min hδ (by linarith)
    set c : ℝ := σ - ρ / 8
    set r₁ : ℝ := σ + ρ / 8
    have hc_lt : c < σ := by dsimp [c]; linarith
    have hr₁_gt : σ < r₁ := by dsimp [r₁]; linarith
    have hr₁_lt : r₁ < b := by
      have : ρ ≤ b - σ := min_le_right _ _
      dsimp [r₁]; linarith
    obtain ⟨c', hc'_mem, hc_lt_c'⟩ := exists_lt_of_lt_csSup zx hc_lt
    let L : ℂ -> ℂ := fun w => ∫ x in Set.Ioi X, (x : ℂ) ^ (w - 1) * (g x : ℂ)
    let S_c' : Set ℂ := {w : ℂ | w.re < c' /\ |w.im| < δ}
    have hSc'_open : IsOpen S_c' :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hSc'_conv : Convex ℝ S_c' :=
      (convex_halfSpace_re_lt c').inter
        (by
          intro u hu v hv a b ha hb hab
          change |((a : ℂ) * u + (b : ℂ) * v).im| < δ
          have hu' : |u.im| < δ := hu
          have hv' : |v.im| < δ := hv
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          calc |a * u.im + b * v.im| ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
            _ = a * |u.im| + b * |v.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ < a * δ + b * δ := by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hb1 : b = 1 := by linarith
                  rw [hb1]; linarith [hv']
                · rcases eq_or_lt_of_le hb with rfl | hb'
                  · have ha1 : a = 1 := by linarith
                    rw [ha1]; linarith [hu']
                  · nlinarith [hu', hv']
            _ = δ := by nlinarith [hab])
    have zq' : AnalyticOnNhd ℂ L S_c' := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hSc'_open
      have hd : DifferentiableAt ℂ L w := by
        set ε : ℝ := (c' - w.re) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith [hw.1]
        have aq (u : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (u - 1) * (g x : ℂ))
            (volume.restrict (Set.Ioi X)) :=
          ((aa _).mul
            (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
        have dy : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) * (g x : ℂ)) (Set.Ioi X) := by
          refine hc'_mem.2.mono' (aq w) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx1 : 1 < x := hX.trans hx
          have hx0 : 0 < x := by linarith
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (ew x hx)]
          have hre : (w - 1).re = w.re - 1 := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hw.1])) (ew x hx)
        have aq' : AEStronglyMeasurable
            (fun x : ℝ => (x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (g x : ℂ))
            (volume.restrict (Set.Ioi X)) :=
          (((aa _).mul
            (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
            (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
        obtain ⟨C, hC, eb⟩ := ch 1 (α := ε) hε
        have ax : IntegrableOn (fun x : ℝ => C * (x ^ (c' - 1) * g x)) (Set.Ioi X) :=
          hc'_mem.2.const_mul C
        have bp : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ u ∈ Metric.ball w ε,
            ‖(x : ℂ) ^ (u - 1) * Complex.log (x : ℂ) * (g x : ℂ)‖ ≤ C * (x ^ (c' - 1) * g x) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
          have hx1 : 1 < x := hX.trans hx
          have hx0 : 0 < x := by linarith
          have hure : u.re ≤ w.re + ε := by
            have h1 : |u.re - w.re| < ε := by
              calc |u.re - w.re| = |(u - w).re| := by simp
                _ ≤ ‖u - w‖ := Complex.abs_re_le_norm _
                _ = dist u w := (Complex.dist_eq u w).symm
                _ < ε := Metric.mem_ball.mp hu
            linarith [(abs_lt.mp h1).2]
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_log hx0.le,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (ew x hx)]
          have hre : (u - 1).re = u.re - 1 := by simp
          rw [hre]
          have xz : Real.log x ≤ C * x ^ ε := by simpa [pow_one] using eb x hx1.le
          calc x ^ (u.re - 1) * Real.log x * g x
              ≤ x ^ (w.re + ε - 1) * (C * x ^ ε) * g x :=
                mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
                  xz (Real.log_nonneg hx1.le) (Real.rpow_nonneg hx0.le _)) (ew x hx)
            _ = C * ((x ^ (w.re + ε - 1) * x ^ ε) * g x) := by ring
            _ = C * (x ^ (c' - 1) * g x) := by
                rw [← Real.rpow_add hx0]; congr 3; dsimp [ε]; ring
        have aw : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ u ∈ Metric.ball w ε,
            HasDerivAt (fun v : ℂ => (x : ℂ) ^ (v - 1) * (g x : ℂ))
              ((x : ℂ) ^ (u - 1) * Complex.log (x : ℂ) * (g x : ℂ)) u := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
          have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [hX.trans hx]).ne'
          have h1 : HasDerivAt (fun v : ℂ => (x : ℂ) ^ (v - 1)) ((x : ℂ) ^ (u - 1) * Complex.log (x : ℂ)) u := by
            simpa [mul_comm] using ((hasDerivAt_id u).sub_const 1).const_cpow (Or.inl hx0)
          exact h1.mul_const _
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hε)
          (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2.differentiableAt
      exact hd.differentiableWithinAt
    have ri' : AnalyticOnNhd ℂ gy S_c' :=
      (hL_diff.mono fun w hw => ⟨lt_trans hw.1 hc'_mem.1, hw.2⟩).analyticOnNhd hSc'_open
    have zi : (((min (-1 : ℝ) (c' - 1) : ℝ) : ℂ)) ∈ S_c' := by
      refine ⟨?_, by simp [hδ]⟩
      show min (-1 : ℝ) (c' - 1) < c'
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have yr : gy =ᶠ[𝓝 (((min (-1 : ℝ) (c' - 1) : ℝ) : ℂ))] L := by
      have vd : IsOpen {w : ℂ | w.re < 0 /\ |w.im| < δ} :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      have de : (((min (-1 : ℝ) (c' - 1) : ℝ) : ℂ)) ∈ {w : ℂ | w.re < 0 /\ |w.im| < δ} := by
        refine ⟨?_, by simp [hδ]⟩
        show min (-1 : ℝ) (c' - 1) < 0
        exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      filter_upwards [vd.mem_nhds de] with w hw
      exact zp w hw.1 hw.2
    have tp : Set.EqOn gy L S_c' :=
      ri'.eqOn_of_preconnected_of_eventuallyEq zq' hSc'_conv.isPreconnected zi yr
    set R : NNReal := ⟨3 * ρ / 8, by positivity⟩
    have ey : Metric.closedBall (c : ℂ) (R : ℝ) ⊆ {z : ℂ | z.re < b /\ |z.im| < δ} := by
      intro z hz
      have kd : ‖z - (c : ℂ)‖ ≤ 3 * ρ / 8 := by
        have h := Metric.mem_closedBall.mp hz
        rw [Complex.dist_eq] at h
        exact h
      have hre : z.re < b := by
        have h1 : |z.re - c| ≤ 3 * ρ / 8 := by
          calc |z.re - c| = |(z - (c : ℂ)).re| := by simp
            _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm _
            _ ≤ 3 * ρ / 8 := kd
        have hρb : ρ ≤ b - σ := min_le_right _ _
        dsimp [c] at h1
        linarith [(abs_le.mp h1).2]
      have him : |z.im| < δ := by
        have h1 : |z.im| ≤ 3 * ρ / 8 := by
          calc |z.im| = |(z - (c : ℂ)).im| := by simp
            _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_im_le_norm _
            _ ≤ 3 * ρ / 8 := kd
        have hρδ : ρ ≤ δ := min_le_left _ _
        linarith
      exact ⟨hre, him⟩
    have hfps := (hL_diff.mono ey).hasFPowerSeriesOnBall (show (0 : ℝ) < (R : ℝ) by change 0 < 3 * ρ / 8; positivity)
    have db : ((r₁ - c : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, ENNReal.ofReal_lt_coe_iff (by positivity)]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [r₁, c]; linarith)]
      change r₁ - c < 3 * ρ / 8
      dsimp [r₁, c]; linarith
    have wz : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n gy (c : ℂ)) * ((r₁ - c : ℝ) : ℂ) ^ n) := by
      have hs := (hfps.hasSum_iteratedFDeriv db).summable
      refine hs.congr fun n => ?_
      have vi : iteratedFDeriv ℂ n gy (c : ℂ) (fun _ : Fin n => ((r₁ - c : ℝ) : ℂ)) =
          ((r₁ - c : ℝ) : ℂ) ^ n * iteratedDeriv n gy (c : ℂ) := by
        have h1 : (fun _ : Fin n => ((r₁ - c : ℝ) : ℂ)) = fun _ : Fin n => ((r₁ - c : ℝ) : ℂ) • (1 : ℂ) := by
          ext _; simp
        rw [h1, (iteratedFDeriv ℂ n gy (c : ℂ)).map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv]
        simp [smul_eq_mul]
      rw [vi, smul_eq_mul]
      ring
    have ze' : (c : ℂ) ∈ S_c' := ⟨by simpa using hc_lt_c', by simp [hδ]⟩
    have lx (n : ℕ) :
        iteratedDeriv n gy (c : ℂ) =
        ((∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x : ℝ) : ℂ) := by
      have hev_c : gy =ᶠ[𝓝 (c : ℂ)] L := by
        filter_upwards [hSc'_open.mem_nhds ze'] with w hw using tp hw
      rw [hev_c.iteratedDeriv_eq n, io hX hg_meas ew hc'_mem.2 n (c : ℂ) (by simpa using hc_lt_c')]
      rw [← bn]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [hX.trans hx]
      rw [← Complex.ofReal_log hx0.le]
      push_cast
      rw [Complex.ofReal_cpow hx0.le]
      push_cast; rfl
    have ut : Summable (fun n : ℕ =>
        ((r₁ - c) ^ n / (n.factorial : ℝ)) * ∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x) := by
      have hre := Complex.reCLM.summable wz
      refine hre.congr fun n => ?_
      rw [lx n]
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      have jt : (((n.factorial : ℂ)⁻¹ * ((∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x : ℝ) : ℂ)) *
          ((r₁ - c : ℝ) : ℂ) ^ n) =
          ((((r₁ - c) ^ n / (n.factorial : ℝ)) * ∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x : ℝ) : ℂ) := by
        push_cast; ring
      rw [jt, Complex.ofReal_re]
    have hr₁_int : IntegrableOn (fun x : ℝ => x ^ (r₁ - 1) * g x) (Set.Ioi X) := by
      refine ⟨(((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hg_meas).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have nh (n : ℕ) (x : ℝ) (hx : X < x) :
          0 ≤ ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x) := by
        have hx1 : 1 < x := hX.trans hx
        have hx0 : 0 < x := by linarith
        have hrc : 0 ≤ r₁ - c := by dsimp [r₁, c]; linarith
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1.le) n)
          (Real.rpow_nonneg hx0.le _)) (ew x hx))
      have so : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)),
          ‖x ^ (r₁ - 1) * g x‖ₑ = ∑' n : ℕ,
            ENNReal.ofReal (((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := hX.trans hx
        have hx0 : 0 < x := by linarith
        have od : 0 ≤ x ^ (r₁ - 1) * g x := mul_nonneg (Real.rpow_nonneg hx0.le _) (ew x hx)
        rw [Real.enorm_eq_ofReal od]
        have ii : x ^ (r₁ - 1) * g x =
            ∑' n : ℕ, ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x) := by
          have h1 : Real.exp ((r₁ - c) * Real.log x) = ∑' n : ℕ, ((r₁ - c) * Real.log x) ^ n / (n.factorial : ℝ) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          have h2 : x ^ (r₁ - 1) = Real.exp ((r₁ - c) * Real.log x) * x ^ (c - 1) := by
            rw [mul_comm (r₁ - c), ← Real.rpow_def_of_pos hx0, ← Real.rpow_add hx0]
            congr 1; ring
          rw [h2, h1, ← tsum_mul_right, ← tsum_mul_right]
          refine tsum_congr fun n => ?_
          rw [mul_pow]; ring
        rw [ii, ENNReal.ofReal_tsum_of_nonneg (fun n => nh n x hx)]
        have hs := (NormedSpace.expSeries_div_summable (𝔸 := ℝ) ((r₁ - c) * Real.log x)).mul_right (x ^ (c - 1) * g x)
        refine hs.congr fun n => ?_
        rw [mul_pow]; ring
      rw [lintegral_congr_ae so]
      have hpow_c : Measurable (fun x : ℝ => x ^ (c - 1)) :=
        (measurable_id : Measurable (fun x : ℝ => x)).pow_const (c - 1)
      have nj (n : ℕ) : Measurable (fun x : ℝ =>
          ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x)) := by
        have hlog_n : Measurable (fun x : ℝ => (Real.log x) ^ n) := Real.measurable_log.pow_const n
        exact measurable_const.mul ((hlog_n.mul hpow_c).mul hg_meas)
      rw [lintegral_tsum (fun n => (nj n).ennreal_ofReal.aemeasurable)]
      have my (n : ℕ) :
          ∫⁻ x in Set.Ioi X, ENNReal.ofReal (((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x)) =
          ENNReal.ofReal (((r₁ - c) ^ n / (n.factorial : ℝ)) * ∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x) := by
        have vo : IntegrableOn (fun x : ℝ => ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x))
            (Set.Ioi X) := by
          obtain ⟨C, hC, eb⟩ := ch n (α := c' - c) (by linarith)
          refine ((hc'_mem.2.const_mul C).const_mul ((r₁ - c) ^ n / (n.factorial : ℝ))).mono' ?_ ?_
          · exact (nj n).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx1 : 1 < x := hX.trans hx
            have hx0 : 0 < x := by linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (nh n x hx)]
            refine mul_le_mul_of_nonneg_left ?_ (by have hrc : 0 ≤ r₁ - c := (by dsimp [r₁, c]; linarith); positivity)
            calc (Real.log x) ^ n * x ^ (c - 1) * g x
                ≤ (C * x ^ (c' - c)) * x ^ (c - 1) * g x :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (eb x hx1.le) (Real.rpow_nonneg hx0.le _)) (ew x hx)
              _ = C * ((x ^ (c' - c) * x ^ (c - 1)) * g x) := by ring
              _ = C * (x ^ (c' - 1) * g x) := by rw [← Real.rpow_add hx0]; congr 3; ring
        rw [← ofReal_integral_eq_lintegral_ofReal vo
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using nh n x hx)]
        rw [integral_const_mul]
      simp_rw [my]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        refine mul_nonneg (by have hrc : 0 ≤ r₁ - c := (by dsimp [r₁, c]; linarith); positivity) ?_
        refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
        have hx1 : 1 < x := hX.trans hx
        have hx0 : 0 < x := by linarith
        exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1.le) n) (Real.rpow_nonneg hx0.le _)) (ew x hx))
        ut]
      exact ENNReal.ofReal_lt_top
    have hr₁_mem : r₁ ∈ A := ⟨hr₁_lt, hr₁_int⟩
    have hle : r₁ ≤ σ := le_csSup zy hr₁_mem
    linarith
  intro r hr
  rw [← hσ_eq] at hr
  obtain ⟨r', hr'_mem, hrr'⟩ := exists_lt_of_lt_csSup zx hr
  refine hr'_mem.2.mono' ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hg_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hX.trans hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (ew x hx))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (ew x hx)
end LagariasLandauH1
open Real Complex Filter MeasureTheory Set Topology LagariasLandauH1 in
theorem bk :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro b hb0 hbh od
  by_cases hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))
  ·
    obtain ⟨δ, hδ, hE_diff⟩ := eo (b := b) (by linarith)
    let S : Set ℂ := {z : ℂ | z.re < b /\ |z.im| < δ}
    have cc : IsOpen S :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have mh : IsOpen {z : ℂ | z.re < 0 /\ |z.im| < δ} :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have mi : Convex ℝ {z : ℂ | z.re < 0 /\ |z.im| < δ} :=
      (convex_halfSpace_re_lt 0).inter
        (by
          intro u hu v hv a c ha hc hac
          change |((a : ℂ) * u + (c : ℂ) * v).im| < δ
          have hu' : |u.im| < δ := hu
          have hv' : |v.im| < δ := hv
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          calc |a * u.im + c * v.im| ≤ |a * u.im| + |c * v.im| := abs_add_le _ _
            _ = a * |u.im| + c * |v.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
            _ < a * δ + c * δ := by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hc1 : c = 1 := by linarith
                  rw [hc1]; linarith [hv']
                · rcases eq_or_lt_of_le hc with rfl | hc'
                  · have ha1 : a = 1 := by linarith
                    rw [ha1]; linarith [hu']
                  · nlinarith [hu', hv']
            _ = δ := by nlinarith [hac])
    have hE_an : AnalyticOnNhd ℂ E_ext S := hE_diff.analyticOnNhd cc
    have ro : DifferentiableOn ℂ (fun z => deriv E_ext z + E_ext z) S :=
      (hE_an.deriv.add hE_an).differentiableOn
    obtain ⟨P1, hP1_at, hP1_deriv⟩ := ef hδ ro (x₀ := -1) (by linarith)
    let md : ℂ -> ℂ := fun z => deriv nicolasT (-1 : ℂ) + P1 z
    have rd : DifferentiableOn ℂ md S := fun z hz =>
      ((hasDerivAt_const z _).add (hP1_deriv z hz.1 hz.2)).differentiableAt.differentiableWithinAt
    have hT1_eq : ∀ z : ℂ, z.re < 0 -> |z.im| < δ -> md z = deriv nicolasT z := by
      let D1 : ℂ -> ℂ := fun z => md z - deriv nicolasT z
      have wi : ∀ z ∈ {w : ℂ | w.re < 0 /\ |w.im| < δ}, D1 z = D1 (-1 : ℂ) := by
        intro z hz
        refine mi.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := D1) ?_ ?_ hz (by simp [hδ])
        · refine (rd.mono fun w hw => ⟨lt_trans hw.1 hb0, hw.2⟩).sub fun w hw => ?_
          have h1 := (aj hw.1).2
          have hev : deriv nicolasT =ᶠ[𝓝 w] fun u => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ) := by
            filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1] with u hu
            exact (aj hu).1.deriv
          exact (h1.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro w hw
          have h1 : HasDerivAt md (deriv E_ext w + E_ext w) w :=
            (hP1_deriv w (lt_trans hw.1 hb0) hw.2).const_add (deriv nicolasT (-1 : ℂ))
          have h2 : HasDerivAt (deriv nicolasT) (deriv nicolasE w + nicolasE w) w := by
            have hev : deriv nicolasT =ᶠ[𝓝 w] fun u => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ) := by
              filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1] with u hu
              exact (aj hu).1.deriv
            exact (aj hw.1).2.congr_of_eventuallyEq hev
          have hevE : nicolasE =ᶠ[𝓝 w] E_ext := by
            filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1] with u hu
            exact ct hu
          have cx : HasDerivAt D1 0 w := by
            have h3 := h1.fun_sub h2
            rw [hevE.deriv_eq, ct hw.1, sub_self] at h3
            exact h3
          rw [fderivWithin_of_isOpen mh hw, cx.hasFDerivAt.fderiv]
          ext; simp
      intro z hz1 hz2
      have h0 : D1 (-1 : ℂ) = 0 := by
        have hP1' : P1 (-1 : ℂ) = 0 := by simpa using hP1_at
        simp [D1, md, hP1']
      have h1 := wi z ⟨hz1, hz2⟩
      rw [h0] at h1
      exact sub_eq_zero.mp h1
    obtain ⟨P2, hP2_at, hP2_deriv⟩ := ef hδ rd (x₀ := -1) (by linarith)
    let jv : ℂ -> ℂ := fun z => nicolasT (-1 : ℂ) + P2 z
    have pw : DifferentiableOn ℂ jv S := fun z hz =>
      ((hasDerivAt_const z _).add (hP2_deriv z hz.1 hz.2)).differentiableAt.differentiableWithinAt
    have hT_eq : ∀ z : ℂ, z.re < 0 -> |z.im| < δ -> jv z = nicolasT z := by
      let D2 : ℂ -> ℂ := fun z => jv z - nicolasT z
      have wh : ∀ z ∈ {w : ℂ | w.re < 0 /\ |w.im| < δ}, D2 z = D2 (-1 : ℂ) := by
        intro z hz
        refine mi.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := D2) ?_ ?_ hz (by simp [hδ])
        · exact (pw.mono fun w hw => ⟨lt_trans hw.1 hb0, hw.2⟩).sub fun w hw =>
            (aj hw.1).1.differentiableAt.differentiableWithinAt
        · intro w hw
          have h1 : HasDerivAt jv (md w) w :=
            (hP2_deriv w (lt_trans hw.1 hb0) hw.2).const_add (nicolasT (-1 : ℂ))
          have h2 : HasDerivAt nicolasT (deriv nicolasT w) w :=
            (aj hw.1).1.differentiableAt.hasDerivAt
          have cx : HasDerivAt D2 0 w := by
            have h3 := h1.fun_sub h2
            rw [hT1_eq w hw.1 hw.2, sub_self] at h3
            exact h3
          rw [fderivWithin_of_isOpen mh hw, cx.hasFDerivAt.fderiv]
          ext; simp
      intro z hz1 hz2
      have h0 : D2 (-1 : ℂ) = 0 := by
        have hP2' : P2 (-1 : ℂ) = 0 := by simpa using hP2_at
        simp [D2, jv, hP2']
      have h1 := wh z ⟨hz1, hz2⟩
      rw [h0] at h1
      exact sub_eq_zero.mp h1
    have hT0 : jv 0 = (nicolasJ 3 : ℂ) := by
      have dp : ContinuousAt (fun x : ℝ => jv (x : ℂ)) 0 :=
        ((pw.differentiableAt (cc.mem_nhds ⟨by simpa using hb0, by simpa using hδ⟩)).continuousAt).comp
          Complex.continuous_ofReal.continuousAt
      have htend1 : Tendsto (fun x : ℝ => jv (x : ℂ)) (𝓝[<] 0) (𝓝 (jv 0)) := by
        simpa using dp.tendsto.mono_left nhdsWithin_le_nhds
      have htend2 : Tendsto (fun x : ℝ => jv (x : ℂ)) (𝓝[<] 0) (𝓝 (nicolasJ 3 : ℂ)) := by
        refine (jg hk_int).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hT_eq (x : ℂ) (by simpa using hx) (by simpa using hδ)).symm
      exact tendsto_nhds_unique htend1 htend2
    let H : ℂ -> ℂ := fun z => jv z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ)
    have lg : DifferentiableOn ℂ H S :=
      pw.sub ((differentiable_id.const_cpow (Or.inl (by norm_num))).mul_const _).differentiableOn
    have hH0 : H 0 = 0 := by simp [H, hT0]
    let um : ℂ -> ℂ := dslope H 0
    have rf : DifferentiableOn ℂ um S :=
      (Complex.differentiableOn_dslope (cc.mem_nhds ⟨by simpa using hb0, by simpa using hδ⟩)).mpr lg
    have wc : ∀ z : ℂ, z.re < 0 -> |z.im| < δ -> um z = nicolasM z := by
      intro z hz1 hz2
      have hz0 : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1
      dsimp only [um]
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hH0, sub_zero]
      dsimp only [H]
      rw [hT_eq z hz1 hz2, ← gb hk_int hz1, mul_div_cancel_left₀ _ hz0]
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp od
    set X : ℝ := max 3 X₀
    have hX3 : 3 ≤ X := le_max_left _ _
    have hX1 : 1 < X := by linarith
    let g : ℝ -> ℝ := fun x => nicolasJ x + x ^ (-b)
    have ew : ∀ x : ℝ, X < x -> 0 ≤ g x := fun x hx =>
      hX₀ x (le_trans (le_max_right _ _) hx.le)
    have hJ_cont : ContinuousOn nicolasJ (Set.Ici (3 : ℝ)) := by
      have hJ_eq (x : ℝ) (hx : 3 ≤ x) : nicolasJ x = nicolasJ 3 - ∫ t in (3 : ℝ)..x, nicolasK t := by
        have hu : Set.Ioc (3 : ℝ) x ∪ Set.Ioi x = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hx
        have no : Disjoint (Set.Ioc (3 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
        have dr : nicolasJ 3 = (∫ t in Set.Ioc (3 : ℝ) x, nicolasK t) + nicolasJ x := by
          dsimp only [nicolasJ]
          rw [← hu, setIntegral_union no measurableSet_Ioi
            (bi hx) (hk_int.mono_set (Set.Ioi_subset_Ioi hx))]
        rw [intervalIntegral.integral_of_le hx]
        linarith
      have vx : ContinuousOn (fun x : ℝ => ∫ t in (3 : ℝ)..x, nicolasK t) (Set.Ici (3 : ℝ)) := by
        intro x hx
        have h1 := intervalIntegral.continuousOn_primitive_interval'
          (f := nicolasK) (μ := volume) (a := 3) (b₁ := 3) (b₂ := x + 1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Set.mem_Ici.mp hx])).mpr
            (bi (by linarith [Set.mem_Ici.mp hx])))
          (by rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx])]; exact ⟨le_rfl, by linarith [Set.mem_Ici.mp hx]⟩)
        have hx_in : x ∈ Set.uIcc (3 : ℝ) (x + 1) := by
          rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx])]; exact ⟨hx, by linarith⟩
        exact (h1 x hx_in).mono_of_mem_nhdsWithin (by
          rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx])]
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : x < x + 1))] with y hy1 hy2
          exact ⟨hy1, hy2.le⟩)
      exact (continuousOn_const.sub vx).congr fun x hx => hJ_eq x hx
    have rl : Continuous (fun x : ℝ => nicolasJ (max 3 x)) :=
      hJ_cont.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 3 x)
    have ia : Measurable (fun x : ℝ => if 3 ≤ x then nicolasJ x else 0) := by
      have heq : (fun x : ℝ => if 3 ≤ x then nicolasJ x else 0) =
          Set.piecewise (Set.Ici (3 : ℝ)) (fun x => nicolasJ (max 3 x)) (fun _ => 0) := by
        ext x
        by_cases hx : 3 ≤ x
        · simp [Set.piecewise, hx, max_eq_right hx]
        · simp [Set.piecewise, hx]
      rw [heq]
      exact rl.measurable.piecewise measurableSet_Ici measurable_const
    have ny : ∀ x : ℝ, 3 ≤ x -> |nicolasJ x| ≤ ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
      intro x hx
      dsimp only [nicolasJ]
      calc |∫ t in Set.Ioi x, nicolasK t|
          ≤ ∫ t in Set.Ioi x, |nicolasK t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| :=
            setIntegral_mono_set hk_int.norm (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hx))
    let g' : ℝ -> ℝ := fun x => (if 3 ≤ x then nicolasJ x else 0) + x ^ (-b)
    have hg'_meas : Measurable g' := ia.add ((measurable_id : Measurable (fun x : ℝ => x)).pow_const (-b))
    have hg'_eq (x : ℝ) (hx : X < x) : g' x = g x := by
      dsimp only [g', g]; rw [if_pos (by linarith)]
    have hg'_nn (x : ℝ) (hx : X < x) : 0 ≤ g' x := by
      rw [hg'_eq x hx]; exact ew x hx
    have hg'_int_neg : ∀ r : ℝ, r < 0 -> IntegrableOn (fun x : ℝ => x ^ (r - 1) * g' x) (Set.Ioi X) := by
      intro r hr
      set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
      have hCJ : 0 ≤ C_J := integral_nonneg fun _ => abs_nonneg _
      have gr : IntegrableOn (fun x : ℝ => (C_J + 1) * x ^ (r - 1)) (Set.Ioi X) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : r - 1 < -1) (by linarith)).const_mul (C_J + 1)
      refine gr.mono' ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hg'_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxX : X < x := hx
      have hx0 : 0 < x := by linarith
      have hx3 : 3 ≤ x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      have hg_le : |g' x| ≤ C_J + 1 := by
        rw [hg'_eq x hx]
        have hxb : |x ^ (-b)| ≤ 1 := by
          rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        exact (abs_add_le _ _).trans (add_le_add (ny x hx3) hxb)
      calc x ^ (r - 1) * |g' x| ≤ x ^ (r - 1) * (C_J + 1) :=
            mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hx0.le _)
        _ = (C_J + 1) * x ^ (r - 1) := mul_comm _ _
    let fw : ℂ -> ℂ := fun z => ∫ x in Set.Ioc (3 : ℝ) X, (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)
    have oh : Differentiable ℂ fw := by
      intro z₀
      set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
      have hCJ : 0 ≤ C_J := integral_nonneg fun _ => abs_nonneg _
      have aq (w : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioc (3 : ℝ) X)) := by
        have ca : (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioc (3 : ℝ) X)]
            fun x : ℝ => (x : ℂ) ^ (w - 1) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [if_pos hx.1.le]
        exact (((aa _).mul
          (Complex.continuous_ofReal.measurable.comp ia)).aestronglyMeasurable).congr ca.symm
      have dy : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * (nicolasJ x : ℂ)) (Set.Ioc (3 : ℝ) X) := by
        refine (integrableOn_const (C := X ^ (|z₀.re| + 2) * C_J) (by simp)).mono' (aq z₀) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
        have hre : (z₀ - 1).re = z₀.re - 1 := by simp
        rw [hre]
        have da : x ^ (z₀.re - 1) ≤ X ^ (|z₀.re| + 2) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith [le_abs_self z₀.re])).trans
            (Real.rpow_le_rpow hx0.le hx.2 (by positivity))
        exact mul_le_mul da (ny x hx.1.le) (abs_nonneg _) (by positivity)
      have aq' : AEStronglyMeasurable
          (fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioc (3 : ℝ) X)) := by
        have ca : (fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioc (3 : ℝ) X)]
            fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * Complex.log (x : ℂ) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [if_pos hx.1.le]
        exact ((((aa _).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
          (Complex.continuous_ofReal.measurable.comp ia)).aestronglyMeasurable).congr ca.symm
      have bp : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (3 : ℝ) X)), ∀ w ∈ Metric.ball z₀ 1,
          ‖(x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)‖ ≤
          X ^ (|z₀.re| + 2) * Real.log X * C_J := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx w hw
        have hx0 : 0 < x := by linarith [hx.1]
        have lm : w.re - 1 ≤ |z₀.re| + 2 := by
          have h1 : |w.re - z₀.re| < 1 := by
            calc |w.re - z₀.re| = |(w - z₀).re| := by simp
              _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
              _ = dist w z₀ := (Complex.dist_eq w z₀).symm
              _ < 1 := Metric.mem_ball.mp hw
          linarith [(abs_lt.mp h1).2, le_abs_self z₀.re]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_log hx0.le,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by linarith [hx.1]))]
        have hre : (w - 1).re = w.re - 1 := by simp
        rw [hre]
        have da : x ^ (w.re - 1) ≤ X ^ (|z₀.re| + 2) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) lm).trans
            (Real.rpow_le_rpow hx0.le hx.2 (by positivity))
        have eb : Real.log x ≤ Real.log X := Real.log_le_log hx0 hx.2
        exact mul_le_mul (mul_le_mul da eb (Real.log_nonneg (by linarith [hx.1])) (by positivity))
          (ny x hx.1.le) (abs_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (by linarith [hx.1, hx.2]) _) (Real.log_nonneg (by linarith [hx.1, hx.2])))
      have aw : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (3 : ℝ) X)), ∀ w ∈ Metric.ball z₀ 1,
          HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1) * (nicolasJ x : ℂ))
            ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx w _
        have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [hx.1]).ne'
        have h1 : HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
          simpa [mul_comm] using ((hasDerivAt_id w).sub_const 1).const_cpow (Or.inl hx0)
        exact h1.mul_const _
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        (Filter.Eventually.of_forall aq) dy aq' bp
        (integrableOn_const (by simp)) aw).2.differentiableAt
    let gy : ℂ -> ℂ := fun z => um z - fw z + (X : ℂ) ^ (z - (b : ℂ)) / ((b : ℂ) - z)
    have rj : DifferentiableOn ℂ gy S := by
      refine (rf.sub oh.differentiableOn).add ?_
      intro z hz
      have hbz : (b : ℂ) - z ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith [hz.1]
      have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < X by linarith).ne'
      have ng : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ (w - (b : ℂ))) z :=
        (differentiableAt_id.sub (differentiableAt_const _)).const_cpow (Or.inl hX0)
      have fz : DifferentiableAt ℂ (fun w : ℂ => (b : ℂ) - w) z :=
        (differentiableAt_const _).sub differentiableAt_id
      exact (ng.div fz hbz).differentiableWithinAt
    have wf : ∀ z : ℂ, z.re < 0 -> |z.im| < δ ->
        gy z = ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (g' x : ℂ) := by
      intro z hz1 hz2
      dsimp only [gy]
      rw [wc z hz1 hz2]
      have po : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Set.Ioi (3 : ℝ)) := by
        set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
        refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul C_J).mono' ?_ ?_
        · have ca : (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioi (3 : ℝ))]
              fun x : ℝ => (x : ℂ) ^ (z - 1) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [if_pos (Set.mem_Ioi.mp hx).le]
          exact (((aa _).mul
            (Complex.continuous_ofReal.measurable.comp ia)).aestronglyMeasurable).congr ca.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
          have hre : (z - 1).re = z.re - 1 := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (ny x (Set.mem_Ioi.mp hx).le) (Real.rpow_nonneg hx0.le _)
      have xc : nicolasM z - fw z = ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
        have hu : Set.Ioc (3 : ℝ) X ∪ Set.Ioi X = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hX3
        have no : Disjoint (Set.Ioc (3 : ℝ) X) (Set.Ioi X) := Set.Ioc_disjoint_Ioi_same
        have h1 : nicolasM z = fw z + ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
          dsimp only [nicolasM, fw]
          rw [← hu, setIntegral_union no measurableSet_Ioi
            (po.mono_set Set.Ioc_subset_Ioi_self) (po.mono_set (Set.Ioi_subset_Ioi hX3))]
        linear_combination h1
      have xo : ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ) =
          (X : ℂ) ^ (z - (b : ℂ)) / ((b : ℂ) - z) := by
        have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ))
            (fun x : ℝ => (x : ℂ) ^ (z - (b : ℂ) - 1)) (Set.Ioi X) := by
          intro x hx
          dsimp only
          have hx0 : 0 < x := by linarith [hX1.trans hx]
          have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
          rw [Complex.ofReal_cpow hx0.le, ← Complex.cpow_add _ _ hx0c]
          congr 1; push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq]
        have h1 := integral_Ioi_cpow_of_lt (a := z - (b : ℂ) - 1) (c := X) (by simp; linarith) (by linarith)
        have h2 : -(X : ℂ) ^ (z - (b : ℂ) - 1 + 1) / (z - (b : ℂ) - 1 + 1) =
            (X : ℂ) ^ (z - (b : ℂ)) / ((b : ℂ) - z) := by
          have ii : z - (b : ℂ) - 1 + 1 = z - (b : ℂ) := by ring
          rw [ii, show (b : ℂ) - z = -(z - (b : ℂ)) by ring, div_neg, neg_div]
        exact h1.trans h2
      rw [xc, ← xo]
      have abi : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Set.Ioi X) :=
        po.mono_set (Set.Ioi_subset_Ioi hX3)
      have yg : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ)) (Set.Ioi X) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : z.re - b - 1 < -1) (by linarith)).mono' ?_ ?_
        · exact ((aa _).mul
            (Complex.continuous_ofReal.measurable.comp (Measurable.pow_const (f := fun x : ℝ => x) measurable_id (-b)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := by linarith [hX1.trans hx]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
          have hre : (z - 1).re = z.re - 1 := by simp
          rw [hre]
          exact le_of_eq (by rw [← Real.rpow_add hx0]; congr 1; ring)
      rw [← integral_add abi yg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [hg'_eq x hx]
      dsimp only [g]; push_cast; ring
    have qa := go hX1 hb0 hδ hg'_meas hg'_nn hg'_int_neg rj wf
    have nx (r : ℝ) (hr : r < b) :
        IntegrableOn (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) (Set.Ioi (3 : ℝ)) := by
      have hIoiX : IntegrableOn (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) (Set.Ioi X) := by
        have hint_g := qa r hr
        have abg : IntegrableOn (fun x : ℝ => x ^ (r - b - 1)) (Set.Ioi X) :=
          integrableOn_Ioi_rpow_of_lt (by linarith : r - b - 1 < -1) (by linarith)
        have dc : IntegrableOn (fun x : ℝ => x ^ (r - 1) * g' x + 2 * x ^ (r - b - 1)) (Set.Ioi X) :=
          hint_g.add (abg.const_mul 2)
        refine dc.mono' ?_ ?_
        · have ca : (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) =ᵐ[volume.restrict (Set.Ioi X)]
              fun x : ℝ => x ^ (r - 1) * |if 3 ≤ x then nicolasJ x else 0| := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hxX : X < x := hx
            rw [if_pos (by linarith)]
          exact ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul ia.abs).aestronglyMeasurable).congr ca.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := by linarith [hX1.trans hx]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (abs_nonneg _))]
          have hJ_le : |nicolasJ x| ≤ g' x + 2 * x ^ (-b) := by
            rw [hg'_eq x hx]
            have hgnn : 0 ≤ nicolasJ x + x ^ (-b) := ew x hx
            have hxb0 : 0 ≤ x ^ (-b) := Real.rpow_nonneg hx0.le _
            rw [abs_le]; constructor <;> dsimp [g] <;> linarith
          calc x ^ (r - 1) * |nicolasJ x|
              ≤ x ^ (r - 1) * (g' x + 2 * x ^ (-b)) :=
                mul_le_mul_of_nonneg_left hJ_le (Real.rpow_nonneg hx0.le _)
            _ = x ^ (r - 1) * g' x + 2 * (x ^ (r - 1) * x ^ (-b)) := by ring
            _ = x ^ (r - 1) * g' x + 2 * x ^ (r - b - 1) := by rw [← Real.rpow_add hx0]; congr 3; ring
      have hIoc : IntegrableOn (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) (Set.Ioc (3 : ℝ) X) := by
        set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
        refine (integrableOn_const (C := X ^ (|r| + 2) * C_J) (by simp)).mono' ?_ ?_
        · have ca : (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) =ᵐ[volume.restrict (Set.Ioc (3 : ℝ) X)]
              fun x : ℝ => x ^ (r - 1) * |if 3 ≤ x then nicolasJ x else 0| := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            rw [if_pos hx.1.le]
          exact ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul ia.abs).aestronglyMeasurable).congr ca.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx0 : 0 < x := by linarith [hx.1]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (abs_nonneg _))]
          have da : x ^ (r - 1) ≤ X ^ (|r| + 2) :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith [le_abs_self r])).trans
              (Real.rpow_le_rpow hx0.le hx.2 (by positivity))
          exact mul_le_mul da (ny x hx.1.le) (abs_nonneg _) (by positivity)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hX3]
      exact hIoc.union hIoiX
    have rg : DifferentiableOn ℂ nicolasM {z : ℂ | z.re < b} := by
      intro z hz
      have hz' : z.re < b := hz
      set ε : ℝ := (b - z.re) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      set r' : ℝ := z.re + 2 * ε
      have hr' : r' < b := by dsimp [r', ε]; linarith
      have aq (w : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioi (3 : ℝ))) := by
        have ca : (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioi (3 : ℝ))]
            fun x : ℝ => (x : ℂ) ^ (w - 1) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [if_pos (Set.mem_Ioi.mp hx).le]
        exact (((aa _).mul
          (Complex.continuous_ofReal.measurable.comp ia)).aestronglyMeasurable).congr ca.symm
      have dy : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Set.Ioi (3 : ℝ)) := by
        refine (nx z.re hz).mono' (aq z) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
        simp [Complex.sub_re]
      have aq' : AEStronglyMeasurable
          (fun x : ℝ => (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioi (3 : ℝ))) := by
        have ca : (fun x : ℝ => (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioi (3 : ℝ))]
            fun x : ℝ => (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [if_pos (Set.mem_Ioi.mp hx).le]
        exact ((((aa _).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
          (Complex.continuous_ofReal.measurable.comp ia)).aestronglyMeasurable).congr ca.symm
      obtain ⟨C, hC, eb⟩ := ch 1 (α := ε) hε
      have ax : IntegrableOn (fun x : ℝ => C * (x ^ (r' - 1) * |nicolasJ x|)) (Set.Ioi (3 : ℝ)) :=
        (nx r' hr').const_mul C
      have bp : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
          ‖(x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)‖ ≤ C * (x ^ (r' - 1) * |nicolasJ x|) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
        have hx1 : 1 < x := by linarith [Set.mem_Ioi.mp hx]
        have hx0 : 0 < x := by linarith
        have lm : w.re ≤ z.re + ε := by
          have h1 : |w.re - z.re| < ε := by
            calc |w.re - z.re| = |(w - z).re| := by simp
              _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
              _ = dist w z := (Complex.dist_eq w z).symm
              _ < ε := Metric.mem_ball.mp hw
          linarith [(abs_lt.mp h1).2]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_log hx0.le,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx1.le)]
        have hre : (w - 1).re = w.re - 1 := by simp
        rw [hre]
        have xz : Real.log x ≤ C * x ^ ε := by simpa [pow_one] using eb x hx1.le
        calc x ^ (w.re - 1) * Real.log x * |nicolasJ x|
            ≤ x ^ (z.re + ε - 1) * (C * x ^ ε) * |nicolasJ x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
                xz (Real.log_nonneg hx1.le) (Real.rpow_nonneg hx0.le _)) (abs_nonneg _)
          _ = C * ((x ^ (z.re + ε - 1) * x ^ ε) * |nicolasJ x|) := by ring
          _ = C * (x ^ (r' - 1) * |nicolasJ x|) := by rw [← Real.rpow_add hx0]; congr 3; dsimp [r']; ring
      have aw : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
          HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1) * (nicolasJ x : ℂ))
            ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w _
        have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [Set.mem_Ioi.mp hx]).ne'
        have h1 : HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
          simpa [mul_comm] using ((hasDerivAt_id w).sub_const 1).const_cpow (Or.inl hx0)
        exact h1.mul_const _
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
        (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2.differentiableAt.differentiableWithinAt
    have wd : AnalyticOnNhd ℂ nicolasM {z : ℂ | z.re < b} :=
      rg.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const)
    exact ⟨nicolasM, fun z hz => wd z hz, fun _ _ => rfl⟩
  ·
    refine ⟨fun _ => 0, fun z _ => analyticAt_const, fun z _ => ?_⟩
    symm
    change ∫ x in Set.Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) = 0
    have ok : EqOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (fun _ => 0) (Set.Ioi (3 : ℝ)) := by
      intro x hx
      dsimp only
      rw [cn hk_int (Set.mem_Ioi.mp hx).le]
      simp
    rw [setIntegral_congr_fun measurableSet_Ioi ok, integral_zero]
end OMACombCase1
namespace OMACombCase2
noncomputable section
open Complex DirichletCharacter Filter Topology
open scoped ArithmeticFunction.vonMangoldt
namespace RHDirect
theorem LSeries_vonMangoldt_eq_neg_deriv_zeta_div {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
theorem LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs
def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n
theorem ek (x : ℝ) : 0 ≤ chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
end RHDirect
end
noncomputable section
open Complex DirichletCharacter Finset RHDirect
open scoped ArithmeticFunction.vonMangoldt
namespace RHDirect.Stage2DirichletAP
theorem iy {q a : ℕ} (hcop : Nat.Coprime a q) :
    IsUnit (a : Zm q) :=
  (ZMod.isUnit_iff_coprime a q).mpr hcop
theorem principal_char_apply_nat {q : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : Zm q) = if Nat.Coprime n q then 1 else 0 := by
  by_cases hcop : Nat.Coprime n q
  · simp [hcop, MulChar.one_apply (iy hcop)]
  · have hnu : ¬ IsUnit (n : Zm q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
    simp [hcop, MulChar.map_nonunit _ hnu]
end RHDirect.Stage2DirichletAP
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace RHDirect.Stage3RealAnalyticLandau
theorem dirSeriesSummable_iff_real {a : ℕ -> ℝ} (ha0 : a 0 = 0) (ha : ∀ n, 0 ≤ a n) (s : ℂ) :
    LSeriesSummable (fun n => (a n : ℂ)) s ↔ Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, ha0]
  · have od : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg od.le,
      div_eq_mul_inv]
def stepSum (a : ℕ -> ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
theorem dw (a : ℕ -> ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]
theorem gn (a : ℕ -> ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
lemma fp (a : ℕ -> ℂ) (k : ℕ) {φ φ' : ℝ -> ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) ->
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [dw a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
lemma en (a : ℕ -> ℂ) (k : ℕ) {φ' : ℝ -> ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have tf : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine tf.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (dw a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm
theorem je (a : ℕ -> ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ -> ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have nm : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have yh : ∀ N : ℕ, 1 ≤ N -> (N : ℝ) ≤ x ->
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) /\
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have lp : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have ou := en a m (hc.mono lp)
      have up := fp a m (fun t ht => hd t (lp ht))
        (hc.mono lp)
      refine ⟨hint_m.trans ou, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m ou, up]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have jn : m + 1 ∉ Finset.Icc 1 m := by simp
      have sg : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert jn]
        ring
      rw [hIcc, Finset.sum_insert jn, heq_m, sg]
      ring
  obtain ⟨hint_N, heq_N⟩ := yh ⌊x⌋₊ hN1 nm
  have lq : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le nm]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have qh : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x ->
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le nm, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [dw a ⌊x⌋₊ ht.1.le hlt]
  have vp : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono lq).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [qh] with t ht de using (ht de).symm
  have uo : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae qh, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (lq ht))
        (hc.mono lq).intervalIntegrable]
  have aal : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N vp, uo, heq_N,
    aal]
  ring
theorem abel_summation_dirichlet (a : ℕ -> ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have lw : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq lw).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have vy : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine vy.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := je a hx hd hc
  have jt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl jt] at hab
  rw [hab]
  have lv : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [lv]
  ring
theorem integrableOn_mellin_of_rpow_bound {E : ℝ -> ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t -> ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have ii : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt ii zero_lt_one).const_mul C) ?_ ?_
  · have da : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul da).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ -> ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t -> ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have st : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have st' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have lv := integrableOn_mellin_of_rpow_bound hE hbd hs
  have ys : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall st) lv st' ?_ ys ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have eb : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have xh : (-z - 1).re = -z.re - 1 := by simp
    rw [xh]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have pc : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul eb hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [pc]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have lw : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [lw]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring
theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ -> ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t -> ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have kb : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) kb
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt
theorem fx {a : ℕ -> ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t -> ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (ka : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have qd : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := ka.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have nd : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [nd, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have da : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ da
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring
  have lv := integrableOn_mellin_of_rpow_bound (gn a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 lv tendsto_id).comp tendsto_natCast_atTop_atTop
  have tl : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (qd.congr' hEq) tl
theorem LSeries_sub_pole_eq_mellin_error {a : ℕ -> ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t -> ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (ka : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have zm : (-s).re < -1 := by simp; linarith
  have yc : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt zm zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have yb : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have ca : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi ca,
      integral_Ioi_cpow_of_lt zm zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have uu : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (gn a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := fx
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs ka
  have aak : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub uu yc, yb]
  rw [hL, aak]
  field_simp
  ring
theorem chebyshevPsi_eq_mathlib_psi (x : ℝ) :
    chebyshevPsi x = Chebyshev.psi x := by
  unfold chebyshevPsi Chebyshev.psi
  have nd : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [nd, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ioc 0 ⌊x⌋₊)]
  simp
theorem chebyshevPsi_le_six_mul {t : ℝ} (ht : 1 ≤ t) :
    chebyshevPsi t ≤ 6 * t := by
  rw [chebyshevPsi_eq_mathlib_psi]
  have h := Chebyshev.psi_le ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl4 : Real.log 4 ≤ 1.4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have eb : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h1
    linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h2 : 2 * Real.sqrt t * Real.log t ≤ 4 * t := by
    calc 2 * Real.sqrt t * Real.log t
        ≤ 2 * Real.sqrt t * (2 * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left eb (by positivity)
      _ = 4 * (Real.sqrt t * Real.sqrt t) := by ring
      _ = 4 * t := by rw [hsq]
  nlinarith
end RHDirect.Stage3RealAnalyticLandau
end
noncomputable section
open Complex DirichletCharacter Finset RHDirect
open scoped ArithmeticFunction.vonMangoldt
namespace RHDirect.Stage3ZeroFreeRegion
def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s
def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
theorem fm {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]
theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (RHDirect.LSeries_vonMangoldt_eq_neg_deriv_zeta_div hs).symm
theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (RHDirect.LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div χ hs).symm
lemma cl (f : ℕ -> ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring
theorem dv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have tu : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have jm : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have on : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have na : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => cl _ σ t n
  have mz : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact cl _ σ (2 * t) n
  have jm' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    jm.congr na
  have on' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    on.congr mz
  unfold LSeries
  rw [tsum_congr na, tsum_congr mz, ← tsum_mul_left, ← tsum_mul_left,
      ← (tu.mul_left 3).tsum_add (jm'.mul_left 4),
      ← ((tu.mul_left 3).add (jm'.mul_left 4)).tsum_add on']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring
lemma ds {f : ℕ -> ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre
lemma il {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]
theorem ea {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have xi :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [xi, dv χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have tu : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have jm : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => cl _ σ t n)
  have on : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact cl _ σ (2 * t) n
  have wx : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((tu.mul_left 3).add (jm.mul_left 4)).add on).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine ds wx fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have jr : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [jr, div_eq_mul_inv, ← Complex.ofReal_inv]
    have tg :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have xf :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [xf, Complex.re_ofReal_mul]
    rw [tg]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : Zm q)
    · set z : ℂ := χ (n : Zm q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : Zm q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have xp : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, xp]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : Zm q) = 1 := MulChar.one_apply hu
      have aae : ‖z‖ ≤ 1 := by
        rw [norm_mul, il hn t, mul_one]
        exact χ.norm_le_one _
      have xh :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : Zm q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [xh]
      exact fm aae
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp
theorem dm {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (negLogDerivZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs, negLogDerivZeta_eq_LSeries hs]
  have jm : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have ts : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ft : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub ts jm]
    refine ds (Summable.sub ts jm) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have jr : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
      rw [jr]
      by_cases hu : IsUnit (n : Zm q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, Complex.zero_re]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)
  simpa [Complex.sub_re] using ft
theorem dh {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := ea χ hσ t
  have h2 := dm (q := q) hσ
  linarith
theorem three_four_one_zeta_re_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := dh (1 : DirichletCharacter ℂ 1) hσ t
  have hL : ∀ s : ℂ, negLogDerivL (1 : DirichletCharacter ℂ 1) s = negLogDerivZeta s := fun s => by
    unfold negLogDerivL negLogDerivZeta
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [one_pow, hL, hL] at h
  exact h
end RHDirect.Stage3ZeroFreeRegion
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace RHDirect.Stage4ExplicitFormula
theorem iz {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / c := by
  have h1 : (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [h1, integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) c⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul, abs_of_pos hc]
  field_simp [hc.ne']
theorem cb {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    h1.comp_mul_left' (inv_ne_zero hc.ne')
  refine (h2.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]
def am (y c t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
    (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
def dt (y c : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, am y c t
lemma eh (c t : ℝ) :
    ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]
lemma ap {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    ‖am y c t‖ ≤ y ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
  unfold am
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
  rw [hre]
  have hle : ‖(c : ℂ) + I * (t : ℂ)‖ ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    have hsq : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 := by
      have h1 : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := eh c t
      have h2 : ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        have : (c : ℂ) + 1 + I * (t : ℂ) = ((c + 1 : ℝ) : ℂ) + I * (t : ℂ) := by push_cast; ring
        rw [this, eh]
      nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + I * (t : ℂ)), norm_nonneg ((c : ℂ) + 1 + I * (t : ℂ))]
  have cu : 0 < c ^ 2 + t ^ 2 := by positivity
  have oq : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    calc c ^ 2 + t ^ 2 = ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + I * (t : ℂ)‖ := by
          rw [← sq, eh]
      _ ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) cu oq
theorem gl {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (am y c) := by
  unfold am
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have da : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) := by
    have hEq : (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) =
        fun t : ℝ => cexp (Complex.log (y : ℂ) * ((c : ℂ) + I * (t : ℂ))) :=
      funext fun t => Complex.cpow_def_of_ne_zero hyC _
    rw [hEq]; fun_prop
  refine da.div (by fun_prop) fun t => mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
theorem gh {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (am y c) :=
  ((cb hc).const_mul (y ^ c)).mono'
    (gl hy hc).aestronglyMeasurable
    (Eventually.of_forall (ap hy hc))
set_option maxHeartbeats 2000000 in
theorem ic {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    dt y c = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  let h : ℝ -> ℂ := fun u =>
    ((Real.exp (-c * max u 0) - Real.exp (-(c + 1) * max u 0) : ℝ) : ℂ)
  have uc : Continuous h := by
    dsimp only [h]; fun_prop
  have kk : ∀ u ≤ (0 : ℝ), h u = 0 := by
    intro u hu
    simp [h, max_eq_right hu]
  have kj : ∀ u : ℝ, 0 < u ->
      h u = cexp (-(c : ℂ) * (u : ℂ)) - cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ)) := by
    intro u hu
    simp only [h, max_eq_left hu.le, Complex.ofReal_sub, Complex.ofReal_exp]
    push_cast
    rfl
  have yk : Integrable h := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun u hu => (kk u hu).symm) measurableSet_Iic
    · have hi1 : IntegrableOn (fun u : ℝ => cexp (-(c : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp [hc]) 0
      have hi2 : IntegrableOn (fun u : ℝ => cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      exact (hi1.sub hi2).congr_fun (fun u hu => (kj u hu).symm) measurableSet_Ioi
  have hf_eq : ∀ ξ : ℝ, FourierTransform.fourier h ξ =
      1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
           ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq']
    have dr : ∫ u : ℝ, cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u =
        (∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) +
        (∫ u in Ioi (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
      have qw : Integrable (fun u : ℝ =>
          cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
        refine yk.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
        · exact ((by fun_prop : Continuous fun u : ℝ =>
            cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I)).smul uc).aestronglyMeasurable
        · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        qw.integrableOn qw.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [dr]
    have qs : ∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      rw [kk u hu, smul_zero]
    rw [qs, zero_add]
    set a₁ : ℂ := -((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    set a₂ : ℂ := -((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    have ha₁ : a₁.re < 0 := by simp [a₁, hc]
    have ha₂ : a₂.re < 0 := by simp [a₂]; linarith
    have ca : Set.EqOn
        (fun u : ℝ => cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u)
        (fun u : ℝ => cexp (a₁ * (u : ℂ)) - cexp (a₂ * (u : ℂ))) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [smul_eq_mul, kj u hu, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have gs : inner ℝ u ξ = u * ξ := by simp [mul_comm]
      rw [gs]
      congr 1
      · congr 1; dsimp only [a₁]; push_cast; ring
      · congr 1; dsimp only [a₂]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi ca,
      integral_sub (integrableOn_exp_mul_complex_Ioi ha₁ 0) (integrableOn_exp_mul_complex_Ioi ha₂ 0),
      integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne₁ : (c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hne₂ : (c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    dsimp only [a₁, a₂]
    field_simp [hne₁, hne₂]
    ring
  have abn : Integrable (FourierTransform.fourier h) := by
    have lw : FourierTransform.fourier h = fun ξ : ℝ =>
        1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
             ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := funext hf_eq
    rw [lw]
    have hdom : Integrable (fun ξ : ℝ => (c ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      (cb hc).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have dp : Continuous (fun ξ : ℝ =>
          1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
               ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))) := by
        refine continuous_const.div (by fun_prop) fun ξ => mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact dp.aestronglyMeasurable
    · have h0 := ap one_pos hc (2 * Real.pi * ξ)
      simpa [am, Complex.one_cpow] using h0
  have og := yk.fourierInv_fourier_eq abn (uc.continuousAt (x := Real.log y))
  rw [Real.fourierInv_eq'] at og
  have cx : ∫ ξ : ℝ, cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
      FourierTransform.fourier h ξ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    have hrew : (fun ξ : ℝ =>
        cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
          FourierTransform.fourier h ξ) =
        fun ξ : ℝ => (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi * ξ) := by
      funext ξ
      rw [hf_eq ξ, smul_eq_mul, mul_one_div]
      have gs : inner ℝ ξ (Real.log y) = Real.log y * ξ := rfl
      rw [gs]
      congr 2
      push_cast; ring
    rw [hrew]
    have iw := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi)
    rw [iw]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr h2pi), Complex.real_smul, Complex.ofReal_inv]
  rw [cx] at og
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have ig := congrArg ((y : ℂ) ^ (c : ℂ) * ·) og
  have qd : (y : ℂ) ^ (c : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) =
      dt y c := by
    unfold dt
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    unfold am
    rw [mul_div_assoc', Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC,
      ← Complex.ofReal_log hy.le, ← Complex.exp_add]
    congr 2; ring
  have tl : (y : ℂ) ^ (c : ℂ) * h (Real.log y) = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hy.le]
    by_cases hy1 : 1 ≤ y
    · have abc : 0 ≤ Real.log y := Real.log_nonneg hy1
      have nk : max (1 - 1 / y) 0 = 1 - 1 / y := by
        rw [max_eq_left]
        have : 1 / y ≤ 1 := (div_le_one hy).mpr hy1
        linarith
      rw [nk]
      dsimp only [h]
      rw [max_eq_left abc, ← Complex.ofReal_mul]
      congr 1
      have h1 : y ^ c * Real.exp (-c * Real.log y) = 1 := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -c * Real.log y = 0 := by ring
        rw [this, Real.exp_zero]
      have h2 : y ^ c * Real.exp (-(c + 1) * Real.log y) = 1 / y := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -(c + 1) * Real.log y = -Real.log y := by ring
        rw [this, Real.exp_neg, Real.exp_log hy, one_div]
      rw [mul_sub, h1, h2]
    · push Not at hy1
      have abb : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1.le
      have nk : max (1 - 1 / y) 0 = 0 := by
        rw [max_eq_right]
        have : 1 ≤ 1 / y := (one_le_div hy).mpr hy1.le
        linarith
      rw [nk, kk (Real.log y) abb, mul_zero, Complex.ofReal_zero]
  rw [qd, tl] at ig
  exact ig
lemma ja {f : ℝ -> ℂ} (hf : Integrable f) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, f t) - (∫ t : ℝ, f t) =
      -((∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)) := by
  have h1 : (∫ t in Iic (-T), f t) + (∫ t in Ioc (-T) T, f t) = ∫ t in Iic T, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioc_eq_Iic (by linarith)]
  have h2 : (∫ t in Iic T, f t) + (∫ t in Ioi T, f t) = ∫ t : ℝ, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  linear_combination h1 + h2
lemma ge {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 2)⁻¹ = 1 / T := by
  have ca : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi ca,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
  have da : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [da]
  field_simp [hT.ne']
  ring
lemma ip (g : ℝ -> ℝ) (T : ℝ) :
    ∫ t in Iic (-T), g (-t) = ∫ t in Ioi T, g t := by
  rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self _ volume,
    ← MeasureTheory.integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : T ≤ t
  · have h1 : -t ∈ Iic (-T) := by simp [ht]
    have h2 : t ∈ Ici T := ht
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : -t ∉ Iic (-T) := by simp [ht]
    have h2 : t ∉ Ici T := ht
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
lemma ek (x : ℝ) : 0 ≤ RHDirect.chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
theorem chebyshevPsi_le_six_mul {x : ℝ} (hx : 1 ≤ x) :
    RHDirect.chebyshevPsi x ≤ 6 * x := by
  have hx0 : 0 < x := by linarith
  have hpsi : RHDirect.chebyshevPsi x = Chebyshev.psi x := by
    unfold RHDirect.chebyshevPsi Chebyshev.psi
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp
  rw [hpsi]
  have h1 := Chebyshev.psi_le hx
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have op : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : Real.log x ≤ 2 * Real.sqrt x := by
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have h3 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos op
    linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  nlinarith
set_option maxHeartbeats 2000000 in
theorem fy {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) ≤ 6 * c / (c - 1) := by
  have hc0 : 0 < c := by linarith
  have wx : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  refine wx.tsum_le_of_sum_range_le fun N => ?_
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp [div_nonneg (by positivity : 0 ≤ 6 * c) (by linarith : 0 ≤ c - 1)]
  · push Not at hN
    set M : ℕ := N - 1
    have hM1 : 1 ≤ M := by omega
    have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hrange : ∑ n ∈ Finset.range N, Λ n * (n : ℝ) ^ (-c) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-c) := by
      have cx : Finset.range N = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [cx, Finset.sum_insert (by simp)]
      simp
    rw [hrange]
    have hab := Stage3RealAnalyticLandau.abel_summation_dirichlet (fun n => (Λ n : ℂ)) hMR (c : ℂ)
    have hre := congrArg Complex.re hab
    have qd : (∑ n ∈ Finset.Icc 1 ⌊(M : ℝ)⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-(c : ℂ))).re =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-c) := by
      rw [Nat.floor_natCast, Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have da : (n : ℂ) ^ (-(c : ℂ)) = (((n : ℝ) ^ (-c) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]; simp
      rw [da, ← Complex.ofReal_mul, Complex.ofReal_re]
    have oo : ∀ t : ℝ, Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t =
        (RHDirect.chebyshevPsi t : ℂ) := fun t => by
      unfold Stage3RealAnalyticLandau.stepSum RHDirect.chebyshevPsi
      rw [Complex.ofReal_sum]
      have cx : Finset.range (⌊t⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [cx, Finset.sum_insert (by simp)]; simp
    have hMpow : ((M : ℝ) : ℂ) ^ (-(c : ℂ)) = (((M : ℝ) ^ (-c) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith)]; simp
    have pm : (∫ t in (1 : ℝ)..(M : ℝ),
        Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1)).re =
        ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) := by
      have ca : Set.EqOn
          (fun t : ℝ => Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1))
          (fun t : ℝ => ((RHDirect.chebyshevPsi t * t ^ (-c - 1) : ℝ) : ℂ)) (Set.uIcc 1 M) := by
        intro t ht
        dsimp only
        rw [Set.uIcc_of_le hMR] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [oo t, Complex.ofReal_mul]
        congr 1
        rw [Complex.ofReal_cpow ht0.le]; simp
      rw [intervalIntegral.integral_congr ca, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [qd, oo M, hMpow, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.re_ofReal_mul, pm] at hre
    rw [hre]
    have hpsiM : RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) ≤ 6 * (M : ℝ) ^ (1 - c) := by
      have h1 : RHDirect.chebyshevPsi M ≤ 6 * (M : ℝ) := chebyshevPsi_le_six_mul hMR
      have da : (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 - c) := by
        calc (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-c) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ (1 + -c) := (Real.rpow_add (by linarith) _ _).symm
          _ = (M : ℝ) ^ (1 - c) := by rw [sub_eq_add_neg]
      calc RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c)
          ≤ (6 * (M : ℝ)) * (M : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
        _ = 6 * ((M : ℝ) * (M : ℝ) ^ (-c)) := by ring
        _ = 6 * (M : ℝ) ^ (1 - c) := by rw [da]
    have pn : ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) := by
      have gr : IntervalIntegrable (fun t : ℝ => RHDirect.chebyshevPsi t * t ^ (-c - 1))
          volume (1 : ℝ) M := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hMR).mpr ?_
        refine Integrable.mono'
          (integrableOn_const (C := 6 * (M : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · have hm : Measurable RHDirect.chebyshevPsi := by
            have h : RHDirect.chebyshevPsi =
                (fun k : ℕ => ∑ n ∈ Finset.range (k + 1), Λ n) ∘ Nat.floor := rfl
            rw [h]; exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
          exact (hm.mul (measurable_id.pow_const _)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
          have ht1 : 1 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          have gj : t ^ (-c - 1) ≤ 1 := by
            calc t ^ (-c - 1) ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
              _ = 1 := Real.rpow_zero t
          rw [Real.norm_of_nonneg (mul_nonneg (ek t)
            (Real.rpow_nonneg ht0.le _))]
          calc RHDirect.chebyshevPsi t * t ^ (-c - 1)
              ≤ RHDirect.chebyshevPsi t * 1 :=
                mul_le_mul_of_nonneg_left gj (ek t)
            _ = RHDirect.chebyshevPsi t := mul_one _
            _ ≤ 6 * t := chebyshevPsi_le_six_mul ht1
            _ ≤ 6 * (M : ℝ) := by linarith [ht.2]
      have hq : IntervalIntegrable (fun t : ℝ => 6 * t ^ (-c)) volume (1 : ℝ) M := by
        have hc_cont : ContinuousOn (fun t : ℝ => 6 * t ^ (-c)) (Set.uIcc 1 M) := by
          rw [Set.uIcc_of_le hMR]
          exact continuousOn_const.mul
            (continuousOn_id.rpow_const fun t ht => Or.inl (by simp; linarith [ht.1]))
        exact hc_cont.intervalIntegrable
      refine intervalIntegral.integral_mono_on hMR gr hq fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have da : t * t ^ (-c - 1) = t ^ (-c) := by
        calc t * t ^ (-c - 1) = t ^ (1 : ℝ) * t ^ (-c - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (-c - 1)) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (-c) := by congr 1; ring
      calc RHDirect.chebyshevPsi t * t ^ (-c - 1)
          ≤ (6 * t) * t ^ (-c - 1) :=
            mul_le_mul_of_nonneg_right (chebyshevPsi_le_six_mul ht.1) (Real.rpow_nonneg ht0.le _)
        _ = 6 * (t * t ^ (-c - 1)) := by ring
        _ = 6 * t ^ (-c) := by rw [da]
    have vr : ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) =
        6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h => by
          rw [Set.uIcc_of_le hMR] at h; linarith [h.1]⟩)]
      rw [Real.one_rpow]
      have heq : -c + 1 = 1 - c := by ring
      rw [heq]
      field_simp [show c - 1 ≠ 0 by linarith, show 1 - c ≠ 0 by linarith]
      ring
    have hstep1 : RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) +
        c * ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) := by
      linarith [mul_le_mul_of_nonneg_left (pn.trans_eq vr) hc0.le]
    have hstep2 : 6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) =
        6 * c / (c - 1) - 6 * (M : ℝ) ^ (1 - c) / (c - 1) := by
      field_simp [show c - 1 ≠ 0 by linarith]
      ring
    have hnn : 0 ≤ 6 * (M : ℝ) ^ (1 - c) / (c - 1) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
    linarith
def psi1Char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (Λ n : ℂ) * χ n * ((max (x - (n : ℝ)) 0 : ℝ) : ℂ)
def truncatedPerronPsi1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x c T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T,
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
lemma ml {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)))
      (psi1Char χ x) := by
  have hEq : ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if n = 0 then (0 : ℂ)
       else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ))) = psi1Char χ x := by
    unfold psi1Char
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [if_neg hn0, ← Complex.ofReal_mul]
      congr 2
      rw [mul_max_of_nonneg _ _ hx.le, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne', mul_zero]
  rw [← hEq]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hn' : ⌊x⌋₊ + 1 ≤ n := by simpa using hn
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0]
  have hlt : x < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2; linarith
  have nk : max (1 - (n : ℝ) / x) 0 = 0 :=
    max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact hlt.le)
  rw [nk]; simp
lemma hj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ ≤
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) := by
  have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
  rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
  have tt : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have xb : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  unfold LSeries
  refine (norm_tsum_le_tsum_norm tt.norm).trans (tt.norm.tsum_le_tsum (fun n => ?_) xb)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn]
    have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hre, Real.rpow_neg hnR.le, div_eq_mul_inv]
    calc ‖χ (n : Zm q)‖ * Λ n * ((n : ℝ) ^ c)⁻¹
        ≤ 1 * Λ n * ((n : ℝ) ^ c)⁻¹ := by
          gcongr; exact χ.norm_le_one _
      _ = Λ n * ((n : ℝ) ^ c)⁻¹ := by ring
set_option maxHeartbeats 2000000 in
theorem gf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    psi1Char χ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ,
          Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
            (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
            (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
  have hc0 : 0 < c := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let F : ℕ -> ℝ -> ℂ := fun n t =>
    if n = 0 then 0
    else (Λ n : ℂ) * χ n * (x : ℂ) * am (x / (n : ℝ)) c t
  have nz : ∀ n : ℕ, Integrable (F n) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (gh (div_pos hx hnR) hc0).const_mul _
  have xb : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  have rn : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (xb.mul_left (x ^ (c + 1) * (Real.pi / c)))
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ∫ t : ℝ, ‖(Λ n : ℂ) * χ n * (x : ℂ) * am (x / (n : ℝ)) c t‖
          ≤ ∫ t : ℝ, (Λ n * x * (x / (n : ℝ)) ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((cb hc0).const_mul _) (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hx.le]
            calc Λ n * ‖χ n‖ * x * ‖am (x / (n : ℝ)) c t‖
                ≤ Λ n * 1 * x * ((x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹) := by
                  gcongr
                  · exact χ.norm_le_one _
                  · exact ap (div_pos hx hnR) hc0 t
              _ = Λ n * x * (x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹ := by ring
        _ = (Λ n * x * (x / (n : ℝ)) ^ c) * (Real.pi / c) := by
            rw [integral_const_mul, iz hc0]
        _ = x ^ (c + 1) * (Real.pi / c) * (Λ n * (n : ℝ) ^ (-c)) := by
            rw [Real.div_rpow hx.le hnR.le, Real.rpow_add hx, Real.rpow_one,
              Real.rpow_neg hnR.le, div_eq_mul_inv]
            ring
  have hswap := hasSum_integral_of_summable_integral_norm nz rn
  have aah : ∀ t : ℝ, ∑' n : ℕ, F n t =
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    intro t
    have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
    rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
    set W : ℂ := (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
    have tt : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
      χ.LSeriesSummable_twist_vonMangoldt hs
    have h1 := (tt.hasSum.mul_right W).tsum_eq
    rw [mul_div_assoc]
    change ∑' n : ℕ, F n t = (∑' n : ℕ, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((c : ℂ) + I * (t : ℂ)) n) * W
    rw [← h1]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      unfold am
      have hpow1 : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) := by
        have hxnC : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hx hnR).ne'
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
        rw [Complex.cpow_def_of_ne_zero hxnC, Complex.cpow_def_of_ne_zero hxC,
          Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub, ← Complex.ofReal_log (div_pos hx hnR).le,
          Real.log_div hx.ne' hnR.ne', ← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hnR.le]
        congr 1; push_cast; ring
      have xp : (x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) := by
        have zl : (c : ℂ) + 1 + I * (t : ℂ) = 1 + ((c : ℂ) + I * (t : ℂ)) := by ring
        rw [zl, Complex.cpow_add 1 ((c : ℂ) + I * (t : ℂ)) hxC, Complex.cpow_one]
      rw [hpow1]
      dsimp only [W]
      calc (Λ n : ℂ) * χ (n : Zm q) * (x : ℂ) *
              ((x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))))
          = χ (n : Zm q) * (Λ n : ℂ) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) *
              (((x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) := by ring
        _ = _ := by rw [xp]
  simp_rw [aah] at hswap
  have ig := hswap.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have my : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [integral_const_mul, mul_left_comm]
      change (Λ n : ℂ) * χ n * (x : ℂ) * dt (x / (n : ℝ)) c = _
      rw [ic (div_pos hx hnR) hc0]
      have yt : 1 / (x / (n : ℝ)) = (n : ℝ) / x := by field_simp [hx.ne', hnR.ne']
      rw [yt]
      ring
  have jm := ig.congr_fun fun n => (my n).symm
  exact (ml χ hx).unique jm
set_option maxHeartbeats 2000000 in
theorem norm_psi1Char_sub_truncatedPerron_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    ‖psi1Char χ x - truncatedPerronPsi1 χ x c T‖ ≤
      (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
  have hc0 : 0 < c := by linarith
  set f : ℝ -> ℂ := fun t =>
    Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
      (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
  set S : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hS_le : S ≤ 6 * c / (c - 1) := fy hc
  have abo : AEStronglyMeasurable f volume := by
    have dp : Continuous f := by
      dsimp only [f]
      have hL : Continuous (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))) := by
        unfold Stage3ZeroFreeRegion.negLogDerivL
        have kb : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have ft : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} := by
          intro s hs
          have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
          exact (DirichletCharacter.differentiableAt_LFunction χ s (.inl hs1)).differentiableWithinAt
        have td : ContinuousOn (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} :=
          ft.continuousOn
        have td' : ContinuousOn (deriv (DirichletCharacter.LFunction χ)) {s : ℂ | 1 < s.re} :=
          (ft.deriv kb).continuousOn
        have vi : Continuous (fun t : ℝ => (c : ℂ) + I * (t : ℂ)) := by fun_prop
        have de : ∀ t : ℝ, ((c : ℂ) + I * (t : ℂ)) ∈ {s : ℂ | 1 < s.re} := fun t => by simp [hc]
        refine (td'.comp_continuous vi de).neg.div (td.comp_continuous vi de) fun t => ?_
        have hs1 : (c : ℂ) + I * (t : ℂ) ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) (by simp [hc.le])
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have da : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) := by
        have hEq : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) =
            fun t : ℝ => cexp (Complex.log (x : ℂ) * ((c : ℂ) + 1 + I * (t : ℂ))) :=
          funext fun t => Complex.cpow_def_of_ne_zero hxC _
        rw [hEq]; fun_prop
      refine (hL.mul da).div (by fun_prop) fun t => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact dp.aestronglyMeasurable
  have mg : ∀ t : ℝ, ‖f t‖ ≤ (S * x ^ (c + 1)) * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    dsimp only [f]
    have hre : ((c : ℂ) + 1 + I * (t : ℂ)).re = c + 1 := by simp
    have h0 := ap one_pos hc0 t
    have fz : ‖(1 : ℂ) / (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))‖ ≤
        (c ^ 2 + t ^ 2)⁻¹ := by
      simpa [am, Complex.one_cpow] using h0
    rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
    have fz' : x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖ ≤
        x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _)
      simpa [norm_div, norm_one, one_div] using fz
    calc ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ *
            (x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖)
        ≤ S * (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) :=
          mul_le_mul (hj χ hc t) fz' (by positivity) hS_nn
      _ = S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by ring
  have tb : Integrable f :=
    ((cb hc0).const_mul (S * x ^ (c + 1))).mono' abo
      (Eventually.of_forall mg)
  have ow : ∀ t : ℝ, t ≠ 0 -> ‖f t‖ ≤ S * x ^ (c + 1) / t ^ 2 := by
    intro t ht
    have h1 := mg t
    have h2 : (c ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_ne_zero ht) (by linarith [sq_nonneg c])
    calc ‖f t‖ ≤ S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := h1
      _ ≤ S * x ^ (c + 1) * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = S * x ^ (c + 1) / t ^ 2 := by rw [div_eq_mul_inv]
  rw [gf χ hx hc]
  unfold truncatedPerronPsi1
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, f t)‖ ≤ _
  rw [← mul_sub, ← neg_sub (∫ t in (-T)..T, f t), ja tb hT, neg_neg,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ua : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ioi T) := by
    have h1 : IntegrableOn (fun t : ℝ => (S * x ^ (c + 1)) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul (S * x ^ (c + 1))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hpos_tail : ‖∫ t in Ioi T, f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Ioi T, f t‖ ≤ ∫ t in Ioi T, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          setIntegral_mono_on tb.integrableOn.norm ua measurableSet_Ioi fun t ht =>
            ow t (hT.trans ht).ne'
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, ge hT]; ring
  have qu : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Iic (-T)) := by
    have h1 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ici T) :=
      ua.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
    have h2 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Neg.neg ⁻¹' Ici T) := h1.comp_neg
    have nd : Neg.neg ⁻¹' Ici T = Iic (-T) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rwa [nd] at h2
  have hneg_tail : ‖∫ t in Iic (-T), f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Iic (-T), f t‖ ≤ ∫ t in Iic (-T), ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Iic (-T), S * x ^ (c + 1) / (-t) ^ 2 :=
          setIntegral_mono_on tb.integrableOn.norm qu measurableSet_Iic fun t ht => by
            have ht0 : t ≠ 0 := by linarith [Set.mem_Iic.mp ht]
            simpa [neg_sq] using ow t ht0
      _ = ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          ip (fun u => S * x ^ (c + 1) / u ^ 2) T
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, ge hT]; ring
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (S * x ^ (c + 1) / T)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
    _ = S * x ^ (c + 1) / (Real.pi * T) := by field_simp [Real.pi_ne_zero, hT.ne']
    _ ≤ (6 * c / (c - 1)) * x ^ (c + 1) / (Real.pi * T) := by gcongr
    _ = (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
        field_simp [Real.pi_ne_zero, hT.ne', show c - 1 ≠ 0 by linarith]
end RHDirect.Stage4ExplicitFormula
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace RHDirect.Stage5ZetaZeroFree
theorem gc {f : ℂ -> ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have gi : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ -> ℂ := fun w => f (z₀ + w) - f z₀
  have abl : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  have hε : ∀ ε : ℝ, 0 < ε ->
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' abl hmaps hR gi hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have ig : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have fz : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ fz two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]
theorem fa {f : ℂ -> ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have yd : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have dp : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have cx : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div cx hne).mul continuousAt_const)
    simpa using dp.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim yd ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := gc hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have ig : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith
lemma cg {f : ℂ -> ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have vh : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have lb : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (Complex.differentiableOn_dslope vh).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨lb.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact lb.continuousOn
  have fk := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at fk
  have ok : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have th : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have kd : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne kd
    have gt : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (th θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [th θ]
    have dp : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (Set.uIcc 0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => th θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt gt dp.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    rw [h2pi, sub_self]
  have ca : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have gr : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hq : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have cx := circleIntegral.integral_sub gr hq
  rw [ok, sub_zero] at cx
  rw [← cx, ← circleIntegral.integral_congr hR.le ca]
  simpa [smul_eq_mul] using fk
set_option maxHeartbeats 2000000 in
theorem borelCaratheodory_deriv_le {f : ℂ -> ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have gi : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  have fk := cg hR gi hf
  have ec : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have nt :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => ec ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have qy : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have aca : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (qy.mul (differentiableAt_const _)).mul ((aca.inv (ec ζ hζ_cb)).pow 2)
  have py : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have tf := cg (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR gi (differentiableOn_const _)
    simpa [deriv_const] using tf
  have hmean := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  unfold circleIntegral at fk nt py hmean
  have sv : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have abu : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have oi : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have kv : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, he_def,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      abu, Complex.conj_conj]
    have vu : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [vu]
    field_simp [oi, he_ne, kv]
  have vz :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have vs : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact ec _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) nt
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm vs] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (sv θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  have jw : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have jb : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at gi
      linarith
  have lu : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (jb.mul jw).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have ub : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (jb.mul (Complex.continuous_conj.comp_continuousOn jw)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (jb.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have pc : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at fk py
      rw [fk, vz, py]
      ring
    rw [h1, ← intervalIntegral.integral_add lu ub,
      ← intervalIntegral.integral_sub (lu.add ub) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have pg : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using Complex.add_conj (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [pg]; push_cast; ring
  have xx :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', Complex.exp_ne_zero]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have aas : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg Complex.re hmean3
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm jw.intervalIntegrable] at h1
      simpa [Complex.reCLM_apply] using h1
    have pm : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn jw).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const pm,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, aas]
    ring
  have ve : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have oa : (0 : ℝ) < 2 * Real.pi := by positivity
  have uj : 0 < R - r := by linarith
  have qo :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← ve, pc]
    refine (intervalIntegral.norm_integral_le_integral_norm oa.le).trans ?_
    refine intervalIntegral.integral_mono_on oa.le ?_ ?_ fun θ _ => ?_
    · exact ((jb.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn jw).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn jw))).intervalIntegrable
    · have de : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ de)
      have kd : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have ku : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have acc : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, acc, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have pl : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos uj) (pow_le_pow_left₀ uj.le kd 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, xx] at qo
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal oa
def ac (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
lemma ci {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith
theorem el {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖ac s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have fz := ci hR hρ hz.le
  unfold ac
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr fz)]
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]
theorem cq {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ac s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold ac
  have oi : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [oi]
  ring
theorem dz {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖ac s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [cq hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]
theorem br {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (ac s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have oi : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ng : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have fz : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have ec : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 oi]
  refine (ng.div fz ec).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [oi]
  ring
theorem fj {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(br hR).deriv, cq hR]
  have oi : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have cx : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have cx' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have xu : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [xu]
  field_simp [oi, cx, cx']
  ring
theorem bc {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [fj hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring
lemma bx {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀).re := by
  rw [bc hR hne]
  have od : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have xs : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos od) (pow_le_pow_left₀ od.le xs.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)
set_option maxHeartbeats 2000000 in
theorem fv {g : ℂ -> ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ -> ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r /\ ρ ≠ s₀ /\ g ρ = 0) /\
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 -> ρ ∈ L) /\
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) /\
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) /\
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => ac s₀ R ρ z)).prod) /\
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have abm : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ abm).mp hN; linarith⟩
  have ue : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have jn : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at jn
    exact le_antisymm hcl jn
  have hpeel : ∀ (n : ℕ) (f : ℂ -> ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) ->
      f s₀ ≠ 0 ->
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) ->
      M₀ < ‖f s₀‖ * q ^ n ->
      ∃ (L : List ℂ) (h : ℂ -> ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r /\ ρ ≠ s₀) /\
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) /\
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) /\
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => ac s₀ R ρ z)).prod) /\
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have nk := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (ue hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      ·
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have nk : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (ue hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, nk⟩
      ·
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ -> ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          have xr : ∃ U : Set ℂ, IsOpen U /\ Metric.closedBall s₀ R ⊆ U /\
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, jx, hU_sub, hfU⟩ := xr
          have hρU : U ∈ 𝓝 ρ :=
            jx.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd jx).mono hU_sub
          have abd : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact abd.mul hds_an
        have vu : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * ac s₀ R ρ z := by
          intro z hz
          have oi : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have fz := ci hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, ac]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [oi, fz]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := vu s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (vu z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, el hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have abk : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (vu s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, dz hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have oc : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right abk oc
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [vu z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have un : ac s₀ R ρ ρ = 0 := by simp [ac]
    have sm : (L.map (fun w => ac s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, un⟩)
    rw [sm, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have oq := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at oq
    have h0 : (L.map (fun w => ac s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp oq.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have fz := ci hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold ac at hBw
    have ng : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right fz
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp ng).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL
set_option maxHeartbeats 2000000 in
theorem hasDerivAt_radial_primitive_ball {H : ℂ -> ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have rm : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have lh : ContinuousOn H (Metric.ball s₀ r) := rm.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (rm w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have db : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have ku := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at ku
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ -> ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have jy : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have km : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact db w hw u hu
  obtain ⟨M₁, hM₁⟩ := jy.exists_bound_of_continuousOn (lh.mono km)
  obtain ⟨M₂, hM₂⟩ := jy.exists_bound_of_continuousOn (hH'_cont.mono km)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have oo : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (lh.comp ?_ fun u hu =>
          db w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (lh.comp ?_ fun u hu =>
          db z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have iw : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (lh.comp iw fun u hu => db z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp iw fun u hu => db z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have ol : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, ol⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have ku := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at ku
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul ol.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ol.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg ol.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have ol : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have de := db w (Metric.ball_subset_closedBall hw) u ol
      have zs : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds de)).hasDerivAt
      have kh : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have iw := zs.comp w kh
      have ig := ((hasDerivAt_id w).sub_const s₀).fun_mul iw
      refine ig.congr_deriv ?_
      dsimp [Function.comp]
      ring
  have kl : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have yx : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have de := db z (Metric.mem_closedBall_self hδ0.le) u hu
      have zs : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds de)).hasDerivAt
      have kh : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have iw : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u zs kh
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul iw).congr_deriv ?_
      ring
    have acf : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have iw : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (lh.comp iw fun u hu => db z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp iw fun u hu => db z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt yx acf.intervalIntegrable
    simpa using h
  rwa [kl] at oo
theorem exists_holomorphic_log_ball {h : ℂ -> ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ -> ℂ, L s₀ = 0 /\
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) /\
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ -> ℂ := fun z => deriv h z / h z
  have lg : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ -> ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have rk : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball lg hz
  refine ⟨L, hL0, rk, fun z hz => ?_⟩
  set q : ℂ -> ℂ := fun w => h w * cexp (-L w)
  have qn : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have yl : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := rk w hw
    have ii : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (yl.mul ii).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have nf : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((qn w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((qn w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at nf
  dsimp only [q] at nf
  have ig : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [nf]
  rw [ig, mul_div_cancel_left₀ _ hhz₀]
lemma fu {s₀ : ℂ} {L : List ℂ} {F : ℂ -> ℂ -> ℂ} {F' : ℂ -> ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have lw : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [lw]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]
set_option maxHeartbeats 2000000 in
theorem ev {g : ℂ -> ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r /\ ρ ≠ s₀ /\ g ρ = 0) /\
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 -> ρ ∈ L) /\
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    fv hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  have ph : ‖(L.map (fun ρ => ac s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) ->
        ‖(l.map (fun ρ => ac s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖ac s₀ R a s₀‖ ≤ 1 := by
          rw [dz hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (ac s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => ac s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) ph
  have ym : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have ud : 0 < ‖h s₀‖ := norm_pos_iff.mpr ym
  have abj : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr abj (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have we : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ ud]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have od : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) ud
    exact Real.log_le_log od h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := fa hr we hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1
  have hB_nz : ∀ ρ ∈ L, ac s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [cq hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := fu (s₀ := s₀) (L := L)
    (F := fun ρ z => ac s₀ R ρ z)
    (F' := fun ρ => deriv (ac s₀ R ρ) s₀)
    (fun ρ _ => (br hR).congr_deriv
      (br hR).deriv.symm)
    hB_nz
  have yl : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := yl.fun_mul hP_d
  have zu : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => ac s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => ac s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => ac s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀)).sum) := by
    rw [zu.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => ac s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro de
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp de
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [ym, hP_ne]
  have pg :
      ((L.map (fun ρ => deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have aaz : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) ->
        ((l.map (fun ρ => deriv (ac s₀ R ρ) s₀ / ac s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [bc hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact aaz L (fun ρ hρ => (hL ρ hρ).2.1)
  have aav : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have aaw : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [aaw, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, pg]
  rw [Complex.neg_re] at aav
  linarith
theorem jh {g : ℂ -> ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 -> ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := ev hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← bc hR hρ_ne]
    exact bx hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith
theorem fi {g : ℂ -> ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 -> ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := ev hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ -> ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← bc hR hρ_ne]
    exact bx hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) -> ρ₀ ∈ l -> φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl de
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp de with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have xj : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [xj]
    ring
  linarith
def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)
lemma bt {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)
lemma bu (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]
lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (bt ht)]
  exact (bu t).le
lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)
lemma ho (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp
lemma ff :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have uv : ∀ a b : ℂ, a ∈ U -> b ∈ U ->
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) ->
      JoinedIn U a b := by
    intro a b ha hb de
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => de t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have ce : 0 < z.re := hz.1
    have wn : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine uv z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      ·
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          wn (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using ce, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := uv z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact ce, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := uv (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := uv (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    ·
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := uv z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := uv w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected
theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have jx : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have lf : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) jx
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have li : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_fractNat).neg
  have rp : ∀ t : ℝ, 1 ≤ t -> ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have lc : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound li zero_le_one rp
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have xu : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [xu, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re ->
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have zp : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have ka : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have zh : ∀ t : ℝ, 1 ≤ t -> ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [ho, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error zh hz ka
    rw [zp] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [ho]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact lf.eqOn_of_preconnected_of_eventuallyEq lc ff
    h2U hEv ⟨hs, hs1⟩
lemma gg {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have dc : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have yf : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ dc measurableSet_Ioi fun t ht => ?_
        · have vq : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (Complex.measurable_ofReal.comp measurable_fractNat)
              (fun u hu => by simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (vq.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := yf
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs hs1
  have mt : riemannZeta s =
      1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    linear_combination hem
  have htail := gg le_rfl hs
  rw [Real.one_rpow] at htail
  rw [mt]
  calc ‖1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖1 / (s - 1) + 1‖ + ‖s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖1 / (s - 1)‖ + ‖(1 : ℂ)‖) + ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ (1 / ‖s - 1‖ + 1) + ‖s‖ * (1 / s.re) := by
        rw [norm_div, norm_one]; gcongr
    _ = 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by ring
theorem ee {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * (|s.im| + 2) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_im, abs_zero] at him; linarith
  have hbd := norm_riemannZeta_le_of_re_pos hs0 hs1
  have tv : 1 ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have pl : 1 / ‖s - 1‖ ≤ 1 := (div_le_one (by linarith)).mpr tv
  have hnorm_s : ‖s‖ ≤ |s.im| + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at h1
    linarith
  have abv : ‖s‖ / s.re ≤ 2 * (|s.im| + 2) := by
    rw [div_le_iff₀ hs0]
    nlinarith [abs_nonneg s.im]
  linarith
theorem et {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 /\
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re /\
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs0 hs1
  have uy : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have ii : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [ii, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (bt ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (bu t).le)
  have ry : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, uy]
    push_cast; rfl
  have abh : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (bt ht0.le) (Real.rpow_nonneg ht0.le _)
  have pn : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have dc : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have lu : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine dc.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (bt ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (bu t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on lu dc measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (bu t).le
  rw [ry, Complex.ofReal_im, Complex.ofReal_re]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have wr : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left pn hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le abh]
lemma cs {f : ℕ -> ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have wy : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have xa : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) wy
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have wl : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have ts := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum ts]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have jr : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [jr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [wl]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm xa).trans ?_
  refine xa.tsum_le_tsum (fun n => ?_) wy
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
lemma jz (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]
theorem norm_riemannZeta_and_inv_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re /\
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re /\
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine cs (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [ArithmeticFunction.zeta_apply, hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have ig := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at ig
    have og : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, ig]
    rw [og]
    exact cs jz hσ t
  exact ⟨h1, h2, (et hσ).2.2⟩
set_option maxHeartbeats 2000000 in
theorem eu {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have li : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fractNat
  have rp : ∀ t : ℝ, 1 ≤ t -> ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans ht)
  have hI_d := Stage3RealAnalyticLandau.hasDerivAt_mellin_of_rpow_bound li zero_le_one rp hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have kb : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [kb.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination riemannZeta_sub_pole_eq_eulerMaclaurin hz.1 hz.2
  have aat : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have aad : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (aat.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  have sy : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (bt ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (bu t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have ii : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [ii, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have zd := Complex.ofRealCLM.integral_comp_comm sy
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re zd
  have sx : IntegrableOn (fun t : ℝ => -(fractNat t * Real.log t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((measurable_fractNat.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (bt ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have eb : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have pc : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 : fractNat t * Real.log t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (bu t).le eb (Real.log_nonneg ht1.le) zero_le_one
    calc fractNat t * Real.log t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [pc]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * Real.log t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have ii : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [ii, ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have zd := Complex.ofRealCLM.integral_comp_comm sx
    simpa [Complex.ofRealCLM_apply, integral_neg] using congrArg Complex.re zd
  have oe : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
      rw [aad]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have jt : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [jt, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [neg_sub, Complex.sub_re, Complex.re_ofReal_mul, hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, Complex.neg_re, hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have dc : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have lu : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine dc.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (bt ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (bu t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on lu dc measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (bu t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (bt ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  obtain ⟨jk, hz_ge, _⟩ := et hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [jk])
  unfold Stage3ZeroFreeRegion.negLogDerivZeta
  rw [hz_eq, Complex.div_ofReal_re]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) oe (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith
theorem norm_negLogDerivZeta_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤
      (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re /\
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  refine ⟨?_, eu hσ⟩
  rw [Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hs,
    Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hsσ]
  have hsumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hsσ
  have hsumt := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  unfold LSeries
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumσ]
  refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
  refine hsumt.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    have jr : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
    rw [jr, ← Complex.ofReal_div, Complex.ofReal_re]
lemma ix : 87 + 40 * Real.log (48000 : ℝ) < 1000 := by
  have da : (48000 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
  have eb : Real.log (48000 : ℝ) ≤ 16 * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 48000) da
    rw [Real.log_pow] at h1
    simpa using h1
  have ot : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith
set_option maxHeartbeats 2000000 in
theorem fn {s : ℂ} (him : 4 ≤ |s.im|)
    (hre : 1 - 1 / (14000 * Real.log (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  have aba : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hz
  set γ : ℝ := s.im
  set β : ℝ := s.re
  set L : ℝ := Real.log (|γ| + 2)
  have qc : 1 < L := by
    have h6 : Real.exp 1 < |γ| + 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h6)
  have ij : 0 < L := zero_lt_one.trans qc
  set δ : ℝ := 1 / (2000 * L)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβ_gt : 7 / 8 < β := by
    have h1 : 1 / (14000 * L) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_le : σ ≤ 5 / 4 := by linarith
  set s₁ : ℂ := (σ : ℂ) + I * (γ : ℂ)
  have hs₁_re : s₁.re = σ := by simp [s₁]
  have hs₁_im : s₁.im = γ := by simp [s₁]
  have hs₁_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₁ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have bo := Complex.abs_im_le_norm (1 - s₁)
    rw [Complex.sub_im, Complex.one_im, hs₁_im] at bo
    have hge4 : 4 ≤ |0 - γ| := by simpa [abs_neg] using him
    linarith
  have hs₁_nz : riemannZeta s₁ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re]; linarith)
  set M₁ : ℝ := 12 * (|γ| + 2) / δ
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₁_bd : ∀ z ∈ Metric.closedBall s₁ (1 / 2), ‖riemannZeta z‖ ≤ M₁ * ‖riemannZeta s₁‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have fs := (abs_le.mp ((Complex.abs_re_le_norm (z - s₁)).trans hz))
    have bo := (abs_le.mp ((Complex.abs_im_le_norm (z - s₁)).trans hz))
    rw [Complex.sub_re, hs₁_re] at fs
    rw [Complex.sub_im, hs₁_im] at bo
    have fr : 1 / 2 ≤ z.re := by linarith
    have iq : z.re ≤ 2 := by linarith
    have ks : 1 ≤ |z.im| := by
      have : |γ| - 1 / 2 ≤ |z.im| := by
        have ku : |γ| ≤ |z.im| + |z.im - γ| := by
          have := abs_sub_le γ z.im 0
          linarith [abs_sub_comm γ z.im, show |γ - 0| = |γ| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [(abs_le.mpr bo)]
      linarith
    have qf : |z.im| ≤ |γ| + 1 / 2 := by
      have ku : |z.im| ≤ |γ| + |z.im - γ| := by
        simpa [add_sub_cancel] using abs_add_le γ (z.im - γ)
      linarith [(abs_le.mpr bo)]
    have mu : ‖riemannZeta z‖ ≤ 6 * (|γ| + 2) := by
      have h := ee fr iq ks
      linarith
    have hinv_s₁ : ‖1 / riemannZeta s₁‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 γ
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₁‖ ≤ M₁ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₁ = riemannZeta z * (1 / riemannZeta s₁) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₁‖
          ≤ (6 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul mu hinv_s₁ (norm_nonneg _) (by positivity)
        _ = M₁ := by dsimp only [M₁]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₁_nz)).mp h1
  have hs₁_zeros : ∀ ρ ∈ Metric.closedBall s₁ (1 / 4), riemannZeta ρ = 0 -> ρ.re ≤ s₁.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re] at hgt; linarith) hρ0
  have hs_mem : s ∈ Metric.closedBall s₁ (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have ft : s - s₁ = (((β - σ : ℝ) : ℂ)) := Complex.ext (by simp [s₁, β]) (by simp [s₁, γ])
    rw [ft, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hlandau₁ := fi (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM₁_ge1 hs₁_an hs₁_nz hs₁_bd hs₁_zeros hs_mem hz
  have hs₁_sub_s : s₁ - s = (((σ - β : ℝ) : ℂ)) := Complex.ext (by simp [s₁, β]) (by simp [s₁, γ])
  have aar : (1 / (s₁ - s)).re = 1 / (σ - β) := by
    rw [hs₁_sub_s, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre_err : (s₁ - s).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [hs₁_sub_s, Complex.ofReal_re, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hle : σ - β ≤ 1 / 4 := by dsimp only [σ]; linarith
    linarith
  have hbound₁ : (Stage3ZeroFreeRegion.negLogDerivZeta s₁).re ≤
      8 * Real.log M₁ + 1 - 1 / (σ - β) := by
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    rw [aar] at hlandau₁
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at hlandau₁
    linarith
  set s₂ : ℂ := (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ)
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₂ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have bo := Complex.abs_im_le_norm (1 - s₂)
    rw [Complex.sub_im, Complex.one_im, hs₂_im] at bo
    have hge8 : 8 ≤ |0 - 2 * γ| := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_pos two_pos]; linarith
    linarith
  have hs₂_nz : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  set M₂ : ℝ := 24 * (|γ| + 2) / δ
  have hM₂_ge1 : 1 ≤ M₂ := by
    dsimp only [M₂]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₂_bd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖riemannZeta z‖ ≤ M₂ * ‖riemannZeta s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have fs := (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz))
    have bo := (abs_le.mp ((Complex.abs_im_le_norm (z - s₂)).trans hz))
    rw [Complex.sub_re, hs₂_re] at fs
    rw [Complex.sub_im, hs₂_im] at bo
    have fr : 1 / 2 ≤ z.re := by linarith
    have iq : z.re ≤ 2 := by linarith
    have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos two_pos]
    have ks : 1 ≤ |z.im| := by
      have ku : |2 * γ| ≤ |z.im| + |z.im - 2 * γ| := by
        have := abs_sub_le (2 * γ) z.im 0
        linarith [abs_sub_comm (2 * γ) z.im, show |2 * γ - 0| = |2 * γ| by simp,
          show |z.im - 0| = |z.im| by simp]
      linarith [(abs_le.mpr bo)]
    have qf : |z.im| ≤ 2 * |γ| + 1 / 2 := by
      have ku : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      linarith [(abs_le.mpr bo)]
    have mu : ‖riemannZeta z‖ ≤ 12 * (|γ| + 2) := by
      have h := ee fr iq ks
      linarith
    have hinv_s₂ : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 (2 * γ)
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₂‖ ≤ M₂ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₂ = riemannZeta z * (1 / riemannZeta s₂) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₂‖
          ≤ (12 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul mu hinv_s₂ (norm_nonneg _) (by positivity)
        _ = M₂ := by dsimp only [M₂]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp h1
  have hs₂_zeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), riemannZeta ρ = 0 -> ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re] at hgt; linarith) hρ0
  have hbound₂ : (Stage3ZeroFreeRegion.negLogDerivZeta s₂).re ≤ 8 * Real.log M₂ := by
    have h := jh (r := 1 / 4) (R := 1 / 2)
      (by norm_num) (by norm_num) hM₂_ge1 hs₂_an hs₂_nz hs₂_bd hs₂_zeros
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at h
    exact h
  have hbound₀ : (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := eu hσ1
    have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hσ_sub] at h
  have h341 := Stage3ZeroFreeRegion.three_four_one_zeta_re_nonneg hσ1 γ
  have h2it : (σ : ℂ) + 2 * I * (γ : ℂ) = s₂ := by dsimp only [s₂]; push_cast; ring
  rw [h2it] at h341
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    dsimp only [M₁, M₂]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg γ]) hδ_pos.le
  have hlogM₁ : Real.log M₁ ≤ Real.log M₂ := Real.log_le_log (by linarith) hM₁_le_M₂
  have hlogM₂ : Real.log M₂ ≤ Real.log (48000 : ℝ) + 2 * L := by
    have hL_le : L ≤ |γ| + 2 := (Real.log_le_sub_one_of_pos (by linarith [abs_nonneg γ])).trans (by linarith)
    have hM₂_le : M₂ ≤ 48000 * (|γ| + 2) ^ 2 := by
      have hM₂_eq : M₂ = 48000 * (|γ| + 2) * L := by
        dsimp only [M₂, δ]; field_simp [ij.ne']; ring
      rw [hM₂_eq]
      nlinarith [abs_nonneg γ]
    calc Real.log M₂ ≤ Real.log (48000 * (|γ| + 2) ^ 2) := Real.log_le_log (by linarith) hM₂_le
      _ = Real.log (48000 : ℝ) + Real.log ((|γ| + 2) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log (48000 : ℝ) + 2 * L := by rw [Real.log_pow]; push_cast; rfl
  have herr_strict : 7 + 32 * Real.log M₁ + 8 * Real.log M₂ < 1 / (2 * δ) := by
    have h1000 : 1000 * L = 1 / (2 * δ) := by
      dsimp only [δ]; field_simp [ij.ne']; ring
    have pc : 7 + 32 * Real.log M₁ + 8 * Real.log M₂ ≤ (87 + 40 * Real.log (48000 : ℝ)) * L := by
      nlinarith [hlogM₁, hlogM₂, qc, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 48000)]
    have h2 : (87 + 40 * Real.log (48000 : ℝ)) * L < 1000 * L :=
      mul_lt_mul_of_pos_right ix ij
    linarith
  have pp : 4 / (σ - β) < 7 / (2 * δ) := by
    have h1 : 4 / (σ - β) < 3 / δ + 1 / (2 * δ) := by
      have h4 : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have h3 : 3 * (1 / δ) = 3 / δ := by ring
      linarith
    have h2 : 3 / δ + 1 / (2 * δ) = 7 / (2 * δ) := by field_simp [hδ_pos.ne']; ring
    linarith
  have hσβ_pos : 0 < σ - β := by linarith
  have qp : 8 * δ < 7 * (σ - β) := by
    have h := (div_lt_div_iff₀ hσβ_pos (by positivity : (0 : ℝ) < 2 * δ)).mp pp
    linarith
  have hβ_strict : β < 1 - δ / 7 := by dsimp only [σ] at qp; linarith
  have hδ7 : δ / 7 = 1 / (14000 * L) := by
    dsimp only [δ]; field_simp [ij.ne']; ring
  linarith
theorem fe :
    ∃ ε₀ : ℝ, 0 < ε₀ /\
      ∀ s : ℂ, |s.im| ≤ 4 -> 1 - ε₀ ≤ s.re -> s ≠ 1 -> riemannZeta s ≠ 0 := by
  set K : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re /\ z.re ≤ 1 /\ |z.im| ≤ 4}
  have jy : IsCompact K := by
    have cx : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-4 : ℝ) 4) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by
          apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [cx]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have vt : (K ∩ riemannZetaZeros).Finite := jy.inter_riemannZetaZeros_finite
  set F : Fs ℂ := vt.toFinset
  have zk : ∀ z ∈ F, 0 < 1 - z.re := by
    intro z hz
    have de : z ∈ K ∩ riemannZetaZeros := vt.mem_toFinset.mp hz
    have hz0 : riemannZeta z = 0 := mem_riemannZetaZeros.mp de.2
    have hlt : z.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz0
    linarith
  by_cases hF : F.Nonempty
  · set m : ℝ := F.inf' hF (fun z => 1 - z.re)
    have pk : 0 < m := (Finset.lt_inf'_iff hF).mpr zk
    refine ⟨min (1 / 4) (m / 2), by positivity, fun s him hre _ hz => ?_⟩
    have aba : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith [min_le_left (1 / 4 : ℝ) (m / 2)], aba.le, him⟩
    have hsF : s ∈ F := vt.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    have hm_le : m ≤ 1 - s.re := Finset.inf'_le (fun z => 1 - z.re) hsF
    linarith [min_le_right (1 / 4 : ℝ) (m / 2)]
  · refine ⟨1 / 4, by norm_num, fun s him hre _ hz => ?_⟩
    have aba : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith, aba.le, him⟩
    have hsF : s ∈ F := vt.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    exact hF ⟨s, hsF⟩
theorem riemannZeta_deLaValleePoussin_zeroFree :
    ∃ c : ℝ, 0 < c /\
      ∀ s : ℂ, 1 - c / Real.log (|s.im| + 2) ≤ s.re -> s ≠ 1 -> riemannZeta s ≠ 0 := by
  obtain ⟨ε₀, hε₀, hbdd⟩ := fe
  set c : ℝ := min (1 / 14000) (ε₀ * Real.log 2)
  have ot : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lz : 0 < c := by positivity
  refine ⟨c, lz, fun s hre hs1 => ?_⟩
  have kx : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have dn : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le ot kx
  by_cases him : 4 ≤ |s.im|
  · refine fn him ?_
    have hc1 : c ≤ 1 / 14000 := min_le_left _ _
    have yt : c / Real.log (|s.im| + 2) ≤ 1 / (14000 * Real.log (|s.im| + 2)) := by
      have h1 := div_le_div_of_nonneg_right hc1 dn.le
      linarith [show (1 / 14000 : ℝ) / Real.log (|s.im| + 2) =
          1 / (14000 * Real.log (|s.im| + 2)) by ring]
    linarith
  · push Not at him
    refine hbdd s him.le ?_ hs1
    have hc2 : c ≤ ε₀ * Real.log 2 := min_le_right _ _
    have yt : c / Real.log (|s.im| + 2) ≤ ε₀ := by
      rw [div_le_iff₀ dn]
      exact hc2.trans (mul_le_mul_of_nonneg_left kx hε₀.le)
    linarith
end RHDirect.Stage5ZetaZeroFree
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace RHDirect.Stage6EffectivePNT
def bv (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
def bg (z : ℂ) : ℂ :=
  -deriv bv z / bv z
theorem me : bv 1 = 1 := by
  simp [bv]
theorem an {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    bv z = (z - 1) * riemannZeta z := by
  unfold bv
  rw [← Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring
theorem ep : DifferentiableOn ℂ bv {z : ℂ | 0 < z.re} := by
  have li : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Stage5ZetaZeroFree.measurable_fractNat).neg
  have rp : ∀ t : ℝ, 1 ≤ t ->
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Stage5ZetaZeroFree.norm_fractNat_le_one (zero_le_one.trans ht)
  have rm := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound li zero_le_one rp
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have xu : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [xu, integral_neg]; ring
  rw [hEq] at rm
  have lg : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    rm.differentiableOn
  unfold bv
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul lg)
theorem bz {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    bg z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have kb : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : bv =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [kb.mem_nhds ⟨hz, hz1⟩] with w hw
    exact an hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have lx : deriv bv z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold bg
  rw [lx, an hz hz1]
  have kv : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [kv, hnz]
  ring
theorem dg :
    IsOpen {z : ℂ | 0 < z.re /\ bv z ≠ 0} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have dp : ContinuousOn bv {z : ℂ | 0 < z.re} := ep.continuousOn
  have nd : {z : ℂ | 0 < z.re /\ bv z ≠ 0} =
      {z : ℂ | 0 < z.re} ∩ bv ⁻¹' ({(0 : ℂ)}ᶜ) := by
    ext z; simp
  rw [nd]
  exact dp.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
theorem bm :
    DifferentiableOn ℂ bg {z : ℂ | 0 < z.re /\ bv z ≠ 0} := by
  have hU := dg
  have cx : {z : ℂ | 0 < z.re /\ bv z ≠ 0} ⊆ {z : ℂ | 0 < z.re} := fun _ hz => hz.1
  have ft : DifferentiableOn ℂ bv {z : ℂ | 0 < z.re /\ bv z ≠ 0} :=
    ep.mono cx
  unfold bg
  exact (ft.deriv hU).neg.div ft fun _ hz => hz.2
set_option maxHeartbeats 2000000 in
theorem fh :
    ∃ c₁ : ℝ, 0 < c₁ /\ ∃ C₁ : ℝ, 0 < C₁ /\
      ∀ s : ℂ, 1 - c₁ / Real.log (|s.im| + 2) ≤ s.re -> s.re ≤ 2 -> 1 ≤ |s.im| ->
        ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₁ * (Real.log (|s.im| + 2)) ^ 2 := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  set c : ℝ := min c₀ (1 / 4) with hc_def
  have lz : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  have hc_le_qtr : c ≤ 1 / 4 := min_le_right _ _
  set c₁ : ℝ := c / 16 with hc₁_def
  have hc₁_pos : 0 < c₁ := by positivity
  set C_right : ℝ := 1 / c₁ + 1
  set C_left : ℝ := (16 / c) * (Real.log (112 / c) + 2)
  have rt : (1 : ℝ) < 112 / c := by
    rw [one_lt_div lz]; linarith
  have rr : 0 < C_left := by
    have dn : 0 < Real.log (112 / c) := Real.log_pos rt
    positivity
  set C₁ : ℝ := max C_right C_left
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le rr (le_max_right _ _)
  refine ⟨c₁, hc₁_pos, C₁, hC₁_pos, fun s hre_lo hre_hi him => ?_⟩
  set t : ℝ := s.im
  set L : ℝ := Real.log (|t| + 2) with hL_def
  have ht2_ge3 : (3 : ℝ) ≤ |t| + 2 := by linarith
  have pf : 0 < |t| + 2 := by linarith
  have qc : 1 < L := by
    have h3 : Real.exp 1 < |t| + 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h3)
  have ij : 0 < L := zero_lt_one.trans qc
  by_cases sk : 1 + c₁ / L ≤ s.re
  ·
    have uw : 1 < s.re := by
      have : 0 < c₁ / L := div_pos hc₁_pos ij
      linarith
    have hs_eq : s = (s.re : ℂ) + I * (t : ℂ) := by
      apply Complex.ext <;> simp [t]
    have hbd := Stage5ZetaZeroFree.norm_negLogDerivZeta_of_one_lt_re uw t
    have xt : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + 1 := by
      have h1 := hbd.1.trans hbd.2
      unfold Stage3ZeroFreeRegion.negLogDerivZeta at h1
      rwa [← hs_eq] at h1
    have pl : 1 / (s.re - 1) ≤ L / c₁ := by
      rw [div_le_div_iff₀ (by linarith) hc₁_pos, one_mul]
      have h1 : c₁ / L ≤ s.re - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 ij.le
      rw [div_mul_cancel₀ _ ij.ne'] at h2
      linarith
    have zo : L ≤ L ^ 2 := by nlinarith
    have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith
    have rq : C_right ≤ C₁ := le_max_left _ _
    calc ‖-deriv riemannZeta s / riemannZeta s‖
        ≤ 1 / (s.re - 1) + 1 := xt
      _ ≤ (1 / c₁) * L + 1 := by linarith [show L / c₁ = (1 / c₁) * L by ring]
      _ ≤ (1 / c₁) * L ^ 2 + 1 * L ^ 2 := by
          have h1 : (1 / c₁) * L ≤ (1 / c₁) * L ^ 2 :=
            mul_le_mul_of_nonneg_left zo (by positivity)
          linarith
      _ = C_right * L ^ 2 := by dsimp only [C_right]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right rq (sq_nonneg L)
  ·
    push Not at sk
    set η : ℝ := c / (8 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set R_open : ℝ := 5 * η
    set R : ℝ := 4 * η
    set r : ℝ := 2 * η
    have mj : 0 < R_open := by positivity
    have hR_pos : 0 < R := by positivity
    have hrR : r < R := by dsimp only [r, R]; linarith
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (t : ℂ) with hs₀_def
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = t := by simp [s₀]
    have mb : ∀ z ∈ Metric.ball s₀ R_open, z ≠ 1 := by
      intro z hz h1
      subst h1
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have bo := (Complex.abs_im_le_norm ((1 : ℂ) - s₀)).trans_lt hz
      rw [Complex.sub_im, Complex.one_im, hs₀_im, zero_sub, abs_neg] at bo
      have hR_lt : R_open < 1 := by dsimp only [R_open]; linarith
      linarith
    have nv : ∀ z ∈ Metric.ball s₀ R_open, riemannZeta z ≠ 0 := by
      intro z hz
      have hz1 : z ≠ 1 := mb z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have fs := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz.le)
      have bo := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz.le)
      rw [Complex.sub_re, hs₀_re] at fs
      rw [Complex.sub_im, hs₀_im] at bo
      have hz_im_le : |z.im| ≤ |t| + 1 / 2 := by
        have ku : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        have hR_le_half : R_open ≤ 1 / 2 := by dsimp only [R_open]; linarith
        linarith [abs_le.mpr bo]
      have er : Real.log (|z.im| + 2) ≤ 2 * L := by
        have hsq : |z.im| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by linarith [abs_nonneg z.im]) hsq
        rw [Real.log_pow] at h1
        simpa [L] using h1
      have os : 0 < Real.log (|z.im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg z.im])
      have hdiv_ge : c / (2 * L) ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c / (2 * L) ≤ c / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_left lz.le os er
          _ ≤ c₀ / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_le_c₀ os.le
      have h4η : 4 * η = c / (2 * L) := by dsimp only [η]; ring
      have wm : 1 - c₀ / Real.log (|z.im| + 2) ≤ z.re := by
        dsimp only [R_open] at fs
        linarith
      exact hzf₀ z wm hz1
    have tk : DifferentiableOn ℂ riemannZeta (Metric.ball s₀ R_open) := fun z hz =>
      (differentiableAt_riemannZeta (mb z hz)).differentiableWithinAt
    obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
      Stage5ZetaZeroFree.exists_holomorphic_log_ball mj tk nv
    have pu : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R_open :=
      Metric.closedBall_subset_ball (by dsimp only [R, R_open]; linarith)
    have pz : DifferentiableOn ℂ Log (Metric.closedBall s₀ R) := fun z hz =>
      (hLog_d z (pu hz)).differentiableAt.differentiableWithinAt
    set M : ℝ := (Real.log (112 / c) + 2) * L with hM_def
    have tn : ∀ z ∈ Metric.closedBall s₀ R, (Log z).re ≤ M := by
      intro z hz
      have gi : z ∈ Metric.ball s₀ R_open := pu hz
      have hz1 : z ≠ 1 := mb z gi
      have hznz : riemannZeta z ≠ 0 := nv z gi
      have hs₀_nz : riemannZeta s₀ ≠ 0 := nv s₀ (Metric.mem_ball_self mj)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have fs := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz)
      have bo := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz)
      rw [Complex.sub_re, hs₀_re] at fs
      rw [Complex.sub_im, hs₀_im] at bo
      have hR_le_8 : R ≤ 1 / 8 := by dsimp only [R]; linarith
      have fr : 1 / 2 ≤ z.re := by linarith
      have iq : z.re ≤ 2 := by linarith
      have ks : 1 / 2 ≤ |z.im| := by
        have ku : |t| ≤ |z.im| + |z.im - t| := by
          have := abs_sub_le t z.im 0
          linarith [abs_sub_comm t z.im, show |t - 0| = |t| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [abs_le.mpr bo]
      have qf : |z.im| ≤ |t| + 1 / 8 := by
        have ku : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        linarith [abs_le.mpr bo]
      have hz_bd : ‖riemannZeta z‖ ≤ 7 * (|t| + 2) := by
        have h1 := Stage5ZetaZeroFree.norm_riemannZeta_le_of_re_pos (by linarith : 0 < z.re) hz1
        have tv : 1 / 2 ≤ ‖z - 1‖ := by
          have := Complex.abs_im_le_norm (z - 1)
          simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
          linarith
        have pl : 1 / ‖z - 1‖ ≤ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < ‖z - 1‖)]; linarith
        have hnorm_z : ‖z‖ ≤ 2 * (|t| + 2) := by
          have := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_pos (by linarith : 0 < z.re)] at this
          linarith
        have abv : ‖z‖ / z.re ≤ 4 * (|t| + 2) := by
          rw [div_le_iff₀ (by linarith : 0 < z.re)]
          nlinarith
        linarith
      have hinv_s₀ : ‖1 / riemannZeta s₀‖ ≤ 16 * L / c := by
        have h := Stage5ZetaZeroFree.norm_riemannZeta_and_inv_of_one_lt_re (by linarith : 1 < 1 + η) t
        have h1 := h.2.1.trans h.2.2
        have cx : (1 + η) - 1 = η := by ring
        rw [cx] at h1
        have hs₀_eq' : ((1 + η : ℝ) : ℂ) + I * (t : ℂ) = s₀ := rfl
        rw [hs₀_eq'] at h1
        have h2 : (1 + η) / η ≤ 2 / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
        have h3 : 2 / η = 16 * L / c := by dsimp only [η]; field_simp [lz.ne', ij.ne']; ring
        linarith
      have uz : ‖riemannZeta z / riemannZeta s₀‖ ≤ (112 / c) * (|t| + 2) ^ 2 := by
        have hL_le_t2 : L ≤ |t| + 2 :=
          (Real.log_le_sub_one_of_pos pf).trans (by linarith)
        rw [show riemannZeta z / riemannZeta s₀ = riemannZeta z * (1 / riemannZeta s₀) by ring,
          norm_mul]
        calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₀‖
            ≤ (7 * (|t| + 2)) * (16 * L / c) :=
              mul_le_mul hz_bd hinv_s₀ (norm_nonneg _) (by positivity)
          _ = (112 / c) * ((|t| + 2) * L) := by ring
          _ ≤ (112 / c) * ((|t| + 2) * (|t| + 2)) := by
              gcongr
          _ = (112 / c) * (|t| + 2) ^ 2 := by ring
      have hre_eq : (Log z).re = Real.log ‖riemannZeta z / riemannZeta s₀‖ := by
        have ii : Real.exp (Log z).re = ‖riemannZeta z / riemannZeta s₀‖ := by
          rw [← Complex.norm_exp, hLog_exp z gi]
        rw [← ii, Real.log_exp]
      have sl : 0 < ‖riemannZeta z / riemannZeta s₀‖ :=
        norm_pos_iff.mpr (div_ne_zero hznz hs₀_nz)
      rw [hre_eq]
      calc Real.log ‖riemannZeta z / riemannZeta s₀‖
          ≤ Real.log ((112 / c) * (|t| + 2) ^ 2) := Real.log_le_log sl uz
        _ = Real.log (112 / c) + Real.log ((|t| + 2) ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (112 / c) + 2 * L := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ (Real.log (112 / c) + 2) * L := by
            nlinarith [Real.log_pos rt]
    have tw : ‖s - s₀‖ ≤ r := by
      have ft : s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) :=
        Complex.ext (by simp [s₀]) (by simp [s₀, t])
      rw [ft, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hc₁_eq : c₁ / L = η / 2 := by dsimp only [c₁, η]; ring
      dsimp only [r]
      constructor <;> linarith
    have hbc := Stage5ZetaZeroFree.borelCaratheodory_deriv_le hR_pos hrR pz tn tw
    have aam : s ∈ Metric.ball s₀ R_open :=
      pu (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact tw.trans hrR.le))
    rw [(hLog_d s aam).deriv, hLog0, Complex.zero_re, sub_zero] at hbc
    have tg : 2 * R / (R - r) ^ 2 = 16 * L / c := by
      dsimp only [R, r, η]
      field_simp [lz.ne', ij.ne']
      ring
    rw [tg] at hbc
    have vg : ‖-deriv riemannZeta s / riemannZeta s‖ = ‖deriv riemannZeta s / riemannZeta s‖ := by
      rw [neg_div, norm_neg]
    rw [vg]
    calc ‖deriv riemannZeta s / riemannZeta s‖
        ≤ (16 * L / c) * M := hbc
      _ = C_left * L ^ 2 := by dsimp only [C_left, M]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)
theorem dl :
    ∃ c₂ : ℝ, 0 < c₂ /\ ∃ C₂ : ℝ, 0 < C₂ /\
      (∀ s : ℂ, 1 - c₂ ≤ s.re -> s.re ≤ 2 -> |s.im| ≤ 1 ->
        bv s ≠ 0 /\ ‖bg s‖ ≤ C₂) /\
      (∀ s : ℂ, 1 - c₂ ≤ s.re -> s.re ≤ 2 -> |s.im| ≤ 1 -> s ≠ 1 ->
        ‖(-deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)‖ ≤ C₂) := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have vj : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c₂ : ℝ := min (1 / 4) (c₀ / (2 * Real.log 3)) with hc₂_def
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂_le_qtr : c₂ ≤ 1 / 4 := min_le_left _ _
  have hc₂_le_log : c₂ ≤ c₀ / (2 * Real.log 3) := min_le_right _ _
  set K : Set ℂ := {z : ℂ | 1 - c₂ ≤ z.re /\ z.re ≤ 2 /\ |z.im| ≤ 1}
  have jy : IsCompact K := by
    have cx : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 - c₂) 2 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [cx]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have km : K ⊆ {z : ℂ | 0 < z.re /\ bv z ≠ 0} := by
    intro z hz
    have ce : 0 < z.re := by linarith [hz.1]
    refine ⟨ce, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [me]; exact one_ne_zero
    · rw [an ce hz1]
      refine mul_ne_zero (sub_ne_zero.mpr hz1) ?_
      have er : Real.log (|z.im| + 2) ≤ Real.log 3 :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith [hz.2.2])
      have dn : 0 < Real.log (|z.im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg z.im])
      have yt : c₂ ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c₂ ≤ c₀ / (2 * Real.log 3) := hc₂_le_log
          _ ≤ c₀ / Real.log 3 := div_le_div_of_nonneg_left hc₀_pos.le vj (by linarith)
          _ ≤ c₀ / Real.log (|z.im| + 2) := div_le_div_of_nonneg_left hc₀_pos.le dn er
      exact hzf₀ z (by linarith [hz.1]) hz1
  have ach : ContinuousOn bg K :=
    (bm.mono km).continuousOn
  obtain ⟨M, hM⟩ := jy.exists_bound_of_continuousOn ach
  set C₂ : ℝ := max M 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c₂, hc₂_pos, C₂, hC₂_pos, ?_, ?_⟩
  · intro s hlo hhi him
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    exact ⟨(km hsK).2, (hM s hsK).trans (le_max_left _ _)⟩
  · intro s hlo hhi him hs1
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    have gq : 0 < s.re := (km hsK).1
    have hsnz : riemannZeta s ≠ 0 := by
      have ux := (km hsK).2
      rw [an gq hs1] at ux
      exact (mul_ne_zero_iff.mp ux).2
    rw [← bz gq hs1 hsnz]
    exact (hM s hsK).trans (le_max_left _ _)
def cw (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0
theorem qe (x : ℝ) : 0 ≤ cw x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)
theorem jj (x : ℝ) :
    (cw x : ℂ) = Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x := by
  unfold cw Stage4ExplicitFormula.psi1Char
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Stage2DirichletAP.principal_char_apply_nat (q := 1) n]
  simp
lemma em (s : ℂ) :
    Stage3ZeroFreeRegion.negLogDerivL (1 : DirichletCharacter ℂ 1) s =
      Stage3ZeroFreeRegion.negLogDerivZeta s := by
  unfold Stage3ZeroFreeRegion.negLogDerivL Stage3ZeroFreeRegion.negLogDerivZeta
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [hL]
set_option maxHeartbeats 2000000 in
theorem es {σ c T : ℝ} (hσ : σ < 1) (hc : 1 < c) (hT : 0 < T) :
    ((∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
      I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * Real.pi * I := by
  set a : ℝ := c - 1
  set b : ℝ := 1 - σ
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have sk : I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * I * (Real.arctan (T / a) : ℂ) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_r : ℝ -> ℂ := fun t =>
      ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan (t / a) : ℂ)
    have gt : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_r (I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have cu : 0 < a ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (a ^ 2 + u ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log cu.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
        have kh : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := by
          simpa using (hasDerivAt_id t).div_const a
        refine (kh.arctan).congr_deriv ?_
        field_simp [ha.ne', cu.ne']
      have h3 := h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hca : (c : ℂ) + (t : ℂ) * I - 1 = (a : ℂ) + (t : ℂ) * I := by
        dsimp only [a]; push_cast; ring
      rw [hca]
      have ie : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have yz : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast cu.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff ie, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div,
        div_eq_iff yz]
      linear_combination ((t : ℂ) * (a : ℂ)) * Complex.I_sq
    have dp : ContinuousOn (fun t : ℝ => I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt gt dp.intervalIntegrable]
    dsimp only [F_r]
    have pj : (-T) ^ 2 = T ^ 2 := by ring
    have ni : -T / a = -(T / a) := neg_div a T
    rw [pj, ni, Real.arctan_neg]
    push_cast; ring
  have qs : I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      -(2 * I * (Real.arctan (T / b) : ℂ)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_l : ℝ -> ℂ := fun t =>
      ((Real.log (b ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) - I * (Real.arctan (t / b) : ℂ)
    have gt : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_l (I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have cu : 0 < b ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (b ^ 2 + u ^ 2) / 2) (t / (b ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => b ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (b ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log cu.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / b)) (b / (b ^ 2 + t ^ 2)) t := by
        have kh : HasDerivAt (fun u : ℝ => u / b) (1 / b) t := by
          simpa using (hasDerivAt_id t).div_const b
        refine (kh.arctan).congr_deriv ?_
        field_simp [hb.ne', cu.ne']
      have h3 := h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hσb : (σ : ℂ) + (t : ℂ) * I - 1 = -(b : ℂ) + (t : ℂ) * I := by
        dsimp only [b]; push_cast; ring
      rw [hσb]
      have ie : -(b : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have yz : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast cu.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff ie, ← mul_div_assoc, ← sub_div, div_mul_eq_mul_div,
        div_eq_iff yz]
      linear_combination (-(t : ℂ) * (b : ℂ)) * Complex.I_sq
    have dp : ContinuousOn (fun t : ℝ => I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt gt dp.intervalIntegrable]
    dsimp only [F_l]
    have pj : (-T) ^ 2 = T ^ 2 := by ring
    have ni : -T / b = -(T / b) := neg_div b T
    rw [pj, ni, Real.arctan_neg]
    push_cast; ring
  have ta : (∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) := by
    have pb : ContinuousOn (fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    have ox : ContinuousOn (fun u : ℝ => ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    rw [← intervalIntegral.integral_sub pb.intervalIntegrable ox.intervalIntegrable]
    set F_h : ℝ -> ℂ := fun u => 2 * I * (Real.arctan ((u - 1) / T) : ℂ)
    have gt : ∀ u ∈ Set.uIcc σ c,
        HasDerivAt F_h (((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) u := by
      intro u _
      have cu : 0 < (u - 1) ^ 2 + T ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => Real.arctan ((x - 1) / T))
          (T / ((u - 1) ^ 2 + T ^ 2)) u := by
        have kh : HasDerivAt (fun x : ℝ => (x - 1) / T) (1 / T) u := by
          simpa using ((hasDerivAt_id u).sub_const 1).div_const T
        refine (kh.arctan).congr_deriv ?_
        field_simp [hT.ne', cu.ne']
        ring
      refine (h1.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
      have ie : (u : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hne2 : (u : ℂ) + (T : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have oq : ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1) * ((u : ℂ) + (T : ℂ) * I - 1) =
          ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by
        push_cast
        linear_combination -((T : ℂ) ^ 2) * Complex.I_sq
      rw [inv_sub_inv ie hne2, oq]
      push_cast
      rw [← mul_div_assoc]
      congr 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt gt
      (pb.sub ox).intervalIntegrable]
    dsimp only [F_h]
    have hσ1 : (σ - 1) / T = -(b / T) := by dsimp only [b]; ring
    have hc1 : (c - 1) / T = a / T := rfl
    rw [hc1, hσ1, Real.arctan_neg]
    push_cast; ring
  rw [ta, sk, qs]
  have hpi_a : Real.arctan (T / a) + Real.arctan (a / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT ha)
    rw [inv_div] at h
    linarith
  have hpi_b : Real.arctan (T / b) + Real.arctan (b / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT hb)
    rw [inv_div] at h
    linarith
  have hpiC : ((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
      ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ)) = (Real.pi : ℂ) := by
    norm_cast
    linarith
  calc 2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) +
          2 * I * (Real.arctan (T / a) : ℂ) - -(2 * I * (Real.arctan (T / b) : ℂ))
      = 2 * I * (((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
          ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ))) := by ring
    _ = 2 * I * (Real.pi : ℂ) := by rw [hpiC]
    _ = 2 * Real.pi * I := by ring
set_option maxHeartbeats 2000000 in
theorem hi {x σ c T : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hc1 : 1 < c) (hT : 0 < T)
    (hzf : ∀ z : ℂ, σ ≤ z.re -> z.re ≤ c -> |z.im| ≤ T -> z ≠ 1 -> riemannZeta z ≠ 0) :
    let F : ℂ -> ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T -
        ((x : ℂ) ^ 2 / 2) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
  intro F
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set W : ℂ -> ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
  have hW_one : W 1 = (x : ℂ) ^ 2 / 2 := by
    dsimp only [W]
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    ring
  have ui : DifferentiableOn ℂ W {s : ℂ | 0 < s.re} := by
    intro s hs
    have gq : 0 < s.re := hs
    have da : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
      have hEq : (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
          fun z : ℂ => cexp (Complex.log (x : ℂ) * (z + 1)) :=
        funext fun z => Complex.cpow_def_of_ne_zero hxC _
      rw [hEq]; fun_prop
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at gq; exact lt_irrefl 0 gq
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (da.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
      (mul_ne_zero hs0 hs1)).differentiableWithinAt
  set H₁ : ℂ -> ℂ := fun s => bg s * W s + dslope W 1 s
  set U : Set ℂ := {s : ℂ | 0 < s.re /\ bv s ≠ 0}
  have it : Set.uIcc σ c ×ℂ Set.uIcc (-T) T ⊆ U := by
    intro z hz
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : σ ≤ c),
      Set.uIcc_of_le (by linarith : -T ≤ T)] at hz
    have ce : 0 < z.re := lt_of_lt_of_le hσ0 hz.1.1
    refine ⟨ce, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [me]; exact one_ne_zero
    · rw [an ce hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1)
        (hzf z hz.1.1 hz.1.2 (abs_le.mpr hz.2) hz1)
  have hH₁_diff : DifferentiableOn ℂ H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
    have lb : DifferentiableOn ℂ (dslope W 1) {s : ℂ | 0 < s.re} :=
      (Complex.differentiableOn_dslope
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr ui
    have h1 : DifferentiableOn ℂ H₁ U :=
      (bm.mul (ui.mono fun _ h => h.1)).add
        (lb.mono fun _ h => h.1)
    exact h1.mono it
  set z₀ : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
  set w₀ : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = σ := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have fk := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H₁ z₀ w₀
    (by simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im] using hH₁_diff)
  simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at fk
  have mq : ∀ s ∈ U, s ≠ 1 -> F s = H₁ s + ((x : ℂ) ^ 2 / 2) * (s - 1)⁻¹ := by
    intro s hs hs1
    have hsnz : riemannZeta s ≠ 0 := by
      have ux := hs.2
      rw [an hs.1 hs1] at ux
      exact (mul_ne_zero_iff.mp ux).2
    have aan := bz hs.1 hs1 hsnz
    dsimp only [F, H₁, Stage3ZeroFreeRegion.negLogDerivZeta]
    rw [aan, dslope_of_ne W hs1, slope_def_field, hW_one]
    have kv : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [W]
    field_simp [kv]
    ring
  have hH₁_cont : ContinuousOn H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := hH₁_diff.continuousOn
  have hbot_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
  have htop_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + (T : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
  have hright_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((c : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
  have hleft_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
  have zg : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
  have wv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
  have sj : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable
  have vl : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable
  have hbot_F : ∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hbot_H₁ zg]
    refine intervalIntegral.integral_congr fun u hu => mq _ (it ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
    · have := congrArg Complex.im h1; simp at this; linarith
  have htop_F : ∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + (T : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add htop_H₁ wv]
    refine intervalIntegral.integral_congr fun u hu => mq _ (it ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
    · have := congrArg Complex.im h1; simp at this; linarith
  have xe : ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((c : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hright_H₁ sj]
    refine intervalIntegral.integral_congr fun t ht => mq _ (it ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
    · have := congrArg Complex.re h1; simp at this; linarith
  have abe : ∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((σ : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hleft_H₁ vl]
    refine intervalIntegral.integral_congr fun t ht => mq _ (it ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
    · have := congrArg Complex.re h1; simp at this; linarith
  have qj := es hσ1 hc1 hT
  have aao :
      ((∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I))) +
      I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) =
      (2 * Real.pi * I) * ((x : ℂ) ^ 2 / 2) := by
    rw [hbot_F, htop_F, xe, abe]
    simp only [smul_eq_mul] at fk qj
    linear_combination fk + ((x : ℂ) ^ 2 / 2) * qj
  have uq :
      Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) := by
    unfold Stage4ExplicitFormula.truncatedPerronPsi1
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F]
    rw [em, mul_comm I (t : ℂ)]
    have zl : (c : ℂ) + 1 + (t : ℂ) * I = (c : ℂ) + (t : ℂ) * I + 1 := by ring
    rw [zl]
  rw [uq]
  have ul : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have rs : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    exact mul_ne_zero ul hI_ne
  apply mul_left_cancel₀ rs
  have pd : (2 * Real.pi * I : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = I := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, mul_comm _ I, mul_assoc, mul_inv_cancel₀ ul, mul_one]
  calc (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2)
      = I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (2 * Real.pi * I : ℂ) * ((x : ℂ) ^ 2 / 2) := by
        rw [mul_sub, ← mul_assoc, pd]
    _ = I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
        linear_combination aao
    _ = (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
        rw [mul_sub, mul_add, ← mul_assoc, pd, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ rs, one_mul, one_mul]
lemma ke (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos u)).mpr h1
lemma gz {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-2 * u) ≤ 1 := by
  have h1 := ke u
  have h2 : u ^ 2 * Real.exp (-2 * u) = (u * Real.exp (-u)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h2]
  nlinarith [mul_nonneg hu (Real.exp_pos (-u)).le]
set_option maxHeartbeats 2000000 in
theorem kp :
    ∃ c : ℝ, 0 < c /\ ∃ C : ℝ, 0 < C /\
      ∀ x : ℝ, 2 ≤ x ->
        |cw x - x ^ 2 / 2| ≤ C * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := fh
  obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂, hbd₂'⟩ := dl
  obtain ⟨c₀, hc₀, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have vk : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_star : ℝ := min (min c₀ c₁) (min (c₂ * Real.log 2) (1 / 4)) with hc_star_def
  have ex : 0 < c_star := by positivity
  have hc_star_le_c₀ : c_star ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_star_le_c₁ : c_star ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_star_le_c₂ : c_star ≤ c₂ * Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have nu : c_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set α : ℝ := Real.sqrt (c_star / 2) with hα_def
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = c_star / 2 := Real.sq_sqrt (by positivity)
  set c_fin : ℝ := α / 2 with hc_fin_def
  have tj : 0 < c_fin := by positivity
  set x₀ : ℝ := max 2 (Real.exp (1 / α ^ 2)) with hx₀_def
  have hx₀_ge2 : 2 ≤ x₀ := le_max_left _ _
  set K_left : ℝ := C₁ + 2 * (C₂ + 1 / c_star)
  have hK_left_pos : 0 < K_left := by positivity
  set K_large : ℝ :=
    (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) * (16 / α ^ 2)
  have jd : 0 < K_large := by positivity
  have hlarge : ∀ x : ℝ, x₀ ≤ x ->
      |cw x - x ^ 2 / 2| ≤ K_large * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
    intro x hx
    have hx2 : 2 ≤ x := hx₀_ge2.trans hx
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := Real.log x with hLx_def
    have rh : Real.log 2 ≤ Lx := Real.log_le_log (by norm_num) hx2
    have gk : 0 < Lx := vk.trans_le rh
    have tm : 1 / α ^ 2 ≤ Lx := by
      have ii : Real.exp (1 / α ^ 2) ≤ x := (le_max_right _ _).trans hx
      exact (Real.log_exp (1 / α ^ 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) ii)
    have hα_sqrt_ge1 : 1 ≤ α * Real.sqrt Lx := by
      have hsq : 1 ^ 2 ≤ (α * Real.sqrt Lx) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt gk.le, one_pow]
        have h := mul_le_mul_of_nonneg_left tm (sq_nonneg α)
        rwa [mul_one_div_cancel (sq_pos_of_pos hα_pos).ne'] at h
      nlinarith [mul_nonneg hα_pos.le (Real.sqrt_nonneg Lx)]
    set T : ℝ := Real.exp (α * Real.sqrt Lx) with hT_def
    have gv : 0 < T := Real.exp_pos _
    have hT_ge_e : Real.exp 1 ≤ T := Real.exp_le_exp.mpr hα_sqrt_ge1
    have hT_ge2 : 2 ≤ T := by linarith [Real.exp_one_gt_d9]
    have hlogT : Real.log T = α * Real.sqrt Lx := Real.log_exp _
    set LT : ℝ := Real.log (T + 2) with hLT_def
    have uk : 1 ≤ LT := by
      have h : Real.exp 1 ≤ T + 2 := by linarith
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h)
    have jc : 0 < LT := zero_lt_one.trans_le uk
    have zr : LT ≤ 2 * (α * Real.sqrt Lx) := by
      have hle2T : T + 2 ≤ 2 * T := by linarith
      have h1 : LT ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hle2T
      rw [Real.log_mul (by norm_num) gv.ne', hlogT] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    set c : ℝ := 1 + 1 / (2 * Lx) with hc_def
    have zf : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < 2 * Lx)]
    have hc_le2 : c ≤ 2 := by
      have h2Lx : 1 ≤ 2 * Lx := by linarith [Real.log_two_gt_d9]
      have : 1 / (2 * Lx) ≤ 1 := (div_le_one (by linarith)).mpr h2Lx
      dsimp only [c]; linarith
    have wp : x ^ (c + 1) ≤ 2 * x ^ 2 := by
      have h1 : x ^ (c + 1) = x ^ 2 * x ^ (1 / (2 * Lx)) := by
        rw [show c + 1 = (2 : ℝ) + 1 / (2 * Lx) by dsimp only [c]; ring,
          Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (1 / (2 * Lx)) = Real.exp (1 / 2) := by
        rw [Real.rpow_def_of_pos hx0, ← hLx_def]
        congr 1; field_simp [gk.ne']
      have h3 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      rw [h1, h2]
      nlinarith [sq_nonneg x]
    set σ_T : ℝ := 1 - c_star / LT with hσ_def
    have hσ_lt1 : σ_T < 1 := by dsimp only [σ_T]; linarith [div_pos ex jc]
    have hσ_ge_half : 1 / 2 ≤ σ_T := by
      have h1 : c_star / LT ≤ 1 / 4 := by
        calc c_star / LT ≤ c_star / 1 := div_le_div_of_nonneg_left ex.le zero_lt_one uk
          _ = c_star := div_one _
          _ ≤ 1 / 4 := nu
      dsimp only [σ_T]; linarith
    have hσ_pos : 0 < σ_T := by linarith
    have hσ_ge_c₂ : 1 - c₂ ≤ σ_T := by
      have qr : Real.log 2 ≤ LT := Real.log_le_log (by norm_num) (by linarith)
      have h1 : c_star / LT ≤ c₂ := by
        rw [div_le_iff₀ jc]
        exact hc_star_le_c₂.trans (mul_le_mul_of_nonneg_left qr hc₂.le)
      dsimp only [σ_T]; linarith
    have ms : ∀ z : ℂ, σ_T ≤ z.re -> z.re ≤ c -> |z.im| ≤ T -> z ≠ 1 -> riemannZeta z ≠ 0 := by
      intro z hlo _ him hz1
      have er : Real.log (|z.im| + 2) ≤ LT :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)
      have dn : 0 < Real.log (|z.im| + 2) := Real.log_pos (by linarith [abs_nonneg z.im])
      have h1 : c_star / LT ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c_star / LT ≤ c_star / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_left ex.le dn er
          _ ≤ c₀ / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_star_le_c₀ dn.le
      exact hzf₀ z (by linarith) hz1
    set F : ℂ -> ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    have htrunc_err :
        ‖(cw x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ ≤
          (48 / Real.pi) * x ^ 2 * Lx / T := by
      rw [jj]
      have h0 := Stage4ExplicitFormula.norm_psi1Char_sub_truncatedPerron_le
        (1 : DirichletCharacter ℂ 1) hx0 zf gv
      have hc_sub : c - 1 = 1 / (2 * Lx) := by dsimp only [c]; ring
      rw [hc_sub] at h0
      calc ‖Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x -
              Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖
          ≤ (6 * c / Real.pi) * x ^ (c + 1) / (1 / (2 * Lx) * T) := h0
        _ ≤ (6 * 2 / Real.pi) * (2 * x ^ 2) / (1 / (2 * Lx) * T) := by
            gcongr
        _ = (48 / Real.pi) * x ^ 2 * Lx / T := by
            field_simp [Real.pi_ne_zero, gk.ne', gv.ne']; ring
    have kg := hi hx0 hσ_pos hσ_lt1 zf gv ms
    have ov : ∀ sgn : ℝ, |sgn| = 1 ->
        ‖∫ u in σ_T..c, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      intro sgn hsgn
      have hle : σ_T ≤ c := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) fun u hu => ?_).trans ?_
      · rw [Set.uIoc_of_le hle] at hu
        set z : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have ce : z.re = u := by simp [z]
        have jk : z.im = sgn * T := by simp [z]
        have ir : |z.im| = T := by
          rw [jk, abs_mul, hsgn, one_mul, abs_of_pos gv]
        have fr : 1 - c₁ / Real.log (|z.im| + 2) ≤ z.re := by
          rw [ce, ir]
          have : c_star / LT ≤ c₁ / LT := div_le_div_of_nonneg_right hc_star_le_c₁ jc.le
          dsimp only [σ_T] at hu; linarith [hu.1]
        have iq : z.re ≤ 2 := by rw [ce]; linarith [hu.2]
        have hnd := hbd₁ z fr iq (by rw [ir]; linarith)
        rw [ir] at hnd
        have vb : ‖(x : ℂ) ^ (z + 1)‖ ≤ x ^ (c + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have xj : (z + 1).re = u + 1 := by simp [ce]
          rw [xj]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2])
        have abz : T ^ 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : T ≤ ‖z‖ := by rw [← ir]; exact Complex.abs_im_le_norm z
          have h2 : T ≤ ‖z + 1‖ := by
            have := Complex.abs_im_le_norm (z + 1)
            simpa [ir] using this
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * ‖(x : ℂ) ^ (z + 1)‖ / ‖z * (z + 1)‖
            ≤ (C₁ * LT ^ 2) * x ^ (c + 1) / T ^ 2 := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hnd vb (norm_nonneg _) (by positivity))
                (sq_pos_of_pos gv) abz
          _ = C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlen : c - σ_T ≤ 2 := by linarith
        calc C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * (c - σ_T)
            ≤ C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
    have aai : ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using ov 1 (by norm_num)
    have hbot_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using ov (-1) (by norm_num)
    have su : ContinuousOn (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      have kb := dg
      have vi : Continuous (fun t : ℝ => (σ_T : ℂ) + (t : ℂ) * I) := by fun_prop
      have de : ∀ t ∈ Set.Icc (-T) T, (σ_T : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 0 < z.re /\ bv z ≠ 0} := by
        intro t ht
        refine ⟨by simp [hσ_pos], ?_⟩
        have ie : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg Complex.re h1; simp at this; linarith
        rw [an (by simp [hσ_pos]) ie]
        exact mul_ne_zero (sub_ne_zero.mpr ie)
          (ms _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) ie)
      have xv : ContinuousOn (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivZeta ((σ_T : ℂ) + (t : ℂ) * I))
          (Set.Icc (-T) T) := by
        have lr : ContinuousOn (fun t : ℝ => bg ((σ_T : ℂ) + (t : ℂ) * I) +
            1 / ((σ_T : ℂ) + (t : ℂ) * I - 1)) (Set.Icc (-T) T) := by
          refine (bm.continuousOn.comp vi.continuousOn de).add ?_
          refine continuousOn_const.div (by fun_prop) fun t _ h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        refine lr.congr fun t ht => ?_
        have ie : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg Complex.re h1; simp at this; linarith
        have hnz : riemannZeta ((σ_T : ℂ) + (t : ℂ) * I) ≠ 0 :=
          ms _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) ie
        dsimp only [Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [bz (by simp [hσ_pos]) ie hnz]
        ring
      have vc : Continuous (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) := by
        have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        have hEq : (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) =
            fun t : ℝ => cexp (Complex.log (x : ℂ) * (((σ_T : ℂ) + (t : ℂ) * I) + 1)) :=
          funext fun t => Complex.cpow_def_of_ne_zero hxC _
        rw [hEq]; fun_prop
      refine (xv.mul vc.continuousOn).div (by fun_prop) fun t _ => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have iu : ∀ a b : ℝ, -T ≤ a -> a ≤ b -> b ≤ T ->
        IntervalIntegrable (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) volume a b := by
      intro a b ha hab hb
      refine (su.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
    have qi :
        ∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I) =
          (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (iu (-T) (-1) le_rfl (by linarith) (by linarith))
        (iu (-1) 1 (by linarith) (by norm_num) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (iu (-T) 1 le_rfl (by linarith) (by linarith))
        (iu 1 T (by linarith) (by linarith) le_rfl)
      rw [h1, h2]
    have kc : ∀ t : ℝ, 1 ≤ |t| -> |t| ≤ T ->
        ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) / t ^ 2 := by
      intro t ht1 htT
      set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
      have ce : z.re = σ_T := by simp [z]
      have jk : z.im = t := by simp [z]
      have er : Real.log (|t| + 2) ≤ LT := Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
      have dn : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
      have fr : 1 - c₁ / Real.log (|z.im| + 2) ≤ z.re := by
        rw [ce, jk]
        have h1 : c_star / LT ≤ c₁ / Real.log (|t| + 2) := by
          calc c_star / LT ≤ c_star / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_left ex.le dn er
            _ ≤ c₁ / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_right hc_star_le_c₁ dn.le
        dsimp only [σ_T]; linarith
      have hnd := hbd₁ z fr (by rw [ce]; linarith) (by rw [jk]; exact ht1)
      have hnd' : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ C₁ * LT ^ 2 := by
        rw [jk] at hnd
        exact hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dn.le er 2) hC₁.le)
      have da : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp [ce]
      have fz : t ^ 2 ≤ ‖z * (z + 1)‖ := by
        rw [norm_mul]
        have h1 : |t| ≤ ‖z‖ := by rw [← jk]; exact Complex.abs_im_le_norm z
        have h2 : |t| ≤ ‖z + 1‖ := by
          have := Complex.abs_im_le_norm (z + 1); simpa [jk] using this
        have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [hsq]
        exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
      have pf : 0 < t ^ 2 := by
        have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht1; linarith
        positivity
      dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
      rw [norm_div, norm_mul, da]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnd' (Real.rpow_nonneg hx0.le _))
        pf fz
    have sw : ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have ti : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) T) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ti.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr gv.le
      linarith
    have qt : ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ Set.uIcc (-T) (-1 : ℝ), HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.2]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have ti : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (-T) (-1 : ℝ)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ti.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr gv.le
      simp only [inv_neg, neg_neg, inv_one]
      linarith
    have hleft_pos_bd : ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have dc : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (1 : ℝ) T := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.1])
      calc ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (1 : ℝ)..T, ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (1 : ℝ)..T, C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (iu 1 T (by linarith) (by linarith) le_rfl).norm dc fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact kc t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
              (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left sw (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    have hleft_neg_bd : ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have dc : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (-T) (-1 : ℝ) := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.2])
      calc ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (-T)..(-1 : ℝ), ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-T)..(-1 : ℝ), C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (iu (-T) (-1) le_rfl (by linarith) (by linarith)).norm dc fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact kc t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
              (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left qt (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    have hleft_mid_bd : ‖∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        4 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1)) fun t ht => ?_).trans ?_
      · rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
        have ce : z.re = σ_T := by simp [z]
        have jk : z.im = t := by simp [z]
        have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; rw [ce] at this; simp at this; linarith
        have ux := hbd₂' z (by rw [ce]; exact hσ_ge_c₂) (by rw [ce]; linarith)
          (by rw [jk, abs_le]; exact ⟨ht.1.le, ht.2⟩) hz1
        have hpole_bd : ‖(1 : ℂ) / (z - 1)‖ ≤ LT / c_star := by
          rw [norm_div, norm_one]
          have aap : c_star / LT ≤ ‖z - 1‖ := by
            have := Complex.abs_re_le_norm (z - 1)
            rw [Complex.sub_re, ce, Complex.one_re, show σ_T - 1 = -(c_star / LT) by dsimp only [σ_T]; ring,
              abs_neg, abs_of_pos (div_pos ex jc)] at this
            exact this
          have h1 : 1 / ‖z - 1‖ ≤ 1 / (c_star / LT) :=
            div_le_div_of_nonneg_left zero_le_one (div_pos ex jc) aap
          simpa [one_div_div] using h1
        have hnd_bd : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ (C₂ + 1 / c_star) * LT ^ 2 := by
          have ku : ‖-deriv riemannZeta z / riemannZeta z‖ ≤
              ‖(-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)‖ + ‖(1 : ℂ) / (z - 1)‖ := by
            simpa [sub_add_cancel] using
              norm_add_le ((-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)) (1 / (z - 1))
          have wg : LT ≤ LT ^ 2 := by nlinarith
          have aaa : 1 ≤ LT ^ 2 := by nlinarith
          calc ‖-deriv riemannZeta z / riemannZeta z‖
              ≤ C₂ + LT / c_star := by linarith
            _ = C₂ * 1 + (1 / c_star) * LT := by ring
            _ ≤ C₂ * LT ^ 2 + (1 / c_star) * LT ^ 2 := by
                have h1 : C₂ * 1 ≤ C₂ * LT ^ 2 := mul_le_mul_of_nonneg_left aaa hC₂.le
                have h2 : (1 / c_star) * LT ≤ (1 / c_star) * LT ^ 2 :=
                  mul_le_mul_of_nonneg_left wg (by positivity)
                linarith
            _ = (C₂ + 1 / c_star) * LT ^ 2 := by ring
        have da : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp [ce]
        have fz : 1 / 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : 1 / 2 ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z; rw [ce, abs_of_pos hσ_pos] at this; linarith
          have h2 : 1 ≤ ‖z + 1‖ := by
            have := Complex.abs_re_le_norm (z + 1)
            have xj : (z + 1).re = σ_T + 1 := by simp [ce]
            rw [xj, abs_of_pos (by linarith)] at this; linarith
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul, da]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * x ^ (σ_T + 1) / ‖z * (z + 1)‖
            ≤ ((C₂ + 1 / c_star) * LT ^ 2) * x ^ (σ_T + 1) / (1 / 2) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hnd_bd (Real.rpow_nonneg hx0.le _)) (by norm_num) fz
          _ = 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by ring
      · norm_num
        linarith
    have ye : ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        2 * K_left * LT ^ 2 * x ^ (σ_T + 1) := by
      rw [qi]
      have htri1 := norm_add_le
        ((∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)))
        (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I))
      have htri2 := norm_add_le
        (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I))
        (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I))
      dsimp only [K_left]
      linarith
    have hshift_bd :
        ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      rw [kg]
      have vf : ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have ss : ‖((2 * Real.pi * I : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have ku :
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
          (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
        have h1 := norm_sub_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)))
        have h2 := norm_add_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
        simp only [norm_mul, vf, ss] at h1 h2
        linarith
      have hterm_left : (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by
        calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * K_left * LT ^ 2 * x ^ (σ_T + 1)) :=
              mul_le_mul_of_nonneg_left ye (by positivity)
          _ = (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by field_simp [Real.pi_ne_zero]
      have mf : ∀ Ival : ℂ, ‖Ival‖ ≤ 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 ->
          (2 * Real.pi)⁻¹ * ‖Ival‖ ≤ (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
        intro Ival hIval
        have aag : x ^ (c + 1) / T ^ 2 ≤ x ^ 2 / T := by
          have h1 : x ^ (c + 1) / T ^ 2 ≤ (2 * x ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right wp (sq_nonneg T)
          have h2 : 2 * x ^ 2 / T ^ 2 ≤ x ^ 2 / T := by
            rw [div_le_div_iff₀ (sq_pos_of_pos gv) gv]
            have hT2 : 2 * T ≤ T ^ 2 := by nlinarith
            nlinarith [sq_nonneg x]
          linarith
        calc (2 * Real.pi)⁻¹ * ‖Ival‖
            ≤ (2 * Real.pi)⁻¹ * (2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) :=
              mul_le_mul_of_nonneg_left hIval (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * (x ^ (c + 1) / T ^ 2) := by
              field_simp [Real.pi_ne_zero, gv.ne']
          _ ≤ (C₁ / Real.pi) * LT ^ 2 * (x ^ 2 / T) :=
              mul_le_mul_of_nonneg_left aag (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      have htop_h := mf _ aai
      have hbot_h := mf _ hbot_bd
      change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤ _
      have on : (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T + (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T =
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      linarith
    have htotal : |cw x - x ^ 2 / 2| ≤
        (48 / Real.pi) * x ^ 2 * Lx / T +
        (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
        (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      have jt : |cw x - x ^ 2 / 2| = ‖(cw x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ := by
        have h : (cw x : ℂ) - ((x : ℂ) ^ 2 / 2) = (((cw x - x ^ 2 / 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h, Complex.norm_real, Real.norm_eq_abs]
      rw [jt]
      have ku : ‖(cw x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ ≤
          ‖(cw x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ +
          ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ := by
        have h1 := norm_add_le
          ((cw x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T)
          (Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2))
        rwa [sub_add_sub_cancel] at h1
      linarith
    have hx_left_exp : x ^ (σ_T + 1) ≤ x ^ 2 * Real.exp (-α * Real.sqrt Lx) := by
      have h1 : x ^ (σ_T + 1) = x ^ 2 * x ^ (-(c_star / LT)) := by
        rw [show σ_T + 1 = (2 : ℝ) + (-(c_star / LT)) by dsimp only [σ_T]; ring,
          Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (-(c_star / LT)) = Real.exp (-(c_star * Lx / LT)) := by
        rw [Real.rpow_def_of_pos hx0, ← hLx_def]; congr 1; ring
      have abq : -(c_star * Lx / LT) ≤ -α * Real.sqrt Lx := by
        have op : 0 < Real.sqrt Lx := Real.sqrt_pos.mpr gk
        have yt : α * Real.sqrt Lx ≤ c_star * Lx / LT := by
          rw [le_div_iff₀ jc]
          calc α * Real.sqrt Lx * LT
              ≤ α * Real.sqrt Lx * (2 * (α * Real.sqrt Lx)) :=
                mul_le_mul_of_nonneg_left zr (by positivity)
            _ = 2 * α ^ 2 * (Real.sqrt Lx) ^ 2 := by ring
            _ = 2 * (c_star / 2) * Lx := by rw [hα_sq, Real.sq_sqrt gk.le]
            _ = c_star * Lx := by ring
        linarith
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr abq) (sq_nonneg x)
    have hinvT : (1 : ℝ) / T = Real.exp (-α * Real.sqrt Lx) := by
      rw [hT_def, one_div, ← Real.exp_neg]; congr 1; ring
    have hLT_sq : LT ^ 2 ≤ (4 * α ^ 2) * Lx := by
      have h1 := pow_le_pow_left₀ jc.le zr 2
      have h2 : (2 * (α * Real.sqrt Lx)) ^ 2 = (4 * α ^ 2) * Lx := by
        rw [mul_pow, mul_pow, Real.sq_sqrt gk.le]; ring
      linarith
    have habsorb : Lx * Real.exp (-α * Real.sqrt Lx) ≤ (16 / α ^ 2) * Real.exp (-c_fin * Real.sqrt Lx) := by
      have dr : Real.exp (-α * Real.sqrt Lx) =
          Real.exp (-2 * ((α / 4) * Real.sqrt Lx)) * Real.exp (-c_fin * Real.sqrt Lx) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_fin]; ring
      rw [dr, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hu_nn : 0 ≤ (α / 4) * Real.sqrt Lx := by positivity
      have hsq_id : Lx * Real.exp (-2 * ((α / 4) * Real.sqrt Lx)) =
          (16 / α ^ 2) * (((α / 4) * Real.sqrt Lx) ^ 2 * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) := by
        have h1 : Lx = (16 / α ^ 2) * ((α / 4) * Real.sqrt Lx) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt gk.le]
          field_simp [hα_pos.ne']; ring
        have h2 := congrArg (· * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) h1
        simpa only [mul_assoc] using h2
      calc Lx * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))
          = (16 / α ^ 2) * (((α / 4) * Real.sqrt Lx) ^ 2 * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) := hsq_id
        _ ≤ (16 / α ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (gz hu_nn) (by positivity)
        _ = 16 / α ^ 2 := mul_one _
    have na : (48 / Real.pi) * x ^ 2 * Lx / T =
        (48 / Real.pi) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]; ring
    have mz : (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) ≤
        ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      calc (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1)
          ≤ (K_left / Real.pi) * ((4 * α ^ 2) * Lx) * (x ^ 2 * Real.exp (-α * Real.sqrt Lx)) := by
            gcongr
        _ = ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by ring
    have hterm3 : (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T ≤
        ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]
      calc (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 * Real.exp (-α * Real.sqrt Lx)
          ≤ (2 * C₁ / Real.pi) * ((4 * α ^ 2) * Lx) * x ^ 2 * Real.exp (-α * Real.sqrt Lx) := by
            gcongr
        _ = ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by ring
    calc |cw x - x ^ 2 / 2|
        ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by linarith
      _ ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * ((16 / α ^ 2) * Real.exp (-c_fin * Real.sqrt Lx)) := by
          gcongr
      _ = K_large * x ^ 2 * Real.exp (-c_fin * Real.sqrt Lx) := by dsimp only [K_large]; ring
  set C_small : ℝ := (13 / 2) * Real.exp (c_fin * Real.sqrt (Real.log x₀))
  set C_fin : ℝ := max K_large C_small
  have ko : 0 < C_fin := lt_of_lt_of_le jd (le_max_left _ _)
  refine ⟨c_fin, tj, C_fin, ko, fun x hx2 => ?_⟩
  by_cases hge : x₀ ≤ x
  · exact (hlarge x hge).trans (by gcongr; exact le_max_left _ _)
  · push Not at hge
    have hpsi1_le : cw x ≤ 6 * x ^ 2 := by
      have h1 : cw x ≤ x * RHDirect.chebyshevPsi x := by
        unfold cw RHDirect.chebyshevPsi
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have nk : max (x - (n : ℝ)) 0 ≤ x := max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      have h2 := Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith : 1 ≤ x)
      nlinarith
    have habs_le : |cw x - x ^ 2 / 2| ≤ (13 / 2) * x ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [qe x]
    have pq : Real.exp (-c_fin * Real.sqrt (Real.log x₀)) ≤ Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have eb : Real.log x ≤ Real.log x₀ := Real.log_le_log (by linarith) hge.le
      have hsqrt : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x₀) := Real.sqrt_le_sqrt eb
      nlinarith
    have pv : C_small * Real.exp (-c_fin * Real.sqrt (Real.log x₀)) = 13 / 2 := by
      dsimp only [C_small]
      rw [mul_assoc, ← Real.exp_add]
      have : c_fin * Real.sqrt (Real.log x₀) + -c_fin * Real.sqrt (Real.log x₀) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    calc |cw x - x ^ 2 / 2|
        ≤ (13 / 2) * x ^ 2 := habs_le
      _ = C_small * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x₀)) := by
          rw [← pv]; ring
      _ ≤ C_small * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
          gcongr
      _ ≤ C_fin * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
theorem gm {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * Chebyshev.psi x ≤ cw (x + h) - cw x /\
    cw (x + h) - cw x ≤ h * Chebyshev.psi (x + h) := by
  have ty : ∀ y : ℝ, Chebyshev.psi y = RHDirect.chebyshevPsi y := fun y =>
    (Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi y).symm
  rw [ty x, ty (x + h)]
  have nm : ⌊x⌋₊ + 1 ≤ ⌊x + h⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
  have cx : Finset.range (⌊x⌋₊ + 1) ⊆ Finset.range (⌊x + h⌋₊ + 1) := Finset.range_mono nm
  have va : cw x = ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0 := by
    unfold cw
    refine Finset.sum_subset cx fun n _ hn => ?_
    have hgt : ⌊x⌋₊ + 1 ≤ n := by simpa [Finset.mem_range] using hn
    have hnx : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
    rw [max_eq_right (by linarith), mul_zero]
  have ft : cw (x + h) - cw x =
      ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
    rw [va]
    unfold cw
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [ft]
  constructor
  ·
    unfold RHDirect.chebyshevPsi
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.range (⌊x⌋₊ + 1), h * Λ n
        = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_le : (n : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
            (Nat.floor_le hx)
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      _ ≤ ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg cx fun n _ _ => ?_
          refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
          rw [sub_nonneg]
          exact max_le_max (by linarith) le_rfl
  ·
    unfold RHDirect.chebyshevPsi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have oo : max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0 ≤ h := by
      rcases le_or_gt (n : ℝ) x with hle | hgt
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), sub_zero]
        exact max_le (by linarith) hh
    have h1 := mul_le_mul_of_nonneg_left oo (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith
set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi :
    ∃ c : ℝ, 0 < c /\ ∃ C : ℝ, 0 < C /\
      ∀ x : ℝ, 2 ≤ x ->
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, C, hC, hpsi1⟩ := kp
  set c' : ℝ := c / 4 with hc'_def
  have hc'_pos : 0 < c' := by positivity
  set K_large : ℝ := 1 / 4 + 20 * C
  have jd : 0 < K_large := by positivity
  have hge4 : ∀ x : ℝ, 4 ≤ x ->
      |Chebyshev.psi x - x| ≤ K_large * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
    intro x hx4
    have hx2 : 2 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := Real.log x with hLx_def
    have gk : 0 < Lx := Real.log_pos (by linarith)
    set E_val : ℝ := Real.exp (-c' * Real.sqrt Lx) with hE_def
    have hE_pos : 0 < E_val := Real.exp_pos _
    have hE_le1 : E_val ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg Lx])
    set h : ℝ := (x / 2) * E_val with hh_def
    have kj : 0 < h := by positivity
    have hh_le_half : h ≤ x / 2 := by nlinarith
    have aaf : 2 ≤ x - h := by linarith
    have hxh_le : x - h ≤ x := by linarith
    have wo : 2 ≤ x + h := by linarith
    have hxph_le2x : x + h ≤ 2 * x := by linarith
    have hexp_half : Real.exp (-c * Real.sqrt (Real.log (x - h))) ≤ E_val ^ 2 := by
      have kx : Lx / 2 ≤ Real.log (x - h) := by
        have h1 : x / 2 ≤ x - h := by linarith
        have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) h1
        rw [Real.log_div hx0.ne' two_ne_zero] at h2
        have hlog4 : 2 * Real.log 2 ≤ Lx := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx4
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at this
          simpa [Lx] using this
        linarith
      have hsqrt_ge : Real.sqrt Lx / 2 ≤ Real.sqrt (Real.log (x - h)) := by
        have hsq : (Real.sqrt Lx / 2) ^ 2 ≤ Real.log (x - h) := by
          rw [div_pow, Real.sq_sqrt gk.le]; norm_num; linarith
        exact Real.le_sqrt_of_sq_le hsq
      have hE2 : E_val ^ 2 = Real.exp (-(c / 2) * Real.sqrt Lx) := by
        rw [hE_def, ← Real.exp_nat_mul]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_x : Real.exp (-c * Real.sqrt Lx) ≤ E_val ^ 2 := by
      have hE2 : E_val ^ 2 = Real.exp (-(c / 2) * Real.sqrt Lx) := by
        rw [hE_def, ← Real.exp_nat_mul]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg Lx]
    have hexp_plus : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ E_val ^ 2 := by
      have kx : Lx ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
      have h1 : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ Real.exp (-c * Real.sqrt Lx) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.sqrt_le_sqrt kx]
      exact h1.trans hexp_x
    have hE_sub : |cw (x - h) - (x - h) ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |cw (x - h) - (x - h) ^ 2 / 2|
          ≤ C * (x - h) ^ 2 * Real.exp (-c * Real.sqrt (Real.log (x - h))) := hpsi1 (x - h) aaf
        _ ≤ C * x ^ 2 * E_val ^ 2 := by
            have hsq : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith
            gcongr
    have zv : |cw x - x ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |cw x - x ^ 2 / 2|
          ≤ C * x ^ 2 * Real.exp (-c * Real.sqrt Lx) := hpsi1 x hx2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by gcongr
    have hE_add : |cw (x + h) - (x + h) ^ 2 / 2| ≤ 4 * C * x ^ 2 * E_val ^ 2 := by
      calc |cw (x + h) - (x + h) ^ 2 / 2|
          ≤ C * (x + h) ^ 2 * Real.exp (-c * Real.sqrt (Real.log (x + h))) := hpsi1 (x + h) wo
        _ ≤ C * (2 * x) ^ 2 * E_val ^ 2 := by
            have hsq : (x + h) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
            gcongr
        _ = 4 * C * x ^ 2 * E_val ^ 2 := by ring
    have hup_sand := (gm hx0.le kj.le).1
    have ya := (gm (by linarith : 0 ≤ x - h) kj.le).2
    rw [sub_add_cancel] at ya
    rw [abs_le]
    constructor
    ·
      have h1 : h * Chebyshev.psi x ≥ h * x - h ^ 2 / 2 +
          (cw x - x ^ 2 / 2) - (cw (x - h) - (x - h) ^ 2 / 2) := by
        linarith [show x ^ 2 / 2 - (x - h) ^ 2 / 2 = h * x - h ^ 2 / 2 by ring]
      have h2 : -(2 * C * x ^ 2 * E_val ^ 2) ≤
          (cw x - x ^ 2 / 2) - (cw (x - h) - (x - h) ^ 2 / 2) := by
        linarith [(abs_le.mp zv).1, (abs_le.mp hE_sub).2]
      have h3 : h * (Chebyshev.psi x - x) ≥ -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : -((1 / 4 + 4 * C) * x * E_val) ≤ Chebyshev.psi x - x := by
        have hrhs : h * (-((1 / 4 + 4 * C) * x * E_val)) = -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (-((1 / 4 + 4 * C) * x * E_val)) ≤ h * (Chebyshev.psi x - x) := by linarith
        exact le_of_mul_le_mul_left this kj
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
    ·
      have h1 : h * Chebyshev.psi x ≤ h * x + h ^ 2 / 2 +
          (cw (x + h) - (x + h) ^ 2 / 2) - (cw x - x ^ 2 / 2) := by
        linarith [show (x + h) ^ 2 / 2 - x ^ 2 / 2 = h * x + h ^ 2 / 2 by ring]
      have h2 : (cw (x + h) - (x + h) ^ 2 / 2) - (cw x - x ^ 2 / 2) ≤
          5 * C * x ^ 2 * E_val ^ 2 := by
        linarith [(abs_le.mp hE_add).2, (abs_le.mp zv).1]
      have h3 : h * (Chebyshev.psi x - x) ≤ h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : Chebyshev.psi x - x ≤ (1 / 4 + 10 * C) * x * E_val := by
        have hrhs : h * ((1 / 4 + 10 * C) * x * E_val) = h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (Chebyshev.psi x - x) ≤ h * ((1 / 4 + 10 * C) * x * E_val) := by linarith
        exact le_of_mul_le_mul_left this kj
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
  set C_small : ℝ := 7 * Real.exp (c' * Real.sqrt (Real.log 4))
  set C_fin : ℝ := max K_large C_small
  have ko : 0 < C_fin := lt_of_lt_of_le jd (le_max_left _ _)
  refine ⟨c', hc'_pos, C_fin, ko, fun x hx2 => ?_⟩
  by_cases hx4 : 4 ≤ x
  · exact (hge4 x hx4).trans (by gcongr; exact le_max_left _ _)
  · push Not at hx4
    have hpsi_le : Chebyshev.psi x ≤ 6 * x := by
      rw [← Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi]
      exact Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith)
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ 7 * x := by
      rw [abs_le]; constructor <;> linarith
    have pq : Real.exp (-c' * Real.sqrt (Real.log 4)) ≤ Real.exp (-c' * Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have hsqrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx4.le)
      nlinarith
    have pv : C_small * Real.exp (-c' * Real.sqrt (Real.log 4)) = 7 := by
      dsimp only [C_small]
      rw [mul_assoc, ← Real.exp_add]
      have : c' * Real.sqrt (Real.log 4) + -c' * Real.sqrt (Real.log 4) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    calc |Chebyshev.psi x - x|
        ≤ 7 * x := habs
      _ = C_small * x * Real.exp (-c' * Real.sqrt (Real.log 4)) := by rw [← pv]; ring
      _ ≤ C_small * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by gcongr
      _ ≤ C_fin * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by gcongr; exact le_max_right _ _
end RHDirect.Stage6EffectivePNT
end
namespace LagariasLandauH1
open Real Complex Filter MeasureTheory Set Topology
open scoped BigOperators
lemma aa (w : ℂ) : Measurable (fun t : ℝ => (t : ℂ) ^ w) := by
  have heq : (fun t : ℝ => (t : ℂ) ^ w) =
      Set.piecewise {t : ℝ | t = 0} (fun _ => if w = 0 then (1 : ℂ) else 0)
        (fun t => Complex.exp (Complex.log (t : ℂ) * w)) := by
    ext t
    by_cases ht : t = 0
    · simp [Set.piecewise, ht, Complex.cpow_def]
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      simp [Set.piecewise, ht, Complex.cpow_def_of_ne_zero htc]
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton 0)
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))
noncomputable def etaPair (k : ℕ) (z : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-z) - ((2 * k + 2 : ℕ) : ℂ) ^ (-z)
lemma dk (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖etaPair k z‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := by
  have h1 : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  let f : ℝ -> ℂ := fun x => (x : ℂ) ^ (-z)
  let f' : ℝ -> ℂ := fun x => (-z) * (x : ℂ) ^ (-z - 1)
  have gt : ∀ x ∈ Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ), HasDerivWithinAt f (f' x) (Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ)) x := by
    intro x hx
    have mv : 0 < x := lt_of_lt_of_le h1 hx.1
    have nc : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using mv)
    have da : HasDerivAt (fun w : ℂ => w ^ (-z)) ((-z) * (x : ℂ) ^ (-z - 1)) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := -z) nc
    exact (da.comp_ofReal).hasDerivWithinAt
  have bp : ∀ x ∈ Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ), ‖f' x‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := by
    intro x hx
    have mv : 0 < x := lt_of_lt_of_le h1 hx.1
    dsimp only [f']
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos mv]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    exact Real.rpow_le_rpow_of_nonpos h1 hx.1 (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le gt bp
    (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have cx : f (2 * k + 2 : ℝ) - f (2 * k + 1 : ℝ) = -etaPair k z := by
    dsimp only [f, etaPair]
    push_cast
    ring
  rw [cx, norm_neg] at hmv
  have kd : ‖(2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1)‖ = 1 := by
    rw [show (2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1) = 1 by ring, norm_one]
  rw [kd, mul_one] at hmv
  exact hmv
lemma fg {z : ℂ} (hz : 0 < z.re) : Summable (fun k => etaPair k z) := by
  have lo : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-z.re - 1)) := by
    have h := (Real.summable_nat_rpow_inv (p := z.re + 1)).mpr (by linarith)
    have kg := h.comp_injective (Nat.succ_injective)
    refine kg.congr fun k => ?_
    rw [Function.comp_apply, Nat.cast_succ, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ * ((k : ℝ) + 1) ^ (-z.re - 1))
    (lo.mul_left _) fun k => ?_
  refine (dk k hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
lemma cf :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, etaPair k z) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set ε : ℝ := z₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ey : Metric.closedBall z₀ ε ⊆ {z : ℂ | ε ≤ z.re} := by
    intro z hz
    have h1 : |z.re - z₀.re| ≤ ε := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
        _ = dist z z₀ := (Complex.dist_eq z z₀).symm
        _ ≤ ε := Metric.mem_closedBall.mp hz
    show ε ≤ z.re
    dsimp [ε] at h1 ⊢
    linarith [(abs_le.mp h1).1]
  have hM : ∀ k : ℕ, ∀ z ∈ Metric.closedBall z₀ ε,
      ‖etaPair k z‖ ≤ (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1) := by
    intro k z hz
    have rv : ε ≤ z.re := ey hz
    have rx : ‖z‖ ≤ ‖z₀‖ + ε := by
      have h1 := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le z z₀]
    calc ‖etaPair k z‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := dk k (lt_of_lt_of_le hε rv)
      _ ≤ (‖z₀‖ + ε) * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) :=
          mul_le_mul_of_nonneg_right rx (Real.rpow_nonneg (by positivity) _)
      _ ≤ (‖z₀‖ + ε) * ((2 * k + 1 : ℝ) ^ (-ε - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
      _ ≤ (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have sd : Summable (fun k : ℕ => (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1)) := by
    have h := (Real.summable_nat_rpow_inv (p := ε + 1)).mpr (by linarith)
    refine (h.comp_injective Nat.succ_injective).congr (fun k => ?_) |>.mul_left _
    rw [Function.comp_apply, Nat.cast_succ, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have ps : ∀ k : ℕ, Differentiable ℂ (fun z => etaPair k z) := fun k => by
    have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (differentiable_id.neg.const_cpow (Or.inl h1)).sub (differentiable_id.neg.const_cpow (Or.inl h2))
  have ws := tendstoUniformlyOn_tsum sd hM
  have np : DifferentiableOn ℂ (fun z => ∑' k : ℕ, etaPair k z) (Metric.ball z₀ ε) := by
    have hseq : ∀ᶠ s : Fs ℕ in atTop,
        DifferentiableOn ℂ (fun z => ∑ k ∈ s, etaPair k z) (Metric.ball z₀ ε) :=
      Filter.Eventually.of_forall fun s => (Differentiable.fun_sum fun k _ => ps k).differentiableOn
    exact (ws.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      hseq Metric.isOpen_ball
  exact (np.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).differentiableWithinAt
lemma az {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z = ∑' k : ℕ, etaPair k z := by
  let S : Set ℂ := {w : ℂ | 0 < w.re} \ {1}
  have cc : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have px : IsPreconnected S := by
    have hpc : IsPathConnected S := by
      refine ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro w hw
      have mw : 0 < w.re := hw.1
      have wq : w ≠ 1 := hw.2
      by_cases him : w.im = 0
      · have h1 : JoinedIn S 2 (2 + Complex.I) := by
          refine JoinedIn.ofLine (f := fun t : ℝ => 2 + (t : ℂ) * Complex.I) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, _, rfl⟩
            refine ⟨by simp, fun h => ?_⟩
            have hre := congrArg Complex.re h
            simp at hre
        have h2 : JoinedIn S (2 + Complex.I) (w + Complex.I) := by
          refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * (2 + Complex.I) + (t : ℂ) * (w + Complex.I)) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, fun h => ?_⟩
            · change 0 < (((1 - t : ℝ) : ℂ) * (2 + Complex.I) + (t : ℂ) * (w + Complex.I)).re
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, zero_mul, sub_zero, add_zero, Complex.re_ofNat]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0
              · linarith
              · nlinarith [ht.2, mw]
            · have him' := congrArg Complex.im h
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_im, add_zero, zero_mul, Complex.im_ofNat, Complex.one_im, him] at him'
              linarith
        have h3 : JoinedIn S (w + Complex.I) w := by
          refine JoinedIn.ofLine (f := fun t : ℝ => w + ((1 - t : ℝ) : ℂ) * Complex.I) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, _, rfl⟩
            refine ⟨by simp [mw], fun h => ?_⟩
            have hre := congrArg Complex.re h
            have hre' : w.re = (1 : ℂ).re := by simpa using hre
            exact wq (Complex.ext hre' him)
        exact (h1.trans h2).trans h3
      · refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * 2 + (t : ℂ) * w) ?_ ?_ ?_ ?_
        · fun_prop
        · simp
        · simp
        · rintro _ ⟨t, ht, rfl⟩
          refine ⟨?_, fun h => ?_⟩
          · change 0 < (((1 - t : ℝ) : ℂ) * 2 + (t : ℂ) * w).re
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.re_ofNat]
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · linarith
            · nlinarith [ht.2, mw]
          · have him' := congrArg Complex.im h
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, add_zero, zero_mul, zero_add, Complex.im_ofNat, Complex.one_im] at him'
            have ht0 : t = 0 := (mul_eq_zero.mp him').resolve_right him
            have hre := congrArg Complex.re h
            simp [ht0] at hre
    exact hpc.isConnected.isPreconnected
  let LHS : ℂ -> ℂ := fun w => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w
  let RHS : ℂ -> ℂ := fun w => ∑' k : ℕ, etaPair k w
  have lf : AnalyticOnNhd ℂ LHS S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) cc
    have h1 : DifferentiableAt ℂ (fun u : ℂ => 1 - (2 : ℂ) ^ (1 - u)) w :=
      (differentiableAt_const 1).sub ((differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow (Or.inl (by norm_num)))
    exact (h1.mul (differentiableAt_riemannZeta hw.2)).differentiableWithinAt
  have lc : AnalyticOnNhd ℂ RHS S :=
    (cf.mono Set.sdiff_subset).analyticOnNhd cc
  have tc : ∀ w : ℂ, 1 < w.re -> LHS w = RHS w := by
    intro w hw
    have mt : riemannZeta w = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
      refine tsum_congr fun n => ?_
      rw [Complex.cpow_neg, one_div]; push_cast; rfl
    have gp : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      have hr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-w.re)) := by
        have h := ((Real.summable_nat_rpow_inv (p := w.re)).mpr hw).comp_injective Nat.succ_injective
        refine h.congr fun n => ?_
        rw [Function.comp_apply, ← Real.rpow_neg (by positivity)]
      refine Summable.of_norm_bounded hr fun n => ?_
      have jt : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [jt, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    have is : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-w)) := by
      have sz : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp at h; omega
      exact (gp.comp_injective sz).congr fun k => by
        simp only [Function.comp_apply]
    have jl : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-w)) := by
      have sz : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
      exact (gp.comp_injective sz).congr fun k => by
        simp only [Function.comp_apply]
    have dr : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) =
        (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-w)) + ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
      have h := tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w))
        (by simpa [Function.comp_def] using jl)
        (by
          refine is.congr fun k => ?_
          congr 1)
      rw [← h]
    have tr : (2 : ℂ) ^ (1 - w) * riemannZeta w = 2 * ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
      rw [mt, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have jr : ((2 * k + 2 : ℕ) : ℂ) ^ (-w) = (2 : ℂ) ^ (-w) * ((k + 1 : ℕ) : ℂ) ^ (-w) := by
        have hnat : ((2 * k + 2 : ℕ) : ℂ) = (((2 : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hnat, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
        norm_num
      rw [jr]
      have h21 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
      rw [h21]; ring
    dsimp only [LHS, RHS, etaPair]
    rw [sub_mul, one_mul, tr, mt, dr, jl.tsum_sub is]
    ring
  have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have de : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [de] with w hw using tc w hw
  exact lf.eqOn_of_preconnected_of_eventuallyEq lc px ⟨by norm_num, by norm_num⟩ hev ⟨hz, hz1⟩
lemma ba {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  have h1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs1.ne
  have heq := az (z := (s : ℂ)) (by simpa using hs0) h1
  intro hz
  rw [hz, mul_zero] at heq
  let a : ℕ -> ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) ^ (-s) - ((2 * k + 2 : ℕ) : ℝ) ^ (-s)
  have nw (k : ℕ) : 0 < a k := by
    dsimp only [a]
    have hlt : ((2 * k + 2 : ℕ) : ℝ) ^ (-s) < ((2 * k + 1 : ℕ) : ℝ) ^ (-s) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast (show 2 * k + 1 < 2 * k + 2 by omega)) (by linarith)
    linarith
  have la (k : ℕ) : etaPair k (s : ℂ) = (a k : ℂ) := by
    dsimp only [etaPair, a]
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow (by positivity)]
    simp
  have se : Summable a := by
    have nb := fg (z := (s : ℂ)) (by simpa using hs0)
    simp_rw [la] at nb
    exact Complex.summable_ofReal.mp nb
  have ln : 0 < ∑' k : ℕ, a k :=
    se.tsum_pos (fun k => (nw k).le) 0 (nw 0)
  have kf : ((∑' k : ℕ, a k : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_tsum]
    simpa [la] using heq.symm
  exact ln.ne' (Complex.ofReal_eq_zero.mp kf)
noncomputable def zetaTimesSubOne : ℂ -> ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma al : Differentiable ℂ zetaTimesSubOne := by
  have ft : DifferentiableOn ℂ zetaTimesSubOne ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hs' : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    have h1 : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs')
    have hev : zetaTimesSubOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs'] with w hw
      exact Function.update_of_ne hw _ _
    exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
  have dp : ContinuousAt zetaTimesSubOne 1 := by
    rw [ContinuousAt, zetaTimesSubOne, Function.update_self, Metric.tendsto_nhds]
    intro ε hε
    have qj := Metric.tendsto_nhds.mp riemannZeta_residue_one ε hε
    rw [eventually_nhdsWithin_iff] at qj
    filter_upwards [qj] with s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [hε]
    · rw [Function.update_of_ne hs1]
      exact hs hs1
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := Set.univ) (c := 1)
    Filter.univ_mem).mp ⟨by simpa [Set.compl_eq_univ_sdiff] using ft, dp⟩
  exact differentiableOn_univ.mp h
lemma ar {s : ℂ} (hs : s ≠ 1) :
    zetaTimesSubOne s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _
lemma eg : zetaTimesSubOne 1 = 1 :=
  Function.update_self _ _ _
lemma cm {s : ℝ} (hs : 0 < s) :
    zetaTimesSubOne (s : ℂ) ≠ 0 := by
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · rw [ar (by exact_mod_cast hlt.ne)]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hlt.ne))
      (ba hs hlt)
  · simp [eg]
  · rw [ar (by exact_mod_cast hgt.ne')]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hgt.ne'))
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hgt))
noncomputable def E_ext (z : ℂ) : ℂ :=
  -(deriv zetaTimesSubOne (1 - z)) / ((1 - z) * zetaTimesSubOne (1 - z)) - 1 / (1 - z) -
    ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
lemma bs {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hζ : riemannZeta (1 - z) ≠ 0) :
    E_ext z = -deriv riemannZeta (1 - z) / ((1 - z) * riemannZeta (1 - z)) + 1 / z -
      ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) := by
  have hs1 : 1 - z ≠ 1 := by intro h; apply hz0; linear_combination -h
  have hs0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hgs : zetaTimesSubOne (1 - z) = (-z) * riemannZeta (1 - z) := by
    rw [ar hs1]; ring
  have nq : deriv zetaTimesSubOne (1 - z) =
      riemannZeta (1 - z) + (-z) * deriv riemannZeta (1 - z) := by
    have hev : zetaTimesSubOne =ᶠ[𝓝 (1 - z)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact Function.update_of_ne hw _ _
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 (1 - z) := (hasDerivAt_id (1 - z)).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta (1 - z)) (1 - z) :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have h3 := h1.fun_mul h2
    rw [h3.deriv]
    ring
  dsimp only [E_ext]
  rw [hgs, nq]
  have ig : (1 - z) * ((-z) * riemannZeta (1 - z)) ≠ 0 :=
    mul_ne_zero hs0 (mul_ne_zero (neg_ne_zero.mpr hz0) hζ)
  field_simp [hs0, hz0, hζ, ig]
  ring
lemma bl :
    Differentiable ℂ (fun z : ℂ => ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) := by
  intro z₀
  let F : ℂ -> ℝ -> ℂ := fun z t => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
  let F' : ℂ -> ℝ -> ℂ := fun z t => ((Chebyshev.psi t - t : ℝ) : ℂ) * ((t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
  have aq (z : ℂ) : AEStronglyMeasurable (F z) (volume.restrict (Set.Ioc (1 : ℝ) 3)) := by
    have hψ : Measurable (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
    exact (hψ.mul (aa _)).aestronglyMeasurable
  have hCψ : ∃ C : ℝ, 0 ≤ C /\ ∀ t ∈ Set.Ioc (1 : ℝ) 3, |Chebyshev.psi t - t| ≤ C := by
    refine ⟨Chebyshev.psi 3 + 3, by linarith [Chebyshev.psi_nonneg 3], fun t ht => ?_⟩
    have h1 := Chebyshev.psi_nonneg t
    have h2 := Chebyshev.psi_mono ht.2
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC0, hC⟩ := hCψ
  have ax : IntegrableOn (fun _ : ℝ => C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3) (Set.Ioc (1 : ℝ) 3) :=
    integrableOn_const (by simp)
  have ma : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (1 : ℝ) 3)), ∀ z ∈ Metric.ball z₀ 1,
      ‖F' z t‖ ≤ C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have rv : z.re - 2 ≤ |z₀.re| + 3 := by
      have h1 : |z.re - z₀.re| < 1 := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ = dist z z₀ := (Complex.dist_eq z z₀).symm
          _ < 1 := Metric.mem_ball.mp hz
      linarith [(abs_lt.mp h1).2, le_abs_self z₀.re]
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have gj : t ^ (z - 2).re ≤ (3 : ℝ) ^ (|z₀.re| + 3) := by
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      calc t ^ (z.re - 2) ≤ t ^ (|z₀.re| + 3) := Real.rpow_le_rpow_of_exponent_le ht1.le rv
        _ ≤ (3 : ℝ) ^ (|z₀.re| + 3) := Real.rpow_le_rpow ht0.le ht.2 (by positivity)
    have er : Real.log t ≤ Real.log 3 := Real.log_le_log ht0 ht.2
    calc |Chebyshev.psi t - t| * (t ^ (z - 2).re * Real.log t)
        ≤ C * ((3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3) :=
          mul_le_mul (hC t ht) (mul_le_mul gj er (Real.log_nonneg ht1.le) (by positivity))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le)) hC0
      _ = C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3 := by ring
  have dy : IntegrableOn (F z₀) (Set.Ioc (1 : ℝ) 3) := by
    refine Integrable.mono' (integrableOn_const (C := C * (3 : ℝ) ^ (|z₀.re| + 3)) (by simp))
      (aq z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have gj : t ^ (z₀ - 2).re ≤ (3 : ℝ) ^ (|z₀.re| + 3) := by
      have hre : (z₀ - 2).re = z₀.re - 2 := by simp
      rw [hre]
      calc t ^ (z₀.re - 2) ≤ t ^ (|z₀.re| + 3) :=
            Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [le_abs_self z₀.re])
        _ ≤ (3 : ℝ) ^ (|z₀.re| + 3) := Real.rpow_le_rpow ht0.le ht.2 (by positivity)
    exact mul_le_mul (hC t ht) gj (Real.rpow_nonneg ht0.le _) hC0
  have aq' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioc (1 : ℝ) 3)) := by
    have hψ : Measurable (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
    have da : Measurable (fun t : ℝ => (t : ℂ) ^ (z₀ - 2) * Complex.log (t : ℂ)) :=
      (aa _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)
    exact (hψ.mul da).aestronglyMeasurable
  have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (1 : ℝ) 3)), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [ht.1]).ne'
    have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w - 2)) ((t : ℂ) ^ (z - 2) * Complex.log (t : ℂ)) z := by
      have := ((hasDerivAt_id z).sub_const 2).const_cpow (Or.inl ht0)
      simpa [mul_comm] using this
    exact h1.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall aq) dy aq' ma ax aw).2.differentiableAt
noncomputable def nicolasK (t : ℝ) : ℝ :=
  (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
noncomputable def nicolasJ (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, nicolasK t
noncomputable def nicolasM (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)
noncomputable def nicolasT (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (nicolasK t : ℂ)
noncomputable def nicolasE (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
lemma bi {x : ℝ} (hx : 3 ≤ x) :
    IntegrableOn nicolasK (Set.Ioc (3 : ℝ) x) := by
  have hψ : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume 3 x :=
    (Chebyshev.psi_mono.intervalIntegrable).sub (continuous_id.intervalIntegrable _ _)
  have pe : ContinuousOn (fun t : ℝ => (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2) (Set.uIcc 3 x) := by
    intro t ht
    have ht3 : 3 ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have jp : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : ContinuousAt (fun u : ℝ => (1 / Real.log u + 1 / (Real.log u) ^ 2) / u ^ 2) t := by
      have eb : ContinuousAt Real.log t := Real.continuousAt_log ht0
      exact (((continuousAt_const.div eb jp).add
        (continuousAt_const.div (eb.pow 2) (pow_ne_zero 2 jp))).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht0))
    exact h1.continuousWithinAt
  have ig := hψ.mul_continuousOn pe
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp ig
lemma cn (jn : ¬ IntegrableOn nicolasK (Set.Ioi (3 : ℝ)))
    {x : ℝ} (hx : 3 ≤ x) : nicolasJ x = 0 := by
  have sr : ¬ IntegrableOn nicolasK (Set.Ioi x) := by
    intro dx
    apply jn
    have sa : Set.Ioc (3 : ℝ) x ∪ Set.Ioi x = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hx
    rw [← sa]
    exact (bi hx).union dx
  exact MeasureTheory.integral_undef sr
lemma ay (t : ℝ) (ht : 1 ≤ t) :
    |Chebyshev.psi t - t| ≤ (Real.log 4 + 5) * t := by
  have h1 := Chebyshev.psi_nonneg t
  have h2 := Chebyshev.psi_le_const_mul_self (by linarith : 0 ≤ t)
  rw [abs_le]
  constructor
  · linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  · linarith
lemma ch (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C /\ ∀ t : ℝ, 1 ≤ t -> (Real.log t) ^ n ≤ C * t ^ α := by
  refine ⟨(n.factorial : ℝ) / α ^ n, by positivity, fun t ht => ?_⟩
  have jp : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : (α * Real.log t) ^ n / (n.factorial : ℝ) ≤ Real.exp (α * Real.log t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have ii : Real.exp (α * Real.log t) = t ^ α := by
    rw [mul_comm, Real.rpow_def_of_pos (by linarith)]
  rw [ii, mul_pow, div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith
lemma bn (f : ℝ -> ℝ) (μ : Measure ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)
lemma au : Measurable nicolasK := by
  have h1 : Measurable (fun t : ℝ => Chebyshev.psi t - t) :=
    Chebyshev.psi_mono.measurable.sub measurable_id
  have eb : Measurable (fun t : ℝ => Real.log t) := Real.measurable_log
  have ot : Measurable (fun t : ℝ => (Real.log t) ^ 2) := eb.pow_const 2
  have ng : Measurable (fun t : ℝ => 1 / Real.log t + 1 / (Real.log t) ^ 2) :=
    (measurable_const.div eb).add (measurable_const.div ot)
  have fz : Measurable (fun t : ℝ => t ^ 2) := (continuous_pow 2 : Continuous (fun t : ℝ => t ^ 2)).measurable
  exact h1.mul (ng.div fz)
lemma af (n : ℕ) {σ : ℝ} (hσ : σ < 0) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => (Real.log t) ^ n * t ^ (σ - 1)) (Set.Ioi a) := by
  obtain ⟨C, hC, eb⟩ := ch n (α := -σ / 2) (by linarith)
  have lt : IntegrableOn (fun t : ℝ => C * t ^ (σ / 2 - 1)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : σ / 2 - 1 < -1) (by linarith : 0 < a)).const_mul C
  refine lt.mono' ?_ ?_
  · have h0 : Measurable (fun t : ℝ => (Real.log t) ^ n) := Real.measurable_log.pow_const n
    have h1 : Measurable (fun t : ℝ => t ^ (σ - 1)) := measurable_id.pow_const (σ - 1)
    exact (h0.mul h1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (ha.trans ht).le
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg ht1) n) (Real.rpow_nonneg ht0.le _))]
    calc (Real.log t) ^ n * t ^ (σ - 1)
        ≤ (C * t ^ (-σ / 2)) * t ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (eb t ht1) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ (-σ / 2) * t ^ (σ - 1)) := by ring
      _ = C * t ^ (σ / 2 - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
lemma ct {z : ℂ} (hz : z.re < 0) : nicolasE z = E_ext z := by
  let s : ℂ := 1 - z
  have gq : 1 < s.re := by simp [s]; linarith
  have si : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_ne1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log 4 + 4, Filter.eventually_ge_atTop 1 |>.mono fun n hn => ?_⟩
    have ka : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun k hk jn => ?_
      have hk0 : k = 0 := by simp only [Finset.mem_Icc] at hk jn; omega
      simp [hk0]
    rw [ka, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n)
    (r := 1) zero_le_one gq hO (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  have qb : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s := by
    simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div gq
  have hψ_int : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) =
      -deriv riemannZeta s / (s * riemannZeta s) := by
    have pr : (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
        (t : ℂ) ^ (-(s + 1))) = ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ka : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi t := by
        rw [Chebyshev.psi_eq_sum_Icc]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn jn => ?_
        have hn0 : n = 0 := by simp only [Finset.mem_Icc] at hn jn; omega
        simp [hn0]
      rw [← Complex.ofReal_sum, ka, show -(s + 1) = z - 2 by dsimp [s]; ring]
    rw [pr] at hL
    have hL' : -deriv riemannZeta s / riemannZeta s =
        s * ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) := by
      simpa [qb] using hL
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re gq
    rw [eq_div_iff (mul_ne_zero si hζ)]
    have h1 := congrArg (fun w => w * riemannZeta s) hL'
    rw [div_mul_cancel₀ _ hζ] at h1
    linear_combination -h1
  have sb : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (z - 2) = -(1 / z) := by
    have heq : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : (t : ℂ) * (t : ℂ) ^ (z - 2) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (z - 2) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ ht0]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have h1 := integral_Ioi_cpow_of_lt (a := z - 1) (c := (1 : ℝ)) (by simp; linarith) zero_lt_one
    simpa [sub_add_cancel, neg_div, one_div] using h1
  have hint_ψ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) zero_lt_one).const_mul (Real.log 4 + 4)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp Chebyshev.psi_mono.measurable).mul
        (aa _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg t),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      calc Chebyshev.psi t * t ^ (z.re - 2)
          ≤ ((Real.log 4 + 4) * t) * t ^ (z.re - 2) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht0.le) (Real.rpow_nonneg ht0.le _)
        _ = (Real.log 4 + 4) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
        _ = (Real.log 4 + 4) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have nl : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) zero_lt_one).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.mul
        (aa _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      exact le_of_eq (by rw [← Real.rpow_one_add' ht0.le (by linarith : (1 : ℝ) + (z.re - 2) ≠ 0)]; congr 1; ring)
  have iv : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    have heq : (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
        (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2)) - (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) := by
      ext t; simp [Pi.sub_apply, sub_mul]
    rw [heq]
    exact hint_ψ.sub nl
  have dr : (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
      (∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) +
      nicolasE z := by
    have hu : Set.Ioc (1 : ℝ) 3 ∪ Set.Ioi (3 : ℝ) = Set.Ioi (1 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    have no : Disjoint (Set.Ioc (1 : ℝ) 3) (Set.Ioi (3 : ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [← hu, setIntegral_union no measurableSet_Ioi
      (iv.mono_set (Set.Ioc_subset_Ioi_self)) (iv.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    rfl
  have yp : ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) =
      -deriv riemannZeta s / (s * riemannZeta s) + 1 / z := by
    have heq : (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
        fun t => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) - (t : ℂ) * (t : ℂ) ^ (z - 2) := by
      ext t; push_cast; ring
    rw [heq, integral_sub hint_ψ nl, hψ_int, sb]; ring
  rw [bs hz0 hz1 (riemannZeta_ne_zero_of_one_lt_re gq)]
  change nicolasE z = -deriv riemannZeta s / (s * riemannZeta s) + 1 / z -
    ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
  linear_combination yp - dr
lemma cz {z : ℂ} (hz : z.re < 0) :
    HasDerivAt nicolasE (∫ t in Set.Ioi (3 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) *
      (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ)) z := by
  set ε : ℝ := -z.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have aq (w : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2)) (volume.restrict (Set.Ioi (3 : ℝ))) :=
    ((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
      (aa _)).aestronglyMeasurable
  have dy : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul
      (Real.log 4 + 5)).mono' (aq z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (z - 2).re = z.re - 2 := by simp
    rw [hre]
    calc |Chebyshev.psi t - t| * t ^ (z.re - 2)
        ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) :=
          mul_le_mul_of_nonneg_right (ay t (by linarith [Set.mem_Ioi.mp ht])) (Real.rpow_nonneg ht0.le _)
      _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have aq' : AEStronglyMeasurable
      (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
      (volume.restrict (Set.Ioi (3 : ℝ))) :=
    (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
      (aa _)).mul
      (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  have ax : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * (Real.log t ^ 1 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
      (af 1 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul (Real.log 4 + 5)
    simpa only [pow_one] using h1
  have bp : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
      ‖((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)‖ ≤
      (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    have lm : w.re ≤ -ε := by
      have h1 : |w.re - z.re| < ε := by
        calc |w.re - z.re| = |(w - z).re| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
          _ = dist w z := (Complex.dist_eq w z).symm
          _ < ε := Metric.mem_ball.mp hw
      dsimp [ε] at h1 ⊢
      linarith [(abs_lt.mp h1).2]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have hre : (w - 2).re = w.re - 2 := by simp
    rw [hre]
    calc |Chebyshev.psi t - t| * t ^ (w.re - 2) * Real.log t
        ≤ ((Real.log 4 + 5) * t) * t ^ (-ε - 2) * Real.log t := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg ht1.le)
          exact mul_le_mul (ay t ht1.le)
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = (Real.log 4 + 5) * (Real.log t * (t ^ (1 : ℝ) * t ^ (-ε - 2))) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3; ring
  have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
      HasDerivAt (fun u : ℂ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (u - 2))
        (((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
    have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ (u - 2)) ((t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)) w := by
      have := ((hasDerivAt_id w).sub_const 2).const_cpow (Or.inl ht0)
      simpa [mul_comm] using this
    simpa [mul_assoc] using h1.const_mul (((Chebyshev.psi t - t : ℝ) : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2
lemma aj {z : ℂ} (hz : z.re < 0) :
    HasDerivAt nicolasT (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) z /\
    HasDerivAt (fun w => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
      (deriv nicolasE z + nicolasE z) z := by
  set ε : ℝ := -z.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have fb (t : ℝ) (ht : 3 < t) : |nicolasK t| ≤ (Real.log 4 + 5) * (2 / (Real.log 3 * t)) := by
    have ht0 : 0 < t := by linarith
    have qq : 1 < Real.log 3 := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) this
    have kw : Real.log 3 < Real.log t := Real.log_lt_log (by norm_num) ht
    have xy : 1 < Real.log t := qq.trans kw
    have mx : 0 ≤ (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2 := by positivity
    dsimp only [nicolasK]
    rw [abs_mul, abs_of_nonneg mx]
    have og : 1 / Real.log t + 1 / (Real.log t) ^ 2 ≤ 2 / Real.log 3 := by
      have h1 : 1 / Real.log t ≤ 1 / Real.log 3 := one_div_le_one_div_of_le (by linarith) kw.le
      have h2 : 1 / (Real.log t) ^ 2 ≤ 1 / Real.log 3 := by
        refine one_div_le_one_div_of_le (by linarith) ?_
        nlinarith
      have h3 : 1 / Real.log 3 + 1 / Real.log 3 = 2 / Real.log 3 := by ring
      linarith
    calc |Chebyshev.psi t - t| * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
        ≤ ((Real.log 4 + 5) * t) * ((2 / Real.log 3) / t ^ 2) :=
          mul_le_mul (ay t (by linarith))
            (div_le_div_of_nonneg_right og (sq_nonneg t)) mx (by positivity)
      _ = (Real.log 4 + 5) * (2 / (Real.log 3 * t)) := by field_simp [ht0.ne']
  have di : Measurable nicolasK := au
  have hT1 : HasDerivAt nicolasT
      (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) z := by
    have aq (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      ((aa _).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    let hC : ℝ := (Real.log 4 + 5) * (2 / Real.log 3)
    have dy : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul hC).mono'
        (aq z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      calc t ^ z.re * |nicolasK t|
          ≤ t ^ z.re * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) :=
            mul_le_mul_of_nonneg_left (fb t ht) (Real.rpow_nonneg ht0.le _)
        _ = hC * (t ^ z.re * t ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2
    have aq' : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((aa _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    have ax : IntegrableOn (fun t : ℝ => hC * (Real.log t * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => hC * (Real.log t ^ 1 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
        (af 1 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul hC
      simpa only [pow_one] using h1
    have bp : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        ‖(t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ)‖ ≤ hC * (Real.log t * t ^ (-ε - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      have lm : w.re ≤ -ε := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        dsimp [ε] at h1 ⊢
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ w.re * Real.log t * |nicolasK t|
          ≤ t ^ (-ε) * Real.log t * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) := by
            refine mul_le_mul ?_ (fb t ht) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le))
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1.le lm) (Real.log_nonneg ht1.le)
        _ = hC * (Real.log t * (t ^ (-ε) * t ^ (-1 : ℝ))) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (t : ℂ) ^ u * (nicolasK t : ℂ))
          ((t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ u) ((t : ℂ) ^ w * Complex.log (t : ℂ)) w := by
        simpa [mul_comm] using (hasDerivAt_id w).const_cpow (Or.inl ht0)
      exact h1.mul_const _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2
  have hT2 : HasDerivAt (fun w => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
      (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)) z := by
    let hC : ℝ := (Real.log 4 + 5) * (2 / Real.log 3)
    have aq (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((aa _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    have dy : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine ((af 1 (σ := z.re) hz (a := 3) (by norm_num)).const_mul hC).mono'
        (aq z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ z.re * Real.log t * |nicolasK t|
          ≤ t ^ z.re * Real.log t * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) :=
            mul_le_mul_of_nonneg_left (fb t ht) (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le))
        _ = hC * (Real.log t ^ 1 * (t ^ z.re * t ^ (-1 : ℝ))) := by
            rw [pow_one, Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t ^ 1 * t ^ (z.re - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have aq' : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((aa _).mul
        ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const 2)).mul
        (Complex.continuous_ofReal.measurable.comp di)).aestronglyMeasurable
    have ax : IntegrableOn (fun t : ℝ => hC * (Real.log t ^ 2 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
      (af 2 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul hC
    have bp : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        ‖(t : ℂ) ^ w * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)‖ ≤ hC * (Real.log t ^ 2 * t ^ (-ε - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      have lm : w.re ≤ -ε := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        dsimp [ε] at h1 ⊢
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ w.re * Real.log t ^ 2 * |nicolasK t|
          ≤ t ^ (-ε) * Real.log t ^ 2 * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) := by
            refine mul_le_mul ?_ (fb t ht) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (sq_nonneg _))
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1.le lm) (sq_nonneg _)
        _ = hC * (Real.log t ^ 2 * (t ^ (-ε) * t ^ (-1 : ℝ))) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t ^ 2 * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have aw : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ))
          ((t : ℂ) ^ w * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ u) ((t : ℂ) ^ w * Complex.log (t : ℂ)) w := by
        simpa [mul_comm] using (hasDerivAt_id w).const_cpow (Or.inl ht0)
      have h2 := (h1.mul_const (Complex.log (t : ℂ))).mul_const (nicolasK t : ℂ)
      exact h2.congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall aq) dy aq' bp ax aw).2
  have halg : ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ) =
      deriv nicolasE z + nicolasE z := by
    rw [(cz hz).deriv]
    have heq : EqOn (fun t : ℝ => (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ))
        (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ) +
          ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
      have sc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have jp : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])).ne'
      have da : (t : ℂ) ^ z = (t : ℂ) ^ (z - 2) * (t : ℂ) ^ 2 := by
        rw [← Complex.cpow_natCast (t : ℂ) 2, ← Complex.cpow_add _ _ sc]
        congr 1; ring
      dsimp only [nicolasK]
      rw [← Complex.ofReal_log ht0.le, da]
      push_cast
      field_simp [sc, jp]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have gr : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
        (Set.Ioi (3 : ℝ)) := by
      refine ((af 1 (σ := z.re) hz (a := 3) (by norm_num)).const_mul (Real.log 4 + 5)).mono' ?_ ?_
      · exact (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
          (aa _)).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
        have hre : (z - 2).re = z.re - 2 := by simp
        rw [hre]
        calc |Chebyshev.psi t - t| * t ^ (z.re - 2) * Real.log t
            ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) * Real.log t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ay t ht1.le)
                (Real.rpow_nonneg ht0.le _)) (Real.log_nonneg ht1.le)
          _ = (Real.log 4 + 5) * (Real.log t ^ 1 * (t ^ (1 : ℝ) * t ^ (z.re - 2))) := by
              rw [pow_one, Real.rpow_one]; ring
          _ = (Real.log 4 + 5) * (Real.log t ^ 1 * t ^ (z.re - 1)) := by
              rw [← Real.rpow_add ht0]; congr 3; ring
    have hq : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul
        (Real.log 4 + 5)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
          (aa _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (z - 2).re = z.re - 2 := by simp
        rw [hre]
        calc |Chebyshev.psi t - t| * t ^ (z.re - 2)
            ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) :=
              mul_le_mul_of_nonneg_right (ay t (by linarith [Set.mem_Ioi.mp ht])) (Real.rpow_nonneg ht0.le _)
          _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
          _ = (Real.log 4 + 5) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
    exact integral_add gr hq
  exact ⟨hT1, halg ▸ hT2⟩
lemma gb (hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))) {z : ℂ} (hz : z.re < 0) :
    z * nicolasM z = nicolasT z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  let μ : Measure ℝ := volume.restrict (Set.Ioi (3 : ℝ))
  let F : ℝ × ℝ -> ℂ := fun p => if p.1 < p.2 then z * (p.1 : ℂ) ^ (z - 1) * (nicolasK p.2 : ℂ) else 0
  have ed' : Measurable F := by
    have di : Measurable nicolasK := au
    have nd : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd |>.measurableSet
    have hg : Measurable (fun p : ℝ × ℝ => z * (p.1 : ℂ) ^ (z - 1) * (nicolasK p.2 : ℂ)) :=
      (measurable_const.mul ((aa _).comp measurable_fst)).mul
        ((Complex.continuous_ofReal.measurable.comp di).comp measurable_snd)
    exact hg.piecewise nd measurable_const
  have ed : AEStronglyMeasurable F (μ.prod μ) := ed'.aestronglyMeasurable
  have nz : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff ed]
    have bp (x : ℝ) (hx : 3 < x) :
        ∫ t, ‖F (x, t)‖ ∂μ ≤ ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
      have hx0 : 0 < x := by linarith
      have dx : Integrable (fun t => ‖z‖ * x ^ (z.re - 1) * |nicolasK t|) μ :=
        hk_int.norm.const_mul (‖z‖ * x ^ (z.re - 1))
      calc ∫ t, ‖F (x, t)‖ ∂μ
          ≤ ∫ t, ‖z‖ * x ^ (z.re - 1) * |nicolasK t| ∂μ := by
            refine integral_mono_ae ?_ dx ?_
            · refine dx.mono' ((ed'.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              dsimp only [F]
              split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
                  Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
                simp [Complex.sub_re]
              · simp; positivity
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              dsimp only [F]
              split_ifs
              · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
                  Complex.norm_real, Real.norm_eq_abs]
                simp [Complex.sub_re]
              · simp; positivity
        _ = ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
            rw [integral_const_mul]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have dx : Integrable (fun t => ‖z‖ * x ^ (z.re - 1) * |nicolasK t|) μ :=
        hk_int.norm.const_mul (‖z‖ * x ^ (z.re - 1))
      refine dx.mono' ((ed'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      dsimp only [F]
      split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.norm_real, Real.norm_eq_abs]
        simp [Complex.sub_re]
      · simp; positivity
    · have ki : Integrable (fun x : ℝ => ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|) μ :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul ‖z‖).mul_const _
      refine ki.mono' ?_ ?_
      · exact ed.norm.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact bp x hx
  have qd : ∫ x, (∫ t, F (x, t) ∂μ) ∂μ = z * nicolasM z := by
    rw [nicolasM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have gs : ∫ t, F (x, t) ∂μ = z * (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
      have h1 : (fun t : ℝ => F (x, t)) = (Set.Ioi x).indicator (fun t => z * (x : ℂ) ^ (z - 1) * (nicolasK t : ℂ)) := by
        ext t; simp [F, Set.indicator, Set.mem_Ioi]
      rw [h1, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp hx).le),
        integral_const_mul, bn]
      rfl
    rw [gs]; ring
  have tl : ∫ t, (∫ x, F (x, t) ∂μ) ∂μ = nicolasT z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ) := by
    have gs (t : ℝ) (ht : 3 < t) :
        ∫ x, F (x, t) ∂μ = ((t : ℂ) ^ z - (3 : ℂ) ^ z) * (nicolasK t : ℂ) := by
      have h1 : (fun x : ℝ => F (x, t)) = (Set.Iio t).indicator (fun x => z * (x : ℂ) ^ (z - 1) * (nicolasK t : ℂ)) := by
        ext x; simp [F, Set.indicator, Set.mem_Iio]
      rw [h1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi, integral_mul_const]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      have nr : ∀ x ∈ Set.uIcc (3 : ℝ) t, HasDerivAt (fun u : ℝ => (u : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
        intro x hx
        have hx0 : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have nc : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx0)
        simpa using ((hasDerivAt_id (x : ℂ)).cpow_const (c := z) nc).comp_ofReal
      have dx : IntervalIntegrable (fun x : ℝ => z * (x : ℂ) ^ (z - 1)) volume 3 t := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx => ?_)
        have hx0 : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        exact Or.inl (by simpa using hx0)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt nr dx
    have ca : ∫ t, (∫ x, F (x, t) ∂μ) ∂μ =
        ∫ t in Set.Ioi (3 : ℝ), ((t : ℂ) ^ z * (nicolasK t : ℂ) - (3 : ℂ) ^ z * (nicolasK t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [gs t ht]; ring
    rw [ca]
    have gr : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine hk_int.norm.mono' ?_ ?_
      · exact ((aa _).mul
          (Complex.continuous_ofReal.measurable.comp au)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
        have hle : t ^ z.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 hz.le
        simpa using mul_le_mul_of_nonneg_right hle (abs_nonneg (nicolasK t))
    have hq : IntegrableOn (fun t : ℝ => (3 : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) :=
      (hk_int.ofReal).const_mul ((3 : ℂ) ^ z)
    rw [integral_sub gr hq, integral_const_mul, bn]
    rfl
  rw [← qd, ← tl]
  exact MeasureTheory.integral_integral_swap nz
lemma ji : IntegrableOn nicolasK (Set.Ioi (3 : ℝ)) := by
  obtain ⟨c, hc, C, hC, hpsi⟩ := RHDirect.Stage6EffectivePNT.effective_pnt_psi
  have major : IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Set.Ioi (3 : ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(Real.log t)⁻¹) (l := 0) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) ht
      have hl : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) ht)
      have hd := ((Real.hasDerivAt_log ht0.ne').inv hl.ne').neg
      change HasDerivAt (fun y : ℝ => -(Real.log y)⁻¹) (1 / (t * Real.log t ^ 2)) t
      rw [show 1 / (t * Real.log t ^ 2) = -(-t⁻¹ / Real.log t ^ 2) by field_simp]
      exact hd
    · intro t ht
      have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 3) ht
      positivity
    · simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  refine (major.const_mul (4 * C / c ^ 2)).mono' au.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht3 : 3 < t := Set.mem_Ioi.mp ht
  have ht0 : 0 < t := by linarith
  have qq : 1 < Real.log 3 := by
    have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) this
  have xy : 1 < Real.log t := qq.trans (Real.log_lt_log (by norm_num) ht3)
  have kw : 0 < Real.log t := by linarith
  set u : ℝ := c * Real.sqrt (Real.log t)
  have hu : 0 ≤ u := by positivity
  have pq : u ^ 2 / 2 ≤ Real.exp u := by
    have ka := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ka
    norm_num at ka
    linarith
  have hu2 : u ^ 2 = c ^ 2 * Real.log t := by
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt kw.le]
  have yq : Real.exp (-u) ≤ 2 / (c ^ 2 * Real.log t) := by
    have xq : 0 < c ^ 2 * Real.log t := by positivity
    rw [le_div_iff₀ xq]
    have h1 : Real.exp (-u) * (c ^ 2 * Real.log t / 2) ≤ Real.exp (-u) * Real.exp u := by
      rw [← hu2]
      exact mul_le_mul_of_nonneg_left pq (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  have hK_nn : 0 ≤ (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2 := by positivity
  have hK_le : (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2 ≤ (2 / Real.log t) / t ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    have hsq : Real.log t ≤ (Real.log t) ^ 2 := by nlinarith
    have og : 1 / (Real.log t) ^ 2 ≤ 1 / Real.log t := one_div_le_one_div_of_le kw hsq
    have htwo : 1 / Real.log t + 1 / Real.log t = 2 / Real.log t := by ring
    linarith
  rw [Real.norm_eq_abs]
  dsimp only [nicolasK]
  rw [abs_mul, abs_of_nonneg hK_nn]
  have xm := hpsi t (by linarith)
  have abr : Real.exp (-c * Real.sqrt (Real.log t)) = Real.exp (-u) := by
    dsimp [u]; ring_nf
  rw [abr] at xm
  calc |Chebyshev.psi t - t| * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
      ≤ (C * t * (2 / (c ^ 2 * Real.log t))) * ((2 / Real.log t) / t ^ 2) := by
        refine mul_le_mul ?_ hK_le hK_nn (by positivity)
        exact xm.trans (mul_le_mul_of_nonneg_left yq (by positivity))
    _ = 4 * C / c ^ 2 * (1 / (t * (Real.log t) ^ 2)) := by
        field_simp [ht0.ne', kw.ne', hc.ne']
        ring
lemma im_ne_zero_of_zeta_zero_strip {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) : ρ.im ≠ 0 := by
  intro him
  have heq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [heq] at hρ
  exact ba (by linarith) h2 hρ
lemma as {ρ w : ℂ} (h : |w.im| < |ρ.im|) :
    (ρ + w).im ≠ 0 := by
  intro h0
  have h1 : w.im = -ρ.im := by simp [Complex.add_im] at h0; linarith
  rw [h1, abs_neg] at h
  exact lt_irrefl _ h
noncomputable def rayOmega (ρ : ℂ) : Set ℂ :=
  {w : ℂ | |w.im| < |ρ.im| /\ riemannZeta (ρ + w) ≠ 0}
noncomputable def rayEC (ρ : ℂ) (w : ℂ) : ℂ :=
  E_ext (1 - ρ - w)
lemma mm {ρ : ℂ} : IsOpen (rayOmega ρ) := by
  let S : Set ℂ := {w : ℂ | |w.im| < |ρ.im|}
  have cc : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have dp : ContinuousOn (fun w : ℂ => riemannZeta (ρ + w)) S := by
    intro w hw
    have him : (ρ + w).im ≠ 0 := as hw
    have ie : ρ + w ≠ 1 := by intro heq; apply him; rw [heq]; simp
    exact (((differentiableAt_riemannZeta ie).continuousAt).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have heq : rayOmega ρ = S ∩ (fun w : ℂ => riemannZeta (ρ + w)) ⁻¹' ({0}ᶜ) := rfl
  rw [heq]
  exact dp.isOpen_inter_preimage cc isOpen_compl_singleton
lemma ej :
    Differentiable ℂ (deriv zetaTimesSubOne) := by
  have han : AnalyticOnNhd ℂ zetaTimesSubOne Set.univ :=
    al.differentiableOn.analyticOnNhd isOpen_univ
  exact fun s => (han s trivial).deriv.differentiableAt
lemma dj {ρ : ℂ} :
    DifferentiableOn ℂ (rayEC ρ) (rayOmega ρ) := by
  intro w hw
  have him : (ρ + w).im ≠ 0 := as hw.1
  have hne0 : ρ + w ≠ 0 := by intro heq; apply him; rw [heq]; simp
  have ie : ρ + w ≠ 1 := by intro heq; apply him; rw [heq]; simp
  have hg_ne : zetaTimesSubOne (ρ + w) ≠ 0 := by
    rw [ar ie]
    exact mul_ne_zero (sub_ne_zero.mpr ie) hw.2
  have ec : (ρ + w) * zetaTimesSubOne (ρ + w) ≠ 0 := mul_ne_zero hne0 hg_ne
  have cx : ∀ u : ℂ, 1 - (1 - ρ - u) = ρ + u := fun u => by ring
  have lw : rayEC ρ = fun u : ℂ =>
      -(deriv zetaTimesSubOne (ρ + u)) / ((ρ + u) * zetaTimesSubOne (ρ + u)) - 1 / (ρ + u) -
        ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ ((1 - ρ - u) - 2) := by
    ext u
    dsimp only [rayEC, E_ext]
    rw [cx u]
  rw [lw]
  have tz : DifferentiableAt ℂ (fun u : ℂ => ρ + u) w := (differentiableAt_const ρ).add differentiableAt_id
  have hlin2 : DifferentiableAt ℂ (fun u : ℂ => 1 - ρ - u) w := (differentiableAt_const (1 - ρ)).sub differentiableAt_id
  have hd_num : DifferentiableAt ℂ (fun u : ℂ => -(deriv zetaTimesSubOne (ρ + u))) w :=
    (ej.differentiableAt.comp w tz).neg
  have hd_den : DifferentiableAt ℂ (fun u : ℂ => (ρ + u) * zetaTimesSubOne (ρ + u)) w :=
    tz.mul (al.differentiableAt.comp w tz)
  have zc : DifferentiableAt ℂ (fun u : ℂ => -(deriv zetaTimesSubOne (ρ + u)) / ((ρ + u) * zetaTimesSubOne (ρ + u))) w :=
    hd_num.div hd_den ec
  have zb : DifferentiableAt ℂ (fun u : ℂ => 1 / (ρ + u)) w :=
    (differentiableAt_const (1 : ℂ)).div tz hne0
  have za : DifferentiableAt ℂ (fun u : ℂ => ∫ t in Set.Ioc (1 : ℝ) 3,
      ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ ((1 - ρ - u) - 2)) w :=
    bl.differentiableAt.comp w hlin2
  exact ((zc.sub zb).sub za).differentiableWithinAt
lemma gd {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0)
    {e : ℝ} (he : 0 < e) : (e : ℂ) ∈ rayOmega ρ :=
  ⟨by simp [abs_pos.mpr him], hray e he⟩
noncomputable def nicolasT1 (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)
noncomputable def nicolasU (z : ℂ) : ℂ :=
  nicolasT1 z - nicolasE z
noncomputable def rayU (ρ : ℂ) (e : ℝ) : ℂ :=
  nicolasU (1 - ρ - 2) - ∫ u in (2 : ℝ)..e, rayEC ρ (u : ℂ)
noncomputable def rayT (ρ : ℂ) (e : ℝ) : ℂ :=
  nicolasT (1 - ρ - 2) - ∫ u in (2 : ℝ)..e, (rayEC ρ (u : ℂ) + rayU ρ u)
noncomputable def rayG (ρ : ℂ) (e : ℝ) : ℂ :=
  (rayT ρ e - (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)) / (1 - ρ - (e : ℂ))
lemma dd {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) :
    ContinuousOn (fun u : ℝ => rayEC ρ (u : ℂ)) (Set.Ioi 0) :=
  dj.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun _ hu => gd him hray hu)
lemma ab {E : Type*} [NormedAddCommGroup E]
    {f : ℝ -> E} (hf : ContinuousOn f (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable f volume a b := by
  refine (hf.mono ?_).intervalIntegrable
  intro x hx
  rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha h1)
  · exact Set.mem_Ioi.mpr (lt_of_lt_of_le hb h1)
lemma ga {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0)
    {e : ℝ} (he : 0 < e) :
    HasDerivAt (rayU ρ) (-rayEC ρ (e : ℂ)) e := by
  have gu := dd him hray
  have ns : ContinuousAt (fun u : ℝ => rayEC ρ (u : ℂ)) e :=
    gu.continuousAt (Ioi_mem_nhds he)
  have lv : IntervalIntegrable (fun u : ℝ => rayEC ρ (u : ℂ)) volume 2 e :=
    ab gu (by norm_num) he
  have hd := intervalIntegral.integral_hasDerivAt_right lv
    (gu.stronglyMeasurableAtFilter isOpen_Ioi e he) ns
  convert! ((hasDerivAt_const e (nicolasU (1 - ρ - 2))).sub hd) using 1
  ring
lemma fc {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) :
    ContinuousOn (rayU ρ) (Set.Ioi 0) :=
  fun _ he => (ga him hray he).continuousAt.continuousWithinAt
lemma jf {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0)
    {e : ℝ} (he : 0 < e) :
    HasDerivAt (rayT ρ) (-(rayEC ρ (e : ℂ) + rayU ρ e)) e := by
  have gu : ContinuousOn (fun u : ℝ => rayEC ρ (u : ℂ) + rayU ρ u) (Set.Ioi 0) :=
    (dd him hray).add (fc him hray)
  have ns : ContinuousAt (fun u : ℝ => rayEC ρ (u : ℂ) + rayU ρ u) e :=
    gu.continuousAt (Ioi_mem_nhds he)
  have lv : IntervalIntegrable (fun u : ℝ => rayEC ρ (u : ℂ) + rayU ρ u) volume 2 e :=
    ab gu (by norm_num) he
  have hd := intervalIntegral.integral_hasDerivAt_right lv
    (gu.stronglyMeasurableAtFilter isOpen_Ioi e he) ns
  convert! ((hasDerivAt_const e (nicolasT (1 - ρ - 2))).sub hd) using 1
  ring
lemma kq {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) :
    AnalyticOnNhd ℝ (rayT ρ) (Set.Ioi 0) := by
  intro e₀ he₀
  have he₀_pos : 0 < e₀ := Set.mem_Ioi.mp he₀
  obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.isOpen_iff.mp mm (e₀ : ℂ)
    (gd him hray he₀_pos)
  set r : ℝ := min (r₀ / 2) (e₀ / 2)
  have id : 0 < r := lt_min (half_pos hr₀_pos) (half_pos he₀_pos)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hr_lt_e₀ : r < e₀ := (min_le_right _ _).trans_lt (half_lt_self he₀_pos)
  have ey : Metric.ball (e₀ : ℂ) r ⊆ rayOmega ρ :=
    (Metric.ball_subset_ball hr_lt_r₀.le).trans hball₀
  let B : Set ℂ := Metric.ball (e₀ : ℂ) r
  have zt : DifferentiableOn ℂ (fun w => -rayEC ρ w) B :=
    (dj.mono ey).neg
  let P₁ : ℂ -> ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - (e₀ : ℂ)) * (-rayEC ρ ((e₀ : ℂ) + (u : ℂ) * (w - (e₀ : ℂ))))
  have hP₁_der (w : ℂ) (hw : w ∈ B) : HasDerivAt P₁ (-rayEC ρ w) w :=
    RHDirect.Stage5ZetaZeroFree.hasDerivAt_radial_primitive_ball zt hw
  have hP₁_diff : DifferentiableOn ℂ P₁ B := fun w hw => (hP₁_der w hw).differentiableAt.differentiableWithinAt
  have xw {x : ℝ} (hx : x ∈ Set.Ioo (e₀ - r) (e₀ + r)) : (x : ℂ) ∈ B := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have xk {e : ℝ} (he : e ∈ Set.Ioo (e₀ - r) (e₀ + r)) :
      rayU ρ e = P₁ (e : ℂ) + (rayU ρ e₀ - P₁ (e₀ : ℂ)) := by
    have sf : Set.uIcc e₀ e ⊆ Set.Ioo (e₀ - r) (e₀ + r) := by
      intro x hx
      rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [id], by linarith [he.2]⟩
      · exact ⟨by linarith [he.1], by linarith [id]⟩
    have ly : ∀ x ∈ Set.uIcc e₀ e, HasDerivAt (fun u : ℝ => rayU ρ u - P₁ (u : ℂ)) 0 x := by
      intro x hx
      have hxI := sf hx
      have rz : 0 < x := by linarith [hxI.1, hr_lt_e₀]
      have hd1 := ga him hray rz
      have hd2 := (hP₁_der (x : ℂ) (xw hxI)).comp_ofReal
      simpa [Pi.sub_def] using hd1.sub hd2
    have ls : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume e₀ e := intervalIntegrable_const
    have kl := intervalIntegral.integral_eq_sub_of_hasDerivAt ly ls
    simp only [intervalIntegral.integral_zero] at kl
    linear_combination -kl
  let aac : ℂ -> ℂ := fun w => P₁ w + (rayU ρ e₀ - P₁ (e₀ : ℂ))
  have rc : DifferentiableOn ℂ aac B := hP₁_diff.add (differentiableOn_const _)
  let H₂ : ℂ -> ℂ := fun w => -(rayEC ρ w + aac w)
  have hH₂_diff : DifferentiableOn ℂ H₂ B :=
    ((dj.mono ey).add rc).neg
  let P₂ : ℂ -> ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - (e₀ : ℂ)) * H₂ ((e₀ : ℂ) + (u : ℂ) * (w - (e₀ : ℂ)))
  have hP₂_der (w : ℂ) (hw : w ∈ B) : HasDerivAt P₂ (H₂ w) w :=
    RHDirect.Stage5ZetaZeroFree.hasDerivAt_radial_primitive_ball hH₂_diff hw
  have hP₂_diff : DifferentiableOn ℂ P₂ B := fun w hw => (hP₂_der w hw).differentiableAt.differentiableWithinAt
  have hP₂_an : AnalyticAt ℂ P₂ (e₀ : ℂ) :=
    hP₂_diff.analyticAt (Metric.ball_mem_nhds (e₀ : ℂ) id)
  have xl : rayT ρ =ᶠ[𝓝 e₀] fun e : ℝ => P₂ (e : ℂ) + (rayT ρ e₀ - P₂ (e₀ : ℂ)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : e₀ - r < e₀) (by linarith : e₀ < e₀ + r)] with e he
    have sf : Set.uIcc e₀ e ⊆ Set.Ioo (e₀ - r) (e₀ + r) := by
      intro x hx
      rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [id], by linarith [he.2]⟩
      · exact ⟨by linarith [he.1], by linarith [id]⟩
    have ly : ∀ x ∈ Set.uIcc e₀ e, HasDerivAt (fun u : ℝ => rayT ρ u - P₂ (u : ℂ)) 0 x := by
      intro x hx
      have hxI := sf hx
      have rz : 0 < x := by linarith [hxI.1, hr_lt_e₀]
      have hd1 := jf him hray rz
      have hd2 := (hP₂_der (x : ℂ) (xw hxI)).comp_ofReal
      have hU_eq : aac (x : ℂ) = rayU ρ x := (xk hxI).symm
      dsimp only [H₂] at hd2
      rw [hU_eq] at hd2
      simpa [Pi.sub_def] using hd1.sub hd2
    have ls : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume e₀ e := intervalIntegrable_const
    have kl := intervalIntegral.integral_eq_sub_of_hasDerivAt ly ls
    simp only [intervalIntegral.integral_zero] at kl
    linear_combination -kl
  have han_rhs : AnalyticAt ℝ (fun e : ℝ => P₂ (e : ℂ) + (rayT ρ e₀ - P₂ (e₀ : ℂ))) e₀ :=
    ((hP₂_an.restrictScalars).comp (Complex.ofRealCLM.analyticAt e₀)).add analyticAt_const
  exact han_rhs.congr xl.symm
lemma analyticOnNhd_rayG {ρ : ℂ} (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) :
    AnalyticOnNhd ℝ (rayG ρ) (Set.Ioi 0) := by
  intro e₀ he₀
  have hT_an : AnalyticAt ℝ (rayT ρ) e₀ := kq him hray e₀ he₀
  have h3_eq : (fun e : ℝ => (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)) =
      fun e : ℝ => Complex.exp (Complex.log (3 : ℂ) * (1 - ρ - (e : ℂ))) * (nicolasJ 3 : ℂ) := by
    ext e
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have wj : Differentiable ℂ (fun w : ℂ => Complex.exp (Complex.log (3 : ℂ) * (1 - ρ - w)) * (nicolasJ 3 : ℂ)) := by
    have kh : Differentiable ℂ (fun w : ℂ => Complex.log (3 : ℂ) * (1 - ρ - w)) :=
      (differentiable_const _).mul ((differentiable_const _).sub differentiable_id)
    exact (Complex.differentiable_exp.comp kh).mul (differentiable_const _)
  have h3_an_C : AnalyticAt ℂ (fun w : ℂ => Complex.exp (Complex.log (3 : ℂ) * (1 - ρ - w)) * (nicolasJ 3 : ℂ)) (e₀ : ℂ) :=
    (wj.differentiableOn (s := Set.univ)).analyticAt Filter.univ_mem
  have h3_an : AnalyticAt ℝ (fun e : ℝ => (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)) e₀ := by
    rw [h3_eq]
    exact (h3_an_C.restrictScalars).comp (Complex.ofRealCLM.analyticAt e₀)
  have ec : ∀ w : ℂ, |w.im| < |ρ.im| -> 1 - ρ - w ≠ 0 := by
    intro w hw h0
    have yj : (1 - ρ - w).im = 0 := by rw [h0]; simp
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at yj
    have : w.im = -ρ.im := by linarith
    rw [this, abs_neg] at hw
    exact lt_irrefl _ hw
  let S : Set ℂ := {w : ℂ | |w.im| < |ρ.im|}
  have cc : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have he₀_S : (e₀ : ℂ) ∈ S := by simp [S, abs_pos.mpr him]
  have vm : DifferentiableOn ℂ (fun w : ℂ => (1 - ρ - w)⁻¹) S := by
    intro w hw
    exact (((differentiableAt_const (1 - ρ)).sub differentiableAt_id).inv (ec w hw)).differentiableWithinAt
  have vn : AnalyticAt ℂ (fun w : ℂ => (1 - ρ - w)⁻¹) (e₀ : ℂ) :=
    vm.analyticAt (cc.mem_nhds he₀_S)
  have abf : AnalyticAt ℝ (fun e : ℝ => (1 - ρ - (e : ℂ))⁻¹) e₀ :=
    (vn.restrictScalars).comp (Complex.ofRealCLM.analyticAt e₀)
  have hG_eq : rayG ρ = fun e : ℝ =>
      (rayT ρ e - (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)) * (1 - ρ - (e : ℂ))⁻¹ := by
    ext e; simp [rayG, div_eq_mul_inv]
  rw [hG_eq]
  exact (hT_an.sub h3_an).mul abf
lemma lk {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0)
    {e : ℝ} (he : 1 < e) :
    rayT ρ e = nicolasT (1 - ρ - (e : ℂ)) := by
  have tx {x : ℝ} (hx : 1 < x) : (1 - ρ - (x : ℂ)).re < 0 := by
    simp [Complex.sub_re]; linarith
  have qk {x : ℝ} (hx : 1 < x) : rayU ρ x = nicolasU (1 - ρ - (x : ℂ)) := by
    have cx : Set.uIcc (2 : ℝ) x ⊆ Set.Ioi (1 : ℝ) := by
      intro u hu
      rcases Set.mem_uIcc.mp hu with ⟨h_lo, _⟩ | ⟨h_lo, _⟩
      · exact Set.mem_Ioi.mpr (by linarith)
      · exact Set.mem_Ioi.mpr (lt_of_lt_of_le hx h_lo)
    have nr : ∀ u ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun y : ℝ => rayU ρ y - nicolasU (1 - ρ - (y : ℂ))) 0 u := by
      intro u hu
      have hu1 : 1 < u := Set.mem_Ioi.mp (cx hu)
      have ce : (1 - ρ - (u : ℂ)).re < 0 := tx hu1
      have ug := ga him hray (show (0 : ℝ) < u by linarith)
      obtain ⟨_, hT2⟩ := aj ce
      have hE_der := (cz ce).differentiableAt.hasDerivAt
      have zn : HasDerivAt nicolasU (nicolasE (1 - ρ - (u : ℂ))) (1 - ρ - (u : ℂ)) := by
        convert! (hT2.sub hE_der) using 1
        ring
      have kh : HasDerivAt (fun y : ℝ => 1 - ρ - (y : ℂ)) (-1 : ℂ) u := by
        simpa [Pi.sub_def] using (hasDerivAt_const u (1 - ρ)).sub (Complex.ofRealCLM.hasDerivAt (x := u))
      have acd : HasDerivAt (fun y : ℝ => nicolasU (1 - ρ - (y : ℂ))) (-nicolasE (1 - ρ - (u : ℂ))) u := by
        simpa [Function.comp_def] using zn.comp u kh
      have hE_eq : rayEC ρ (u : ℂ) = nicolasE (1 - ρ - (u : ℂ)) :=
        (ct ce).symm
      rw [hE_eq] at ug
      simpa [Pi.sub_def] using ug.sub acd
    have kl := intervalIntegral.integral_eq_sub_of_hasDerivAt nr intervalIntegrable_const
    have h2 : rayU ρ 2 = nicolasU (1 - ρ - ((2 : ℝ) : ℂ)) := by norm_num [rayU]
    rw [intervalIntegral.integral_zero, h2, sub_self, sub_zero] at kl
    exact sub_eq_zero.mp kl.symm
  have cx : Set.uIcc (2 : ℝ) e ⊆ Set.Ioi (1 : ℝ) := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h_lo, _⟩ | ⟨h_lo, _⟩
    · exact Set.mem_Ioi.mpr (by linarith)
    · exact Set.mem_Ioi.mpr (lt_of_lt_of_le he h_lo)
  have nr : ∀ u ∈ Set.uIcc (2 : ℝ) e,
      HasDerivAt (fun y : ℝ => rayT ρ y - nicolasT (1 - ρ - (y : ℂ))) 0 u := by
    intro u hu
    have hu1 : 1 < u := Set.mem_Ioi.mp (cx hu)
    have ce : (1 - ρ - (u : ℂ)).re < 0 := tx hu1
    have uh := jf him hray (show (0 : ℝ) < u by linarith)
    obtain ⟨hT1, _⟩ := aj ce
    have kh : HasDerivAt (fun y : ℝ => 1 - ρ - (y : ℂ)) (-1 : ℂ) u := by
      simpa [Pi.sub_def] using (hasDerivAt_const u (1 - ρ)).sub (Complex.ofRealCLM.hasDerivAt (x := u))
    have ace : HasDerivAt (fun y : ℝ => nicolasT (1 - ρ - (y : ℂ))) (-nicolasT1 (1 - ρ - (u : ℂ))) u := by
      simpa [nicolasT1, Function.comp_def] using hT1.comp u kh
    have aaj : rayEC ρ (u : ℂ) + rayU ρ u = nicolasT1 (1 - ρ - (u : ℂ)) := by
      dsimp only [rayEC]
      rw [ct ce |>.symm, qk hu1]
      dsimp [nicolasU]
      ring
    rw [aaj] at uh
    simpa [Pi.sub_def] using uh.sub ace
  have kl := intervalIntegral.integral_eq_sub_of_hasDerivAt nr intervalIntegrable_const
  have h2 : rayT ρ 2 = nicolasT (1 - ρ - ((2 : ℝ) : ℂ)) := by norm_num [rayT]
  rw [intervalIntegral.integral_zero, h2, sub_self, sub_zero] at kl
  exact sub_eq_zero.mp kl.symm
lemma rayG_eq_nicolasM {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0)
    {e : ℝ} (he : 1 < e) :
    rayG ρ e = nicolasM (1 - ρ - (e : ℂ)) := by
  have ce : (1 - ρ - (e : ℂ)).re < 0 := by simp [Complex.sub_re]; linarith
  have wn : 1 - ρ - (e : ℂ) ≠ 0 := by intro h0; rw [h0] at ce; simp at ce
  have hfub := gb ji ce
  dsimp only [rayG]
  rw [lk h1 him hray he, ← hfub, mul_div_cancel_left₀ _ wn]
lemma gw {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    (h1 : 1 / 2 < ρ.re) (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) :
    ∃ (m : ℕ) (e₁ M : ℝ), 0 < m /\ 0 < e₁ /\ e₁ < 1 / 2 /\ 0 ≤ M /\
      ∀ u : ℝ, 0 < u -> u ≤ e₁ ->
        ‖rayEC ρ (u : ℂ) + ((m : ℂ) / ρ) * ((u⁻¹ : ℝ) : ℂ)‖ ≤ M := by
  let S : Set ℂ := {w : ℂ | |w.im| < |ρ.im|}
  have cc : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change |(a • x + b • y).im| < |ρ.im|
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc |a * x.im + b * y.im|
        ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * |ρ.im| + b * |ρ.im| := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1
            change |y.im| < |ρ.im| at hy
            linarith
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
              (mul_le_mul_of_nonneg_left hy.le hb)
      _ = |ρ.im| := by rw [← add_mul, hab, one_mul]
  let f : ℂ -> ℂ := fun w => riemannZeta (ρ + w)
  have abp : DifferentiableOn ℂ f S := by
    intro w hw
    have yj : (ρ + w).im ≠ 0 := as hw
    have ie : ρ + w ≠ 1 := by intro heq; apply yj; rw [heq]; simp
    exact ((differentiableAt_riemannZeta ie).comp w (differentiableAt_id.const_add ρ)).differentiableWithinAt
  have uf : AnalyticOnNhd ℂ f S := abp.analyticOnNhd cc
  have h0S : (0 : ℂ) ∈ S := by simp [S, abs_pos.mpr him]
  have h1S : (1 : ℂ) ∈ S := by simp [S, abs_pos.mpr him]
  have hf0 : f 0 = 0 := by simpa [f] using hρ
  have hf1 : f 1 ≠ 0 := by simpa [f] using hray 1 zero_lt_one
  have hord1 : analyticOrderAt f 1 ≠ ⊤ := by
    rw [(uf 1 h1S).analyticOrderAt_eq_zero.mpr hf1]
    exact ENat.zero_ne_top
  have or : analyticOrderAt f 0 ≠ ⊤ :=
    uf.analyticOrderAt_ne_top_of_isPreconnected hS_conv.isPreconnected h1S h0S hord1
  have sp : analyticOrderAt f 0 ≠ 0 :=
    (uf 0 h0S).analyticOrderAt_ne_zero.mpr hf0
  set m : ℕ := analyticOrderNatAt f 0
  have pk : 0 < m := by
    by_contra hm0
    have hm_eq : analyticOrderNatAt f 0 = 0 := by omega
    apply sp
    rw [← Nat.cast_analyticOrderNatAt or, hm_eq, Nat.cast_zero]
  obtain ⟨g, hg_an, hg0, hfeq⟩ := (uf 0 h0S).analyticOrderAt_ne_top.mp or
  have hfeq' : f =ᶠ[𝓝 0] fun w : ℂ => w ^ m * g w := by
    filter_upwards [hfeq] with w hw
    simpa [sub_zero, smul_eq_mul] using hw
  have yo : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ g w := hg_an.eventually_analyticAt
  have yn : ∀ᶠ w in 𝓝 (0 : ℂ), g w ≠ 0 := hg_an.continuousAt.eventually_ne hg0
  have vv : ∀ᶠ w in 𝓝 (0 : ℂ), deriv f w = deriv riemannZeta (ρ + w) := by
    filter_upwards [cc.mem_nhds h0S] with w hw
    have yj : (ρ + w).im ≠ 0 := as hw
    have ie : ρ + w ≠ 1 := by intro heq; apply yj; rw [heq]; simp
    have hd : HasDerivAt f (deriv riemannZeta (ρ + w)) w := by
      simpa [f, Function.comp_def] using
        (differentiableAt_riemannZeta ie).hasDerivAt.comp w ((hasDerivAt_id w).const_add ρ)
    exact hd.deriv
  obtain ⟨δ, hδ_pos, rb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hfeq'.and (yo.and (yn.and (vv.and (cc.mem_nhds h0S)))))
  set e₁ : ℝ := min (δ / 2) (1 / 4)
  have he₁_pos : 0 < e₁ := lt_min (half_pos hδ_pos) (by norm_num)
  have he₁_half : e₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have he₁_lt_δ : e₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hρ_ne0 : ρ ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
  let reg (w : ℂ) : ℂ :=
    (m : ℂ) / (ρ * (ρ + w)) - deriv g w / ((ρ + w) * g w) + 1 / (1 - ρ - w) -
      ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ ((1 - ρ - w) - 2)
  have lr : ContinuousOn (fun u : ℝ => reg (u : ℂ)) (Set.Icc 0 e₁) := by
    intro u hu
    have mo : (u : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2.trans_lt he₁_lt_δ
    obtain ⟨_, hg_u, hgu_ne, _, huS⟩ := rb (u : ℂ) mo
    have himu : (ρ + (u : ℂ)).im ≠ 0 := as huS
    have hρu_ne0 : ρ + (u : ℂ) ≠ 0 := by intro heq; apply himu; rw [heq]; simp
    have h1ρu_ne0 : 1 - ρ - (u : ℂ) ≠ 0 := by
      intro heq
      have qx : (1 - ρ - (u : ℂ)).im = 0 := by rw [heq]; simp
      simp [Complex.sub_im] at qx
      exact him qx
    have hc1 : ContinuousAt (fun x : ℝ => (m : ℂ) / (ρ * (ρ + (x : ℂ)))) u :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add Complex.continuous_ofReal.continuousAt))
        (mul_ne_zero hρ_ne0 hρu_ne0)
    have hc2 : ContinuousAt (fun x : ℝ => deriv g (x : ℂ) / ((ρ + (x : ℂ)) * g (x : ℂ))) u :=
      (hg_u.deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt).div
        ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).mul
          (hg_u.continuousAt.comp Complex.continuous_ofReal.continuousAt))
        (mul_ne_zero hρu_ne0 hgu_ne)
    have hc3 : ContinuousAt (fun x : ℝ => 1 / (1 - ρ - (x : ℂ))) u :=
      continuousAt_const.div (continuousAt_const.sub Complex.continuous_ofReal.continuousAt) h1ρu_ne0
    have hc4 : ContinuousAt (fun x : ℝ => ∫ t in Set.Ioc (1 : ℝ) 3,
        ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ ((1 - ρ - (x : ℂ)) - 2)) u :=
      (bl.continuous.comp (continuous_const.sub Complex.continuous_ofReal)).continuousAt
    exact (((hc1.sub hc2).add hc3).sub hc4).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn lr
  set M : ℝ := max M₀ 0
  refine ⟨m, e₁, M, pk, he₁_pos, he₁_half, le_max_right _ _, fun u hu_pos hu_le => ?_⟩
  have mo : (u : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
    exact hu_le.trans_lt he₁_lt_δ
  obtain ⟨hfu_eq, hg_u, hgu_ne, hf_der_u, huS⟩ := rb (u : ℂ) mo
  have abx : deriv f (u : ℂ) = deriv (fun w : ℂ => w ^ m * g w) (u : ℂ) := by
    have hev_u : f =ᶠ[𝓝 (u : ℂ)] fun w : ℂ => w ^ m * g w :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds mo) (fun z hz => (rb z hz).1)
    exact hev_u.deriv_eq
  have himu : (ρ + (u : ℂ)).im ≠ 0 := as huS
  have hρu_ne0 : ρ + (u : ℂ) ≠ 0 := by intro heq; apply himu; rw [heq]; simp
  have hz0 : 1 - ρ - (u : ℂ) ≠ 0 := by
    intro heq
    have qx : (1 - ρ - (u : ℂ)).im = 0 := by rw [heq]; simp
    simp [Complex.sub_im] at qx
    exact him qx
  have hz1 : 1 - ρ - (u : ℂ) ≠ 1 := by
    intro heq
    apply hρu_ne0
    linear_combination -heq
  have lp : 1 - (1 - ρ - (u : ℂ)) = ρ + (u : ℂ) := by ring
  have hζ_ne : riemannZeta (1 - (1 - ρ - (u : ℂ))) ≠ 0 := by
    rw [lp]
    exact hray u hu_pos
  have tq := bs hz0 hz1 hζ_ne
  change rayEC ρ (u : ℂ) = _ at tq
  rw [lp] at tq
  have acb : deriv (fun w : ℂ => w ^ m * g w) (u : ℂ) =
      (m : ℂ) * (u : ℂ) ^ (m - 1) * g (u : ℂ) + (u : ℂ) ^ m * deriv g (u : ℂ) := by
    have hd1 : HasDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * (u : ℂ) ^ (m - 1)) (u : ℂ) := by
      simpa using hasDerivAt_pow m (u : ℂ)
    exact (hd1.mul hg_u.differentiableAt.hasDerivAt).deriv
  have hζ_der_eq : deriv riemannZeta (ρ + (u : ℂ)) =
      (m : ℂ) * (u : ℂ) ^ (m - 1) * g (u : ℂ) + (u : ℂ) ^ m * deriv g (u : ℂ) := by
    rw [← hf_der_u, abx, acb]
  have hζ_val_eq : riemannZeta (ρ + (u : ℂ)) = (u : ℂ) ^ m * g (u : ℂ) := hfu_eq
  have wt : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
  have xn : (u : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ wt
  have sn : (u : ℂ) ^ m = (u : ℂ) * (u : ℂ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have halg_eq : rayEC ρ (u : ℂ) + ((m : ℂ) / ρ) * ((u⁻¹ : ℝ) : ℂ) = reg (u : ℂ) := by
    rw [tq, hζ_der_eq, hζ_val_eq, sn, Complex.ofReal_inv]
    dsimp only [reg]
    field_simp [wt, xn, hgu_ne, hρ_ne0, hρu_ne0, hz0]
    ring
  rw [halg_eq]
  exact (hM₀ u ⟨hu_pos.le, hu_le⟩).trans (le_max_left _ _)
lemma tendsto_norm_rayG_atTop {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    (h1 : 1 / 2 < ρ.re) (him : ρ.im ≠ 0)
    (hray : ∀ v : ℝ, 0 < v -> riemannZeta (ρ + (v : ℂ)) ≠ 0) :
    Tendsto (fun e : ℝ => ‖rayG ρ e‖) (𝓝[>] 0) atTop := by
  obtain ⟨m, e₁, M_A, pk, he₁_pos, he₁_half, hMA_nn, hMA⟩ :=
    gw hρ h1 him hray
  have hρ_ne0 : ρ ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
  let c_m : ℂ := (m : ℂ) / ρ
  have hcm_ne0 : c_m ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr pk.ne') hρ_ne0
  have acj : 0 < ‖c_m‖ := norm_pos_iff.mpr hcm_ne0
  let A : ℝ -> ℂ := fun u => rayEC ρ (u : ℂ) + c_m * ((u⁻¹ : ℝ) : ℂ)
  have js := dd him hray
  have pa : ContinuousOn (fun u : ℝ => ((u⁻¹ : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.inv₀ fun x hx => (Set.mem_Ioi.mp hx).ne')
  have aci : ContinuousOn A (Set.Ioi 0) :=
    js.add (continuousOn_const.mul pa)
  have qv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      ∫ x in a..b, ((x⁻¹ : ℝ) : ℂ) = ((Real.log b - Real.log a : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have nr : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log x⁻¹ x := by
      intro x hx
      have hx0 : 0 < x := by
        rcases Set.mem_uIcc.mp hx with ⟨h_lo, _⟩ | ⟨h_lo, _⟩ <;> linarith
      exact Real.hasDerivAt_log hx0.ne'
    have lv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
      refine ab ?_ ha hb
      exact continuousOn_id.inv₀ fun x hx => (Set.mem_Ioi.mp hx).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt nr lv
  have jq {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ e₁) :
      ∫ x in u..e₁, rayEC ρ (x : ℂ) =
        c_m * (Real.log u : ℂ) - c_m * (Real.log e₁ : ℂ) + ∫ x in u..e₁, A x := by
    have lw : (fun x : ℝ => rayEC ρ (x : ℂ)) = fun x : ℝ => A x - c_m * ((x⁻¹ : ℝ) : ℂ) := by
      ext x; dsimp [A]; ring
    rw [lw, intervalIntegral.integral_sub
      (ab aci hu_pos he₁_pos)
      ((ab pa hu_pos he₁_pos).const_mul c_m),
      intervalIntegral.integral_const_mul, qv hu_pos he₁_pos, Complex.ofReal_sub]
    ring
  have ky {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ e₁) :
      ‖∫ x in u..e₁, A x‖ ≤ M_A * e₁ := by
    have hb1 : ‖∫ x in u..e₁, A x‖ ≤ M_A * |e₁ - u| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hu_le] at hx
      exact hMA x (lt_of_lt_of_le hu_pos hx.1.le) hx.2
    have habs : |e₁ - u| ≤ e₁ := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact hb1.trans (mul_le_mul_of_nonneg_left habs hMA_nn)
  let C_U : ℝ := ‖rayU ρ e₁‖ + ‖c_m‖ * |Real.log e₁| + M_A * e₁
  have hCU_nn : 0 ≤ C_U := by dsimp [C_U]; positivity
  have ql {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ e₁) :
      ‖rayU ρ u‖ ≤ C_U + ‖c_m‖ * (-Real.log u) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ab js (by norm_num : (0 : ℝ) < 2) hu_pos)
      (ab js hu_pos he₁_pos)
    have dr : rayU ρ u = rayU ρ e₁ + ∫ x in u..e₁, rayEC ρ (x : ℂ) := by
      dsimp only [rayU]
      rw [← hadj]
      ring
    rw [dr, jq hu_pos hu_le]
    have jo : Real.log u < 0 := Real.log_neg hu_pos (by linarith)
    have hn1 : ‖c_m * (Real.log u : ℂ)‖ = ‖c_m‖ * (-Real.log u) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg jo]
    have hn2 : ‖c_m * (Real.log e₁ : ℂ)‖ = ‖c_m‖ * |Real.log e₁| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htri1 := norm_add_le (rayU ρ e₁) (c_m * (Real.log u : ℂ) - c_m * (Real.log e₁ : ℂ) + ∫ x in u..e₁, A x)
    have htri2 := norm_add_le (c_m * (Real.log u : ℂ) - c_m * (Real.log e₁ : ℂ)) (∫ x in u..e₁, A x)
    have wu := norm_sub_le (c_m * (Real.log u : ℂ)) (c_m * (Real.log e₁ : ℂ))
    rw [hn1, hn2] at wu
    dsimp only [C_U]
    linarith [ky hu_pos hu_le]
  let ru : ℝ -> ℝ := fun x => C_U * x + ‖c_m‖ * (x - x * Real.log x)
  have mn {e : ℝ} (he_pos : 0 < e) (he_le : e ≤ e₁) :
      ‖∫ u in e..e₁, rayU ρ u‖ ≤ ru e₁ := by
    let aab : ℝ -> ℝ := fun u => C_U + ‖c_m‖ * (-Real.log u)
    have oz : ContinuousOn aab (Set.Ioi 0) :=
      continuousOn_const.add (continuousOn_const.mul
        ((Real.continuousOn_log.mono fun x hx => (Set.mem_Ioi.mp hx).ne').neg))
    have hle1 : ‖∫ u in e..e₁, rayU ρ u‖ ≤ ∫ u in e..e₁, aab u := by
      refine intervalIntegral.norm_integral_le_of_norm_le he_le ?_
        (ab oz he_pos he₁_pos)
      exact Filter.Eventually.of_forall fun u hu => ql (lt_trans he_pos hu.1) hu.2
    have hder_P : ∀ x ∈ Set.uIcc e e₁, HasDerivAt ru (aab x) x := by
      intro x hx
      rw [Set.uIcc_of_le he_le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le he_pos hx.1
      have hd1 : HasDerivAt (fun y : ℝ => C_U * y) C_U x := by
        simpa using (hasDerivAt_id x).const_mul C_U
      have hd_mul : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
      have hd_sub : HasDerivAt (fun y : ℝ => y - y * Real.log y) (-Real.log x) x := by
        refine ((hasDerivAt_id x).sub hd_mul).congr_deriv ?_
        rw [mul_inv_cancel₀ hx0.ne']
        ring
      exact hd1.add (hd_sub.const_mul ‖c_m‖)
    have kl := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_P
      (ab oz he_pos he₁_pos)
    have hPe_nn : 0 ≤ ru e := by
      have jo : Real.log e < 0 := Real.log_neg he_pos (by linarith)
      have hprod_neg : e * Real.log e < 0 := mul_neg_of_pos_of_neg he_pos jo
      have hterm_pos : 0 < e - e * Real.log e := by linarith
      dsimp only [ru]
      positivity
    linarith [hle1, kl]
  let K_T : ℝ := ‖rayT ρ e₁‖ + ‖c_m‖ * |Real.log e₁| + M_A * e₁ + ru e₁
  have qm {e : ℝ} (he_pos : 0 < e) (he_le : e ≤ e₁) :
      ‖c_m‖ * (-Real.log e) - K_T ≤ ‖rayT ρ e‖ := by
    have oy : ContinuousOn (fun u : ℝ => rayEC ρ (u : ℂ) + rayU ρ u) (Set.Ioi 0) :=
      js.add (fc him hray)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ab oy (by norm_num : (0 : ℝ) < 2) he_pos)
      (ab oy he_pos he₁_pos)
    have dr : rayT ρ e = rayT ρ e₁ +
        (∫ u in e..e₁, rayEC ρ (u : ℂ)) + (∫ u in e..e₁, rayU ρ u) := by
      have zl := intervalIntegral.integral_add
        (ab js he_pos he₁_pos)
        (ab (fc him hray) he_pos he₁_pos)
      dsimp only [rayT]
      rw [← hadj, zl]
      ring
    have yw : rayT ρ e - c_m * (Real.log e : ℂ) =
        rayT ρ e₁ - c_m * (Real.log e₁ : ℂ) + (∫ u in e..e₁, A u) + (∫ u in e..e₁, rayU ρ u) := by
      rw [dr, jq he_pos he_le]
      ring
    have hn_le : ‖rayT ρ e - c_m * (Real.log e : ℂ)‖ ≤ K_T := by
      rw [yw]
      have hn2 : ‖c_m * (Real.log e₁ : ℂ)‖ = ‖c_m‖ * |Real.log e₁| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htri1 := norm_add_le (rayT ρ e₁ - c_m * (Real.log e₁ : ℂ) + ∫ u in e..e₁, A u) (∫ u in e..e₁, rayU ρ u)
      have htri2 := norm_add_le (rayT ρ e₁ - c_m * (Real.log e₁ : ℂ)) (∫ u in e..e₁, A u)
      have wu := norm_sub_le (rayT ρ e₁) (c_m * (Real.log e₁ : ℂ))
      rw [hn2] at wu
      dsimp only [K_T]
      linarith [ky he_pos he_le, mn he_pos he_le]
    have jo : Real.log e < 0 := Real.log_neg he_pos (by linarith)
    have hn_main : ‖c_m * (Real.log e : ℂ)‖ = ‖c_m‖ * (-Real.log e) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg jo]
    have hrev : ‖c_m * (Real.log e : ℂ)‖ ≤ ‖rayT ρ e‖ + ‖rayT ρ e - c_m * (Real.log e : ℂ)‖ := by
      calc ‖c_m * (Real.log e : ℂ)‖
          = ‖rayT ρ e - (rayT ρ e - c_m * (Real.log e : ℂ))‖ := by ring_nf
        _ ≤ ‖rayT ρ e‖ + ‖rayT ρ e - c_m * (Real.log e : ℂ)‖ := norm_sub_le _ _
    linarith
  let ob : ℝ := ‖1 - ρ‖ + 1
  have hD_pos : 0 < ob := by dsimp [ob]; positivity
  let C_J : ℝ := 3 * |nicolasJ 3|
  let wk : ℝ -> ℝ := fun e => (‖c_m‖ * (-Real.log e) - K_T - C_J) / ob
  have us : Tendsto (fun e : ℝ => -Real.log e) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ur : Tendsto (fun e : ℝ => ‖c_m‖ * (-Real.log e)) (𝓝[>] 0) atTop :=
    us.const_mul_atTop acj
  have om : Tendsto (fun e : ℝ => ‖c_m‖ * (-Real.log e) - K_T - C_J) (𝓝[>] 0) atTop := by
    have h1' : (fun e : ℝ => ‖c_m‖ * (-Real.log e) - K_T - C_J) =
        fun e : ℝ => ‖c_m‖ * (-Real.log e) + (-K_T - C_J) := by ext e; ring
    rw [h1']
    exact Filter.tendsto_atTop_add_const_right _ _ ur
  have qg : Tendsto wk (𝓝[>] 0) atTop :=
    om.atTop_div_const hD_pos
  refine Filter.tendsto_atTop_mono' _ ?_ qg
  have abt : Set.Ioc (0 : ℝ) e₁ ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT he₁_pos
  have abs : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 ≤ ‖c_m‖ * (-Real.log e) - K_T - C_J :=
    om.eventually_ge_atTop 0
  filter_upwards [abt, abs] with e ⟨he_pos, he_le⟩ hnum_nn
  have ec : 1 - ρ - (e : ℂ) ≠ 0 := by
    intro h0
    have qx : (1 - ρ - (e : ℂ)).im = 0 := by rw [h0]; simp
    simp [Complex.sub_im] at qx
    exact him qx
  have cu : 0 < ‖1 - ρ - (e : ℂ)‖ := norm_pos_iff.mpr ec
  have aby : ‖1 - ρ - (e : ℂ)‖ ≤ ob := by
    dsimp only [ob]
    calc ‖1 - ρ - (e : ℂ)‖ ≤ ‖1 - ρ‖ + ‖(e : ℂ)‖ := norm_sub_le _ _
      _ = ‖1 - ρ‖ + e := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he_pos]
      _ ≤ ‖1 - ρ‖ + 1 := by linarith
  have zz : ‖(3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)‖ ≤ C_J := by
    rw [norm_mul, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3),
      Complex.norm_real, Real.norm_eq_abs]
    have hre : (1 - ρ - (e : ℂ)).re ≤ 1 := by simp [Complex.sub_re]; linarith
    have hrpow : (3 : ℝ) ^ (1 - ρ - (e : ℂ)).re ≤ 3 := by
      calc (3 : ℝ) ^ (1 - ρ - (e : ℂ)).re ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hre
        _ = 3 := Real.rpow_one 3
    dsimp only [C_J]
    exact mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)
  have aau : ‖c_m‖ * (-Real.log e) - K_T - C_J ≤
      ‖rayT ρ e - (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)‖ := by
    have hrev : ‖rayT ρ e‖ ≤ ‖rayT ρ e - (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)‖ +
        ‖(3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)‖ := by
      calc ‖rayT ρ e‖
          = ‖(rayT ρ e - (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)) +
              (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith [qm he_pos he_le, zz, hrev]
  change (‖c_m‖ * (-Real.log e) - K_T - C_J) / ob ≤ ‖rayG ρ e‖
  calc (‖c_m‖ * (-Real.log e) - K_T - C_J) / ob
      ≤ (‖c_m‖ * (-Real.log e) - K_T - C_J) / ‖1 - ρ - (e : ℂ)‖ :=
        div_le_div_of_nonneg_left hnum_nn cu aby
    _ ≤ ‖rayT ρ e - (3 : ℂ) ^ (1 - ρ - (e : ℂ)) * (nicolasJ 3 : ℂ)‖ / ‖1 - ρ - (e : ℂ)‖ :=
        div_le_div_of_nonneg_right aau cu.le
    _ = ‖rayG ρ e‖ := by rw [rayG, norm_div]
end LagariasLandauH1
theorem bj : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro ρ hρ h1 h2 hray
  have him : ρ.im ≠ 0 := LagariasLandauH1.im_ne_zero_of_zeta_zero_strip hρ h1 h2
  refine ⟨LagariasLandauH1.rayG ρ,
    LagariasLandauH1.analyticOnNhd_rayG him hray,
    fun e he => LagariasLandauH1.rayG_eq_nicolasM h1 him hray he,
    LagariasLandauH1.tendsto_norm_rayG_atTop hρ h1 him hray⟩
end OMACombCase2
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1.main OMACombCase1.bk OMACombCase2.bj
