import OMAStatements.S_mo_509427
import Mathlib

namespace OMA.Aux189

open Set OMA.S_mo_509427

/-- smooth path in U: smooth on all of ℝ, maps [0,1] into U -/
def SPath (U : Set ℂ) (γ : ℝ → ℂ) : Prop := (∀ k : ℕ, ContDiff ℝ k γ) ∧ MapsTo γ (Icc 0 1) U

theorem ci_ftc {U : Set ℂ} (hU : IsOpen U) {G h : ℂ → ℂ} (hG : ∀ z ∈ U, HasDerivAt G (h z) z)
    (hh : ContinuousOn h U) {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) :
    contourIntegral h γ = G (γ 1) - G (γ 0) := by
  unfold contourIntegral
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  have hGc : ContinuousOn G U := fun z hz => (hG z hz).continuousAt.continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => G (γ t))
    zero_le_one ?_ ?_ ?_
  · exact hGc.comp hγc hγU
  · intro t ht
    have hnhds : Icc (0:ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hd : DifferentiableAt ℝ γ t :=
      (hγ.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt hnhds
    rw [derivWithin_of_mem_nhds hnhds]
    exact (hG (γ t) (hγU (Ioo_subset_Icc_self ht))).comp t hd.hasDerivAt
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hh.comp hγc hγU).mul (hγ.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl)

lemma SPath.diff {U : Set ℂ} {γ : ℝ → ℂ} (h : SPath U γ) : Differentiable ℝ γ :=
  (h.1 1).differentiable (by norm_num)

lemma SPath.cont_deriv {U : Set ℂ} {γ : ℝ → ℂ} (h : SPath U γ) : Continuous (deriv γ) :=
  (h.1 1).continuous_deriv (by norm_num)

lemma ci_eq_deriv {h : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : Differentiable ℝ γ) :
    contourIntegral h γ = ∫ t in (0:ℝ)..1, h (γ t) * deriv γ t := by
  unfold contourIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only
  rw [(hγ t).derivWithin (uniqueDiffOn_Icc_zero_one t ht)]


lemma phi_diff : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)

lemma phi_deriv_left {x : ℝ} (hx : x ≤ 0) : deriv Real.smoothTransition x = 0 := by
  rw [← (phi_diff x).derivWithin (uniqueDiffOn_Iic 0 x hx)]
  have : derivWithin Real.smoothTransition (Iic 0) x = derivWithin (fun _ => (0:ℝ)) (Iic 0) x :=
    derivWithin_congr (fun y hy => Real.smoothTransition.zero_of_nonpos hy)
      (Real.smoothTransition.zero_of_nonpos hx)
  rw [this]; simp

lemma phi_deriv_right {x : ℝ} (hx : 1 ≤ x) : deriv Real.smoothTransition x = 0 := by
  rw [← (phi_diff x).derivWithin (uniqueDiffOn_Ici 1 x hx)]
  have : derivWithin Real.smoothTransition (Ici 1) x = derivWithin (fun _ => (1:ℝ)) (Ici 1) x :=
    derivWithin_congr (fun y hy => Real.smoothTransition.one_of_one_le hy)
      (Real.smoothTransition.one_of_one_le hx)
  rw [this]; simp

lemma phi_mem (x : ℝ) : Real.smoothTransition x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

noncomputable def pcat (γ1 γ2 : ℝ → ℂ) : ℝ → ℂ :=
  fun t => γ1 (Real.smoothTransition (2 * t)) + γ2 (Real.smoothTransition (2 * t - 1)) - γ2 0

def prev (γ : ℝ → ℂ) : ℝ → ℂ := fun t => γ (1 - t)

def pseg (z w : ℂ) : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)

lemma pcat_left {γ1 γ2 : ℝ → ℂ} {t : ℝ} (ht : t ≤ 1 / 2) :
    pcat γ1 γ2 t = γ1 (Real.smoothTransition (2 * t)) := by
  simp only [pcat]
  rw [Real.smoothTransition.zero_of_nonpos (x := 2 * t - 1) (by linarith)]; ring

lemma pcat_right {γ1 γ2 : ℝ → ℂ} (hj : γ1 1 = γ2 0) {t : ℝ} (ht : 1 / 2 ≤ t) :
    pcat γ1 γ2 t = γ2 (Real.smoothTransition (2 * t - 1)) := by
  simp only [pcat]
  rw [Real.smoothTransition.one_of_one_le (x := 2 * t) (by linarith), hj]; ring

lemma pcat_zero (γ1 γ2 : ℝ → ℂ) : pcat γ1 γ2 0 = γ1 0 := by
  rw [pcat_left (by norm_num)]; simp

lemma pcat_one {γ1 γ2 : ℝ → ℂ} (hj : γ1 1 = γ2 0) : pcat γ1 γ2 1 = γ2 1 := by
  rw [pcat_right hj (by norm_num)]; norm_num

lemma spath_cat {U : Set ℂ} {γ1 γ2 : ℝ → ℂ} (h1 : SPath U γ1) (h2 : SPath U γ2)
    (hj : γ1 1 = γ2 0) : SPath U (pcat γ1 γ2) := by
  refine ⟨fun k => ?_, fun t ht => ?_⟩
  · have a1 := h1.1 k
    have a2 := h2.1 k
    have hp : ContDiff ℝ k Real.smoothTransition := Real.smoothTransition.contDiff
    unfold pcat
    apply ContDiff.sub _ contDiff_const
    apply ContDiff.add
    · exact a1.comp (hp.comp (contDiff_const.mul contDiff_id))
    · exact a2.comp (hp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · rcases le_total t (1 / 2) with h | h
    · rw [pcat_left h]; exact h1.2 (phi_mem _)
    · rw [pcat_right hj h]; exact h2.2 (phi_mem _)

lemma prev_zero (γ : ℝ → ℂ) : prev γ 0 = γ 1 := by simp [prev]
lemma prev_one (γ : ℝ → ℂ) : prev γ 1 = γ 0 := by simp [prev]

lemma spath_rev {U : Set ℂ} {γ : ℝ → ℂ} (h : SPath U γ) : SPath U (prev γ) := by
  refine ⟨fun k => ?_, fun t ht => ?_⟩
  · exact (h.1 k).comp (contDiff_const.sub contDiff_id)
  · exact h.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma spath_seg {U : Set ℂ} {z w : ℂ} (hs : ∀ t ∈ Icc (0:ℝ) 1, z + (t : ℂ) * (w - z) ∈ U) :
    SPath U (pseg z w) := by
  refine ⟨fun k => ?_, fun t ht => hs t ht⟩
  unfold pseg
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)

lemma spath_const {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : SPath U (fun _ => z) :=
  ⟨fun _ => contDiff_const, fun _ _ => hz⟩

lemma ci_rev {U : Set ℂ} {h : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : SPath U γ) :
    contourIntegral h (prev γ) = - contourIntegral h γ := by
  have hd : ∀ t, HasDerivAt (prev γ) ((-1:ℝ) • deriv γ (1 - t)) t := by
    intro t
    have := (hγ.diff (1 - t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_sub 1)
    exact this
  have hdiff : Differentiable ℝ (prev γ) := fun t => (hd t).differentiableAt
  rw [ci_eq_deriv hdiff, ci_eq_deriv hγ.diff]
  have : ∀ t, h (prev γ t) * deriv (prev γ) t = -(h (γ (1 - t)) * deriv γ (1 - t)) := by
    intro t
    rw [(hd t).deriv]; simp [prev]
  simp_rw [this]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun s => h (γ s) * deriv γ s) 1]
  norm_num

lemma hpsi1 (t : ℝ) : HasDerivAt (fun t => Real.smoothTransition (2 * t))
    (deriv Real.smoothTransition (2 * t) * 2) t := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  exact (phi_diff (2 * t)).hasDerivAt.comp t h2

lemma hpsi2 (t : ℝ) : HasDerivAt (fun t => Real.smoothTransition (2 * t - 1))
    (deriv Real.smoothTransition (2 * t - 1) * 2) t := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2:ℝ)).sub_const 1
  exact (phi_diff (2 * t - 1)).hasDerivAt.comp t h2

lemma cont_dphi : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)

lemma g_cont {U : Set ℂ} {h : ℂ → ℂ} (hh : ContinuousOn h U) {γ : ℝ → ℂ} (hγ : SPath U γ) :
    ContinuousOn (fun s => h (γ s) * deriv γ s) (Icc 0 1) :=
  (hh.comp hγ.diff.continuous.continuousOn hγ.2).mul hγ.cont_deriv.continuousOn

lemma ci_cat {U : Set ℂ} {h : ℂ → ℂ} (hh : ContinuousOn h U) {γ1 γ2 : ℝ → ℂ}
    (h1 : SPath U γ1) (h2 : SPath U γ2) (hj : γ1 1 = γ2 0) :
    contourIntegral h (pcat γ1 γ2) = contourIntegral h γ1 + contourIntegral h γ2 := by
  have hc := spath_cat h1 h2 hj
  have hdc : ∀ t, HasDerivAt (pcat γ1 γ2)
      ((deriv Real.smoothTransition (2 * t) * 2) • deriv γ1 (Real.smoothTransition (2 * t))
        + (deriv Real.smoothTransition (2 * t - 1) * 2)
          • deriv γ2 (Real.smoothTransition (2 * t - 1))) t := by
    intro t
    have a1 := (h1.diff (Real.smoothTransition (2 * t))).hasDerivAt.scomp t (hpsi1 t)
    have a2 := (h2.diff (Real.smoothTransition (2 * t - 1))).hasDerivAt.scomp t (hpsi2 t)
    exact (a1.add a2).sub_const (γ2 0)
  rw [ci_eq_deriv hc.diff, ci_eq_deriv h1.diff, ci_eq_deriv h2.diff]
  have hI : ContinuousOn (fun t => h (pcat γ1 γ2 t) * deriv (pcat γ1 γ2) t) (Icc 0 1) :=
    g_cont hh hc
  have i1 : IntervalIntegrable (fun t => h (pcat γ1 γ2 t) * deriv (pcat γ1 γ2) t)
      MeasureTheory.volume 0 (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact hI.mono (Icc_subset_Icc le_rfl (by norm_num))
  have i2 : IntervalIntegrable (fun t => h (pcat γ1 γ2 t) * deriv (pcat γ1 γ2) t)
      MeasureTheory.volume (1/2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact hI.mono (Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · have e : ∫ t in (0:ℝ)..(1/2), h (pcat γ1 γ2 t) * deriv (pcat γ1 γ2) t
        = ∫ t in (0:ℝ)..(1/2), (deriv Real.smoothTransition (2 * t) * 2) •
            ((fun s => h (γ1 s) * deriv γ1 s) ∘ (fun t => Real.smoothTransition (2 * t))) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [Function.comp_apply]
      rw [(hdc t).deriv, pcat_left ht.2, phi_deriv_left (x := 2 * t - 1) (by linarith [ht.2])]
      simp only [zero_mul, zero_smul, add_zero]
      rw [mul_smul_comm]
    rw [e, intervalIntegral.integral_deriv_smul_comp' (fun x _ => hpsi1 x)
      ((cont_dphi.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
      ((g_cont hh h1).mono (by rintro _ ⟨x, _, rfl⟩; exact phi_mem _))]
    norm_num
  · have e : ∫ t in (1/2:ℝ)..1, h (pcat γ1 γ2 t) * deriv (pcat γ1 γ2) t
        = ∫ t in (1/2:ℝ)..1, (deriv Real.smoothTransition (2 * t - 1) * 2) •
            ((fun s => h (γ2 s) * deriv γ2 s) ∘ (fun t => Real.smoothTransition (2 * t - 1))) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [Function.comp_apply]
      rw [(hdc t).deriv, pcat_right hj ht.1, phi_deriv_right (x := 2 * t) (by linarith [ht.1])]
      simp only [zero_mul, zero_smul, zero_add]
      rw [mul_smul_comm]
    rw [e, intervalIntegral.integral_deriv_smul_comp' (fun x _ => hpsi2 x)
      ((cont_dphi.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const).continuousOn
      ((g_cont hh h2).mono (by rintro _ ⟨x, _, rfl⟩; exact phi_mem _))]
    norm_num

def Joined (U : Set ℂ) (z w : ℂ) : Prop := ∃ γ, SPath U γ ∧ γ 0 = z ∧ γ 1 = w

lemma joined_refl {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : Joined U z z :=
  ⟨_, spath_const hz, rfl, rfl⟩

lemma joined_symm {U : Set ℂ} {z w : ℂ} (h : Joined U z w) : Joined U w z := by
  obtain ⟨γ, hγ, h0, h1⟩ := h
  exact ⟨prev γ, spath_rev hγ, by rw [prev_zero, h1], by rw [prev_one, h0]⟩

lemma joined_trans {U : Set ℂ} {z w v : ℂ} (h : Joined U z w) (h' : Joined U w v) :
    Joined U z v := by
  obtain ⟨γ, hγ, h0, h1⟩ := h
  obtain ⟨δ, hδ, h0', h1'⟩ := h'
  have hj : γ 1 = δ 0 := by rw [h1, h0']
  exact ⟨pcat γ δ, spath_cat hγ hδ hj, by rw [pcat_zero, h0], by rw [pcat_one hj, h1']⟩

def jsetoid (U : Set ℂ) : Setoid U :=
  ⟨fun x y => Joined U x y, ⟨fun x => joined_refl x.2, joined_symm, joined_trans⟩⟩

lemma ci_indep {U : Set ℂ} {h : ℂ → ℂ} (hh : ContinuousOn h U)
    (hloop : ∀ γ : ℝ → ℂ, SPath U γ → γ 0 = γ 1 → contourIntegral h γ = 0)
    {γ δ : ℝ → ℂ} (hγ : SPath U γ) (hδ : SPath U δ) (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1) :
    contourIntegral h γ = contourIntegral h δ := by
  have hj : γ 1 = prev δ 0 := by rw [prev_zero, h1]
  have hL := spath_cat hγ (spath_rev hδ) hj
  have := hloop _ hL (by rw [pcat_zero, pcat_one hj, prev_one, h0])
  rw [ci_cat hh hγ (spath_rev hδ) hj, ci_rev hδ] at this
  linear_combination this

theorem primitive {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hloop : ∀ γ : ℝ → ℂ, SPath U γ → γ 0 = γ 1 → contourIntegral f γ = 0) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  classical
  have hfc : ContinuousOn f U := hf.continuousOn
  let s := jsetoid U
  let b : U → ℂ := fun x => ((Quotient.mk s x).out : U).val
  have hb : ∀ x : U, Joined U (b x) x := fun x => Quotient.mk_out (s := s) x
  have hbeq : ∀ x y : U, Joined U x y → b x = b y := by
    intro x y hxy
    have : Quotient.mk s x = Quotient.mk s y := Quotient.sound hxy
    simp only [b, this]
  let pth : U → ℝ → ℂ := fun x => Classical.choose (hb x)
  have hpth : ∀ x : U, SPath U (pth x) ∧ pth x 0 = b x ∧ pth x 1 = x :=
    fun x => Classical.choose_spec (hb x)
  let F : ℂ → ℂ := fun z => if hz : z ∈ U then contourIntegral f (pth ⟨z, hz⟩) else 0
  have hF : ∀ (x : U) (γ : ℝ → ℂ), SPath U γ → γ 0 = b x → γ 1 = x →
      F x = contourIntegral f γ := by
    intro x γ hγ h0 h1
    simp only [F, dif_pos x.2]
    exact ci_indep hfc hloop (hpth x).1 hγ (by rw [(hpth x).2.1, h0]) (by rw [(hpth x).2.2, h1])
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨G, hG⟩ := (hf.mono hball).isExactOn_ball
  have key : ∀ w ∈ Metric.ball z r, F w = G w + (F z - G z) := by
    intro w hw
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, z + (t : ℂ) * (w - z) ∈ Metric.ball z r := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm]
      rw [Metric.mem_ball] at hw
      calc t * dist w z ≤ 1 * dist w z := by gcongr; exact ht.2
        _ < r := by simpa using hw
    have hσB : SPath (Metric.ball z r) (pseg z w) := spath_seg hseg
    have hσ : SPath U (pseg z w) := ⟨hσB.1, fun t ht => hball (hσB.2 ht)⟩
    have hσ0 : pseg z w 0 = z := by simp [pseg]
    have hσ1 : pseg z w 1 = w := by simp [pseg]
    have hwU : w ∈ U := hball hw
    let zU : U := ⟨z, hz⟩
    let wU : U := ⟨w, hwU⟩
    have hJ : Joined U zU wU := ⟨_, hσ, hσ0, hσ1⟩
    have hj : pth zU 1 = pseg z w 0 := by rw [(hpth zU).2.2, hσ0]
    have h1 := hF wU (pcat (pth zU) (pseg z w)) (spath_cat (hpth zU).1 hσ hj)
      (by rw [pcat_zero, (hpth zU).2.1, hbeq zU wU hJ]) (by rw [pcat_one hj, hσ1])
    have h2 := hF zU (pth zU) (hpth zU).1 (hpth zU).2.1 (hpth zU).2.2
    have h3 := ci_ftc Metric.isOpen_ball hG (hfc.mono hball) ((hσB.1 1).contDiffOn) hσB.2
    rw [hσ0, hσ1] at h3
    change F w = _
    rw [h1, ci_cat hfc (hpth zU).1 hσ hj, h3]
    change _ = G w + (F zU - G z)
    rw [h2]; ring
  have hev : F =ᶠ[nhds z] fun w => G w + (F z - G z) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) key
  exact ((hG z (Metric.mem_ball_self hr)).add_const (F z - G z)).congr_of_eventuallyEq hev

lemma iter_analytic {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n F) U := by
  intro n
  induction n with
  | zero => simpa using hF.analyticOnNhd hU
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma ci_integrable {U : Set ℂ} {q : ℂ → ℂ} (hq : ContinuousOn q U) {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hγU : MapsTo γ (Icc 0 1) U) :
    IntervalIntegrable (fun t => q (γ t) * derivWithin γ (Icc 0 1) t) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  apply ContinuousOn.mul
  · exact hq.comp hγ.continuousOn hγU
  · exact hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

lemma ci_add {U : Set ℂ} {q1 q2 : ℂ → ℂ} (hq1 : ContinuousOn q1 U) (hq2 : ContinuousOn q2 U)
    {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hγU : MapsTo γ (Icc 0 1) U) :
    contourIntegral (fun z => q1 z + q2 z) γ = contourIntegral q1 γ + contourIntegral q2 γ := by
  unfold contourIntegral
  rw [← intervalIntegral.integral_add (ci_integrable hq1 hγ hγU) (ci_integrable hq2 hγ hγU)]
  congr 1; funext t; ring

lemma deg_deriv_lt {p : Polynomial ℂ} {n : ℕ} (h : p.degree < ((n + 1 : ℕ) : WithBot ℕ)) :
    p.derivative.degree < (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · subst hp; simp
  have h1 := Polynomial.degree_derivative_lt hp
  rw [Polynomial.degree_eq_natDegree hp] at h h1
  have h2 : p.natDegree ≤ n := by
    have : p.natDegree < n + 1 := by exact_mod_cast h
    omega
  exact lt_of_lt_of_le h1 (WithBot.coe_le_coe.mpr h2)

lemma fwd {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    ∀ n : ℕ, ∀ p : Polynomial ℂ, p.degree < n → ∀ γ : ℝ → ℂ, ContDiffOn ℝ 1 γ (Icc 0 1) →
      MapsTo γ (Icc 0 1) U → γ 0 = γ 1 →
        contourIntegral (fun z => p.eval z * iteratedDeriv n F z) γ = 0 := by
  have hA := iter_analytic hU hF
  intro n
  induction n with
  | zero =>
    intro p hp γ _ _ _
    have : p = 0 := by
      rw [← Polynomial.degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.mp (by exact_mod_cast hp)
    subst this
    simp [contourIntegral]
  | succ n ih =>
    intro p hp γ hγ hγU hcl
    have hp' := deg_deriv_lt (by exact_mod_cast hp)
    have hc : ∀ m, ContinuousOn (iteratedDeriv m F) U := fun m => (hA m).continuousOn
    have hderiv : ∀ z ∈ U, HasDerivAt (fun z => p.eval z * iteratedDeriv n F z)
        (p.derivative.eval z * iteratedDeriv n F z + p.eval z * iteratedDeriv (n + 1) F z) z := by
      intro z hz
      have h1 := Polynomial.hasDerivAt p z
      have h2 : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F z) z := by
        rw [iteratedDeriv_succ]
        exact ((hA n z hz).differentiableAt).hasDerivAt
      exact h1.mul h2
    have hcont1 : ContinuousOn (fun z => p.derivative.eval z * iteratedDeriv n F z) U :=
      (Polynomial.continuous _).continuousOn.mul (hc n)
    have hcont2 : ContinuousOn (fun z => p.eval z * iteratedDeriv (n + 1) F z) U :=
      (Polynomial.continuous _).continuousOn.mul (hc (n + 1))
    have hftc := ci_ftc hU hderiv (hcont1.add hcont2) hγ hγU
    rw [hcl, sub_self, ci_add hcont1 hcont2 hγ hγU, ih _ hp' γ hγ hγU hcl, zero_add] at hftc
    exact hftc

lemma antideriv (p : Polynomial ℂ) {n : ℕ} (hp : p.degree < (n : WithBot ℕ)) :
    ∃ P : Polynomial ℂ, Polynomial.derivative P = p ∧ P.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  by_cases h0 : p = 0
  · exact ⟨0, by simp [h0], by simp⟩
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1), ?_, ?_⟩
  · rw [Polynomial.derivative_sum]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.derivative_C_mul_X_pow]
    congr 2
    · push_cast
      field_simp
  · have hnd : p.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree h0] at hp; exact_mod_cast hp
    have hle : (∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)).natDegree
          ≤ p.natDegree + 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Finset.mem_range] at hi
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
    have hlt := lt_of_le_of_lt hle (show p.natDegree + 1 < n + 1 by omega)
    exact WithBot.coe_lt_coe.mpr hlt

lemma bwd {U : Set ℂ} (hU : IsOpen U) : ∀ n : ℕ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
    (∀ p : Polynomial ℂ, p.degree < n →
      ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
        Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
          contourIntegral (fun z => p.eval z * f z) γ = 0) →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn (iteratedDeriv n F) f U := by
  intro n
  induction n with
  | zero =>
    intro f hf _
    exact ⟨f, hf, fun z _ => by simp⟩
  | succ n ih =>
    intro f hf hcond
    have hloop : ∀ γ : ℝ → ℂ, SPath U γ → γ 0 = γ 1 → contourIntegral f γ = 0 := by
      intro γ hγ hcl
      have := hcond 1 (by
          rw [Polynomial.degree_one]; exact_mod_cast Nat.succ_pos n) γ
        (fun k => (hγ.1 k).contDiffOn) hγ.2 hcl
      simpa using this
    obtain ⟨G, hG⟩ := primitive hU hf hloop
    have hGd : DifferentiableOn ℂ G U := fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have hGc : ContinuousOn G U := hGd.continuousOn
    have hfc : ContinuousOn f U := hf.continuousOn
    have hcondG : ∀ p : Polynomial ℂ, p.degree < n →
        ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
          Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
            contourIntegral (fun z => p.eval z * G z) γ = 0 := by
      intro p hp γ hγ hγU hcl
      obtain ⟨P, hP, hPd⟩ := antideriv p hp
      have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 1) := by simpa using hγ 1
      have hderiv : ∀ z ∈ U, HasDerivAt (fun z => P.eval z * G z)
          (p.eval z * G z + P.eval z * f z) z := by
        intro z hz
        have h1 := Polynomial.hasDerivAt P z
        rw [hP] at h1
        exact h1.mul (hG z hz)
      have hc1 : ContinuousOn (fun z => p.eval z * G z) U :=
        (Polynomial.continuous _).continuousOn.mul hGc
      have hc2 : ContinuousOn (fun z => P.eval z * f z) U :=
        (Polynomial.continuous _).continuousOn.mul hfc
      have hftc := ci_ftc hU hderiv (hc1.add hc2) hγ1 hγU
      rw [hcl, sub_self, ci_add hc1 hc2 hγ1 hγU, hcond P (by exact_mod_cast hPd) γ hγ hγU hcl,
        add_zero] at hftc
      exact hftc
    obtain ⟨F, hF, hFG⟩ := ih G hGd hcondG
    refine ⟨F, hF, fun z hz => ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n F =ᶠ[nhds z] G :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hFG
    rw [hev.deriv_eq]
    exact (hG z hz).deriv

lemma ci_congr {U : Set ℂ} {q1 q2 : ℂ → ℂ} (h : EqOn q1 q2 U) {γ : ℝ → ℂ}
    (hγU : MapsTo γ (Icc 0 1) U) : contourIntegral q1 γ = contourIntegral q2 γ := by
  unfold contourIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only
  rw [h (hγU ht)]

open Classical in
noncomputable def ext {U : Set ℂ} (g : C(U, ℂ)) : ℂ → ℂ :=
  fun z => if h : z ∈ U then g ⟨z, h⟩ else 0

lemma ext_of_mem {U : Set ℂ} (g : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) : ext g z = g ⟨z, hz⟩ := by
  unfold ext; exact dif_pos hz

lemma ext_cont {U : Set ℂ} (g : C(U, ℂ)) : ContinuousOn (ext g) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : U.domRestrict (ext g) = g := by
    funext x; simp [Set.domRestrict, ext_of_mem g x.2]
  rw [this]; exact g.continuous

def Cond (U : Set ℂ) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ p : Polynomial ℂ, p.degree < n →
    ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
      Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
        contourIntegral (fun z => p.eval z * f z) γ = 0

lemma charS {U : Set ℂ} (hU : IsOpen U) (n : ℕ) (g : C(U, ℂ)) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ ∀ z : U, iteratedDeriv n F z = g z) ↔
      DifferentiableOn ℂ (ext g) U ∧ Cond U n (ext g) := by
  constructor
  · rintro ⟨F, hF, hFg⟩
    have heq : EqOn (iteratedDeriv n F) (ext g) U := by
      intro z hz; rw [ext_of_mem g hz]; exact hFg ⟨z, hz⟩
    refine ⟨(iter_analytic hU hF n).differentiableOn.congr (fun z hz => (heq hz).symm), ?_⟩
    intro p hp γ hγ hγU hcl
    have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 1) := by simpa using hγ 1
    rw [← fwd hU hF n p hp γ hγ1 hγU hcl]
    apply ci_congr _ hγU
    intro z hz; simp only; rw [heq hz]
  · rintro ⟨hd, hc⟩
    obtain ⟨F, hF, hFg⟩ := bwd hU n (ext g) hd hc
    exact ⟨F, hF, fun z => by rw [hFg z.2, ext_of_mem g z.2]⟩

lemma unif {U : Set ℂ} {ι : Type*} {l : Filter ι} {G : ι → C(U, ℂ)} {g : C(U, ℂ)}
    (h : Filter.Tendsto G l (nhds g)) {K : Set ℂ} (hKU : K ⊆ U) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => ext (G i)) (ext g) l K := by
  set K' : Set U := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKU]; exact hK
  have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h K' hK'
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with i hi
  intro z hz
  rw [ext_of_mem g (hKU hz), ext_of_mem (G i) (hKU hz)]
  exact hi ⟨z, hKU hz⟩ hz

lemma isClosedS {U : Set ℂ} (hU : IsOpen U) (n : ℕ) :
    IsClosed {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z} := by
  set S := {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z}
  apply isClosed_of_closure_subset
  intro g hg
  rw [mem_closure_iff_clusterPt] at hg
  set l := nhds g ⊓ Filter.principal S
  have : l.NeBot := hg
  have hT : Filter.Tendsto (fun x : C(U, ℂ) => x) l (nhds g) := inf_le_left
  have hS : ∀ᶠ x in l, x ∈ S := Filter.mem_inf_of_right (Filter.mem_principal_self S)
  have hS' : ∀ᶠ x in l, DifferentiableOn ℂ (ext x) U ∧ Cond U n (ext x) := by
    filter_upwards [hS] with x hx
    exact (charS hU n x).mp hx
  show g ∈ S
  rw [Set.mem_ofPred_eq, charS hU n g]
  constructor
  · have hloc : TendstoLocallyUniformlyOn (fun x : C(U, ℂ) => ext x) (ext g) l U :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
        (fun K hKU hK => unif hT hKU hK)
    exact hloc.differentiableOn (hS'.mono fun x hx => hx.1) hU
  · intro p hp γ hγ hγU hcl
    have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 1) := by simpa using hγ 1
    have hKc : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ1.continuousOn
    have hKU : γ '' Icc 0 1 ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hγU ht
    have hu := unif hT hKU hKc
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun t => p.eval (γ t) * derivWithin γ (Icc 0 1) t)
      (((Polynomial.continuous p).comp_continuousOn hγ1.continuousOn).mul
        (hγ1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
    set C' := |C| + 1
    have hC' : 0 < C' := by positivity
    have hcg : ContinuousOn (fun z => p.eval z * ext g z) U :=
      (Polynomial.continuous _).continuousOn.mul (ext_cont g)
    have key : ∀ ε > 0, ‖contourIntegral (fun z => p.eval z * ext g z) γ‖ ≤ ε * C' := by
      intro ε hε
      rw [Metric.tendstoUniformlyOn_iff] at hu
      obtain ⟨x, hx1, hx2⟩ := ((hu ε hε).and hS').exists
      have hcx : ContinuousOn (fun z => p.eval z * ext x z) U :=
        (Polynomial.continuous _).continuousOn.mul (ext_cont x)
      have h0 := hx2.2 p hp γ hγ hγU hcl
      rw [← sub_zero (contourIntegral _ γ), ← h0]
      unfold contourIntegral
      rw [← intervalIntegral.integral_sub (ci_integrable hcg hγ1 hγU) (ci_integrable hcx hγ1 hγU)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (C := ε * C')
        (f := fun t => (fun z => p.eval z * ext g z) (γ t) * derivWithin γ (Icc 0 1) t -
          (fun z => p.eval z * ext x z) (γ t) * derivWithin γ (Icc 0 1) t) (by
          intro t ht
          rw [uIoc_of_le zero_le_one] at ht
          have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have e : (fun z => p.eval z * ext g z) (γ t) * derivWithin γ (Icc 0 1) t -
              (fun z => p.eval z * ext x z) (γ t) * derivWithin γ (Icc 0 1) t
              = (p.eval (γ t) * derivWithin γ (Icc 0 1) t) * (ext g (γ t) - ext x (γ t)) := by
            simp only; ring
          rw [e, norm_mul]
          have h1 := hC t htI
          have h2 := hx1 (γ t) ⟨t, htI, rfl⟩
          rw [dist_eq_norm] at h2
          have h3 : ‖p.eval (γ t) * derivWithin γ (Icc 0 1) t‖ ≤ C' := by
            simp only [C']; linarith [le_abs_self C]
          calc _ ≤ C' * ε := mul_le_mul h3 h2.le (norm_nonneg _) hC'.le
            _ = ε * C' := by ring)
      simpa using hb
    by_contra hne
    have hpos : 0 < ‖contourIntegral (fun z => p.eval z * ext g z) γ‖ := norm_pos_iff.mpr hne
    have := key (‖contourIntegral (fun z => p.eval z * ext g z) γ‖ / (2 * C')) (by positivity)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hC'.ne'] at this
    linarith

theorem main_proof :
    (∀ (U : Set ℂ), IsOpen U → ∀ (n : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f U →
      ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn (iteratedDeriv n F) f U) ↔
        ∀ p : Polynomial ℂ, p.degree < n →
          ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
            Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
              contourIntegral (fun z => p.eval z * f z) γ = 0)) ∧
    (∀ (U : Set ℂ), IsOpen U → ∀ n : ℕ,
      IsClosed {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z} ∧
      IsComplete {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z}) := by
  refine ⟨fun U hU n f hf => ⟨?_, fun h => bwd hU n f hf h⟩, fun U hU n =>
    ⟨isClosedS hU n, (isClosedS hU n).isComplete⟩⟩
  rintro ⟨F, hF, hEq⟩ p hp γ hγ hγU hcl
  have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 1) := by simpa using hγ 1
  rw [← fwd hU hF n p hp γ hγ1 hγU hcl]
  apply ci_congr _ hγU
  intro z hz; simp only; rw [hEq hz]

end OMA.Aux189


theorem OMA.solution : type_of% @OMA.S_mo_509427.main := OMA.Aux189.main_proof
