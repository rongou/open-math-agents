import OMAStatements.S_mo_293104
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_293104
open scoped ContDiff
private lemma under (F D : ℝ × ℝ → ℝ) (cF : Continuous F) (cD : Continuous D) (hd : ∀ s t, HasDerivAt (fun r => F (r,t)) (D (s,t)) s) (a b : ℝ) : HasDerivAt (fun s => ∫ t in a..b, F (s,t)) (∫ t in a..b, D (0,t)) 0 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).bddAbove_image (f := fun p => ‖D p‖) cD.norm.continuousOn (α := ℝ) (K := Icc (-1:ℝ) 1 ×ˢ uIcc a b)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s t => F (s,t)) (F' := fun s t => D (s,t)) (bound := fun _ => M) (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)) _ _ _ _ _ _).2
  · exact Eventually.of_forall fun s => (cF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (cF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (cD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht s hs => hM ⟨(s,t),⟨hs,uIoc_subset_uIcc ht⟩,rfl⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ s _ => hd s t

theorem OMA.solution : type_of% @OMA.S_mo_293104.main := by
  intro n hn L q hL hq
  have hj : ContDiff ℝ ∞ (jet q) := by unfold jet; fun_prop
  have hDL : ContDiff ℝ ∞ (fderiv ℝ L) := hL.fderiv_right (by simp)
  have hp (w : E n) : ContDiff ℝ ∞ (mom L q w) := by unfold mom; fun_prop
  have hf (w : E n) : Continuous (fun t => force L q t w) := by unfold force; fun_prop
  have var (w : E n) (h : ℝ → ℝ) (a b : ℝ) (hh : ContDiff ℝ ∞ h) (hs : tsupport h ⊆ Ioo a b) : HasDerivAt (diffAction L q w h a b) (∫ t in a..b, h t * (force L q t w - deriv (mom L q w) t)) 0 := by
    let J := fun p : ℝ × ℝ => (p.2,q p.2 + (p.1*h p.2) • w,deriv q p.2 + (p.1*deriv h p.2) • w)
    let V := fun t => ((0:ℝ),h t • w,deriv h t • w)
    have hJ : Continuous J := by dsimp [J]; fun_prop
    have ch := hh.continuous
    have dh : Continuous (deriv h) := hh.continuous_deriv (by simp)
    have hV : Continuous V := by dsimp [V]; fun_prop
    have dJ (s t : ℝ) : HasDerivAt (fun r => J (r,t)) (V t) s := by
      dsimp [J,V]; convert (hasDerivAt_const s t).prodMk (((((hasDerivAt_id s).mul_const (h t)).smul_const w).const_add (q t)).prodMk ((((hasDerivAt_id s).mul_const (deriv h t)).smul_const w).const_add (deriv q t))) using 1 <;> simp
    have A := under (fun p => L (J p) - L (jet q p.2)) (fun p => fderiv ℝ L (J p) (V p.2)) (by fun_prop) (by fun_prop) (fun s t => by simpa only [Function.comp_def] using (((hL.differentiable (by simp)) (J (s,t))).hasFDerivAt.comp_hasDerivAt s (dJ s t)).sub_const (L (jet q t))) a b
    change HasDerivAt _ _ _ at A
    convert A using 1
    · rfl
    have eqn (t : ℝ) : fderiv ℝ L (J (0,t)) (V t) = h t * force L q t w + deriv h t * mom L q w t := by
      have e : V t = h t • ((0:ℝ),w,(0:E n)) + deriv h t • ((0:ℝ),(0:E n),w) := by ext <;> simp [V]
      rw [e,map_add,map_smul,map_smul]; simp [J,jet,force,mom]
    simp_rw [eqn]
    have z (x : ℝ) (hx : x ∉ Ioo a b) : h x = 0 := by contrapose! hx; exact hs (subset_tsupport _ hx)
    have I := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := h) (v := mom L q w) (fun t _ => (hh.differentiable (by simp) t).hasDerivAt) (fun t _ => ((hp w).differentiable (by simp) t).hasDerivAt) (dh.intervalIntegrable a b) (((hp w).continuous_deriv (by simp)).intervalIntegrable a b)
    simp [z a (by simp),z b (by simp)] at I
    simp_rw [mul_sub]; rw [intervalIntegral.integral_sub, intervalIntegral.integral_add] <;> try apply Continuous.intervalIntegrable <;> try fun_prop
    linarith
  constructor
  · intro H t w
    let R := fun x => force L q x w - deriv (mom L q w) x
    have c : Continuous R := (hf w).sub ((hp w).continuous_deriv (by simp))
    have ae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) c.locallyIntegrable (by
      intro h hh hc
      obtain ⟨r,hr,hs⟩ := hc.isBounded.subset_ball_lt 0 0
      rw [Real.ball_eq_Ioo] at hs
      simp only [zero_sub,zero_add] at hs
      have Z := (var w h (-r) r hh hs).unique (H w h (-r) r hh hc hs)
      rw [intervalIntegral.integral_of_le (by linarith)] at Z
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-r) r)]
      · exact Z
      · intro x hx; have hx' : h x = 0 := by contrapose! hx; exact Ioo_subset_Ioc_self (hs (subset_tsupport _ hx))
        simp [hx'])
    exact sub_eq_zero.mp (congrFun ((c.ae_eq_iff_eq volume continuous_const).mp ae) t)
  · intro H w h a b hh _ hs
    simpa [H] using var w h a b hh hs
