import OMAStatements.S_mo_373166
import Mathlib
open OMA.S_mo_373166 MeasureTheory Set Filter
open scoped Topology
private def freq (k : ℕ) : ℝ := k+1
noncomputable section
private def u (t : ℝ) (k : ℕ) := Real.sin (freq k * t) / (freq k)^2
private def v (t : ℝ) (k : ℕ) := Real.cos (freq k * t) / freq k
private lemma posf (k : ℕ) : 0 < freq k := by unfold freq; linarith [Nat.cast_nonneg (α := ℝ) k]
private lemma hs : Summable (fun k => 1 / (freq k)^2) := by
  simpa [freq, Nat.cast_add] using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
private lemma lpBound (d : Bool) (a : ℝ → ℕ → ℝ) (hc : ∀ k, Continuous (fun t => a t k))
    (hb : ∀ t k, energy d (a t) k ≤ 1 / (freq k)^2) : timeLp 2 d a := by
  have hn (t k) : 0 ≤ energy d (a t) k := by cases d <;> simp [energy] <;> positivity
  have hsum t := Summable.of_nonneg_of_le (hn t) (hb t) hs
  refine ⟨fun k => (hc k).aestronglyMeasurable, Filter.Eventually.of_forall hsum, ?_⟩
  simp only [Real.sq_sqrt (tsum_nonneg (hn _))]
  apply Integrable.mono' (g := fun _ : ℝ => ∑' k, 1 / (freq k)^2) (integrableOn_const (μ := volume) (C := ∑' k, 1 / (freq k)^2) (s := Ioo (0:ℝ) 1) (by simp [Real.volume_Ioo]))
  · apply Measurable.aestronglyMeasurable
    apply Measurable.tsum
    intro k
    cases d <;> simp only [energy, Bool.false_eq_true, if_false, if_true] <;> fun_prop (disch := exact (hc k).measurable)
  · exact Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (hn t))] using (hsum t).tsum_le_tsum (hb t) hs
private lemma hd (t : ℝ) (k : ℕ) : HasDerivAt (fun s => u s k) (v t k) t := by
  unfold u v
  convert (((hasDerivAt_id t).const_mul (freq k)).sin.div_const ((freq k)^2)) using 1 <;> try simp [id_eq]
  all_goals first  | rfl | (field_simp [(posf k).ne'] <;> ring)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373166.main) := by
  intro H
  have hu : timeLp 2 false u := by
    apply lpBound _ _ (fun k => continuous_iff_continuousAt.mpr fun t => (hd t k).continuousAt)
    intro t k
    simp [energy,u,show ((k+1:ℕ):ℝ) = freq k by simp [freq]]
    field_simp [(posf k).ne']
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith [Real.sin_sq_add_cos_sq (freq k*t), sq_nonneg (Real.cos (freq k*t)), posf k]
  have hv : timeLp 2 true v := by
    apply lpBound _ _ (by intro k; unfold v; fun_prop)
    intro t k
    simp [energy,v,show ((k+1:ℕ):ℝ) = freq k by simp [freq]]
    have hh : 1 ≤ freq k := by unfold freq; linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [(posf k).ne']
    nlinarith [Real.sin_sq_add_cos_sq (freq k*t), sq_nonneg (Real.sin (freq k*t)),sq_nonneg (freq k-1)]
  have hi := H u v hu hv (by
    intro φ hφ hcomp hsub k
    have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hsub h).1))
    have h1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hsub h).2))
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun t => u t k) (v := φ) (u' := fun t => v t k) (v' := deriv φ) (fun t _ => hd t k) (fun t _ => (hφ.differentiable (by simp) t).hasDerivAt) (by apply Continuous.intervalIntegrable; unfold v; fun_prop) ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _), h0,h1]; ring)
  haveI : NeZero (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by intro h; have := congrArg (fun μ : Measure ℝ => μ univ) h; norm_num [Real.volume_Ioo] at this⟩
  obtain ⟨t,ht⟩ := hi.2.1.exists
  have ht' : Tendsto (fun k => (Real.cos (freq k*t))^2) atTop (𝓝 0) := by
    have he : energy false (v t) = (fun k => Real.cos (freq k*t)^2) := by
      funext k
      simp only [energy, Bool.false_eq_true, if_false, v, show ((k+1:ℕ):ℝ) = freq k by simp [freq]]
      field_simp [(posf k).ne']
    rw [← he]; exact ht.tendsto_atTop_zero
  have h2 := ht'.comp (show Tendsto (fun k : ℕ => 2*k+1) atTop atTop from tendsto_atTop_mono (fun k => by omega : ∀ k : ℕ, k ≤ 2*k+1) tendsto_id)
  have h3 := ((tendsto_const_nhds (x := (2:ℝ))).mul ht' |>.sub (tendsto_const_nhds (x := (1:ℝ)))).pow 2
  have he : (fun k => (Real.cos (freq (2*k+1)*t))^2) = (fun k => (2*(Real.cos (freq k*t))^2-1)^2) := by
    funext k; rw [show freq (2*k+1)*t = 2*(freq k*t) by simp [freq]; ring, Real.cos_two_mul]
  rw [Function.comp_def, he] at h2
  have := tendsto_nhds_unique h2 h3
  norm_num at this
