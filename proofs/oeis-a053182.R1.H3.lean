import OMAReductions.R_oeis_a053182_R1

-- Step oeis-a053182.R1.H3: hypothesis H3 of reduction oeis-a053182.R1
-- Credit: @nixhound
-- H3 := (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) ~[atTop]     (fun x : ℝ => x / (Real.log x) ^ 2)

open Filter Asymptotics Set MeasureTheory
open scoped Topology
namespace OMA.LogIntegralTwo
/-- A lower bound on the derivative ratio gives an eventual lower bound on the ratio itself. -/
lemma lowerBound {F G f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ᶠ x in atTop, HasDerivAt F (f x) x)
    (hG : ∀ᶠ x in atTop, HasDerivAt G (g x) x)
    (hder : ∀ᶠ x in atTop, b*g x ≤ f x)
    (ht : Tendsto G atTop atTop) : ∀ᶠ x in atTop, a < F x / G x := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hF.and (hG.and hder))
  have der (x : ℝ) (hx : A ≤ x) := (hA x hx).1.sub ((hA x hx).2.1.const_mul b)
  have mono : MonotoneOn (fun x => F x - b*G x) (Ici A) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici A)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hA x (interior_subset hx)).2.2)
  have hc := (ht.const_div_atTop (F A-b*G A)).eventually_const_lt (show a-b<0 by linarith)
  filter_upwards [eventually_ge_atTop A,ht.eventually_gt_atTop 0,hc] with x hx hpos hsmall
  have hh := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  change F A-b*G A ≤ F x-b*G x at hh
  apply (lt_div_iff₀ hpos).mpr
  have := (lt_div_iff₀ hpos).mp hsmall
  linarith

/-- The denominator tends to infinity and its derivative is eventually positive. -/
lemma equivalent {F G f g : ℝ → ℝ}
    (hF : ∀ᶠ x in atTop, HasDerivAt F (f x) x)
    (hG : ∀ᶠ x in atTop, HasDerivAt G (g x) x)
    (hpos : ∀ᶠ x in atTop, 0 < g x) (ht : Tendsto G atTop atTop)
    (hd : Tendsto (fun x => f x / g x) atTop (𝓝 1)) : F ~[atTop] G := by
  rw [isEquivalent_iff_tendsto_one ((ht.eventually_gt_atTop 0).mono fun _ h => h.ne')]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    apply lowerBound hab hF hG _ ht
    filter_upwards [hd.eventually_const_lt hb,hpos] with x hx h
    exact ((lt_div_iff₀ h).mp hx).le
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have hh := lowerBound (neg_lt_neg hba) (hF.mono fun _ h => h.neg) hG (f:=fun x => -f x) (by
      filter_upwards [hd.eventually_lt_const hb,hpos] with x hx h
      have := (div_lt_iff₀ h).mp hx
      linarith) ht
    filter_upwards [hh] with x hx
    simpa [Pi.neg_apply,neg_div] using hx

end OMA.LogIntegralTwo

open OMA.LogIntegralTwo

theorem OMA.solution : OMA.R_oeis_a053182_R1.H3 := by
  let f := fun t : ℝ => 1 / Real.log t ^ 2
  let g := fun t : ℝ => f t * (1-2/Real.log t)
  have cont (t : ℝ) (ht : 1<t) : ContinuousAt f t := continuousAt_const.div
    ((Real.continuousAt_log (by linarith)).pow 2) (pow_ne_zero _ (Real.log_pos ht).ne')
  apply equivalent (f:=f) (g:=g)
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
    apply intervalIntegral.integral_hasDerivAt_right
    · exact ContinuousOn.intervalIntegrable_of_Icc hx.le fun t ht =>
        (cont t (by have := ht.1; linarith)).continuousWithinAt
    · exact ((measurable_const.div (Real.measurable_log.pow_const 2)).stronglyMeasurable).stronglyMeasurableAtFilter
    · exact cont x (by linarith)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hl := (Real.log_pos hx).ne'
    convert (hasDerivAt_id x).div ((Real.hasDerivAt_log hx0).pow 2) (pow_ne_zero _ hl) using 1 <;> first | rfl | simp [g,f,field]
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 2] with x hx
    dsimp [g,f]
    exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by linarith)).mpr hx))
  · have small : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
    have pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^2 / x := by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have := Real.log_pos hx
      positivity
    simpa [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨small,pos⟩)
  · have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_log_atTop.const_div_atTop 2)
    have hh := h.inv₀ (by norm_num)
    apply Tendsto.congr' _ (by simpa using hh)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    dsimp [f,g]
    have hl := (Real.log_pos hx).ne'
    field_simp
