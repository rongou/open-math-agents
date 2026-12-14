import OMAStatements.S_mo_328565
import Mathlib
open OMA.S_mo_328565 Set Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_328565.main := by
  intro L R a c b k j q z p v w hL hR ha hc hb hk hj hp hv hw hF hG t ht
  let F := density a c b k j (1/R) q z p v w
  let G := rate a c b k j (1/R) p v w
  have hder (s x : ℝ) : HasDerivAt (fun y => F y x) (G s x) s := by
    have h1 := (hp s x).2.1.hasDerivAt
    have h2 := (hv s x).2.1.hasDerivAt
    have h3 := (hw s x).2.1.hasDerivAt
    have h4 := (hp s x).2.2.1.hasDerivAt
    have h5 := (hw s x).2.2.1.hasDerivAt
    have h6 := (hp s x).2.2.2.hasDerivAt
    have h7 := (hv s x).2.2.2.hasDerivAt
    have h8 := (hw s x).2.2.2.hasDerivAt
    have H := (((((((((h4.pow 2).const_mul a).add ((h4.pow 2).const_mul c)).add ((h5.pow 2).const_mul a)).add ((h7.pow 2).const_mul b)).add ((((h6.add h2).add (h3.const_mul (1/R))).pow 2).const_mul k)).add (((h8.sub (h1.const_mul (1/R))).pow 2).const_mul j)).add_const (q^2)).add_const (z^2)).div_const 2
    convert H using 1 <;> first | rfl | (dsimp [G, rate, Dt]; ring)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (bound := fun _ => M) (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)) (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF t |>.intervalIntegrable _ _) (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable _ intervalIntegrable_const _).2
  · filter_upwards with x hx s hs'
    rw [uIoc_of_le hL.le] at hx
    exact hM (s,x) ⟨hs',hx.1.le,hx.2⟩
  · exact Eventually.of_forall fun x _ s _ => hder s x
