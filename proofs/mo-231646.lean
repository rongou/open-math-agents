import OMAStatements.S_mo_231646
import Mathlib
open OMA.S_mo_231646 Set Complex
private lemma negV (α β m x : ℝ) (ha : 0 < α) (hm : 0 < m) (hx : 0 < x) : (V α β m x).im < 0 := by
  unfold V
  simp [Complex.div_im, Complex.normSq_apply, -Complex.ofReal_mul, -Complex.ofReal_pow]
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_231646.main := by
  intro a b α β m ha hab hα hβ hm l y v w hy hv va vb he ⟨t, ht, hyt⟩
  by_contra! hl
  let F := fun x => (y x).re * (v x).im - (y x).im * (v x).re
  let D := fun x => (y x).re * (w x).im - (y x).im * (w x).re
  have hd (x) (h : x ∈ Icc a b) : HasDerivAt F (D x) x := by
    have yr := reCLM.hasFDerivAt.comp_hasDerivAt x (hy x h)
    have yi := imCLM.hasFDerivAt.comp_hasDerivAt x (hy x h)
    have vr := reCLM.hasFDerivAt.comp_hasDerivAt x (hv x h)
    have vi := imCLM.hasFDerivAt.comp_hasDerivAt x (hv x h)
    apply (((yr.mul vi).sub (yi.mul vr))).congr_deriv
    change (v x).re * (v x).im + (y x).re * (w x).im - ((v x).im * (v x).re + (y x).im * (w x).re) = _
    unfold D
    ring
  have form (x) (h : x ∈ Ioo a b) : D x = ((V α β m x).im - l.im) * ((y x).re^2 + (y x).im^2) := by
    have e := he x h
    have ew : w x = V α β m x * y x - l * y x := by linear_combination -e
    simp [D, ew, Complex.mul_re, Complex.mul_im]; ring
  have mono : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun x h => (hd x h).continuousAt.continuousWithinAt)
    · exact fun x h => (hd x (interior_subset h)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv, form x hx]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [negV α β m x hα hm (ha.trans hx.1)]) (by positivity)
  have eq0 (x) (h : x ∈ Ioo a b) : F x = 0 := by
    have h₁ := mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self h) h.1.le
    have h₂ := mono (Ioo_subset_Icc_self h) (right_mem_Icc.mpr hab.le) h.2.le
    simp [F,va,vb] at h₁ h₂ ⊢; linarith
  have ev : F =ᶠ[nhds t] fun _ => 0 := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (fun x hx => eq0 x hx)
  have hz := ev.deriv_eq
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv, deriv_const, form t ht] at hz
  have hp : 0 < (y t).re^2 + (y t).im^2 := by simpa [Complex.normSq_apply, pow_two] using Complex.normSq_pos.mpr hyt
  exact (ne_of_lt (mul_neg_of_neg_of_pos (by linarith [negV α β m t hα hm (ha.trans ht.1)] : (V α β m t).im - l.im < 0) hp)) hz
