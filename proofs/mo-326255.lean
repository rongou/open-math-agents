import OMAStatements.S_mo_326255
import Mathlib
open Set
private lemma zeroSlope {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) (he : f a = f b) : ∃ t ∈ Ioo a b, deriv f t = 0 := by
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope f hab (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  exact ⟨t,ht,by simpa [he] using h⟩
private lemma quadD (A B x : ℝ) : HasDerivAt (fun t : ℝ => A*t^2+B*t) (2*A*x+B) x := by
  rw [show 2*A*x+B = A*((2:ℝ)*x^(2-1:ℕ)*1)+B*1 by ring]
  exact (((hasDerivAt_id x).pow 2).const_mul A).add ((hasDerivAt_id x).const_mul B)
private lemma quadDD (A B x : ℝ) : HasDerivAt (fun t : ℝ => 2*A*t+B) (2*A) x := by simpa using (((hasDerivAt_id x).const_mul (2*A)).add_const B)

theorem OMA.solution : type_of% @OMA.S_mo_326255.main := by
  intro h c b m M hc hb base vert horiz
  have bounds (x : ℝ) (hx : x ∈ Icc (-c) c) : m*b^2 ≤ 2*h x b ∧ 2*h x b ≤ M*b^2 := by
    let A := h x b / b^2
    let g := fun t => h x t - (A*t^2+0*t)
    let v := fun t => deriv (h x) t - (2*A*t+0)
    have d (t) (ht : t ∈ Icc 0 b) : HasDerivAt g (v t) t := (vert x hx t ht).1.hasDerivAt.fun_sub (quadD A 0 t)
    have e (t) (ht : t ∈ Icc 0 b) := (vert x hx t ht).2.1.hasDerivAt.fun_sub (quadDD A 0 t)
    obtain ⟨s,hs,hs'⟩ := zeroSlope hb (fun t ht => (d t ht).differentiableAt) (show g 0 = g b by dsimp [g,A]; rw [(base x hx).1]; field_simp; ring)
    have vs : v s = 0 := (d s (Ioo_subset_Icc_self hs)).deriv.symm.trans hs'
    have inc : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc le_rfl hs.2.le
    obtain ⟨t,ht,ht'⟩ := zeroSlope hs.1 (fun t ht => (e t (inc ht)).differentiableAt) (show v 0 = v s by rw [vs]; simp [v,(base x hx).2])
    have eqn := (e t (inc (Ioo_subset_Icc_self ht))).deriv.symm.trans ht'
    have hp := (vert x hx t (inc (Ioo_subset_Icc_self ht))).2.2
    have ha : A*b^2 = h x b := by dsimp [A]; field_simp
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hp.1 (sq_nonneg b),mul_le_mul_of_nonneg_right hp.2 (sq_nonneg b), congrArg (fun r => r*b^2) eqn]
  let f := fun x => h x b
  let A := (f c + f (-c) - 2*f 0)/(2*c^2)
  let B := (f c - f (-c))/(2*c)
  let g := fun t => f t - (A*t^2+B*t)
  let v := fun t => deriv f t - (2*A*t+B)
  have d (t) (ht : t ∈ Icc (-c) c) : HasDerivAt g (v t) t := (horiz t ht).1.hasDerivAt.fun_sub (quadD A B t)
  have e (t) (ht : t ∈ Icc (-c) c) := (horiz t ht).2.hasDerivAt.fun_sub (quadDD A B t)
  have hneg : -c < 0 := neg_neg_of_pos hc
  obtain ⟨u,hu,hu'⟩ := zeroSlope hneg (fun t ht => (d t ⟨ht.1,ht.2.trans hc.le⟩).differentiableAt) (show g (-c) = g 0 by dsimp [g,A,B]; field_simp; ring)
  obtain ⟨w,hw,hw'⟩ := zeroSlope hc (fun t ht => (d t ⟨hneg.le.trans ht.1,ht.2⟩).differentiableAt) (show g 0 = g c by dsimp [g,A,B]; field_simp; ring)
  have inc : Icc u w ⊆ Icc (-c) c := Icc_subset_Icc hu.1.le hw.2.le
  have huw := hu.2.trans hw.1
  obtain ⟨t,ht,ht'⟩ := zeroSlope huw (fun t ht => (e t (inc ht)).differentiableAt) (show v u = v w by rw [← (d u (inc (left_mem_Icc.mpr huw.le))).deriv, ← (d w (inc (right_mem_Icc.mpr huw.le))).deriv, hu',hw'])
  have ht0 := inc (Ioo_subset_Icc_self ht)
  refine ⟨t,ht0, (le_div_iff₀ (sq_pos_of_pos hc)).2 ?_⟩
  have eqn := (e t ht0).deriv.symm.trans ht'
  change deriv (deriv f) t - 2*A = 0 at eqn
  have ha : A*(2*c^2) = f c + f (-c) - 2*f 0 := by dsimp [A]; field_simp
  dsimp [f] at ha eqn
  nlinarith [(bounds c ⟨by linarith, le_rfl⟩).2, (bounds (-c) ⟨le_rfl,by linarith⟩).2, (bounds 0 ⟨hneg.le,hc.le⟩).1, congrArg (fun r => r*c^2) eqn]
