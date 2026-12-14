import OMAStatements.S_mo_442224

/-!
Pólya's cone-area inequality and a two-function generalization.
Problem source: Sergei, https://mathoverflow.net/questions/442224 (CC BY-SA 4.0),
citing problem 230 of the 1957 Otto Dunkel Memorial Problem Book.
Formal statement credit: @connoranderson. Independent proof: @grp06.
The shorter proof by @gearashi factors the pointwise inequality and integrates
the derivative bound directly.
-/

open Set MeasureTheory
open scoped Topology

private theorem cone_pointwise (x y v w : ℝ)
    (hx : 0 < x) (hy : 0 ≤ y) (hv : 0 ≤ v) (ht : y * v ≤ x * w) :
    2 * (y * Real.sqrt (v^2 + w^2)) ≤
      w * Real.sqrt (x^2 + y^2) + y * ((x*v + y*w) / Real.sqrt (x^2 + y^2)) := by
  let r := Real.sqrt (x^2+y^2)
  let s := Real.sqrt (v^2+w^2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have hs2 : s^2 = v^2+w^2 := Real.sq_sqrt (by positivity)
  have hw : 0 ≤ w := nonneg_of_mul_nonneg_right ((mul_nonneg hy hv).trans ht) hx
  -- Clearing the radius and squaring leaves two nonnegative factors.
  have bound : 2*(y*s)*r ≤ w*(x^2+y^2)+y*(x*v+y*w) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (2*(y*s)*r)^2 = 4*y^2*(s^2*r^2) := by ring
      _ ≤ _ := by
        rw [hr2,hs2]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
          (show 0 ≤ w*x^3 + 3*v*x^2*y + 4*v*y^3 by positivity)]
  change 2*(y*s) ≤ w*r + y*((x*v+y*w)/r)
  apply (mul_le_mul_iff_left₀ hr).mp
  calc
    _ ≤ w*(x^2+y^2)+y*(x*v+y*w) := bound
    _ = _ := by rw [← hr2]; field_simp


private theorem cone_two_functions (a : ℝ) (x y v w : ℝ → ℝ)
    (ha : 0 < a) (_hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hx : OMA.S_mo_442224.regular a x v) (hy : OMA.S_mo_442224.regular a y w)
    (hslope : ∀ t ∈ Ioo 0 a, 0 < x t ∧ 0 ≤ y t ∧ 0 ≤ v t ∧ y t*v t ≤ x t*w t) :
    2 * (∫ t in (0:ℝ)..a, y t * Real.sqrt ((v t)^2 + (w t)^2)) ≤
      y a * Real.sqrt ((x a)^2 + (y a)^2) := by
  obtain ⟨hxc,hvc,hxd⟩ := hx
  obtain ⟨hyc,hwc,hyd⟩ := hy
  let r (t : ℝ) := Real.sqrt ((x t)^2+(y t)^2)
  let d (t : ℝ) := w t * r t + y t * ((x t*v t + y t*w t)/r t)
  let g (t : ℝ) := y t * Real.sqrt ((v t)^2+(w t)^2)
  have hc : ContinuousOn (fun t => y t*r t) (Icc 0 a) :=
    hyc.mul ((hxc.pow 2).add (hyc.pow 2)).sqrt
  have hg : ContinuousOn (fun t => 2*g t) (Icc 0 a) :=
    continuousOn_const.mul (hyc.mul ((hvc.pow 2).add (hwc.pow 2)).sqrt)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt (fun u => y u*r u) (d t) t := by
    have hs : 0 < (x t)^2+(y t)^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (hslope t ht).1) (sq_nonneg _)
    apply (hyd t ht).fun_mul
    convert (((hxd t ht).pow 2).fun_add ((hyd t ht).pow 2)).sqrt hs.ne' using 1
    all_goals first | rfl | (simp [r]; ring)
  have bound := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ha.le hc
    (fun t ht => (hd t ht).hasDerivWithinAt) (hg.integrableOn_Icc)
    (fun t ht => cone_pointwise (x t) (y t) (v t) (w t)
      (hslope t ht).1 (hslope t ht).2.1 (hslope t ht).2.2.1 (hslope t ht).2.2.2)
  simpa only [intervalIntegral.integral_const_mul, g, r, hy0, zero_mul, sub_zero] using bound


theorem OMA.solution : type_of% @OMA.S_mo_442224.main := by
  constructor
  · intro a b f p q ha _hb hf0 hfa hf hnonneg hq
    have hpmono : MonotoneOn p (Icc 0 a) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := q) (convex_Icc 0 a) hf.2.1
      · rw [interior_Icc]
        exact fun t ht => (hq t ht).1.hasDerivWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hq t ht).2
    have hslope : ∀ t ∈ Ioo 0 a, f t ≤ t * p t := by
      intro t ht
      have hc : ContinuousOn f (Icc 0 t) :=
        hf.1.mono fun u hu => ⟨hu.1, hu.2.trans ht.2.le⟩
      have hder : ∀ u ∈ Ioo 0 t, HasDerivAt f (p u) u :=
        fun u hu => hf.2.2 u ⟨hu.1, hu.2.trans ht.2⟩
      obtain ⟨c, hc', heq⟩ := exists_hasDerivAt_eq_slope f p ht.1 hc hder
      have hle : p c ≤ p t :=
        hpmono ⟨hc'.1.le, hc'.2.le.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hc'.2.le
      simp only [hf0, sub_zero] at heq
      rw [heq] at hle
      simpa only [mul_comm (p t) t] using (div_le_iff₀ ht.1).mp hle
    have hId : OMA.S_mo_442224.regular a (fun t : ℝ => t) (fun _ => 1) :=
      ⟨continuousOn_id, continuousOn_const, fun t _ => hasDerivAt_id t⟩
    simpa [hfa] using
      (cone_two_functions a (fun t => t) f (fun _ => 1) p ha rfl hf0 hId hf
        (fun t ht => ⟨ht.1, hnonneg t ⟨ht.1.le, ht.2.le⟩, zero_le_one,
          by simpa only [mul_one] using hslope t ht⟩))
  · exact cone_two_functions
