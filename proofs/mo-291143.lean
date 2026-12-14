import OMAStatements.S_mo_291143
import Mathlib

-- Problem: mo-291143
-- Upstream: https://mathoverflow.net/questions/291143
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_291143

open Set OMA.S_mo_291143
open scoped ENNReal

private theorem proj_inner (u z : ℂ) :
    projection u z = inner ℝ u z := by
  rw [Complex.inner]
  simp [projection, Complex.mul_re]
  ring

private theorem proj_cont (u : ℂ) : Continuous (projection u) := by
  rw [show projection u = (fun z => inner ℝ u z) from funext (proj_inner u)]
  exact continuous_const.inner continuous_id

private theorem proj_add (u x y : ℂ) :
    projection u (x + y) = projection u x + projection u y := by
  simp [proj_inner, inner_add_right]

private theorem proj_smul (u x : ℂ) (a : ℝ) :
    projection u (a • x) = a * projection u x := by
  rw [proj_inner, proj_inner, real_inner_smul_right]

private theorem proj_neg (u z : ℂ) : projection (-u) z = -projection u z := by
  simp [projection]
  ring

private theorem proj_self (u : Circle) : projection u u = 1 := by
  rw [proj_inner, real_inner_self_eq_norm_sq, Circle.norm_coe]
  norm_num

private theorem proj_le_norm (u : Circle) (z : ℂ) : projection u z ≤ ‖z‖ := by
  simpa [proj_inner, Circle.norm_coe] using real_inner_le_norm (u : ℂ) z

private theorem unit_sq (u : Circle) :
    (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
  simpa [Complex.normSq_apply] using Circle.normSq_coe u

private theorem contact_proj (h k : Circle → ℝ) (u : Circle) :
    projection u (contact h k u) = h u := by
  simp only [projection, contact, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination h u * unit_sq u

private theorem frame_reconstruction (p : Circle → ℂ) :
    contact (fun u => projection u (p u))
      (fun u => projection (Complex.I * (u : ℂ)) (p u)) = p := by
  funext u
  apply Complex.ext <;>
    simp only [contact, projection, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · linear_combination (p u).re * unit_sq u
  · linear_combination (p u).im * unit_sq u

private theorem interior_buffer {K : Set ℂ} {c : ℂ} (hc : c ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Circle, c + r • (u : ℂ) ∈ K := by
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  refine ⟨d / 2, by linarith, fun u => interior_subset (hsub ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < d / 2), Circle.norm_coe, mul_one]
  linarith

private theorem interior_bound {K : Set ℂ} {c : ℂ} (hc : c ∈ interior K)
    (p : Circle → ℂ)
    (hp : ∀ u : Circle, p u ∈ K ∧ ∀ z ∈ K, projection u z ≤ projection u (p u)) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Circle, projection u c + r ≤ projection u (p u) := by
  obtain ⟨r, hr, hball⟩ := interior_buffer hc
  refine ⟨r, hr, fun u => ?_⟩
  have hh := (hp u).2 _ (hball u)
  rw [proj_add, proj_smul, proj_self, mul_one] at hh
  exact hh

private theorem no_interior_max {K : Set ℂ} {z : ℂ} (u : Circle)
    (hz : ∀ w ∈ K, projection u w ≤ projection u z) :
    z ∉ interior K := by
  intro hint
  obtain ⟨r, hr, hball⟩ := interior_buffer hint
  have hb := hz _ (hball u)
  rw [proj_add, proj_smul, proj_self, mul_one] at hb
  linarith

private theorem unique_max {K : Set ℂ} (hs : StrictConvex ℝ K) (u : Circle)
    {p z : ℂ} (hp : p ∈ K) (hz : z ∈ K)
    (hm : ∀ w ∈ K, projection u w ≤ projection u p)
    (he : projection u z = projection u p) : z = p := by
  by_contra hne
  have hmid := hs hz hp hne (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  apply no_interior_max u _ hmid
  intro w hw
  rw [proj_add, proj_smul, proj_smul, he]
  linarith [hm w hw]

private theorem isolation {K : Set ℂ} (hc : IsCompact K) (hs : StrictConvex ℝ K)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z ∈ K, ‖z‖ ≤ M)
    (u : Circle) {p : ℂ} (hp : p ∈ K)
    (hm : ∀ z ∈ K, projection u z ≤ projection u p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      ‖z - p‖ ≤ ε + C * (projection u p - projection u z) := by
  let A : Set ℂ := K ∩ {z | ε ≤ ‖z - p‖}
  have hAc : IsCompact A :=
    hc.inter_right (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
  by_cases hA : A.Nonempty
  · obtain ⟨w, hw, hmax⟩ := hAc.exists_isMaxOn hA (proj_cont u).continuousOn
    have hgap : 0 < projection u p - projection u w := by
      have hle := hm w hw.1
      have hne : w ≠ p := by
        intro he
        have hh := hw.2
        change ε ≤ ‖w - p‖ at hh
        simp [he] at hh
        linarith
      exact sub_pos.mpr (lt_of_le_of_ne hle (fun he => hne (unique_max hs u hp hw.1 hm he)))
    let C := 2 * M / (projection u p - projection u w)
    have hC : 0 ≤ C := div_nonneg (by positivity) hgap.le
    refine ⟨C, hC, fun z hz => ?_⟩
    by_cases hzA : z ∈ A
    · have hle := isMaxOn_iff.mp hmax z hzA
      have hmul : C * (projection u p - projection u w) = 2 * M :=
        div_mul_cancel₀ _ hgap.ne'
      have hmul' := mul_le_mul_of_nonneg_left (show projection u p - projection u w ≤
        projection u p - projection u z by linarith) hC
      have hn := norm_sub_le z p
      linarith [hb z hz, hb p hp]
    · have hn : ‖z - p‖ < ε := lt_of_not_ge (fun h => hzA ⟨hz, h⟩)
      have hh := mul_nonneg hC (sub_nonneg.mpr (hm z hz))
      linarith
  · refine ⟨0, le_rfl, fun z hz => ?_⟩
    have hn : ‖z - p‖ < ε := lt_of_not_ge (fun h => hA ⟨z, hz, h⟩)
    simpa using hn.le

private theorem normalized_functional (L : ℂ →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (u : Circle) (a : ℝ), 0 < a ∧ ∀ z : ℂ, L z = a * projection u z := by
  let w := (InnerProductSpace.toDual ℝ ℂ).symm L
  have hw : w ≠ 0 := by
    intro he
    apply hL
    have he' := congrArg (InnerProductSpace.toDual ℝ ℂ) he
    simpa [w] using he'
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
  refine ⟨u, ‖w‖, hn, fun z => ?_⟩
  rw [proj_inner]
  change L z = ‖w‖ * inner ℝ (‖w‖⁻¹ • w) z
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm

private theorem hull_proj {p : Circle → ℂ} {h : Circle → ℝ}
    (hh : ∀ u v : Circle, projection u (p v) ≤ h u) (u : Circle) :
    ∀ z ∈ closedConvexHull ℝ (range p), projection u z ≤ h u := by
  let H : Set ℂ := {z | projection u z ≤ h u}
  have hv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change projection u x ≤ h u at hx
    change projection u y ≤ h u at hy
    change projection u (a • x + b • y) ≤ h u
    rw [proj_add, proj_smul, proj_smul]
    calc
      _ ≤ a * h u + b * h u := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  exact fun z hz => closedConvexHull_min (by rintro _ ⟨v,rfl⟩; exact hh u v)
    hv (isClosed_le (proj_cont u) continuous_const) hz

private theorem hull_isolation {p : Circle → ℂ} {h : Circle → ℝ} (u : Circle)
    {ε C : ℝ}
    (hh : ∀ v : Circle, ‖p v - p u‖ ≤ ε + C * (h u - projection u (p v))) :
    ∀ z ∈ closedConvexHull ℝ (range p),
      ‖z - p u‖ ≤ ε + C * (h u - projection u z) := by
  let H : Set ℂ := {z | ‖z - p u‖ ≤ ε + C * (h u - projection u z)}
  have hv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change ‖x - p u‖ ≤ ε + C * (h u - projection u x) at hx
    change ‖y - p u‖ ≤ ε + C * (h u - projection u y) at hy
    change ‖a • x + b • y - p u‖ ≤ ε + C * (h u - projection u (a • x + b • y))
    have he : a • x + b • y - p u = a • (x - p u) + b • (y - p u) := by
      rw [smul_sub, smul_sub]
      have h := congrArg (fun r : ℝ => r • p u) hab
      rw [add_smul, one_smul] at h
      calc
        _ = a • x + b • y - (a • p u + b • p u) := by rw [h]
        _ = _ := by abel
    rw [he, proj_add, proj_smul, proj_smul]
    calc
      _ ≤ ‖a • (x - p u)‖ + ‖b • (y - p u)‖ := norm_add_le _ _
      _ = a * ‖x - p u‖ + b * ‖y - p u‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
          abs_of_nonneg hb]
      _ ≤ a * (ε + C * (h u - projection u x)) +
          b * (ε + C * (h u - projection u y)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by linear_combination (ε + C * h u) * hab
  have hc : IsClosed H := isClosed_le ((continuous_id.sub continuous_const).norm)
    (continuous_const.add (continuous_const.mul (continuous_const.sub (proj_cont u))))
  exact fun z hz => closedConvexHull_min (by rintro _ ⟨v,rfl⟩; exact hh v) hv hc hz

private theorem hull_ball {p : Circle → ℂ} {h : Circle → ℝ}
    (he : ∀ u : Circle, projection u (p u) = h u)
    {c : ℂ} {r : ℝ} (hb : ∀ u : Circle, projection u c + r ≤ h u) :
    Metric.ball c r ⊆ closedConvexHull ℝ (range p) := by
  intro z hz
  by_contra hzK
  obtain ⟨L, b, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_closedConvexHull (𝕜 := ℝ) (s := range p))
      isClosed_closedConvexHull hzK
  have hL : L ≠ 0 := by
    intro hzero
    have h := hlt (p 1) (subset_closedConvexHull (𝕜 := ℝ) (mem_range_self 1))
    simp [hzero] at h hgt
    linarith
  obtain ⟨u,a,ha,hLa⟩ := normalized_functional L hL
  have h := (hlt (p u) (subset_closedConvexHull (𝕜 := ℝ) (mem_range_self u))).trans hgt
  rw [hLa, hLa, he] at h
  have h' := lt_of_mul_lt_mul_left h ha.le
  have hnorm := proj_le_norm u (z - c)
  have hz' : ‖z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hsum := proj_add u (z - c) c
  rw [sub_add_cancel] at hsum
  linarith [hb u]

private theorem realized_to_scalar {f : ℝ → ℝ} (hf : Realized f) : ScalarCriterion f := by
  obtain ⟨K, p, hK, hS, ⟨c,hc⟩, hp, hlen, hsurj, hwidth⟩ := hf
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  have hM' : 0 ≤ M := (norm_nonneg (p 1)).trans (hM _ (hp 1).1)
  let h : Circle → ℝ := fun u => projection u (p u)
  let k : Circle → ℝ := fun u => projection (Complex.I * (u : ℂ)) (p u)
  have he : contact h k = p := frame_reconstruction p
  obtain ⟨r,hr,hball⟩ := interior_bound hc p hp
  refine ⟨h,k,⟨M,hM',?_⟩,⟨c,r,hr,hball⟩,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact fun u => hM _ (hp u).1
  · rw [he]
    exact fun u v => (hp u).2 _ (hp v).1
  · rw [he]
    intro u ε hε
    obtain ⟨C,hC,hi⟩ := isolation hK hS hM' hM u (hp u).1 (hp u).2 ε hε
    exact ⟨C,hC,fun v => hi _ (hp v).1⟩
  · rwa [he]
  · rwa [he]
  · rw [he]
    exact hwidth

private theorem scalar_to_realized {f : ℝ → ℝ} (hf : ScalarCriterion f) : Realized f := by
  obtain ⟨h,k,⟨M,hM,hbound⟩,⟨c,r,hr,hball⟩,hproj,hiso,hlen,hsurj,hwidth⟩ := hf
  let p := contact h k
  let K := closedConvexHull ℝ (range p)
  have hcv : Convex ℝ K := convex_closedConvexHull
  have hcl : IsClosed K := isClosed_closedConvexHull
  have hmem : ∀ u : Circle, p u ∈ K := fun u => subset_closedConvexHull (𝕜 := ℝ) (mem_range_self u)
  have hcp : ∀ u : Circle, projection u (p u) = h u := contact_proj h k
  have hsup : ∀ u : Circle, ∀ z ∈ K, projection u z ≤ h u := hull_proj hproj
  have hb : K ⊆ Metric.closedBall 0 M := closedConvexHull_min
    (by rintro _ ⟨u,rfl⟩; simpa [Metric.mem_closedBall,dist_zero_right] using hbound u)
    (convex_closedBall _ _) Metric.isClosed_closedBall
  have hcompact : IsCompact K := (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset hcl hb
  have hin : (interior K).Nonempty := ⟨c, interior_maximal (hull_ball hcp hball)
    Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  have huniq : ∀ (u : Circle) (z : ℂ), z ∈ K → projection u z = h u → z = p u := by
    intro u z hz he
    by_contra hne
    have hpos : 0 < ‖z - p u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨C,_,hC⟩ := hiso u (‖z - p u‖ / 2) (by linarith)
    have hle := hull_isolation (p := p) (h := h) u hC z hz
    rw [he, sub_self, mul_zero, add_zero] at hle
    linarith
  have hstrict : StrictConvex ℝ K := by
    intro x hx y hy hxy a b ha hb hab
    by_contra hnot
    let z := a • x + b • y
    have hz : z ∈ K := hcv hx hy ha.le hb.le hab
    obtain ⟨L,hL,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hcv hnot hin
    obtain ⟨u,d,hd,hdu⟩ := normalized_functional L hL
    have hle := hmax (p u) (hmem u)
    rw [hdu, hdu, hcp] at hle
    have he : projection u z = h u := (hsup u z hz).antisymm
      (le_of_mul_le_mul_left hle hd)
    change projection u (a • x + b • y) = h u at he
    rw [proj_add, proj_smul, proj_smul] at he
    have hxle := hsup u x hx
    have hyle := hsup u y hy
    have hxe : projection u x = h u := by
      by_contra hne
      have hxlt := lt_of_le_of_ne hxle hne
      have hh := mul_lt_mul_of_pos_left hxlt ha
      have hh' := mul_le_mul_of_nonneg_left hyle hb.le
      have hsum : a * h u + b * h u = h u := by rw [← add_mul, hab, one_mul]
      linarith
    have hye : projection u y = h u := by
      by_contra hne
      have hylt := lt_of_le_of_ne hyle hne
      have hh := mul_lt_mul_of_pos_left hylt hb
      have hh' := mul_le_mul_of_nonneg_left hxle ha.le
      have hsum : a * h u + b * h u = h u := by rw [← add_mul, hab, one_mul]
      linarith
    exact hxy ((huniq u x hx hxe).trans (huniq u y hy hye).symm)
  refine ⟨K,p,hcompact,hstrict,hin,fun u => ⟨hmem u,fun z hz => ?_⟩,hlen,hsurj,fun t ht => ?_⟩
  · rw [hcp]
    exact hsup u z hz
  · rw [hcp, hcp]
    exact hwidth t ht

private theorem antipodal_exp (t : ℝ) :
    Circle.exp (t + Real.pi) = -Circle.exp t := by
  apply Circle.ext
  rw [Circle.coe_neg, Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi,
    Complex.exp_pi_mul_I, mul_neg_one]

private theorem antipodal_contacts {K : Set ℂ} {p : Circle → ℂ}
    (hint : (interior K).Nonempty)
    (hp : ∀ u : Circle, p u ∈ K ∧ ∀ z ∈ K, projection u z ≤ projection u (p u))
    (u : Circle) : p u ≠ p (-u) := by
  obtain ⟨c,hc⟩ := hint
  obtain ⟨r,hr,hb⟩ := interior_bound hc p hp
  intro he
  have h1 := hb u
  have h2 := hb (-u)
  rw [← he, Circle.coe_neg, proj_neg, proj_neg] at h2
  linarith

private theorem arc_bound {p : Circle → ℂ} (hlen : arc p (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) : arc p t ≤ 1 := by
  rw [← hlen]
  exact eVariationOn.mono _ (Icc_subset_Icc le_rfl ht.2)

private theorem arc_mem {p : Circle → ℂ} (hlen : arc p (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    (arc p t).toReal ∈ Icc (0 : ℝ) 1 := by
  have h := arc_bound hlen ht
  have hfin : arc p t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using (ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top).mpr h

private theorem arc_lt {p : Circle → ℂ} (hlen : arc p (2 * Real.pi) = 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 * Real.pi))
    (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) (hst : s ≤ t)
    (hp : p (Circle.exp s) ≠ p (Circle.exp t)) :
    (arc p s).toReal < (arc p t).toReal := by
  let g : ℝ → ℂ := fun a => p (Circle.exp a)
  have hsum : arc p s + eVariationOn g (Icc s t) = arc p t := by
    unfold arc
    rw [← eVariationOn.union g (isGreatest_Icc hs.1) (isLeast_Icc hst),
      Icc_union_Icc_eq_Icc hs.1 hst]
  have hpos : 0 < eVariationOn g (Icc s t) := by
    refine lt_of_lt_of_le (edist_pos.mpr hp) ?_
    exact eVariationOn.edist_le g ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩
  have hfinS : arc p s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (arc_bound hlen hs)
  have hfinT : arc p t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (arc_bound hlen ht)
  apply (ENNReal.toReal_lt_toReal hfinS hfinT).mpr
  rw [← hsum]
  exact ENNReal.lt_add_right hfinS hpos.ne'

private theorem repeated_value {f : ℝ → ℝ} (hf : Realized f) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, x ≠ y ∧ f x = f y := by
  obtain ⟨K,p,_,_,hint,hp,hlen,hsurj,hwidth⟩ := hf
  intro x hx
  obtain ⟨t,ht,rfl⟩ := hsurj hx
  have hpne : ∀ a : ℝ, p (Circle.exp a) ≠ p (Circle.exp (a + Real.pi)) := by
    intro a
    rw [antipodal_exp]
    exact antipodal_contacts hint hp (Circle.exp a)
  have hsame : ∀ a : ℝ, a ∈ Icc (0 : ℝ) (2 * Real.pi) →
      a + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) →
      f (arc p a).toReal = f (arc p (a + Real.pi)).toReal := by
    intro a ha hb
    rw [hwidth a ha, hwidth (a + Real.pi) hb]
    rw [antipodal_exp (a + Real.pi), antipodal_exp a, neg_neg]
    ring
  by_cases h : t ≤ Real.pi
  · have ht' : t + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩
    exact ⟨_, arc_mem hlen ht', (arc_lt hlen ht ht' (by linarith [Real.pi_pos]) (hpne t)).ne,
      hsame t ht ht'⟩
  · have ht' : t - Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
    have he : t - Real.pi + Real.pi = t := by ring
    have htt : t - Real.pi + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := by rw [he]; exact ht
    have hh := arc_lt hlen ht' htt (by linarith [Real.pi_pos]) (hpne (t - Real.pi))
    rw [he] at hh
    have hw := hsame (t - Real.pi) ht' htt
    rw [he] at hw
    exact ⟨_, arc_mem hlen ht', hh.ne', hw.symm⟩

end OMA.Aux_mo_291143

theorem OMA.solution : type_of% @OMA.S_mo_291143.main := by
  intro f
  exact ⟨⟨OMA.Aux_mo_291143.realized_to_scalar, OMA.Aux_mo_291143.scalar_to_realized⟩,
    OMA.Aux_mo_291143.repeated_value⟩
