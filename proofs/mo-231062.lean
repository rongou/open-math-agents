import OMAStatements.S_mo_231062

/- References:
Manfred Weis, Least Width of Planar Unimodal Curves with Unit Diameter, MathOverflow (2016), https://mathoverflow.net/questions/231062
-/


namespace Lens231062
open Set
open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

lemma pt_eta (z : Plane) : pt (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

lemma pt_neg (x y : ℝ) : -pt x y = pt (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

lemma dist_sq (z w : Plane) :
    dist z w ^ 2 = (z 0 - w 0)^2 + (z 1 - w 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  change ‖z 0 - w 0‖ ^ 2 + ‖z 1 - w 1‖ ^ 2 = _
  simp [Real.norm_eq_abs]

abbrev band : Set ℝ := Icc (-12) 12
noncomputable def q (x : ℝ) : ℝ := Real.sqrt (169 - x^2)

lemma q_cont : Continuous q := by unfold q; fun_prop

lemma q_sq {x : ℝ} (hx : x ∈ band) : (q x)^2 = 169 - x^2 := by
  change -12 ≤ x ∧ x ≤ 12 at hx
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (show 0 ≤ x + 12 by linarith [hx.1])
    (show 0 ≤ 12 - x by linarith [hx.2])]

lemma q_bounds {x : ℝ} (hx : x ∈ band) : 5 ≤ q x ∧ q x ≤ 13 := by
  have hsq := q_sq hx
  have hq : 0 ≤ q x := Real.sqrt_nonneg _
  change -12 ≤ x ∧ x ≤ 12 at hx
  constructor
  · by_contra! h
    nlinarith [mul_pos (show 0 < 5 + q x by linarith) (show 0 < 5 - q x by linarith),
      mul_nonneg (show 0 ≤ x + 12 by linarith [hx.1]) (show 0 ≤ 12 - x by linarith [hx.2])]
  · by_contra! h
    nlinarith [sq_nonneg x, mul_pos (show 0 < q x + 13 by linarith)
      (show 0 < q x - 13 by linarith)]

lemma q_even (x : ℝ) : q (-x) = q x := by simp [q]

lemma q_eq_five {x : ℝ} (hx : x ∈ band) (h : q x = 5) : x = -12 ∨ x = 12 := by
  have hs := q_sq hx
  rw [h] at hs
  have : (x + 12) * (x - 12) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h₁ | h₂
  · left; linarith
  · right; linarith

lemma q_concave : ConcaveOn ℝ band q := by
  have hc : Convex ℝ band := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  change a * q x + b * q y ≤ q (a * x + b * y)
  have hz : a * x + b * y ∈ band := hc hx hy ha hb hab
  have hsum (w : ℝ) (hw : w ∈ band) : w^2 + (q w)^2 = 169 := by linarith [q_sq hw]
  have hid :
      (a*x+b*y)^2 + (a*q x+b*q y)^2 + a*b*((x-y)^2+(q x-q y)^2) =
        (a+b)*(a*(x^2+(q x)^2)+b*(y^2+(q y)^2)) := by ring
  rw [hsum x hx, hsum y hy, hab, one_mul, ← add_mul, hab, one_mul] at hid
  have h₁ := mul_nonneg (mul_nonneg ha hb) (show 0 ≤ (x-y)^2+(q x-q y)^2 by positivity)
  have h₂ : 0 ≤ q (a*x+b*y) := Real.sqrt_nonneg _
  have h₃ : 0 ≤ a*q x+b*q y :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))
  by_contra! h
  nlinarith [hsum _ hz, mul_pos (show 0 < a*q x+b*q y - q (a*x+b*y) by linarith)
    (show 0 < a*q x+b*q y + q (a*x+b*y) by linarith)]

lemma q_lip {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) (hxy : x ≤ y) :
    |q x - q y| ≤ (12/5) * (y-x) := by
  have he : (q x-q y)*(q x+q y) = (y-x)*(y+x) := by nlinarith [q_sq hx, q_sq hy]
  have hlow : 10 ≤ q x + q y := by linarith [(q_bounds hx).1, (q_bounds hy).1]
  have hhigh : |y+x| ≤ 24 := by
    rw [abs_le]
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hv := congrArg abs he
  have hyx : 0 ≤ y-x := sub_nonneg.mpr hxy
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q x+q y by linarith), abs_of_nonneg hyx] at hv
  linarith [mul_le_mul_of_nonneg_left hlow (abs_nonneg (q x-q y)),
    mul_le_mul_of_nonneg_left hhigh hyx]

lemma concave_between {f : ℝ → ℝ} {x y z : ℝ}
    (hf : ConcaveOn ℝ band f) (hx : x ∈ band) (hz : z ∈ band)
    (hxy : x ≤ y) (hyz : y ≤ z) : min (f x) (f z) ≤ f y := by
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact min_le_left _ _
  have hd : 0 < z-x := by linarith
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hyz) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy.le) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hy : a*x+b*z=y := by dsimp [a,b]; field_simp; ring
  have h := hf.2 hx hz ha hb hab
  change a*f x+b*f z ≤ f (a*x+b*z) at h
  rw [hy] at h
  calc
    min (f x) (f z) = (a+b)*min (f x) (f z) := by rw [hab, one_mul]
    _ ≤ a*f x+b*f z := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    _ ≤ f y := h

lemma concave_sides {f : ℝ → ℝ} {m : ℝ}
    (hf : ConcaveOn ℝ band f) (hm : m ∈ band) (hmax : ∀ x ∈ band, f x ≤ f m) :
    MonotoneOn f (Icc (-12) m) ∧ AntitoneOn f (Icc m 12) := by
  constructor
  · intro x hx y hy hxy
    have hx' : x ∈ band := ⟨hx.1, hx.2.trans hm.2⟩
    simpa only [min_eq_left (hmax x hx')] using concave_between hf hx' hm hxy hy.2
  · intro x hx y hy hxy
    have hy' : y ∈ band := ⟨hm.1.trans hy.1, hy.2⟩
    simpa only [min_eq_right (hmax y hy')] using concave_between hf hm hy' hx.1 hxy

noncomputable def upper (x : ℝ) : Plane := pt x (q x - 5)
noncomputable def lower (x : ℝ) : Plane := pt x (5 - q x)

lemma dist_upper_sides {a : ℝ} (ha : a ∈ band) :
    AntitoneOn (fun x => dist (upper a) (upper x)) (Icc (-12) a) ∧
      MonotoneOn (fun x => dist (upper a) (upper x)) (Icc a 12) := by
  let f : ℝ → ℝ := fun x => a*x+q a*q x
  have hf : ConcaveOn ℝ band f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    have hc := q_concave.2 hx hy hu hv huv
    change u*q x+v*q y ≤ q (u*x+v*y) at hc
    change u*(a*x+q a*q x)+v*(a*y+q a*q y) ≤
      a*(u*x+v*y)+q a*q (u*x+v*y)
    have hqa : 0 ≤ q a := Real.sqrt_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hc hqa]
  have he {x : ℝ} (hx : x ∈ band) : dist (upper a) (upper x)^2 = 338 - 2*f x := by
    rw [dist_sq]
    simp only [upper, pt_zero, pt_one, f]
    nlinarith only [q_sq ha, q_sq hx]
  have hmax : ∀ x ∈ band, f x ≤ f a := by
    intro x hx
    have h := he ha
    rw [dist_self] at h
    nlinarith only [he hx, h, sq_nonneg (dist (upper a) (upper x))]
  obtain ⟨hmono, hanti⟩ := concave_sides hf ha hmax
  constructor
  · intro x hx y hy hxy
    have h := hmono hx hy hxy
    have hx' : x ∈ band := ⟨hx.1, hx.2.trans ha.2⟩
    have hy' : y ∈ band := ⟨hy.1, hy.2.trans ha.2⟩
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [he hx', he hy', h])
  · intro x hx y hy hxy
    have h := hanti hx hy hxy
    have hx' : x ∈ band := ⟨ha.1.trans hx.1, hx.2⟩
    have hy' : y ∈ band := ⟨ha.1.trans hy.1, hy.2⟩
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [he hx', he hy', h])

lemma dist_lower_peak {a : ℝ} (ha : a ∈ band) :
    ∃ m ∈ band, MonotoneOn (fun x => dist (upper a) (lower x)) (Icc (-12) m) ∧
      AntitoneOn (fun x => dist (upper a) (lower x)) (Icc m 12) := by
  let f : ℝ → ℝ := fun x => -2*a*x+2*(q a-10)*q x
  have he {x : ℝ} (hx : x ∈ band) :
      dist (upper a) (lower x)^2 = a^2+(q a-10)^2+169+f x := by
    rw [dist_sq]
    simp only [upper, lower, pt_zero, pt_one, f]
    nlinarith only [q_sq hx]
  suffices h : ∃ m ∈ band, MonotoneOn f (Icc (-12) m) ∧ AntitoneOn f (Icc m 12) by
    obtain ⟨m, hm, hmono, hanti⟩ := h
    refine ⟨m, hm, ?_, ?_⟩
    · intro x hx y hy hxy
      have h := hmono hx hy hxy
      have hx' : x ∈ band := ⟨hx.1, hx.2.trans hm.2⟩
      have hy' : y ∈ band := ⟨hy.1, hy.2.trans hm.2⟩
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [he hx', he hy', h])
    · intro x hx y hy hxy
      have h := hanti hx hy hxy
      have hx' : x ∈ band := ⟨hm.1.trans hx.1, hx.2⟩
      have hy' : y ∈ band := ⟨hm.1.trans hy.1, hy.2⟩
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [he hx', he hy', h])
  by_cases hq : 10 ≤ q a
  · have hf : ConcaveOn ℝ band f := by
      refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy u v hu hv huv
      have hc := q_concave.2 hx hy hu hv huv
      change u*q x+v*q y ≤ q (u*x+v*y) at hc
      change u*(-2*a*x+2*(q a-10)*q x)+v*(-2*a*y+2*(q a-10)*q y) ≤
        -2*a*(u*x+v*y)+2*(q a-10)*q (u*x+v*y)
      nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(q a-10) by linarith)]
    have hfc : Continuous f := (continuous_const.mul continuous_id).add (continuous_const.mul q_cont)
    have hne : band.Nonempty := ⟨0, by norm_num [band]⟩
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hfc.continuousOn
    exact ⟨m, hm, concave_sides hf hm (fun x hx => hmax hx)⟩
  · have hq' : q a < 10 := lt_of_not_ge hq
    have hs := q_sq ha
    have ht : (12/5)*(10-q a) ≤ |a| := by
      have hprod := mul_nonneg (show 0 ≤ q a-5 by linarith [(q_bounds ha).1])
        (show 0 ≤ 2035-169*q a by linarith)
      apply (sq_le_sq₀ (by linarith) (abs_nonneg a)).mp
      rw [sq_abs]
      nlinarith only [hprod, hs]
    by_cases ha₀ : 0 ≤ a
    · rw [abs_of_nonneg ha₀] at ht
      refine ⟨-12, by norm_num [band], ?_, ?_⟩
      · intro x hx y hy _
        have : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
        rw [this]
      · intro x hx y hy hxy
        have hlip := q_lip hx hy hxy
        have hl : q x-q y ≤ (12/5)*(y-x) := (le_abs_self _).trans hlip
        have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 10-q a by linarith)
        have h₂ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)
        change -2*a*y+2*(q a-10)*q y ≤ -2*a*x+2*(q a-10)*q x
        nlinarith only [h₁, h₂]
    · rw [abs_of_neg (lt_of_not_ge ha₀)] at ht
      refine ⟨12, by norm_num [band], ?_, ?_⟩
      · intro x hx y hy hxy
        have hlip := q_lip hx hy hxy
        have hl : q y-q x ≤ (12/5)*(y-x) := by
          have h := (neg_le_abs (q x-q y)).trans hlip
          linarith only [h]
        have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 10-q a by linarith)
        have h₂ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)
        change -2*a*x+2*(q a-10)*q x ≤ -2*a*y+2*(q a-10)*q y
        nlinarith only [h₁, h₂]
      · intro x hx y hy _
        have : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
        rw [this]

end Lens231062

namespace Lens231062

open Set
open scoped RealInnerProductSpace

noncomputable def lens : Set Plane :=
  Metric.closedBall (pt 0 5) 13 ∩ Metric.closedBall (pt 0 (-5)) 13

lemma lens_compact : IsCompact lens :=
  (isCompact_closedBall _ _).inter (isCompact_closedBall _ _)

lemma lens_convex : Convex ℝ lens := (convex_closedBall _ _).inter (convex_closedBall _ _)

lemma lens_mem (z : Plane) :
    z ∈ lens ↔ z 0 ^ 2 + (z 1 - 5)^2 ≤ 169 ∧ z 0 ^ 2 + (z 1 + 5)^2 ≤ 169 := by
  change dist z (pt 0 5) ≤ 13 ∧ dist z (pt 0 (-5)) ≤ 13 ↔ _
  rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13),
    ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13), dist_sq, dist_sq]
  norm_num [sub_neg_eq_add]

lemma lens_interior (z : Plane) :
    z ∈ interior lens ↔ z 0 ^ 2 + (z 1 - 5)^2 < 169 ∧ z 0 ^ 2 + (z 1 + 5)^2 < 169 := by
  rw [lens, interior_inter, interior_closedBall _ (by norm_num : (13 : ℝ) ≠ 0),
    interior_closedBall _ (by norm_num : (13 : ℝ) ≠ 0)]
  change dist z (pt 0 5) < 13 ∧ dist z (pt 0 (-5)) < 13 ↔ _
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13),
    ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13), dist_sq, dist_sq]
  norm_num [sub_neg_eq_add]

lemma lens_nonempty : (interior lens).Nonempty :=
  ⟨pt 0 0, (lens_interior _).mpr (by norm_num)⟩

lemma lens_bounds {z : Plane} (hz : z ∈ lens) : z 0 ∈ band ∧ |z 1| ≤ 8 := by
  obtain ⟨h₁, h₂⟩ := (lens_mem z).mp hz
  have hv : (z 0)^2 + (|z 1|+5)^2 ≤ 169 := by
    rcases le_total 0 (z 1) with h | h
    · simpa only [abs_of_nonneg h] using h₂
    · rw [abs_of_nonpos h]
      nlinarith only [h₁]
  have hab := abs_nonneg (z 1)
  have ha₂ : |z 0| ≤ 12 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg |z 1|]
  refine ⟨abs_le.mp ha₂, ?_⟩
  by_contra! h
  nlinarith [sq_nonneg (z 0), mul_pos (show 0 < |z 1|-8 by linarith)
    (show 0 < |z 1|+18 by linarith)]

lemma lens_frontier (z : Plane) :
    z ∈ frontier lens ↔ ∃ x ∈ band, z = upper x ∨ z = lower x := by
  have hc : IsClosed lens := lens_compact.isClosed
  change z ∈ closure lens ∧ z ∉ interior lens ↔ _
  rw [hc.closure_eq]
  constructor
  · rintro ⟨hz, hn⟩
    obtain ⟨h₁, h₂⟩ := (lens_mem _).mp hz
    have hband := (lens_bounds hz).1
    refine ⟨z 0, hband, ?_⟩
    rw [lens_interior] at hn
    have hs := q_sq hband
    have hq := (q_bounds hband).1
    by_cases hy : 0 ≤ z 1
    · left
      have he : (z 0)^2 + (z 1+5)^2 = 169 := by
        by_contra hh
        have ht := lt_of_le_of_ne h₂ hh
        apply hn
        constructor
        · nlinarith
        · exact ht
      have hf : (z 1+5-q (z 0))*(z 1+5+q (z 0)) = 0 := by nlinarith
      have hg := (mul_eq_zero.mp hf).resolve_right (by linarith)
      calc
        z = pt (z 0) (z 1) := (pt_eta z).symm
        _ = upper (z 0) := by
          unfold upper
          congr 1
          linarith only [hg]
    · right
      have he : (z 0)^2 + (z 1-5)^2 = 169 := by
        by_contra hh
        have ht := lt_of_le_of_ne h₁ hh
        apply hn
        constructor
        · exact ht
        · nlinarith
      have hf : (z 1-5+q (z 0))*(z 1-5-q (z 0)) = 0 := by nlinarith
      have hg := (mul_eq_zero.mp hf).resolve_right (by linarith)
      calc
        z = pt (z 0) (z 1) := (pt_eta z).symm
        _ = lower (z 0) := by
          unfold lower
          congr 1
          linarith only [hg]
  · rintro ⟨x, hx, rfl | rfl⟩
    · have hq := (q_bounds hx).1
      have hs := q_sq hx
      rw [lens_mem, lens_interior]
      simp only [upper, pt_zero, pt_one]
      exact ⟨⟨by nlinarith, by nlinarith⟩, fun h => by nlinarith [h.2]⟩
    · have hq := (q_bounds hx).1
      have hs := q_sq hx
      rw [lens_mem, lens_interior]
      simp only [lower, pt_zero, pt_one]
      exact ⟨⟨by nlinarith, by nlinarith⟩, fun h => by nlinarith [h.1]⟩

end Lens231062

namespace Lens231062

open Set Real

noncomputable def X (t : ℝ) : ℝ := 12 * sin (t-π/2)

noncomputable def C (t : ℝ) : ℝ := cos (t-π/2)

noncomputable def gamma (t : ℝ) : Plane :=
  pt (X t) (144 * C t * |C t| / (q (X t) + 5))

lemma X_band (t : ℝ) : X t ∈ band := by
  change -12 ≤ X t ∧ X t ≤ 12
  unfold X
  exact ⟨by linarith [neg_one_le_sin (t-π/2)], by linarith [sin_le_one (t-π/2)]⟩

lemma X_strict : StrictMonoOn X (Icc 0 π) := by
  intro t ht u hu htu
  have hmem {v : ℝ} (hv : v ∈ Icc 0 π) : v-π/2 ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hh := strictMonoOn_sin (hmem ht) (hmem hu) (by linarith : t-π/2 < u-π/2)
  unfold X
  linarith

lemma X_onto {x : ℝ} (hx : x ∈ band) : ∃ t ∈ Icc 0 π, X t = x := by
  have hs : -1 ≤ x/12 := by linarith [hx.1]
  have ht : x/12 ≤ 1 := by linarith [hx.2]
  have hm := arcsin_mem_Icc (x/12)
  refine ⟨arcsin (x/12)+π/2, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
  rw [X, show arcsin (x/12)+π/2-π/2 = arcsin (x/12) by ring, sin_arcsin hs ht]
  ring

lemma X_pi : X π = 12 := by
  unfold X
  rw [show π-π/2=π/2 by ring, sin_pi_div_two]
  ring

lemma gamma_cont : Continuous gamma := by
  have hX : Continuous X := by unfold X; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hY : Continuous (fun t => 144 * C t * |C t| / (q (X t) + 5)) :=
    ((continuous_const.mul hC).mul hC.abs).div
      ((q_cont.comp hX).add continuous_const) (fun t => by
        have hq : 0 ≤ q (X t) := Real.sqrt_nonneg _
        linarith)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hX
  · exact hY

lemma gamma_shift (t : ℝ) : gamma (t+π) = -gamma t := by
  have hx : X (t+π) = -X t := by
    unfold X
    rw [show t+π-π/2=(t-π/2)+π by ring, sin_add_pi]
    ring
  have hc : C (t+π) = -C t := by
    unfold C
    rw [show t+π-π/2=(t-π/2)+π by ring, cos_add_pi]
  rw [gamma, gamma, pt_neg, hx, hc, q_even, abs_neg]
  congr 1
  ring

lemma gamma_periodic : Function.Periodic gamma (2*π) := by
  intro t
  rw [show t+2*π=(t+π)+π by ring, gamma_shift, gamma_shift, neg_neg]

lemma gamma_upper {t : ℝ} (ht : t ∈ Icc 0 π) : gamma t = upper (X t) := by
  have hc : 0 ≤ C t :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp := sin_sq_add_cos_sq (t-π/2)
  have hs := q_sq (X_band t)
  have hden : q (X t) + 5 ≠ 0 := by linarith [(q_bounds (X_band t)).1]
  rw [gamma, upper, abs_of_nonneg hc]
  congr 1
  apply (div_eq_iff hden).2
  unfold C at *
  unfold X at hs ⊢
  nlinarith only [hp, hs]

lemma lower_neg_upper (x : ℝ) : -upper x = lower (-x) := by
  rw [upper, lower, pt_neg, q_even]
  congr 1
  ring

lemma gamma_lower {t : ℝ} (ht : t ∈ Icc π (2*π)) :
    gamma t = lower (-X (t-π)) := by
  calc
    gamma t = gamma ((t-π)+π) := congrArg gamma (by ring)
    _ = -gamma (t-π) := gamma_shift _
    _ = lower (-X (t-π)) := by
      rw [gamma_upper ⟨by linarith [ht.1], by linarith [ht.2]⟩, lower_neg_upper]

lemma neg_band {x : ℝ} (hx : x ∈ band) : -x ∈ band :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma gamma_injective : InjOn gamma (Ico 0 (2*π)) := by
  have topInj {t u : ℝ} (ht : t ∈ Ico 0 π) (hu : u ∈ Ico 0 π)
      (he : gamma t = gamma u) : t = u := by
    have ht' : t ∈ Icc 0 π := ⟨ht.1, ht.2.le⟩
    have hu' : u ∈ Icc 0 π := ⟨hu.1, hu.2.le⟩
    rw [gamma_upper ht', gamma_upper hu'] at he
    exact X_strict.injOn ht' hu' (congrArg (fun z : Plane => z 0) he)
  have bottomInj {t u : ℝ} (ht : t ∈ Ico π (2*π)) (hu : u ∈ Ico π (2*π))
      (he : gamma t = gamma u) : t = u := by
    have ht' : t-π ∈ Icc 0 π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu' : u-π ∈ Icc 0 π := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [gamma_lower ⟨ht.1, ht.2.le⟩, gamma_lower ⟨hu.1, hu.2.le⟩] at he
    have hv : -X (t-π) = -X (u-π) := congrArg (fun z : Plane => z 0) he
    have hw := X_strict.injOn ht' hu' (neg_injective hv)
    linarith
  have cross {t u : ℝ} (ht : t ∈ Ico 0 π) (hu : u ∈ Ico π (2*π)) :
      gamma t ≠ gamma u := by
    intro he
    have ht' : t ∈ Icc 0 π := ⟨ht.1, ht.2.le⟩
    have hu' : u-π ∈ Icc 0 π := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [gamma_upper ht', gamma_lower ⟨hu.1, hu.2.le⟩] at he
    have hx : X t = -X (u-π) := congrArg (fun z : Plane => z 0) he
    have hy : q (X t)-5 = 5-q (-X (u-π)) := congrArg (fun z : Plane => z 1) he
    rw [← hx] at hy
    have htlt := X_strict ht' (right_mem_Icc.mpr pi_pos.le) ht.2
    have hult := X_strict hu' (right_mem_Icc.mpr pi_pos.le) (by linarith [hu.2] : u-π < π)
    rw [X_pi] at htlt hult
    rcases q_eq_five (X_band t) (by linarith) with heq | heq <;> linarith
  intro t ht u hu he
  by_cases htπ : t < π <;> by_cases huπ : u < π
  · exact topInj ⟨ht.1, htπ⟩ ⟨hu.1, huπ⟩ he
  · exact (cross ⟨ht.1, htπ⟩ ⟨le_of_not_gt huπ, hu.2⟩ he).elim
  · exact (cross ⟨hu.1, huπ⟩ ⟨le_of_not_gt htπ, ht.2⟩ he.symm).elim
  · exact bottomInj ⟨le_of_not_gt htπ, ht.2⟩ ⟨le_of_not_gt huπ, hu.2⟩ he

lemma gamma_image : gamma '' Ico 0 (2*π) = frontier lens := by
  have hπ := pi_pos
  have lift {t : ℝ} (ht : t ∈ Icc 0 (2*π)) : gamma t ∈ gamma '' Ico 0 (2*π) := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact ⟨t, ⟨ht.1, hlt⟩, rfl⟩
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [heq]
      simpa only [zero_add] using (gamma_periodic 0).symm
  ext z
  rw [lens_frontier]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ π
    · exact ⟨X t, X_band t, Or.inl (gamma_upper ⟨ht.1, h⟩)⟩
    · exact ⟨-X (t-π), neg_band (X_band _), Or.inr (gamma_lower ⟨le_of_not_ge h, ht.2.le⟩)⟩
  · rintro ⟨x, hx, rfl | rfl⟩
    · obtain ⟨t, ht, he⟩ := X_onto hx
      rw [← he, ← gamma_upper ht]
      exact lift ⟨ht.1, by linarith [ht.2]⟩
    · obtain ⟨t, ht, he⟩ := X_onto (neg_band hx)
      have he' : -X ((t+π)-π) = x := by rw [add_sub_cancel_right, he, neg_neg]
      rw [← he', ← gamma_lower ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact lift ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Lens231062

namespace Lens231062

open Set Real OMA.S_mo_231062

lemma mono_join {β : Type*} [Preorder β] {f : ℝ → β} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hl : MonotoneOn f (Icc a b)) (hr : MonotoneOn f (Icc b c)) :
    MonotoneOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact hl ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  by_cases hxb : b ≤ x
  · exact hr ⟨hxb, hx.2⟩ ⟨hxb.trans hxy, hy.2⟩ hxy
  exact (hl ⟨hx.1, le_of_not_ge hxb⟩ ⟨hab, le_rfl⟩ (le_of_not_ge hxb)).trans
    (hr ⟨le_rfl, hbc⟩ ⟨le_of_not_ge hyb, hy.2⟩ (le_of_not_ge hyb))

lemma anti_join {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : AntitoneOn f (Icc a b)) (hr : AntitoneOn f (Icc b c)) :
    AntitoneOn f (Icc a c) := mono_join (β := ℝᵒᵈ) hab hbc hl hr

lemma upper_start {r : ℝ} (hr : r ∈ Icc 0 π) :
    UnimodalOn (fun s => dist (gamma r) (gamma (r+s))) 0 (2*π) := by
  let f : ℝ → ℝ := fun t => dist (gamma r) (gamma t)
  let a := X r
  have ha : a ∈ band := X_band r
  obtain ⟨hTopLeft, hTopRight⟩ := dist_upper_sides ha
  obtain ⟨m, hm, hBotLeft, hBotRight⟩ := dist_lower_peak ha
  obtain ⟨u, hu, hXu⟩ := X_onto (neg_band hm)
  let v := u+π
  have hπ := pi_pos
  have hv : v ∈ Icc π (2*π) := ⟨by dsimp [v]; linarith [hu.1], by dsimp [v]; linarith [hu.2]⟩
  let B : ℝ → ℝ := fun t => -X (t-π)
  have hBm : B v = m := by
    dsimp [B, v]
    rw [add_sub_cancel_right, hXu, neg_neg]
  have hBband (t : ℝ) : B t ∈ band := neg_band (X_band _)
  have hBanti : AntitoneOn B (Icc π (2*π)) := by
    intro x hx y hy hxy
    change -X (y-π) ≤ -X (x-π)
    apply neg_le_neg
    exact X_strict.monotoneOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  have hStart : MonotoneOn f (Icc r π) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc 0 π := ⟨hr.1.trans hx.1, hx.2⟩
    have hy' : y ∈ Icc 0 π := ⟨hr.1.trans hy.1, hy.2⟩
    dsimp [f]
    rw [gamma_upper hr, gamma_upper hx', gamma_upper hy']
    exact hTopRight ⟨X_strict.monotoneOn hr hx' hx.1, (X_band x).2⟩
      ⟨X_strict.monotoneOn hr hy' hy.1, (X_band y).2⟩ (X_strict.monotoneOn hx' hy' hxy)
  have hBottom {t : ℝ} (ht : t ∈ Icc π (2*π)) :
      f t = dist (upper a) (lower (B t)) := by
    unfold f a B
    rw [gamma_upper hr, gamma_lower ht]
  have hMidLeft : MonotoneOn f (Icc π v) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc π (2*π) := ⟨hx.1, hx.2.trans hv.2⟩
    have hy' : y ∈ Icc π (2*π) := ⟨hy.1, hy.2.trans hv.2⟩
    have hxB := hBanti hx' hv hx.2
    have hyB := hBanti hy' hv hy.2
    rw [hBm] at hxB hyB
    rw [hBottom hx', hBottom hy']
    exact hBotRight ⟨hyB, (hBband y).2⟩ ⟨hxB, (hBband x).2⟩ (hBanti hx' hy' hxy)
  have hMidRight : AntitoneOn f (Icc v (2*π)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc π (2*π) := ⟨hv.1.trans hx.1, hx.2⟩
    have hy' : y ∈ Icc π (2*π) := ⟨hv.1.trans hy.1, hy.2⟩
    have hxB := hBanti hv hx' hx.1
    have hyB := hBanti hv hy' hy.1
    rw [hBm] at hxB hyB
    rw [hBottom hx', hBottom hy']
    exact hBotLeft ⟨(hBband y).1, hyB⟩ ⟨(hBband x).1, hxB⟩ (hBanti hx' hy' hxy)
  have hEnd : AntitoneOn f (Icc (2*π) (r+2*π)) := by
    intro x hx y hy hxy
    have hx' : x-2*π ∈ Icc 0 π := ⟨by linarith [hx.1], by linarith [hx.2, hr.2]⟩
    have hy' : y-2*π ∈ Icc 0 π := ⟨by linarith [hy.1], by linarith [hy.2, hr.2]⟩
    have hre (t : ℝ) (ht : t-2*π ∈ Icc 0 π) : f t = dist (upper a) (upper (X (t-2*π))) := by
      unfold f a
      have he := gamma_periodic (t-2*π)
      change gamma (t-2*π+2*π) = gamma (t-2*π) at he
      rw [sub_add_cancel] at he
      rw [he, gamma_upper hr, gamma_upper ht]
    rw [hre x hx', hre y hy']
    exact hTopLeft
      ⟨(X_band _).1, X_strict.monotoneOn hx' hr (by linarith [hx.2])⟩
      ⟨(X_band _).1, X_strict.monotoneOn hy' hr (by linarith [hy.2])⟩
      (X_strict.monotoneOn hx' hy' (by linarith))
  have hmono := mono_join hr.2 hv.1 hStart hMidLeft
  have hanti := anti_join hv.2 (by linarith [hr.1]) hMidRight hEnd
  refine ⟨v-r, ⟨by linarith [hr.2, hv.1], by linarith [hr.1, hv.2]⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hmono (show r+x ∈ Icc r v from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (show r+y ∈ Icc r v from ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by linarith)
  · intro x hx y hy hxy
    exact hanti (show r+x ∈ Icc v (r+2*π) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (show r+y ∈ Icc v (r+2*π) from ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by linarith)

lemma lens_unimodal : IsUnimodalCurve lens := by
  refine ⟨gamma, 2*π, ⟨by positivity, gamma_cont, gamma_periodic, gamma_injective, gamma_image⟩, ?_⟩
  intro t
  let r := toIcoMod pi_pos 0 t
  have hr : r ∈ Ico 0 π := toIcoMod_mem_Ico' pi_pos t
  have he : r + (toIcoDiv pi_pos 0 t) • π = t := toIcoMod_add_toIcoDiv_zsmul pi_pos 0 t
  have hfun : (fun s => dist (gamma t) (gamma (t+s))) =
      (fun s => dist (gamma r) (gamma (r+s))) := by
    funext s
    have hp : Function.Periodic (fun x => dist (gamma x) (gamma (x+s))) π := by
      intro x
      change dist (gamma (x+π)) (gamma (x+π+s)) = _
      rw [show x+π+s=x+s+π by ring, gamma_shift, gamma_shift, dist_neg_neg]
    have hh := (hp.zsmul (toIcoDiv pi_pos 0 t)) r
    change dist (gamma (r+(toIcoDiv pi_pos 0 t) • π))
      (gamma (r+(toIcoDiv pi_pos 0 t) • π+s)) = _ at hh
    simpa only [he] using hh
  rw [hfun]
  exact upper_start ⟨hr.1, hr.2.le⟩

end Lens231062

namespace Lens231062

open Set OMA.S_mo_231062
open scoped RealInnerProductSpace

lemma inner_coords (z u : Plane) : ⟪z, u⟫ = z 0 * u 0 + z 1 * u 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma inner_bound {z u : Plane} (hz : z ∈ lens) (hu : u ∈ Metric.sphere (0 : Plane) 1) :
    |⟪z, u⟫| ≤ 20 := by
  have hd := dist_sq u 0
  rw [Metric.mem_sphere.mp hu] at hd
  have huSq : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa using hd.symm
  have hu₀ : |u 0| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith only [huSq, sq_nonneg (u 1)]
  have hu₁ : |u 1| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith only [huSq, sq_nonneg (u 0)]
  obtain ⟨hx, hy⟩ := lens_bounds hz
  have hx' : |z 0| ≤ 12 := abs_le.mpr hx
  rw [inner_coords]
  calc
    |z 0 * u 0 + z 1 * u 1| ≤ |z 0 * u 0| + |z 1 * u 1| := abs_add_le _ _
    _ ≤ 12*1+8*1 := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx' hu₀ (abs_nonneg _) (by norm_num))
        (mul_le_mul hy hu₁ (abs_nonneg _) (by norm_num))
    _ = 20 := by norm_num

lemma shadow_nonempty (u : Plane) : ((fun z : Plane => ⟪z, u⟫) '' lens).Nonempty :=
  (lens_nonempty.mono interior_subset).image _

lemma shadow_bounded (u : Plane) (hu : u ∈ Metric.sphere (0 : Plane) 1) :
    BddAbove ((fun z : Plane => ⟪z, u⟫) '' lens) ∧ BddBelow ((fun z : Plane => ⟪z, u⟫) '' lens) := by
  constructor
  · refine ⟨20, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (inner_bound hz hu)).2
  · refine ⟨-20, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (inner_bound hz hu)).1

lemma range_width_bounded :
    BddAbove (range (fun u : Metric.sphere (0 : Plane) 1 => width lens u)) ∧
    BddBelow (range (fun u : Metric.sphere (0 : Plane) 1 => width lens u)) := by
  have hzero : pt 0 0 ∈ lens := interior_subset (lens_interior _ |>.2 (by norm_num))
  have h (u : Metric.sphere (0 : Plane) 1) : 0 ≤ width lens u ∧ width lens u ≤ 40 := by
    obtain ⟨hup, hlow⟩ := shadow_bounded u.1 u.2
    have hm := mem_image_of_mem (fun z : Plane => ⟪z, u.1⟫) hzero
    have h₁ := le_csSup hup hm
    have h₂ := csInf_le hlow hm
    have h₃ : sSup ((fun z : Plane => ⟪z, u.1⟫) '' lens) ≤ 20 := by
      apply csSup_le (shadow_nonempty _)
      rintro _ ⟨z, hz, rfl⟩
      exact (abs_le.mp (inner_bound hz u.2)).2
    have h₄ : -20 ≤ sInf ((fun z : Plane => ⟪z, u.1⟫) '' lens) := by
      apply le_csInf (shadow_nonempty _)
      rintro _ ⟨z, hz, rfl⟩
      exact (abs_le.mp (inner_bound hz u.2)).1
    unfold width
    exact ⟨by linarith only [h₁, h₂], by linarith only [h₃, h₄]⟩
  exact ⟨⟨40, by rintro _ ⟨u, rfl⟩; exact (h u).2⟩, ⟨0, by rintro _ ⟨u, rfl⟩; exact (h u).1⟩⟩

noncomputable def horizontal : Metric.sphere (0 : Plane) 1 :=
  ⟨pt 1 0, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num⟩

noncomputable def vertical : Metric.sphere (0 : Plane) 1 :=
  ⟨pt 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num⟩

lemma horizontal_bound : 24 ≤ maxWidth lens := by
  obtain ⟨hup, hlow⟩ := shadow_bounded horizontal.1 horizontal.2
  have hp : pt 12 0 ∈ lens := (lens_mem _).2 (by norm_num)
  have hm : pt (-12) 0 ∈ lens := (lens_mem _).2 (by norm_num)
  have h₁ := le_csSup hup (mem_image_of_mem (fun z : Plane => ⟪z, horizontal.1⟫) hp)
  have h₂ := csInf_le hlow (mem_image_of_mem (fun z : Plane => ⟪z, horizontal.1⟫) hm)
  have h : 24 ≤ width lens horizontal := by
    unfold width
    simp only [inner_coords, horizontal, pt_zero, pt_one, mul_one, mul_zero, add_zero] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  exact h.trans (le_ciSup range_width_bounded.1 horizontal)

lemma vertical_bound : minWidth lens ≤ 16 := by
  have hup : sSup ((fun z : Plane => ⟪z, vertical.1⟫) '' lens) ≤ 8 := by
    apply csSup_le (shadow_nonempty _)
    rintro _ ⟨z, hz, rfl⟩
    simpa [inner_coords, vertical] using (abs_le.mp (lens_bounds hz).2).2
  have hlo : -8 ≤ sInf ((fun z : Plane => ⟪z, vertical.1⟫) '' lens) := by
    apply le_csInf (shadow_nonempty _)
    rintro _ ⟨z, hz, rfl⟩
    simpa [inner_coords, vertical] using (abs_le.mp (lens_bounds hz).2).1
  have h : width lens vertical ≤ 16 := by unfold width; linarith only [hup, hlo]
  exact (ciInf_le range_width_bounded.2 vertical).trans h

end Lens231062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := by
  intro h
  have h₀ := h Lens231062.lens Lens231062.lens_compact Lens231062.lens_convex
    Lens231062.lens_nonempty Lens231062.lens_unimodal
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h₁ := (div_le_iff₀ hs).mp (h₀.trans Lens231062.vertical_bound)
  have hb : Real.sqrt 2 < 3/2 := by
    apply (sq_lt_sq₀ hs.le (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [h₁, hb, Lens231062.horizontal_bound]
