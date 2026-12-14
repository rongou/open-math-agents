import OMAStatements.S_mo_466565

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_466565

private theorem law_ext {x y : Law} (h : x.μ = y.μ) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem hom_ext {A B : OverReal} {f g : Hom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hh := funext h
  cases f
  cases g
  cases hh
  rfl

private theorem mean_dirac_aux (r : ℝ) : mean (dirac r) = r := by
  simp [mean, dirac]

private theorem dilate_dirac_aux (r a : ℝ) :
    dilate r (dirac a) = dirac (r * a) := by
  apply law_ext
  exact Measure.map_dirac' (by fun_prop) a

private theorem dilate_one_aux (x : Law) : dilate 1 x = x := by
  apply law_ext
  change x.μ.map (fun t => 1 * t) = x.μ
  simp

private theorem sum_dirac_aux (x : Law) (a : ℝ) :
    (sum x (dirac a)).μ = x.μ.map (fun t => t + a) :=
  Measure.conv_dirac x.μ a

private theorem dirac_sum_aux (a : ℝ) (x : Law) :
    (sum (dirac a) x).μ = x.μ.map (fun t => a + t) :=
  Measure.dirac_conv a x.μ

private theorem sum_zero_aux (x : Law) : sum x (dirac 0) = x := by
  apply law_ext
  rw [sum_dirac_aux]
  simp

private theorem zero_sum_aux (x : Law) : sum (dirac 0) x = x := by
  apply law_ext
  rw [dirac_sum_aux]
  simp

private theorem translate_aux (x : Law) (a b : ℝ) :
    sum (sum x (dirac a)) (dirac b) = sum x (dirac (a + b)) := by
  apply law_ext
  rw [sum_dirac_aux, sum_dirac_aux, sum_dirac_aux,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, add_assoc]

private noncomputable def diracHom : Hom unit laws where
  toFun := dirac
  map_grade := mean_dirac_aux
  map_add a b := by
    change ℝ at a b
    apply law_ext
    exact (Measure.dirac_conv_dirac a b).symm
  map_scale r x := (dilate_dirac_aux r x).symm

private theorem centered_aux (x : Law) :
    ∃! p : Law × ℝ, mean p.1 = 0 ∧ x = sum p.1 (dirac p.2) := by
  refine ⟨(sum x (dirac (-mean x)), mean x), ⟨?_, ?_⟩, ?_⟩
  · change laws.grade (laws.add x (dirac (-mean x))) = 0
    rw [laws.grade_add]
    change mean x + mean (dirac (-mean x)) = 0
    rw [mean_dirac_aux, add_neg_cancel]
  · change x = sum (sum x (dirac (-mean x))) (dirac (mean x))
    rw [translate_aux, neg_add_cancel, sum_zero_aux]
  · rintro ⟨z, r⟩ ⟨hz, h⟩
    change x = sum z (dirac r) at h
    have hr : r = mean x := by
      conv_rhs => rw [h]
      change r = laws.grade (laws.add z (dirac r))
      rw [laws.grade_add]
      change r = mean z + mean (dirac r)
      rw [hz, mean_dirac_aux, zero_add]
    apply Prod.ext
    · change z = sum x (dirac (-mean x))
      rw [← hr, h, translate_aux, add_neg_cancel, sum_zero_aux]
    · exact hr

private noncomputable def half : ℝ≥0∞ := ((1 / 2 : ℝ≥0) : ℝ≥0∞)

private theorem half_add_half : half + half = 1 := by
  rw [half, ← ENNReal.coe_add, ← ENNReal.coe_one]
  congr 1
  norm_num

private noncomputable def twoPoint : Law where
  μ := half • Measure.dirac 0 + half • Measure.dirac 1
  probability := ⟨by simp [Measure.add_apply, Measure.smul_apply, half_add_half]⟩
  integrable := (integrable_dirac (by simp)).smul_measure (by simp [half]) |>.add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp [half]))

private theorem no_additive_aux :
    ¬ ∃ t : Law → ℝ → Law,
      (∀ x r, t x r = dilate r x) ∧ (∀ x r s, t x (r + s) = sum (t x r) (t x s)) := by
  rintro ⟨t, ht, ha⟩
  have h := ha twoPoint 1 1
  rw [ht, ht, dilate_one_aux] at h
  have he := congrArg (fun x : Law => x.μ {1}) h
  have hleft : (dilate (1 + 1) twoPoint).μ {1} = 0 := by
    change Measure.map (fun x : ℝ => (1 + 1) * x)
      (half • Measure.dirac 0 + half • Measure.dirac 1) {1} = 0
    rw [Measure.map_add _ _ (by fun_prop)]
    have hm : Measurable (fun x : ℝ => (1 + 1) * x) := by fun_prop
    simp [Measure.map_smul, Measure.map_dirac' hm, Measure.add_apply, Measure.smul_apply]
  have hright : (sum twoPoint twoPoint).μ {1} ≠ 0 := by
    change ((half • Measure.dirac (0 : ℝ) + half • Measure.dirac 1).conv
      (half • Measure.dirac 0 + half • Measure.dirac 1)) {1} ≠ 0
    unfold Measure.conv
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
    have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    simp only [Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.map_add _ _ hm, Measure.map_smul]
    have hd (a b : ℝ) : Measure.map (fun p : ℝ × ℝ => p.1 + p.2)
        ((Measure.dirac a).prod (Measure.dirac b)) = Measure.dirac (a + b) :=
      Measure.dirac_conv_dirac a b
    simp [hd, Measure.add_apply, Measure.smul_apply, half]
  exact hright (he.symm.trans hleft)

private theorem left_pair_aux (x : Law) :
    (pair (comp diracHom (toUnit laws)) (identity laws)).toFun x =
      purePair laws laws (dirac 1) x := by
  apply Subtype.ext
  change (dirac (mean x), x) = (dilate (mean x) (dirac 1), dilate (mean (dirac 1)) x)
  rw [dilate_dirac_aux, mul_one, mean_dirac_aux, dilate_one_aux]

private theorem right_pair_aux (x : Law) :
    (pair (identity laws) (comp diracHom (toUnit laws))).toFun x =
      purePair laws laws x (dirac 1) := by
  apply Subtype.ext
  change (x, dirac (mean x)) = (dilate (mean (dirac 1)) x, dilate (mean x) (dirac 1))
  rw [dilate_dirac_aux, mul_one, mean_dirac_aux, dilate_one_aux]

private theorem primitive_aux (x : Law) (hx : mean x = 0) :
    (diagonal laws).toFun x =
      (tensor laws laws).add (purePair laws laws (dirac 1) x)
        (purePair laws laws x (dirac 1)) := by
  rw [← left_pair_aux, ← right_pair_aux]
  apply Subtype.ext
  change (x, x) = (sum (dirac (mean x)) x, sum x (dirac (mean x)))
  rw [hx, zero_sum_aux, sum_zero_aux]

private theorem diagonal_one_aux :
    (diagonal laws).toFun (dirac 1) = purePair laws laws (dirac 1) (dirac 1) := by
  rw [← left_pair_aux]
  apply Subtype.ext
  change (dirac 1, dirac 1) = (dirac (mean (dirac 1)), dirac 1)
  rw [mean_dirac_aux]

private theorem section_aux :
    ComonoidLaws laws (diagonal laws) diracHom := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hom_ext
    exact mean_dirac_aux
  all_goals apply hom_ext <;> intro x <;> rfl

end OMA.S_mo_466565

open OMA.S_mo_466565

theorem OMA.solution : type_of% @OMA.S_mo_466565.main := by
  refine ⟨?_, ?_, ?_, diracHom, fun _ => rfl, section_aux, centered_aux,
    fun x => ⟨left_pair_aux x, right_pair_aux x⟩, primitive_aux, diagonal_one_aux,
    ?_, fun _ _ => rfl, no_additive_aux⟩
  · intro A
    refine ⟨toUnit A, trivial, fun f _ => hom_ext ?_⟩
    exact f.map_grade
  · intro A B C f g
    refine ⟨pair f g, ⟨rfl, rfl⟩, ?_⟩
    rintro h ⟨hf, hg⟩
    apply hom_ext
    intro x
    exact Subtype.ext (Prod.ext (congrArg (fun k : Hom C A => k.toFun x) hf)
      (congrArg (fun k : Hom C B => k.toFun x) hg))
  · intro A B C D f g x y
    apply Subtype.ext
    change (f.toFun (A.scale (B.grade y) x), g.toFun (B.scale (A.grade x) y)) =
      (C.scale (D.grade (g.toFun y)) (f.toFun x), D.scale (C.grade (f.toFun x)) (g.toFun y))
    rw [f.map_scale, g.map_scale, f.map_grade, g.map_grade]
  · intro z r hz
    rw [← primitive_aux z hz, ← diagonal_one_aux]
    change (diagonal laws).toFun (laws.add z (dirac r)) = _
    rw [(diagonal laws).map_add, ← (diagonal laws).map_scale]
    change _ = (tensor laws laws).add ((diagonal laws).toFun z)
      ((diagonal laws).toFun (dilate r (dirac 1)))
    rw [dilate_dirac_aux, mul_one]
