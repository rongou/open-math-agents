import OMAStatements.S_mo_322226

/- Crux. For every universe u,
  ∀ (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0) (a b : ℝ),
    0 < a → 0 < b →
    ∀ (v : TangentSpace (𝓡∂ 3) (project.{u} (upper x))),
      ambientVelocity.{u} (upper x) v = (a • (y : E), -b) →
      ∀ (U : WithTop ℝ) (η : ℝ → Base.{u}),
        IsMaximalGeodesicFrom roundMetric.{u} (project (upper x)) v U η →
        EqOn η (candidate.{u} x y hxy a b) (timeInterval U ∩ timeInterval (↑(4 / b))).
-/

namespace OMA
namespace Mo322226

open Set Topology Filter Bundle Bornology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

universe u

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : E) 1
abbrev H := Icc (-2 : ℝ) 2
abbrev Cover := S × H

def flip (x : Cover) : Cover :=
  (-x.1, ⟨-x.2.val, by rcases x.2.property with ⟨hl, hr⟩; constructor <;> linarith⟩)

theorem flip_flip (x : Cover) : flip (flip x) = x := by
  apply Prod.ext
  · exact neg_neg x.1
  · apply Subtype.ext
    exact neg_neg x.2.val

theorem continuous_flip : Continuous flip :=
  (continuous_fst.neg).prodMk
    ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

def orbitSetoid : Setoid Cover where
  r x y := x = y ∨ flip x = y
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (flip_flip x)
    · intro x y z hxy hyz
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (flip_flip x).symm

abbrev OrbitSpace := Quotient orbitSetoid
abbrev Base := ULift.{u} OrbitSpace

def orbitProject : Cover → OrbitSpace := Quotient.mk''

theorem orbitProject_eq_iff (x y : Cover) : orbitProject x = orbitProject y ↔ x = y ∨ flip x = y :=
  ⟨fun h => Quotient.exact (s := orbitSetoid) h, fun h => Quotient.sound (s := orbitSetoid) h⟩

theorem isOpenMap_orbitProject : IsOpenMap orbitProject := by
  intro s hs
  apply isOpen_coinduced.2
  have heq : orbitProject ⁻¹' (orbitProject '' s) = s ∪ flip ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (orbitProject_eq_iff x y).1 hyx.symm with rfl | h
      · exact Or.inl hy
      · right
        change flip x ∈ s
        rwa [h]
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨flip x, hx, (orbitProject_eq_iff _ _).2 (Or.inr (flip_flip x))⟩
  change IsOpen (orbitProject ⁻¹' (orbitProject '' s))
  rw [heq]
  exact hs.union (hs.preimage continuous_flip)

instance : SecondCountableTopology OrbitSpace :=
  TopologicalSpace.Quotient.secondCountableTopology isOpenMap_orbitProject

instance : T2Space OrbitSpace := by
  have hquot : IsOpenQuotientMap orbitProject :=
    ⟨Quotient.mk''_surjective, continuous_quotient_mk', isOpenMap_orbitProject⟩
  rw [t2Space_iff_of_isOpenQuotientMap hquot]
  have h : {p : Cover × Cover | orbitProject p.1 = orbitProject p.2} =
      {p | p.1 = p.2} ∪ {p | flip p.1 = p.2} := by
    ext p
    exact orbitProject_eq_iff p.1 p.2
  rw [h]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq (continuous_flip.comp continuous_fst) continuous_snd)

def project : Cover → Base.{u} := ULift.up ∘ orbitProject

theorem project_eq_iff (x y : Cover) : project.{u} x = project y ↔ x = y ∨ flip x = y :=
  ⟨fun h => (orbitProject_eq_iff _ _).1 (congrArg ULift.down h),
    fun h => congrArg ULift.up ((orbitProject_eq_iff _ _).2 h)⟩

theorem project_flip (x : Cover) : project.{u} (flip x) = project x :=
  (project_eq_iff _ _).2 (Or.inr (flip_flip x))

theorem continuous_project : Continuous project.{u} :=
  Homeomorph.ulift.symm.continuous.comp continuous_quotient_mk'

theorem isOpenMap_project : IsOpenMap project.{u} :=
  Homeomorph.ulift.symm.isOpenMap.comp isOpenMap_orbitProject

theorem project_surjective : Function.Surjective project.{u} :=
  Homeomorph.ulift.symm.surjective.comp Quotient.mk''_surjective

instance : SecondCountableTopology Base.{u} :=
  (Homeomorph.ulift : Base.{u} ≃ₜ OrbitSpace).secondCountableTopology

def greatCircle (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0) (s : ℝ) : S :=
  ⟨Real.cos s • (x : E) + Real.sin s • (y : E), by
    have hx : ‖(x : E)‖ = 1 := by simpa [Metric.mem_sphere] using x.property
    have hy : ‖(y : E)‖ = 1 := by simpa [Metric.mem_sphere] using y.property
    have hyx : inner ℝ (y : E) (x : E) = 0 := (real_inner_comm _ _).trans hxy
    rw [Metric.mem_sphere, dist_zero_right]
    have hnorm : ‖Real.cos s • (x : E) + Real.sin s • (y : E)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hxy, hyx, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hx, hy, mul_one, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq s]
    nlinarith [norm_nonneg (Real.cos s • (x : E) + Real.sin s • (y : E))]⟩

theorem greatCircle_add_pi (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0) (s : ℝ) :
    greatCircle x y hxy (s + Real.pi) = -greatCircle x y hxy s := by
  apply Subtype.ext
  change Real.cos (s + Real.pi) • (x : E) + Real.sin (s + Real.pi) • (y : E) =
    -(Real.cos s • (x : E) + Real.sin s • (y : E))
  rw [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, neg_add]

def height (b t : ℝ) : H :=
  ⟨max (-2) (min 2 (2 - b * t)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem height_val (b t : ℝ) (hb : 0 < b) (ht : t ∈ Icc 0 (4 / b)) :
    (height b t).val = 2 - b * t := by
  have hl : 0 ≤ b * t := mul_nonneg hb.le ht.1
  have hr : b * t ≤ 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp ht.2
  exact max_eq_right (by rw [min_eq_right (by linarith : 2 - b * t ≤ 2)]; linarith) |>.trans
    (min_eq_right (by linarith))

def candidate (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0) (a b : ℝ) (t : ℝ) : Base :=
  project (greatCircle x y hxy (a * t), height b t)

theorem candidate_collision (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : Real.pi * b < 4 * a) :
    ∃ t₀ t₁, t₀ ∈ Ioo 0 (4 / b) ∧ t₁ ∈ Ioo 0 (4 / b) ∧ t₀ < t₁ ∧
      candidate x y hxy a b t₀ = candidate x y hxy a b t₁ := by
  have hab' : Real.pi / (2 * a) < 2 / b := by
    apply (div_lt_div_iff₀ (by positivity) hb).2
    linarith
  have hπ : 0 < Real.pi / (2 * a) := by positivity
  let t₀ := 2 / b - Real.pi / (2 * a)
  let t₁ := 2 / b + Real.pi / (2 * a)
  have hsplit : 4 / b = 2 / b + 2 / b := by ring
  have ht₀ : t₀ ∈ Ioo 0 (4 / b) := by
    rw [mem_Ioo, hsplit]
    dsimp [t₀]
    constructor <;> linarith
  have ht₁ : t₁ ∈ Ioo 0 (4 / b) := by
    rw [mem_Ioo, hsplit]
    dsimp [t₁]
    constructor <;> linarith
  refine ⟨t₀, t₁, ht₀, ht₁, by dsimp [t₀, t₁]; linarith, ?_⟩
  apply (project_eq_iff _ _).2
  right
  apply Prod.ext
  · change -greatCircle x y hxy (a * t₀) = greatCircle x y hxy (a * t₁)
    have hangle : a * t₁ = a * t₀ + Real.pi := by
      dsimp [t₀, t₁]
      field_simp
      <;> ring
    rw [hangle, greatCircle_add_pi]
  · apply Subtype.ext
    change -(height b t₀).val = (height b t₁).val
    rw [height_val b t₀ hb (Ioo_subset_Icc_self ht₀), height_val b t₁ hb (Ioo_subset_Icc_self ht₁)]
    dsimp [t₀, t₁]
    field_simp
    <;> ring

def sheet (p : Cover) : Set Cover := {q | 0 < inner ℝ (p.1 : E) (q.1 : E)}

theorem isOpen_sheet (p : Cover) : IsOpen (sheet p) :=
  isOpen_lt continuous_const (continuous_const.inner (continuous_subtype_val.comp continuous_fst))

theorem mem_sheet (p : Cover) : p ∈ sheet p := by
  have hp : ‖(p.1 : E)‖ = 1 := by simpa [Metric.mem_sphere] using p.1.property
  change 0 < inner ℝ (p.1 : E) (p.1 : E)
  rw [real_inner_self_eq_norm_sq, hp]
  norm_num

theorem injOn_project_sheet (p : Cover) : InjOn project (sheet p) := by
  intro x hx y hy h
  rcases (project_eq_iff x y).1 h with hxy | rfl
  · exact hxy
  · change 0 < inner ℝ (p.1 : E) (x.1 : E) at hx
    change 0 < inner ℝ (p.1 : E) (-(x.1 : E)) at hy
    rw [inner_neg_right] at hy
    linarith

def localProject (p : Cover) : OpenPartialHomeomorph Cover Base := by
  letI : Nonempty Cover := ⟨p⟩
  let e := (injOn_project_sheet p).toPartialEquiv project (sheet p)
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict e continuous_project.continuousOn
    (isOpenMap_project.comp (isOpen_sheet p).isOpenEmbedding_subtypeVal.isOpenMap) (isOpen_sheet p)

theorem localProject_apply (p q : Cover) : localProject p q = project q := rfl

theorem localProject_source (p : Cover) : (localProject p).source = sheet p := rfl

abbrev E₁ := EuclideanSpace ℝ (Fin 1)
abbrev E₂ := EuclideanSpace ℝ (Fin 2)

def splitCoordinates : E ≃L[ℝ] E₁ × E₂ := EuclideanSpace.finAddEquivProd (n := 1) (m := 2)

theorem splitCoordinates_zero (u : E) : (splitCoordinates u).1 0 = u 0 := rfl

def halfProd : ModelProd (EuclideanHalfSpace 1) E₂ ≃ₜ EuclideanHalfSpace 3 where
  toFun u := ⟨splitCoordinates.symm (u.1.val, u.2), by
    change 0 ≤ splitCoordinates.symm (u.1.val, u.2) 0
    rw [← splitCoordinates_zero, splitCoordinates.apply_symm_apply]
    exact u.1.property⟩
  invFun u := (⟨(splitCoordinates u.val).1, by
    change 0 ≤ (splitCoordinates u.val).1 0
    rw [splitCoordinates_zero]
    exact u.property⟩, (splitCoordinates u.val).2)
  left_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (splitCoordinates.apply_symm_apply (u.1.val, u.2))
    · change (splitCoordinates (splitCoordinates.symm (u.1.val, u.2))).2 = u.2
      rw [splitCoordinates.apply_symm_apply]
  right_inv u := by
    apply Subtype.ext
    exact splitCoordinates.symm_apply_apply u.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact splitCoordinates.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := by
    have hc := splitCoordinates.continuous.comp (continuous_subtype_val (p := fun u : E => 0 ≤ u 0))
    exact (hc.fst.subtype_mk _).prodMk hc.snd

instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

def coverChart (p : Cover) : OpenPartialHomeomorph Cover (EuclideanHalfSpace 3) :=
  (Homeomorph.prodComm S H).toOpenPartialHomeomorph.trans
    (((chartAt (EuclideanHalfSpace 1) p.2).prod (chartAt E₂ p.1)).trans
      halfProd.toOpenPartialHomeomorph)

theorem mem_coverChart (p : Cover) : p ∈ (coverChart p).source := by
  simp [coverChart, OpenPartialHomeomorph.trans_source, mem_chart_source]
  exact mem_chart_source (H := EuclideanHalfSpace 1) p.2

def baseChart (p : Cover) : OpenPartialHomeomorph Base (EuclideanHalfSpace 3) :=
  (localProject p).symm.trans (coverChart p)

theorem project_mem_baseChart (p : Cover) : project.{u} p ∈ (baseChart.{u} p).source := by
  have h : p ∈ (localProject p).source := mem_sheet p
  change localProject p p ∈ ((localProject p).symm.trans (coverChart p)).source
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨(localProject p).map_source h, ?_⟩
  change (localProject p).symm (localProject p p) ∈ (coverChart p).source
  rw [(localProject p).left_inv h]
  exact mem_coverChart p

def representative (p : Base) : Cover := Classical.choose (project_surjective p)

theorem project_representative (p : Base) : project (representative p) = p :=
  Classical.choose_spec (project_surjective p)

instance : ChartedSpace (EuclideanHalfSpace 3) Base.{u} where
  atlas := range baseChart
  chartAt p := baseChart (representative p)
  mem_chart_source p := by
    simpa only [project_representative] using project_mem_baseChart.{u} (representative p)
  chart_mem_atlas p := ⟨representative p, rfl⟩

def axis (i : Fin 3) : S :=
  ⟨EuclideanSpace.single i 1, by simp [Metric.mem_sphere]⟩

def initialHorizontal : E := (4 / 5 : ℝ) • (axis 1 : E)

theorem norm_initialHorizontal : ‖initialHorizontal‖ = 4 / 5 := by
  norm_num [initialHorizontal, axis, norm_smul]

theorem initialHorizontal_tangent : inner ℝ (axis 0 : E) initialHorizontal = 0 := by
  simp [initialHorizontal, axis, real_inner_smul_right, EuclideanSpace.inner_single_left]

theorem collision_cone {u : E} {z : ℝ}
    (h : ‖u - initialHorizontal‖ ^ 2 + (z - (-(3 / 5 : ℝ))) ^ 2 < (1 / 10 : ℝ) ^ 2) :
    0 < ‖u‖ ∧ 0 < -z ∧ Real.pi * (-z) < 4 * ‖u‖ := by
  have hu : ‖u - initialHorizontal‖ < 1 / 10 := by
    by_contra! hu
    have hprod : 0 ≤ (‖u - initialHorizontal‖ - 1 / 10) * (‖u - initialHorizontal‖ + 1 / 10) :=
      mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    nlinarith [sq_nonneg (z + 3 / 5)]
  have hzl : -(7 / 10 : ℝ) < z := by
    by_contra! hz
    have hprod : 0 ≤ (-z - 7 / 10) * (-z - 1 / 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg ‖u - initialHorizontal‖]
  have hzr : z < -(1 / 2 : ℝ) := by
    by_contra! hz
    have hprod : 0 ≤ (z + 1 / 2) * (z + 7 / 10) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg ‖u - initialHorizontal‖]
  have hn := norm_sub_norm_le initialHorizontal u
  rw [norm_initialHorizontal, norm_sub_rev initialHorizontal u] at hn
  have hh : 7 / 10 < ‖u‖ := by linarith
  have hz : 0 < -z := by linarith
  refine ⟨by linarith, hz, ?_⟩
  calc
    Real.pi * (-z) < 4 * (-z) := mul_lt_mul_of_pos_right Real.pi_lt_four hz
    _ < 4 * ‖u‖ := by linarith

def normalized (u : E) (hu : 0 < ‖u‖) : S :=
  ⟨‖u‖⁻¹ • u, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hu.ne'⟩

theorem normalized_tangent (x : S) (u : E) (hu : 0 < ‖u‖)
    (hx : inner ℝ (x : E) u = 0) : inner ℝ (x : E) (normalized u hu : E) = 0 := by
  simp [normalized, real_inner_smul_right, hx]

theorem smul_normalized (u : E) (hu : 0 < ‖u‖) : ‖u‖ • (normalized u hu : E) = u := by
  change ‖u‖ • (‖u‖⁻¹ • u) = u
  rw [smul_smul, mul_inv_cancel₀ hu.ne', one_smul]

open S_mo_322226

abbrev HalfProductModel := (𝓡∂ 1).prod (𝓡 2)
abbrev CoverModel := (𝓡 2).prod (𝓡∂ 1)

theorem smooth_halfProd : ContMDiff HalfProductModel (𝓡∂ 3) ∞ halfProd := by
  have h : ContMDiff HalfProductModel 𝓘(ℝ, E) ∞ (splitCoordinates.symm ∘ HalfProductModel) :=
    splitCoordinates.symm.toContinuousLinearMap.contMDiff.comp HalfProductModel.contMDiff
  rw [← contMDiffOn_univ]
  refine ((𝓡∂ 3).contMDiffOn_symm.comp h.contMDiffOn ?_).congr ?_
  · intro u _
    exact ⟨halfProd u, rfl⟩
  · intro u _
    exact ((𝓡∂ 3).left_inv (halfProd u)).symm

theorem smooth_halfProd_symm : ContMDiff (𝓡∂ 3) HalfProductModel ∞ halfProd.symm := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E₁ × E₂) ∞ (splitCoordinates ∘ (𝓡∂ 3)) :=
    splitCoordinates.toContinuousLinearMap.contMDiff.comp (𝓡∂ 3).contMDiff
  rw [← contMDiffOn_univ]
  refine (HalfProductModel.contMDiffOn_symm.comp h.contMDiffOn ?_).congr ?_
  · intro u _
    exact ⟨halfProd.symm u, rfl⟩
  · intro u _
    exact (HalfProductModel.left_inv (halfProd.symm u)).symm

theorem smooth_coverChart (p : Cover) :
    ContMDiffOn CoverModel (𝓡∂ 3) ∞ (coverChart p) (coverChart p).source := by
  let e : OpenPartialHomeomorph (H × S) (ModelProd (EuclideanHalfSpace 1) E₂) :=
    (chartAt (EuclideanHalfSpace 1) p.2).prod (chartAt E₂ p.1)
  have hs : ContMDiff CoverModel HalfProductModel ∞ (Homeomorph.prodComm S H) :=
    contMDiff_snd.prodMk contMDiff_fst
  have he : ContMDiffOn HalfProductModel HalfProductModel ∞ e e.source :=
    contMDiffOn_chart (x := (p.2, p.1))
  refine smooth_halfProd.comp_contMDiffOn (he.comp hs.contMDiffOn ?_)
  intro u hu
  exact hu.2.1

theorem smooth_coverChart_symm (p : Cover) :
    ContMDiffOn (𝓡∂ 3) CoverModel ∞ (coverChart p).symm (coverChart p).target := by
  let e : OpenPartialHomeomorph (H × S) (ModelProd (EuclideanHalfSpace 1) E₂) :=
    (chartAt (EuclideanHalfSpace 1) p.2).prod (chartAt E₂ p.1)
  have hs : ContMDiff HalfProductModel CoverModel ∞ (Homeomorph.prodComm H S) :=
    contMDiff_snd.prodMk contMDiff_fst
  have he : ContMDiffOn HalfProductModel HalfProductModel ∞ e.symm e.target :=
    contMDiffOn_chart_symm (x := (p.2, p.1))
  refine hs.comp_contMDiffOn (he.comp smooth_halfProd_symm.contMDiffOn ?_)
  intro u hu
  exact hu.1.2

theorem interval_inverse_contDiff (v : H) :
    ContDiffOn ℝ ∞ (fun u => ((extChartAt (𝓡∂ 1) v).symm u).val)
      (extChartAt (𝓡∂ 1) v).target := by
  have heval : ContDiff ℝ ∞ (fun u : E₁ => u 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toContinuousLinearMap).contDiff
  change ContDiffOn ℝ ∞ (fun u => ((chartAt (EuclideanHalfSpace 1) v).symm ((𝓡∂ 1).symm u)).val)
    ((chartAt (EuclideanHalfSpace 1) v).extend (𝓡∂ 1)).target
  have hchart : chartAt (EuclideanHalfSpace 1) v =
      if v.val < 2 then IccLeftChart (-2) 2 else IccRightChart (-2) 2 := rfl
  rw [hchart]
  split
  · refine (heval.add (contDiff_const (c := (-2 : ℝ)))).contDiffOn.congr ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hw : ((𝓡∂ 1).symm u).val 0 ≤ 2 - (-2) := le_of_lt hu.1
    rw [IccLeftChart_symm_apply_of_le hw]
    change ((𝓡∂ 1).symm u).val 0 + (-2) = u 0 + (-2)
    rw [show ((𝓡∂ 1).symm u).val = u from (𝓡∂ 1).right_inv hu.2]
  · refine ((contDiff_const (c := (2 : ℝ))).sub heval).contDiffOn.congr ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hw : ((𝓡∂ 1).symm u).val 0 ≤ 2 - (-2) := le_of_lt hu.1
    rw [IccRightChart_symm_apply_of_le hw]
    change 2 - ((𝓡∂ 1).symm u).val 0 = 2 - u 0
    rw [show ((𝓡∂ 1).symm u).val = u from (𝓡∂ 1).right_inv hu.2]

theorem interval_value_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : H → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x y => ?_⟩
  change ContDiffOn ℝ ∞ (fun u => ((extChartAt (𝓡∂ 1) x).symm u).val) _
  exact (interval_inverse_contDiff x).mono inter_subset_left

theorem smooth_flip : ContMDiff CoverModel CoverModel ∞ flip := by
  let f : H → ℝ := fun t => -t.val
  have hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ f := interval_value_smooth.neg
  have hmap : MapsTo f univ (Icc (-2) 2) := by
    intro t _
    change -t.val ∈ Icc (-2) 2
    rcases t.property with ⟨hl, hr⟩
    constructor <;> linarith
  let reflHeight : H → H := fun t => ⟨f t, hmap (mem_univ t)⟩
  have hheight : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ reflHeight := by
    rw [← contMDiffOn_univ]
    refine (contMDiffOn_projIcc.comp hf.contMDiffOn hmap).congr ?_
    intro t ht
    exact (projIcc_of_mem (by norm_num : (-2 : ℝ) ≤ 2) (hmap ht)).symm
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun x : S => -x) := contMDiff_neg_sphere (n := 2)
  exact (hs.comp contMDiff_fst).prodMk (hheight.comp contMDiff_snd)

theorem smooth_base_transition (p q : Cover) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((baseChart.{u} p).symm.trans (baseChart q))
      ((baseChart.{u} p).symm.trans (baseChart q)).source := by
  let e := (baseChart.{u} p).symm.trans (baseChart q)
  let f : EuclideanHalfSpace 3 → Cover := (coverChart p).symm
  let r := localProject.{u} q
  have hf : ContMDiffOn (𝓡∂ 3) CoverModel ∞ f e.source :=
    (smooth_coverChart_symm p).mono (fun _ ht => ht.1.1)
  intro t ht
  have hq : project (f t) ∈ r.target := ht.2.1
  have hq' : r.symm (project (f t)) ∈ sheet q := r.map_target hq
  have hchoice : ∃ F : Cover → Cover, ContMDiff CoverModel CoverModel ∞ F ∧
      (∀ x, project.{u} (F x) = project x) ∧ F (f t) ∈ sheet q := by
    have heq : project (f t) = project (r.symm (project (f t))) := (r.right_inv hq).symm
    rcases (project_eq_iff _ _).1 heq with h | h
    · exact ⟨id, contMDiff_id, fun _ => rfl, h ▸ hq'⟩
    · exact ⟨flip, smooth_flip, project_flip, h ▸ hq'⟩
  obtain ⟨F, hF, hpF, hFt⟩ := hchoice
  let A := e.source ∩ (F ∘ f) ⁻¹' sheet q
  have hFf := hF.comp_contMDiffOn hf
  have hA : A ∈ 𝓝 t := inter_mem (e.open_source.mem_nhds ht)
    ((hFf.continuousOn.continuousAt (e.open_source.mem_nhds ht)).preimage_mem_nhds
      ((isOpen_sheet q).mem_nhds hFt))
  have hlift (z : EuclideanHalfSpace 3) (hz : z ∈ A) :
      r.symm (project (f z)) = F (f z) := by
    change r.symm (project (f z)) = F (f z)
    rw [← hpF (f z)]
    exact r.left_inv hz.2
  have htarget : MapsTo (F ∘ f) A (coverChart q).source := by
    intro z hz
    change F (f z) ∈ (coverChart q).source
    rw [← hlift z hz]
    exact hz.1.2.2
  have hc := (smooth_coverChart q).comp (hFf.mono inter_subset_left) htarget
  have he : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ e A := by
    refine hc.congr ?_
    intro z hz
    change coverChart q (r.symm (project (f z))) = coverChart q (F (f z))
    rw [hlift z hz]
  exact ((he t ⟨ht, hFt⟩).contMDiffAt hA).contMDiffWithinAt

theorem smooth_half_coordinates {f : EuclideanHalfSpace 3 → EuclideanHalfSpace 3}
    {s : Set (EuclideanHalfSpace 3)} (hf : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ f s) :
    ContDiffOn ℝ ∞ ((𝓡∂ 3) ∘ f ∘ (𝓡∂ 3).symm) ((𝓡∂ 3).symm ⁻¹' s ∩ range (𝓡∂ 3)) :=
  ((𝓡∂ 3).contMDiff.comp_contMDiffOn
    (hf.comp ((𝓡∂ 3).contMDiffOn_symm.mono inter_subset_right) (fun _ hz => hz.1))).contDiffOn

instance baseIsManifold : IsManifold (𝓡∂ 3) ∞ Base.{u} := by
  refine { toHasGroupoid := ⟨?_⟩ }
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨smooth_half_coordinates (smooth_base_transition.{u} p q),
    smooth_half_coordinates (smooth_base_transition.{u} q p)⟩

open IsManifold

theorem baseChart_mem_maximalAtlas (x : Cover) :
    baseChart.{u} x ∈ maximalAtlas (𝓡∂ 3) ∞ Base.{u} :=
  subset_maximalAtlas ⟨x, rfl⟩

theorem smooth_localLift (x : Cover) :
    ContMDiffOn (𝓡∂ 3) CoverModel ∞ (localProject.{u} x).symm (baseChart.{u} x).source := by
  have hc := contMDiffOn_of_mem_maximalAtlas (baseChart_mem_maximalAtlas.{u} x)
  have htarget : MapsTo (baseChart.{u} x) (baseChart.{u} x).source (coverChart x).target := by
    intro a ha
    exact (coverChart x).map_source ha.2
  refine ((smooth_coverChart_symm x).comp hc htarget).congr ?_
  intro a ha
  exact ((coverChart x).left_inv ha.2).symm

theorem smooth_project : ContMDiff CoverModel (𝓡∂ 3) ∞ project.{u} := by
  intro x
  let A := sheet x ∩ (coverChart x).source
  have hxt : x ∈ A := ⟨mem_sheet x, mem_coverChart x⟩
  have hA : IsOpen A := (isOpen_sheet x).inter (coverChart x).open_source
  have htarget : MapsTo (coverChart x) A (baseChart.{u} x).target := by
    intro a ha
    refine ⟨(coverChart x).map_source ha.2, ?_⟩
    change (coverChart x).symm (coverChart x a) ∈ (localProject.{u} x).source
    rw [(coverChart x).left_inv ha.2]
    exact ha.1
  have hc : ContMDiffOn CoverModel (𝓡∂ 3) ∞ project.{u} A := by
    refine ((contMDiffOn_symm_of_mem_maximalAtlas (baseChart_mem_maximalAtlas.{u} x)).comp
      ((smooth_coverChart x).mono inter_subset_right) htarget).congr ?_
    intro a ha
    change project a = project ((coverChart x).symm (coverChart x a))
    rw [(coverChart x).left_inv ha.2]
  exact (hc x hxt).contMDiffAt (hA.mem_nhds hxt)

def upper (x : S) : Cover := (x, ⟨2, by norm_num⟩)

def liftAmbient (x : Cover) (p : Base) : E × ℝ :=
  let y := (localProject x).symm p
  ((y.1 : E), y.2.val)

def ambientVelocity (x : Cover) : TangentSpace (𝓡∂ 3) (project x) →ₗ[ℝ] E × ℝ :=
  (mfderiv (𝓡∂ 3) 𝓘(ℝ, E × ℝ) (liftAmbient x) (project x)).toLinearMap

theorem liftAmbient_flip (x : Cover) :
    liftAmbient.{u} (flip x) =ᶠ[𝓝 (project.{u} x)] -liftAmbient.{u} x := by
  let r := localProject.{u} x
  let s := localProject.{u} (flip x)
  have hx : project x ∈ r.target := r.map_source (mem_sheet x)
  filter_upwards [r.open_target.mem_nhds hx] with p hp
  have hr := r.right_inv hp
  have hs : flip (r.symm p) ∈ s.source := by
    have hy := r.map_target hp
    change 0 < inner ℝ (x.1 : E) ((r.symm p).1 : E) at hy
    change 0 < inner ℝ (-(x.1 : E)) (-((r.symm p).1 : E))
    simpa only [inner_neg_left, inner_neg_right, neg_neg] using hy
  have hproj : s (flip (r.symm p)) = p := (project_flip _).trans hr
  have he : s.symm p = flip (r.symm p) :=
    (congrArg s.symm hproj.symm).trans (s.left_inv hs)
  change ((↑(s.symm p).1 : E), (s.symm p).2.val) =
    -((↑(r.symm p).1 : E), (r.symm p).2.val)
  rw [he]
  rfl

theorem boundary_project (x : Cover) (hx : x.2.val = -2 ∨ x.2.val = 2) :
    project.{u} x ∈ (𝓡∂ 3).boundary Base.{u} := by
  let e := baseChart.{u} x
  have he : e ∈ atlas (EuclideanHalfSpace 3) Base.{u} := ⟨x, rfl⟩
  change (𝓡∂ 3).IsBoundaryPoint (project.{u} x)
  apply (ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := 𝓡∂ 3) (n := ∞)
    (by simp) he (project_mem_baseChart.{u} x)).2
  have hmem : e.extend (𝓡∂ 3) (project x) ∈ (e.extend (𝓡∂ 3)).target :=
    (e.extend (𝓡∂ 3)).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using
        (project_mem_baseChart.{u} x))
  refine ⟨subset_closure hmem, ?_⟩
  intro hi'
  have hsubset : (e.extend (𝓡∂ 3)).target ⊆ range (𝓡∂ 3) := by
    rw [OpenPartialHomeomorph.extend_target]
    exact inter_subset_right
  have hpos := interior_mono hsubset hi'
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hpos
  change 0 < (e (project x)).val 0 at hpos
  change 0 < (coverChart x ((localProject.{u} x).symm (localProject x x))).val 0 at hpos
  rw [(localProject x).left_inv (mem_sheet x)] at hpos
  change 0 < splitCoordinates.symm
    (((chartAt (EuclideanHalfSpace 1) x.2) x.2).val, (chartAt E₂ x.1) x.1) 0 at hpos
  rw [← splitCoordinates_zero, splitCoordinates.apply_symm_apply] at hpos
  have hchart : chartAt (EuclideanHalfSpace 1) x.2 =
      if x.2.val < 2 then IccLeftChart (-2) 2 else IccRightChart (-2) 2 := rfl
  rw [hchart] at hpos
  rcases hx with hl | hr
  · rw [if_pos (by linarith), IccLeftChart_apply] at hpos
    change 0 < x.2.val - (-2) at hpos
    linarith
  · rw [if_neg (by linarith), IccRightChart_apply] at hpos
    change 0 < 2 - x.2.val at hpos
    linarith

theorem smooth_localLift_at (x : Cover) :
    ContMDiffAt (𝓡∂ 3) CoverModel ∞ (localProject.{u} x).symm (project.{u} x) :=
  (smooth_localLift x _ (project_mem_baseChart x)).contMDiffAt
    ((baseChart x).open_source.mem_nhds (project_mem_baseChart x))

theorem localLift_project (x : Cover) : (localProject.{u} x).symm (project x) = x :=
  (localProject.{u} x).left_inv (mem_sheet x)

theorem mfderiv_localLift_surjective (x : Cover) :
    Function.Surjective (mfderiv (𝓡∂ 3) CoverModel (localProject.{u} x).symm (project x)) := by
  let r := localProject.{u} x
  have hcomp : r.symm ∘ project =ᶠ[𝓝 x] id := by
    filter_upwards [r.open_source.mem_nhds (mem_sheet x)] with y hy
    exact r.left_inv hy
  have hD := ((hasMFDerivAt_id (I := CoverModel) (x := x)).congr_of_eventuallyEq hcomp).mfderiv
  rw [mfderiv_comp x ((smooth_localLift_at x).mdifferentiableAt (by simp))
    ((smooth_project x).mdifferentiableAt (by simp))] at hD
  intro w
  exact ⟨mfderiv CoverModel (𝓡∂ 3) project.{u} x w,
    congrArg (fun f => f w) hD⟩

theorem ambientVelocity_components (x : Cover) (v : TangentSpace (𝓡∂ 3) (project.{u} x)) :
    let w := mfderiv (𝓡∂ 3) CoverModel (localProject.{u} x).symm (project x) v
    ambientVelocity.{u} x v =
      (mfderiv (𝓡 2) 𝓘(ℝ, E) ((↑) : S → E) x.1 w.1,
       mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) x.2 w.2) := by
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let r := localProject.{u} x
  let F : Cover → E × ℝ := fun y => ((y.1 : E), y.2.val)
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ ((↑) : S → E) := contMDiff_coe_sphere
  have h₁ : ContMDiff CoverModel 𝓘(ℝ, E) ∞ ((Subtype.val : S → E) ∘ (Prod.fst : Cover → S)) :=
    hs.comp contMDiff_fst
  have h₂ : ContMDiff CoverModel 𝓘(ℝ, ℝ) ∞ (Subtype.val ∘ (Prod.snd : Cover → H)) :=
    interval_value_smooth.comp contMDiff_snd
  have hF : ContMDiff CoverModel 𝓘(ℝ, E × ℝ) ∞ F := h₁.prodMk_space h₂
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, E × ℝ) (F ∘ r.symm) (project x) v = _
  rw [mfderiv_comp_of_eq ((hF x).mdifferentiableAt (by simp))
    ((smooth_localLift_at x).mdifferentiableAt (by simp)) (localLift_project x)]
  let w : E₂ × E₁ := mfderiv (𝓡∂ 3) CoverModel r.symm (project x) v
  change mfderiv CoverModel 𝓘(ℝ, E × ℝ) F (r.symm (project x)) w = _
  rw [show r.symm (project x) = x from localLift_project x]
  unfold F
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hD := mfderiv_prodMk ((h₁ x).mdifferentiableAt (by simp))
    ((h₂ x).mdifferentiableAt (by simp))
  refine (congrArg (fun D : E₂ × E₁ →L[ℝ] E × ℝ => D w) hD).trans ?_
  apply Prod.ext
  · change mfderiv CoverModel 𝓘(ℝ, E) ((Subtype.val : S → E) ∘ Prod.fst) x w = _
    rw [mfderiv_comp _ ((hs x.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      mfderiv_fst]
    rfl
  · change mfderiv CoverModel 𝓘(ℝ, ℝ) ((Subtype.val : H → ℝ) ∘ Prod.snd) x w = _
    rw [mfderiv_comp _ ((interval_value_smooth x.2).mdifferentiableAt (by simp))
      mdifferentiableAt_snd, mfderiv_snd]
    rfl

theorem ambientVelocity_tangent (x : Cover) (p : Base.{u}) (hp : project x = p)
    (v : TangentSpace (𝓡∂ 3) p) : inner ℝ (x.1 : E) (ambientVelocity.{u} x v).1 = 0 := by
  subst p
  rw [ambientVelocity_components]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  rw [← range_mfderiv_coe_sphere (n := 2) x.1]
  exact ⟨_, rfl⟩

theorem ambientVelocity_surj (x : Cover) (u : E) (z : ℝ) (hu : inner ℝ (x.1 : E) u = 0) :
    ∃ v, ambientVelocity.{u} x v = (u, z) := by
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  have hu' := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
  rw [← range_mfderiv_coe_sphere (n := 2) x.1] at hu'
  obtain ⟨h, hh⟩ := hu'
  obtain ⟨v, hv⟩ := mfderiv_localLift_surjective.{u} x
    (h, z • (1 : TangentSpace (𝓡∂ 1) x.2))
  refine ⟨v, ?_⟩
  rw [ambientVelocity_components, hv]
  change (mfderiv (𝓡 2) 𝓘(ℝ, E) (Subtype.val : S → E) x.1 h,
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) x.2 (z • 1)) = (u, z)
  apply Prod.ext
  · exact hh
  · change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) x.2 (z • 1) = z
    rw [map_smul]
    have hone : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) x.2 1 = 1 :=
      mfderiv_subtypeVal_Icc_one x.2
    calc
      _ = z • (1 : ℝ) := congrArg (z • ·) hone
      _ = z := mul_one z

theorem mfderiv_localLift_injective (x : Cover) :
    Function.Injective (mfderiv (𝓡∂ 3) CoverModel (localProject.{u} x).symm (project x)) := by
  let f : E →ₗ[ℝ] E₂ × E₁ :=
    (mfderiv (𝓡∂ 3) CoverModel (localProject.{u} x).symm (project x)).toLinearMap
  have hr : Module.finrank ℝ E = Module.finrank ℝ (E₂ × E₁) := by
    simp [E, E₁, E₂, Module.finrank_prod]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := f)).2
    (mfderiv_localLift_surjective x)

theorem interval_derivative_injective (z : H) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) z) := by
  let f : E₁ →ₗ[ℝ] ℝ :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) z).toLinearMap
  have hr : Module.finrank ℝ E₁ = Module.finrank ℝ ℝ := by simp [E₁]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := f)).2
  intro w
  refine ⟨w • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩
  change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) z (w • 1) = w
  rw [map_smul]
  have h : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : H → ℝ) z 1 = 1 :=
    mfderiv_subtypeVal_Icc_one z
  exact (congrArg (w • ·) h).trans (mul_one w)

theorem ambientVelocity_injective (x : Cover) : Function.Injective (ambientVelocity.{u} x) := by
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  intro v w h
  rw [ambientVelocity_components, ambientVelocity_components] at h
  apply mfderiv_localLift_injective x
  apply Prod.ext
  · exact mfderiv_coe_sphere_injective (n := 2) x.1 (congrArg Prod.fst h)
  · exact interval_derivative_injective x.2 (congrArg Prod.snd h)

theorem smooth_liftAmbient_at (x : Cover) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, E × ℝ) ∞ (liftAmbient.{u} x) (project x) := by
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ ((↑) : S → E) := contMDiff_coe_sphere
  have h₁ : ContMDiff CoverModel 𝓘(ℝ, E) ∞ (fun y : Cover => (y.1 : E)) :=
    hs.comp contMDiff_fst
  have h₂ : ContMDiff CoverModel 𝓘(ℝ, ℝ) ∞ (fun y : Cover => y.2.val) :=
    interval_value_smooth.comp contMDiff_snd
  exact (h₁.prodMk_space h₂).contMDiffAt.comp _ (smooth_localLift_at x)

abbrev Ambient := E × ℝ

def ambientForm : Ambient →L[ℝ] Ambient →L[ℝ] ℝ :=
  let f := ContinuousLinearMap.fst ℝ E ℝ
  let g := ContinuousLinearMap.snd ℝ E ℝ
  let k : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  k.bilinearComp f f +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp g g

theorem ambientForm_apply (a b : Ambient) :
    ambientForm a b = inner ℝ a.1 b.1 + a.2 * b.2 := rfl

def pullAmbient (D : E →L[ℝ] Ambient) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E Ambient ℝ).flip D).comp (ambientForm.comp D)

theorem pullAmbient_apply (D : E →L[ℝ] Ambient) (v w : E) :
    pullAmbient D v w = ambientForm (D v) (D w) := rfl

theorem pullAmbient_neg (D : E →L[ℝ] Ambient) : pullAmbient (-D) = pullAmbient D := by
  ext v w
  simp [pullAmbient_apply]

set_option synthInstance.maxHeartbeats 120000 in
theorem smooth_pullAmbient : ContDiff ℝ ∞ pullAmbient := by
  unfold pullAmbient
  let C := (ContinuousLinearMap.compL ℝ E Ambient ℝ).flip
  have hC : ContDiff ℝ ∞ (fun D : E →L[ℝ] Ambient => C D) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] Ambient)
      (F := (Ambient →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) (n := ∞) C
  let F : (E →L[ℝ] Ambient) →L[ℝ] (E →L[ℝ] Ambient →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E Ambient (Ambient →L[ℝ] ℝ) ambientForm
  have hF : ContDiff ℝ ∞ (fun D : E →L[ℝ] Ambient => ambientForm.comp D) := by
    change ContDiff ℝ ∞ ⇑F
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] Ambient)
      (F := E →L[ℝ] Ambient →L[ℝ] ℝ) (n := ∞) F
  exact hC.clm_comp hF

abbrev liftDerivative (x : Cover) (p : Base.{u}) : E →L[ℝ] Ambient :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, Ambient) (liftAmbient.{u} x) p

theorem liftDerivative_flip (x : Cover) :
    liftDerivative.{u} (flip x) (project (flip x)) = -liftDerivative.{u} x (project x) := by
  rw [project_flip]
  exact ((liftAmbient_flip.{u} x).mfderiv_eq (I := 𝓡∂ 3)
    (I' := 𝓘(ℝ, Ambient))).trans mfderiv_neg

theorem liftAmbient_agree (x y : Cover) (hy : y ∈ (localProject.{u} x).source) :
    liftAmbient.{u} y =ᶠ[𝓝 (project.{u} y)] liftAmbient.{u} x := by
  let r := localProject.{u} y
  let s := localProject.{u} x
  have hy' : project.{u} y ∈ r.target := r.map_source (mem_sheet y)
  have hy₀ : r.symm (project y) = y := localLift_project y
  have hpre : ∀ᶠ p in 𝓝 (project.{u} y), r.symm p ∈ s.source :=
    (r.symm.continuousOn.continuousAt (r.open_target.mem_nhds hy')).eventually
      (s.open_source.mem_nhds (hy₀.symm ▸ hy))
  filter_upwards [r.open_target.mem_nhds hy', hpre] with p hp hps
  have h : s (r.symm p) = p := r.right_inv hp
  have hh : s.symm p = r.symm p := (congrArg s.symm h.symm).trans (s.left_inv hps)
  unfold liftAmbient
  rw [show (localProject.{u} x).symm p = (localProject.{u} y).symm p from hh]

def roundInner (p : Base.{u}) : E →L[ℝ] E →L[ℝ] ℝ :=
  pullAmbient (liftDerivative (representative p) p)

theorem roundInner_project (x : Cover) :
    roundInner (project.{u} x) = pullAmbient (liftDerivative.{u} x (project x)) := by
  have h := (project_eq_iff.{u} x (representative (project.{u} x))).1
    (project_representative (project.{u} x)).symm
  unfold roundInner
  rcases h with he | he
  · rw [← he]
  · rw [← he]
    have hflip := liftDerivative_flip.{u} x
    rw [project_flip] at hflip
    rw [hflip, pullAmbient_neg]

theorem roundInner_lift (x : Cover) {p : Base.{u}} (hp : p ∈ (localProject.{u} x).target) :
    roundInner p = pullAmbient (liftDerivative.{u} x p) := by
  let r := localProject.{u} x
  have hp' : project.{u} (r.symm p) = p := r.right_inv hp
  rw [← hp', roundInner_project]
  congr 1
  exact (liftAmbient_agree x (r.symm p) (r.map_target hp)).mfderiv_eq

theorem roundInner_sq (x : Cover) (v : E) :
    roundInner (project.{u} x) v v =
      ‖(ambientVelocity.{u} x v).1‖ ^ 2 + (ambientVelocity.{u} x v).2 ^ 2 := by
  simp only [roundInner_project, pullAmbient_apply, ambientForm_apply,
    real_inner_self_eq_norm_sq, pow_two]
  rfl

def roundMetric : S_mo_322226.Metric (d := 3) (M := Base.{u}) where
  inner := roundInner
  symm := by
    intro p v w
    obtain ⟨x, rfl⟩ := project_surjective p
    change E at v w
    change roundInner (project.{u} x) v w = roundInner (project x) w v
    rw [roundInner_project]
    simp only [pullAmbient_apply, ambientForm_apply]
    rw [real_inner_comm, mul_comm]
  pos := by
    intro p v hv
    obtain ⟨x, rfl⟩ := project_surjective p
    change E at v
    change 0 < roundInner (project.{u} x) v v
    rw [roundInner_sq]
    have hn : ambientVelocity.{u} x v ≠ 0 := by
      intro h
      apply hv
      exact ambientVelocity_injective x (h.trans (map_zero _).symm)
    by_contra! h
    apply hn
    apply Prod.ext
    · exact norm_eq_zero.mp (by nlinarith [sq_nonneg (ambientVelocity.{u} x v).2])
    · change (ambientVelocity.{u} x v).2 = (0 : ℝ)
      nlinarith [sq_nonneg ‖(ambientVelocity.{u} x v).1‖]
  isVonNBounded := by
    intro p
    obtain ⟨x, rfl⟩ := project_surjective p
    let A : E →ₗ[ℝ] Ambient := (liftDerivative.{u} x (project x)).toLinearMap
    have hi : Function.Injective A := ambientVelocity_injective.{u} x
    obtain ⟨K, _, hK⟩ := (LinearMap.injective_iff_antilipschitz A).1 hi
    change IsVonNBounded ℝ {v : E | roundInner (project.{u} x) v v < 1}
    apply (NormedSpace.isVonNBounded_iff' ℝ).2
    refine ⟨K, fun v hv => ?_⟩
    change roundInner (project.{u} x) v v < 1 at hv
    rw [roundInner_sq] at hv
    have hv' : ‖ambientVelocity.{u} x v‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      constructor
      · nlinarith [sq_nonneg (ambientVelocity.{u} x v).2]
      · rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ‖(ambientVelocity.{u} x v).1‖]
    have hd := hK.le_mul_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at hd
    exact hd.trans (mul_le_of_le_one_right K.coe_nonneg (show ‖A v‖ ≤ 1 from hv'))
  contMDiff := by
    intro p
    obtain ⟨x, rfl⟩ := project_surjective p
    let G (q : Base.{u}) : TangentSpace (𝓡∂ 3) q →L[ℝ] TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ :=
      roundInner q
    apply (Bundle.contMDiffAt_section (IB := 𝓡∂ 3) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (s := G) (project.{u} x)).2
    let f := liftAmbient.{u} x
    let p := project.{u} x
    let D := inTangentCoordinates (𝓡∂ 3) 𝓘(ℝ, Ambient) id f (liftDerivative.{u} x) p
    have hD : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, E →L[ℝ] Ambient) ∞ D p :=
      (smooth_liftAmbient_at x).mfderiv_const (by simp)
    have hP := smooth_pullAmbient.contMDiff.contMDiffAt.comp p hD
    apply hP.congr_of_eventuallyEq
    have ht : p ∈ (localProject.{u} x).target := (localProject.{u} x).map_source (mem_sheet x)
    filter_upwards [(localProject.{u} x).open_target.mem_nhds ht,
      (chartAt (EuclideanHalfSpace 3) p).open_source.mem_nhds (mem_chart_source _ _)] with q hq hq'
    rw [hom_trivializationAt_apply]
    ext v w
    have hq₁ : q ∈ (trivializationAt E (TangentSpace (𝓡∂ 3)) p).baseSet := hq'
    have hq₂ : q ∈ (trivializationAt ℝ (Bundle.Trivial Base.{u} ℝ) p).baseSet := by simp
    change (ContinuousLinearMap.inCoordinates E (TangentSpace (𝓡∂ 3))
      (E →L[ℝ] ℝ) (fun q : Base.{u} => TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ)
      p q p q (G q)) v w = pullAmbient (D q) v w
    rw [inCoordinates_apply_eq₂ hq₁ hq₁ hq₂]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    change roundInner q _ _ = _
    rw [roundInner_lift x hq]
    unfold D inTangentCoordinates ContinuousLinearMap.inCoordinates
    simp only [id_eq, TangentBundle.continuousLinearMapAt_model_space]
    let e := trivializationAt E (TangentSpace (𝓡∂ 3)) p
    change ambientForm (liftDerivative x q (e.symm q v)) (liftDerivative x q (e.symm q w)) =
      ambientForm (liftDerivative x q (e.symmL ℝ q v)) (liftDerivative x q (e.symmL ℝ q w))
    rw [e.symmL_apply hq₁, e.symmL_apply hq₁]

theorem roundMetric_sq (x : Cover) (v : TangentSpace (𝓡∂ 3) (project.{u} x)) :
    roundMetric.{u}.inner (project x) v v =
      ‖(ambientVelocity.{u} x v).1‖ ^ 2 + (ambientVelocity.{u} x v).2 ^ 2 := by
  exact roundInner_sq x v

theorem smooth_liftAmbient_on (x : Cover) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Ambient) ∞ (liftAmbient.{u} x) (baseChart.{u} x).source := by
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ ((↑) : S → E) := contMDiff_coe_sphere
  have h₁ : ContMDiff CoverModel 𝓘(ℝ, E) ∞ (fun y : Cover => (y.1 : E)) :=
    hs.comp contMDiff_fst
  have h₂ : ContMDiff CoverModel 𝓘(ℝ, ℝ) ∞ (fun y : Cover => y.2.val) :=
    interval_value_smooth.comp contMDiff_snd
  exact (h₁.prodMk_space h₂).comp_contMDiffOn (smooth_localLift x)

def chartLift (a : Base.{u}) : E → Ambient :=
  liftAmbient (representative a) ∘ (extChartAt (𝓡∂ 3) a).symm

theorem chartLift_smooth (a : Base.{u}) :
    ContDiffOn ℝ ∞ (chartLift a) (extChartAt (𝓡∂ 3) a).target := by
  let e := extChartAt (𝓡∂ 3) a
  have hmap : MapsTo e.symm e.target (baseChart (representative a)).source := by
    intro z hz
    change e.symm z ∈ (chartAt (EuclideanHalfSpace 3) a).source
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact e.map_target hz
  exact ((smooth_liftAmbient_on (representative a)).comp
    (contMDiffOn_extChartAt_symm a) hmap).contDiffOn

theorem chartLift_fderivWithin (a : Base.{u}) {z : E}
    (hz : z ∈ (extChartAt (𝓡∂ 3) a).target) :
    let e := extChartAt (𝓡∂ 3) a
    fderivWithin ℝ (chartLift a) e.target z =
      (liftDerivative (representative a) (e.symm z)).comp
        (mfderivWithin (𝓡 3) (𝓡∂ 3) e.symm e.target z) := by
  let e := extChartAt (𝓡∂ 3) a
  let x := representative a
  have hs : e.symm z ∈ (baseChart.{u} x).source := by
    change e.symm z ∈ (chartAt (EuclideanHalfSpace 3) a).source
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact e.map_target hz
  have h₁ := ((smooth_liftAmbient_on x _ hs).contMDiffAt
    ((baseChart x).open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h₂ := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡∂ 3) (n := ∞) a hz).mdifferentiableWithinAt
    (by simp)
  have hu := (uniqueDiffOn_extChartAt_target (I := 𝓡∂ 3) a z hz).uniqueMDiffWithinAt
  intro e'
  rw [← mfderivWithin_eq_fderivWithin]
  exact mfderiv_comp_mfderivWithin z h₁ h₂ hu

theorem roundMetric_inChart (a : Base.{u}) {z : E} (hz : z ∈ (extChartAt (𝓡∂ 3) a).target)
    (v w : E) :
    metricInChart roundMetric.{u} a z v w =
      ambientForm (fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z v)
        (fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z w) := by
  let e := extChartAt (𝓡∂ 3) a
  let x := representative a
  have hs : e.symm z ∈ (baseChart.{u} x).source := by
    change e.symm z ∈ (chartAt (EuclideanHalfSpace 3) a).source
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact e.map_target hz
  have hm : e.symm z ∈ (localProject.{u} x).target := hs.1
  unfold metricInChart
  dsimp only [roundMetric]
  rw [roundInner_lift x hm, chartLift_fderivWithin a hz]
  rfl

theorem chartLift_fderivWithin_tangent (a : Base.{u}) {z : E}
    (hz : z ∈ (extChartAt (𝓡∂ 3) a).target) (w : E) :
    inner ℝ (chartLift a z).1
      (fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z w).1 = 0 := by
  let e := extChartAt (𝓡∂ 3) a
  let x := representative a
  have hs : e.symm z ∈ (baseChart.{u} x).source := by
    change e.symm z ∈ (chartAt (EuclideanHalfSpace 3) a).source
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact e.map_target hz
  have hm : e.symm z ∈ (localProject.{u} x).target := hs.1
  let y := (localProject.{u} x).symm (e.symm z)
  have hp : project.{u} y = e.symm z := (localProject x).right_inv hm
  have hD : liftDerivative.{u} y (project y) = liftDerivative.{u} x (project y) :=
    (liftAmbient_agree x y ((localProject x).map_target hm)).mfderiv_eq
  rw [chartLift_fderivWithin a hz]
  change inner ℝ (y.1 : E) ((liftDerivative.{u} x (e.symm z))
    (mfderivWithin (𝓡 3) (𝓡∂ 3) e.symm e.target z w)).1 = 0
  rw [← hp, ← hD]
  exact ambientVelocity_tangent y (project y) rfl _

theorem chartLift_fderivWithin_injective (a : Base.{u}) {z : E}
    (hz : z ∈ (extChartAt (𝓡∂ 3) a).target) :
    Function.Injective (fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z) := by
  let e := extChartAt (𝓡∂ 3) a
  let x := representative a
  have hs : e.symm z ∈ (baseChart.{u} x).source := by
    change e.symm z ∈ (chartAt (EuclideanHalfSpace 3) a).source
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact e.map_target hz
  have hm : e.symm z ∈ (localProject.{u} x).target := hs.1
  let y := (localProject.{u} x).symm (e.symm z)
  have hp : project.{u} y = e.symm z := (localProject x).right_inv hm
  have hD : liftDerivative.{u} y (project y) = liftDerivative.{u} x (project y) :=
    (liftAmbient_agree x y ((localProject x).map_target hm)).mfderiv_eq
  have hu := (uniqueDiffOn_extChartAt_target (I := 𝓡∂ 3) a z hz).uniqueMDiffWithinAt
  have hg := (contMDiffWithinAt_extChartAt_symm_range (I := 𝓡∂ 3) (n := ∞) a hz).mdifferentiableWithinAt
    (by simp)
  have hDinv := (hg.mfderivWithin_mono hu (extChartAt_target_subset_range a))
  have hI := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ 3) hz
  rw [← hDinv] at hI
  rw [chartLift_fderivWithin a hz]
  change Function.Injective ((liftDerivative.{u} x (e.symm z)).comp
    (mfderivWithin (𝓡 3) (𝓡∂ 3) e.symm e.target z))
  have hi : Function.Injective (liftDerivative.{u} x (e.symm z)) := by
    rw [← hp, ← hD]
    exact ambientVelocity_injective y
  exact hi.comp hI.injective

def orientationMap (a : Base.{u}) (z : E) : Ambient →L[ℝ] Ambient :=
  let D := fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z
  D.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight ((chartLift a z).1, 0)

theorem orientationMap_apply (a : Base.{u}) (z : E) (v : Ambient) :
    orientationMap a z v =
      fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z v.1 +
        v.2 • ((chartLift a z).1, 0) := rfl

theorem chartLift_normal_unit (a : Base.{u}) (z : E) :
    inner ℝ (chartLift a z).1 (chartLift a z).1 = 1 := by
  rw [real_inner_self_eq_norm_sq]
  let y := ((localProject.{u} (representative a)).symm
    ((extChartAt (𝓡∂ 3) a).symm z)).1
  have hy : ‖(y : E)‖ = 1 := by simpa [Metric.mem_sphere] using y.property
  change ‖(y : E)‖ ^ 2 = 1
  simp [hy]

theorem orientationMap_det_ne_zero (a : Base.{u}) {z : E}
    (hz : z ∈ (extChartAt (𝓡∂ 3) a).target) :
    (orientationMap a z).toLinearMap.det ≠ 0 := by
  have hD := chartLift_fderivWithin_injective a hz
  have hker : LinearMap.ker (orientationMap a z).toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro v hv
    change orientationMap a z v = 0 at hv
    rw [orientationMap_apply] at hv
    have h := congrArg (fun w : Ambient => inner ℝ (chartLift a z).1 w.1) hv
    change inner ℝ (chartLift a z).1
      ((fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z v.1).1 +
        v.2 • (chartLift a z).1) = inner ℝ (chartLift a z).1 0 at h
    rw [inner_add_right, chartLift_fderivWithin_tangent a hz, real_inner_smul_right, chartLift_normal_unit,
      inner_zero_right, zero_add, mul_one] at h
    have hv₁ : v.1 = 0 := hD (by simpa [h] using hv)
    exact Prod.ext hv₁ h
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) hker

theorem chartLift_fderivWithin_surj_tangent (a : Base.{u}) {z : E}
    (hz : z ∈ (extChartAt (𝓡∂ 3) a).target) (v : E) (r : ℝ)
    (hv : inner ℝ (chartLift a z).1 v = 0) :
    ∃ w : E, fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z w = (v, r) := by
  have hdet := orientationMap_det_ne_zero a hz
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
    LinearMap.ker_eq_bot_iff_range_eq_top, LinearMap.range_eq_top] at hdet
  obtain ⟨q, hq⟩ := hdet (v, r)
  change orientationMap a z q = (v, r) at hq
  rw [orientationMap_apply] at hq
  have h := congrArg (fun w : Ambient => inner ℝ (chartLift a z).1 w.1) hq
  change inner ℝ (chartLift a z).1
    ((fderivWithin ℝ (chartLift a) (extChartAt (𝓡∂ 3) a).target z q.1).1 +
      q.2 • (chartLift a z).1) = inner ℝ (chartLift a z).1 v at h
  rw [inner_add_right, chartLift_fderivWithin_tangent a hz, real_inner_smul_right,
    chartLift_normal_unit, hv, zero_add, mul_one] at h
  exact ⟨q.1, by simpa [h] using hq⟩

theorem orientationMap_continuousOn (a : Base.{u}) :
    ContinuousOn (orientationMap a) (extChartAt (𝓡∂ 3) a).target := by
  let e := extChartAt (𝓡∂ 3) a
  have hD := (chartLift_smooth a).continuousOn_fderivWithin
    (uniqueDiffOn_extChartAt_target (I := 𝓡∂ 3) a) (by simp)
  let P : (E →L[ℝ] Ambient) →L[ℝ] Ambient →L[ℝ] Ambient :=
    (ContinuousLinearMap.compL ℝ Ambient E Ambient).flip (ContinuousLinearMap.fst ℝ E ℝ)
  let Q : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
    ContinuousLinearMap.smulRightL ℝ Ambient Ambient (ContinuousLinearMap.snd ℝ E ℝ)
  exact (P.continuous.comp_continuousOn hD).add
    (Q.continuous.comp_continuousOn (((chartLift_smooth a).continuousOn.fst).prodMk continuousOn_const))

theorem liftAmbient_overlap (x y : Cover) (p : Base.{u})
    (hx : p ∈ (localProject.{u} x).target) (hy : p ∈ (localProject.{u} y).target) :
    ∃ k : ℝ, (k = 1 ∨ k = -1) ∧
      liftAmbient x =ᶠ[𝓝 p] fun q => k • liftAmbient y q := by
  let v := (localProject.{u} x).symm p
  let w := (localProject.{u} y).symm p
  have hv : project.{u} v = p := (localProject x).right_inv hx
  have hw : project.{u} w = p := (localProject y).right_inv hy
  have hx' := liftAmbient_agree x v ((localProject x).map_target hx)
  have hy' := liftAmbient_agree y w ((localProject y).map_target hy)
  rw [hv] at hx'
  rw [hw] at hy'
  rcases (project_eq_iff.{u} w v).1 (hw.trans hv.symm) with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [← h] at hx'
    simpa only [one_smul] using hx'.symm.trans hy'
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [← h] at hx'
    have hf := liftAmbient_flip.{u} w
    rw [hw] at hf
    filter_upwards [hx', hy', hf] with q hq₁ hq₂ hq₃
    rw [← hq₁, hq₃, ← hq₂, neg_one_smul]
    rfl

theorem orientationMap_transition (a b p : Base.{u})
    (ha : p ∈ (extChartAt (𝓡∂ 3) a).source) (hb : p ∈ (extChartAt (𝓡∂ 3) b).source) :
    let e := extChartAt (𝓡∂ 3) a
    let f := extChartAt (𝓡∂ 3) b
    let T := fderivWithin ℝ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' f.source) (e p)
    (orientationMap a (e p)).toLinearMap.det =
      (orientationMap b (f p)).toLinearMap.det * T.toLinearMap.det := by
  let e := extChartAt (𝓡∂ 3) a
  let f := extChartAt (𝓡∂ 3) b
  let s := e.target ∩ e.symm ⁻¹' f.source
  let z := e p
  let w := f p
  let T := fderivWithin ℝ (f ∘ e.symm) s z
  have hz : z ∈ e.target := e.map_source ha
  have hw : w ∈ f.target := f.map_source hb
  have hp : e.symm z = p := e.left_inv ha
  have ha' : p ∈ (chartAt (EuclideanHalfSpace 3) a).source := by
    rwa [← extChartAt_source (I := 𝓡∂ 3)]
  have hb' : p ∈ (chartAt (EuclideanHalfSpace 3) b).source := by
    rwa [← extChartAt_source (I := 𝓡∂ 3)]
  obtain ⟨k, hk, hLift⟩ := liftAmbient_overlap (representative a) (representative b) p ha'.1 hb'.1
  have hec := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡∂ 3) (n := ∞) a hz).continuousWithinAt
  have hpre : e.symm ⁻¹' f.source ∈ 𝓝[e.target] z := hec.preimage_mem_nhdsWithin
    (hp ▸ ((isOpen_extChartAt_source b).mem_nhds hb))
  have hs : z ∈ s := ⟨hz, by change e.symm z ∈ f.source; rwa [hp]⟩
  have hu := (uniqueDiffOn_extChartAt_target (I := 𝓡∂ 3) a z hz).inter' hpre
  have hmap : MapsTo (f ∘ e.symm) s f.target := fun q hq => f.map_source hq.2
  have hba : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ f (e.symm z) := by
    rw [hp]
    exact contMDiffAt_extChartAt' hb'
  have hTc : ContDiffWithinAt ℝ ∞ (f ∘ e.symm) s z :=
    (hba.comp_contMDiffWithinAt z
      ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡∂ 3) (n := ∞) a hz).mono
        inter_subset_left)).contDiffWithinAt
  have hT := (hTc.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hFb := ((chartLift_smooth b w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hFbc : HasFDerivWithinAt (chartLift b ∘ (f ∘ e.symm))
      ((fderivWithin ℝ (chartLift b) f.target w).comp T) s z := by
    have hh : (f ∘ e.symm) z = w := congrArg f hp
    have hFb' : HasFDerivWithinAt (chartLift b)
        (fderivWithin ℝ (chartLift b) f.target w) f.target ((f ∘ e.symm) z) := hh ▸ hFb
    exact hFb'.comp z hT hmap
  have htend : Tendsto e.symm (𝓝[s] z) (𝓝 p) := by
    rw [← hp]
    exact hec.mono inter_subset_left
  have hgerm : chartLift a =ᶠ[𝓝[s] z] fun q => k • chartLift b ((f ∘ e.symm) q) := by
    filter_upwards [hLift.comp_tendsto htend, self_mem_nhdsWithin] with q hq hqs
    change liftAmbient (representative a) (e.symm q) =
      k • liftAmbient (representative b) (f.symm (f (e.symm q)))
    rw [f.left_inv hqs.2]
    exact hq
  have hval : chartLift a z = k • chartLift b w := by
    have h := hgerm.eq_of_nhdsWithin hs
    simpa only [Function.comp_apply, hp] using h
  have hD : fderivWithin ℝ (chartLift a) e.target z =
      k • (fderivWithin ℝ (chartLift b) f.target w).comp T := by
    rw [← fderivWithin_subset inter_subset_left hu
      ((chartLift_smooth a z hz).differentiableWithinAt (by simp)),
      hgerm.fderivWithin_eq_of_mem hs]
    exact (hFbc.const_smul k).fderivWithin hu
  let R : Ambient →ₗ[ℝ] Ambient := T.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hmat : (orientationMap a z).toLinearMap =
      k • (orientationMap b w).toLinearMap.comp R := by
    apply LinearMap.ext
    intro q
    change orientationMap a z q = k • orientationMap b w (T q.1, q.2)
    rw [orientationMap_apply, orientationMap_apply, hD, hval]
    have hv : (((k • chartLift b w).1, 0) : Ambient) = k • ((chartLift b w).1, 0) := by
      apply Prod.ext
      · rfl
      · simp
    simp only [hv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_add]
    rw [smul_comm q.2 k]
  change (orientationMap a z).toLinearMap.det = (orientationMap b w).toLinearMap.det * T.toLinearMap.det
  rw [hmat, LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_prodMap]
  rcases hk with rfl | rfl <;> norm_num [Ambient, E, Module.finrank_prod]

theorem base_orientable : IsOrientable (d := 3) (M := Base.{u}) := by
  let D (a p : Base.{u}) := (orientationMap a (extChartAt (𝓡∂ 3) a p)).toLinearMap.det
  let sign (a p : Base.{u}) : ℝ := if 0 < D a p then 1 else -1
  have hD (a : Base.{u}) : ContinuousOn (D a) (extChartAt (𝓡∂ 3) a).source := by
    apply ContinuousLinearMap.continuous_det.comp_continuousOn
    exact (orientationMap_continuousOn a).comp (continuousOn_extChartAt a) (extChartAt (𝓡∂ 3) a).mapsTo
  have hn (a p : Base.{u}) (hp : p ∈ (extChartAt (𝓡∂ 3) a).source) : D a p ≠ 0 :=
    orientationMap_det_ne_zero a ((extChartAt (𝓡∂ 3) a).map_source hp)
  refine ⟨sign, ?_, ?_, ?_⟩
  · intro a p hp
    rcases lt_or_gt_of_ne (hn a p hp) with h | h
    · apply (continuousWithinAt_const (b := (-1 : ℝ))).congr_of_eventuallyEq_of_mem _ hp
      filter_upwards [(hD a p hp).eventually_lt continuousWithinAt_const h] with q hq
      exact if_neg hq.not_gt
    · apply (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq_of_mem _ hp
      filter_upwards [continuousWithinAt_const.eventually_lt (hD a p hp) h] with q hq
      exact if_pos hq
  · intro a p _
    unfold sign
    split <;> simp
  · intro a b p ha hb
    let e := extChartAt (𝓡∂ 3) a
    let f := extChartAt (𝓡∂ 3) b
    let J := (fderivWithin ℝ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' f.source) (e p)).toLinearMap.det
    have ht : D a p = D b p * J := orientationMap_transition a b p ha hb
    change 0 < sign a p * sign b p * J
    have hsign (c : Base.{u}) (hc : p ∈ (extChartAt (𝓡∂ 3) c).source) :
        0 < sign c p * D c p := by
      unfold sign
      split_ifs with h
      · simpa using h
      · simpa using lt_of_le_of_ne (le_of_not_gt h) (hn c p hc)
    have hA := hsign a ha
    have hB := hsign b hb
    have hh : (sign b p) ^ 2 = 1 := by unfold sign; split <;> norm_num
    apply pos_of_mul_pos_left _ hB.le
    calc
      0 < sign a p * D a p := hA
      _ = (sign a p * sign b p * J) * (sign b p * D b p) := by
        rw [ht]
        linear_combination -(sign a p * J * D b p) * hh

theorem interior_project (x : Cover) (hl : -2 < x.2.val) (hr : x.2.val < 2) :
    (𝓡∂ 3).IsInteriorPoint (project.{u} x) := by
  let e := baseChart.{u} x
  have he : e ∈ atlas (EuclideanHalfSpace 3) Base.{u} := ⟨x, rfl⟩
  apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ 3) (n := ∞)
    (by simp) he (project_mem_baseChart.{u} x)).2
  apply e.mem_interior_extend_target (I := 𝓡∂ 3) (e.map_source (project_mem_baseChart x))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < (coverChart x ((localProject.{u} x).symm (localProject x x))).val 0
  rw [(localProject x).left_inv (mem_sheet x)]
  change 0 < splitCoordinates.symm
    (((chartAt (EuclideanHalfSpace 1) x.2) x.2).val, (chartAt E₂ x.1) x.1) 0
  rw [← splitCoordinates_zero, splitCoordinates.apply_symm_apply]
  have hchart : chartAt (EuclideanHalfSpace 1) x.2 =
      if x.2.val < 2 then IccLeftChart (-2) 2 else IccRightChart (-2) 2 := rfl
  rw [hchart, if_pos hr, IccLeftChart_apply]
  change 0 < x.2.val - (-2)
  linarith

theorem ambientForm_symm (v w : Ambient) : ambientForm v w = ambientForm w v := by
  simp only [ambientForm_apply]
  rw [real_inner_comm, mul_comm]

theorem two_le_smooth : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

theorem second_deriv_comp (F : E → Ambient) (X : ℝ → E) (t : ℝ)
    (hF : ContDiffAt ℝ ∞ F (X t)) (hX : ContDiffAt ℝ ∞ X t) :
    deriv (deriv (F ∘ X)) t =
      fderiv ℝ (fderiv ℝ F) (X t) (deriv X t) (deriv X t) +
        fderiv ℝ F (X t) (deriv (deriv X) t) := by
  have hX' := hX.differentiableAt (by simp)
  have hXd := (hX.derivWithin (m := 1) two_le_smooth).differentiableAt_one
  have hFd := (hF.fderiv_right (m := 1) two_le_smooth).differentiableAt_one
  have h := (hFd.hasFDerivAt.comp_hasDerivAt t hX'.hasDerivAt).clm_apply hXd.hasDerivAt
  have hone : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨u, hu, hFu⟩ := hF.contDiffOn (m := 1) hone (by simp)
  obtain ⟨v, hv, hXv⟩ := hX.contDiffOn (m := 1) hone (by simp)
  have he : deriv (F ∘ X) =ᶠ[𝓝 t] fun s => fderiv ℝ F (X s) (deriv X s) := by
    have hu' : interior u ∈ 𝓝 (X t) :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hu)
    have hv' : interior v ∈ 𝓝 t :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hv)
    filter_upwards [hX'.continuousAt.preimage_mem_nhds hu', hv'] with s hs hs'
    have hf := ((hFu (X s) (interior_subset hs)).contDiffAt
      (mem_interior_iff_mem_nhds.mp hs)).differentiableAt (by norm_num)
    have hx := ((hXv s (interior_subset hs')).contDiffAt
      (mem_interior_iff_mem_nhds.mp hs')).differentiableAt (by norm_num)
    exact (hf.hasFDerivAt.comp_hasDerivAt s hx.hasDerivAt).deriv
  exact he.deriv_eq.trans h.deriv

theorem chartEnergy_derivative (a : Base.{u}) {z : E}
    (hz : z ∈ interior (extChartAt (𝓡∂ 3) a).target) (u y w : E) :
    let e := extChartAt (𝓡∂ 3) a
    let D := fderiv ℝ (chartLift a) z
    let H := fderiv ℝ (fderiv ℝ (chartLift a)) z
    fderivWithin ℝ (fun z' => metricInChart roundMetric a z' y w) e.target z u =
      ambientForm (H u y) (D w) + ambientForm (D y) (H u w) := by
  let e := extChartAt (𝓡∂ 3) a
  let F := chartLift a
  have hF := (chartLift_smooth a z (interior_subset hz)).contDiffAt
    (mem_interior_iff_mem_nhds.mp hz)
  have hD := (hF.fderiv_right (m := 1) two_le_smooth).differentiableAt_one
  have hy := hD.hasFDerivAt.clm_apply (hasFDerivAt_const y z)
  have hw := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have h := (ambientForm.hasFDerivAt.comp z hy).clm_apply hw
  have he : (fun z' => metricInChart roundMetric a z' y w) =ᶠ[𝓝 z]
      fun z' => ambientForm (fderiv ℝ F z' y) (fderiv ℝ F z' w) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with z' hz'
    rw [roundMetric_inChart a (interior_subset hz'),
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz')]
  dsimp only
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz), he.fderiv_eq]
  have hh := congrArg (fun D : E →L[ℝ] ℝ => D u) h.fderiv
  simpa [F, Function.comp_def, add_comm] using hh

theorem chartEnergy_iff (a : Base.{u}) (X : ℝ → E) (t : ℝ)
    (hz : X t ∈ interior (extChartAt (𝓡∂ 3) a).target) (hX : ContDiffAt ℝ ∞ X t) (w : E) :
    let e := extChartAt (𝓡∂ 3) a
    let v := deriv X t
    let acc := deriv (deriv X) t
    let G := metricInChart roundMetric a
    let DG (u y z : E) := fderivWithin ℝ (fun x' => G x' y z) e.target (X t) u
    (2 * G (X t) acc w + 2 * DG v v w = DG w v v) ↔
      ambientForm (deriv (deriv (chartLift a ∘ X)) t) (fderiv ℝ (chartLift a) (X t) w) = 0 := by
  let F := chartLift a
  have hF := (chartLift_smooth a (X t) (interior_subset hz)).contDiffAt
    (mem_interior_iff_mem_nhds.mp hz)
  have hs := hF.isSymmSndFDerivAt (by simpa [minSmoothness] using two_le_smooth) w (deriv X t)
  dsimp only
  rw [second_deriv_comp F X t hF hX, roundMetric_inChart a (interior_subset hz),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz),
    chartEnergy_derivative a hz, chartEnergy_derivative a hz, map_add,
    ContinuousLinearMap.add_apply, hs]
  rw [ambientForm_symm (fderiv ℝ F (X t) (deriv X t))
    (fderiv ℝ (fderiv ℝ F) (X t) (deriv X t) w)]
  constructor <;> intro h <;> linarith

theorem sphere_product_acceleration (F : ℝ → Ambient) (t : ℝ) (hF : ContDiffAt ℝ ∞ F t)
    (hunit : (fun s => inner ℝ (F s).1 (F s).1) =ᶠ[𝓝 t] fun _ => (1 : ℝ))
    (hperp : ∀ (v : E) (r : ℝ), inner ℝ (F t).1 v = 0 →
      ambientForm (deriv (deriv F) t) (v, r) = 0) :
    deriv (deriv F) t = (-‖(deriv F t).1‖ ^ 2 • (F t).1, 0) := by
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let V := deriv F
  let A := deriv V t
  have hV := (hF.derivWithin (m := 1) two_le_smooth).differentiableAt_one
  have hFt := hF.differentiableAt (by simp)
  have hPV : HasDerivAt (fun s => (V s).1) A.1 t :=
    P.hasFDerivAt.comp_hasDerivAt t hV.hasDerivAt
  have hPF : HasDerivAt (fun s => (F s).1) (V t).1 t :=
    P.hasFDerivAt.comp_hasDerivAt t hFt.hasDerivAt
  obtain ⟨K, hK, hFK⟩ := hF.contDiffOn (m := 1) (WithTop.coe_le_coe.mpr le_top) (by simp)
  have hKi : interior K ∈ 𝓝 t := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK)
  have huu : ∀ᶠ s in 𝓝 t, (fun r => inner ℝ (F r).1 (F r).1) =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
    hunit.eventually_nhds
  have hvel : (fun s => inner ℝ (F s).1 (V s).1) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hKi, huu] with s hs hu
    have hfs := ((hFK s (interior_subset hs)).contDiffAt
      (mem_interior_iff_mem_nhds.mp hs)).differentiableAt_one
    have hd : HasDerivAt (fun r => (F r).1) (V s).1 s :=
      P.hasFDerivAt.comp_hasDerivAt s hfs.hasDerivAt
    have h := (hd.inner ℝ hd).deriv
    rw [hu.deriv_eq, deriv_const] at h
    have he := real_inner_comm (V s).1 (F s).1
    linarith
  have hr := (hPF.inner ℝ hPV).deriv
  rw [hvel.deriv_eq, deriv_const, real_inner_self_eq_norm_sq] at hr
  let W := A.1 + ‖(V t).1‖ ^ 2 • (F t).1
  have hW : inner ℝ (F t).1 W = 0 := by
    dsimp only [W]
    rw [inner_add_right, real_inner_smul_right, hunit.eq_of_nhds, mul_one]
    linarith
  have hA₁ : A.1 = -‖(V t).1‖ ^ 2 • (F t).1 := by
    have h := hperp W 0 hW
    rw [ambientForm_apply] at h
    change inner ℝ A.1 W + A.2 * 0 = 0 at h
    rw [mul_zero, add_zero] at h
    have hw : inner ℝ W W = 0 := by
      change inner ℝ (A.1 + _) W = 0
      rw [inner_add_left, real_inner_smul_left, hW, mul_zero, add_zero, h]
    have hw' : W = 0 := inner_self_eq_zero.mp hw
    rw [neg_smul]
    exact (eq_neg_iff_add_eq_zero).2 hw'
  have hA₂ : A.2 = 0 := by
    have h := hperp 0 1 (inner_zero_right _)
    simpa [ambientForm_apply, A, V] using h
  exact Prod.ext hA₁ hA₂

theorem geodesic_chart_acceleration {γ : ℝ → Base.{u}} {s : Set ℝ}
    (hγ : IsGeodesicOn roundMetric γ s) {t : ℝ} (ht : t ∈ interior s)
    (a : Base.{u}) (ha : γ t ∈ (extChartAt (𝓡∂ 3) a).source)
    (hp : (𝓡∂ 3).IsInteriorPoint (γ t)) :
    let X := extChartAt (𝓡∂ 3) a ∘ γ
    let F := chartLift a ∘ X
    deriv (deriv F) t = (-‖(deriv F t).1‖ ^ 2 • (F t).1, 0) := by
  let e := extChartAt (𝓡∂ 3) a
  let X := e ∘ γ
  let F := chartLift a ∘ X
  have ha' : γ t ∈ (chartAt (EuclideanHalfSpace 3) a).source := by
    rwa [← extChartAt_source (I := 𝓡∂ 3)]
  have hz : X t ∈ interior e.target :=
    ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 3) a) ha').mp hp
  have hγt := (hγ.1 t (interior_subset ht)).contMDiffAt (mem_interior_iff_mem_nhds.mp ht)
  have he : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ e (γ t) := contMDiffAt_extChartAt' ha'
  have hX : ContDiffAt ℝ ∞ X t := (he.comp t hγt).contDiffAt
  have hF : ContDiffAt ℝ ∞ F t :=
    ((chartLift_smooth a (X t) (interior_subset hz)).contDiffAt
      (mem_interior_iff_mem_nhds.mp hz)).comp t hX
  change deriv (deriv F) t = _
  apply sphere_product_acceleration F t hF
  · exact Filter.Eventually.of_forall fun _ => chartLift_normal_unit a _
  · intro v r hv
    obtain ⟨w, hw⟩ := chartLift_fderivWithin_surj_tangent a (interior_subset hz) v r hv
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)] at hw
    rw [← hw]
    exact (chartEnergy_iff a X t hz hX w).1 (hγ.2 t ht a ha w)

def phaseField (p : Ambient × Ambient) : Ambient × Ambient :=
  (p.2, (-inner ℝ p.2.1 p.2.1 • p.1.1, 0))

theorem phaseField_smooth : ContDiff ℝ 1 phaseField := by
  unfold phaseField
  have hv : ContDiff ℝ 1 (fun p : Ambient × Ambient => p.2.1) := by fun_prop
  have hx : ContDiff ℝ 1 (fun p : Ambient × Ambient => p.1.1) := by fun_prop
  exact contDiff_snd.prodMk (((hv.inner ℝ hv).neg.smul hx).prodMk contDiff_const)

theorem phase_solution_on_Icc {a b : ℝ} (hab : a < b) (F : ℝ → Ambient)
    (hF : ContDiffOn ℝ 2 F (Icc a b))
    (hacc : ∀ t ∈ Ioo a b,
      deriv (deriv F) t = (-‖(deriv F t).1‖ ^ 2 • (F t).1, 0)) :
    let P := fun t => (F t, derivWithin F (Icc a b) t)
    ContinuousOn P (Icc a b) ∧
      ∀ t ∈ Ico a b, HasDerivWithinAt P (phaseField (P t)) (Ici t) t := by
  let s := Icc a b
  let V := derivWithin F s
  let P := fun t => (F t, V t)
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hV : ContDiffOn ℝ 1 V s := hF.derivWithin hs (by norm_num)
  have hP : ContinuousOn P s := hF.continuousOn.prodMk hV.continuousOn
  have hde : EqOn (derivWithin V s) (fun t => (phaseField (P t)).2) (Ioo a b) := by
    intro t ht
    have hn : s ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hvg : V =ᶠ[𝓝 t] deriv F := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
    rw [derivWithin_of_mem_nhds hn, hvg.deriv_eq, hacc t ht]
    simp only [P, phaseField, hvg.eq_of_nhds, real_inner_self_eq_norm_sq]
  have hde' : EqOn (derivWithin V s) (fun t => (phaseField (P t)).2) s :=
    hde.of_subset_closure (hV.continuousOn_derivWithin hs le_rfl)
      (phaseField_smooth.continuous.comp_continuousOn hP).snd Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  refine ⟨hP, fun t ht => ?_⟩
  have hts : t ∈ s := ⟨ht.1, ht.2.le⟩
  have hFd : HasDerivWithinAt F (V t) s t :=
    (hF.differentiableOn (by norm_num) t hts).hasDerivWithinAt
  have hVd : HasDerivWithinAt V (derivWithin V s t) s t :=
    (hV.differentiableOn (by norm_num) t hts).hasDerivWithinAt
  have hPd := hFd.prodMk hVd
  rw [hde' hts] at hPd
  exact hPd.mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with u hu hu'
    exact ⟨ht.1.trans hu, hu'.le⟩)

theorem ambient_solution_unique_on_Icc {a b : ℝ} (hab : a < b) (F G : ℝ → Ambient)
    (hF : ContDiffOn ℝ 2 F (Icc a b)) (hG : ContDiffOn ℝ 2 G (Icc a b))
    (haccF : ∀ t ∈ Ioo a b,
      deriv (deriv F) t = (-‖(deriv F t).1‖ ^ 2 • (F t).1, 0))
    (haccG : ∀ t ∈ Ioo a b,
      deriv (deriv G) t = (-‖(deriv G t).1‖ ^ 2 • (G t).1, 0))
    (hp : F a = G a) (hv : derivWithin F (Icc a b) a = derivWithin G (Icc a b) a) :
    EqOn F G (Icc a b) := by
  let P := fun t => (F t, derivWithin F (Icc a b) t)
  let Q := fun t => (G t, derivWithin G (Icc a b) t)
  obtain ⟨hP, hPd⟩ := phase_solution_on_Icc hab F hF haccF
  obtain ⟨hQ, hQd⟩ := phase_solution_on_Icc hab G hG haccG
  obtain ⟨rP, hrP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  obtain ⟨rQ, hrQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  let R := Metric.closedBall (0 : Ambient × Ambient) (max rP rQ)
  obtain ⟨K, hK⟩ := phaseField_smooth.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have he : EqOn P Q (Icc a b) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => phaseField) (s := fun _ => R)
      (fun _ _ => hK) hP hPd
      (fun _ ht => mem_closedBall_zero_iff.mpr ((hrP _ ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _)))
      hQ hQd
      (fun _ ht => mem_closedBall_zero_iff.mpr ((hrQ _ ⟨ht.1, ht.2.le⟩).trans (le_max_right _ _)))
      (Prod.ext hp hv)
  exact fun _ ht => congrArg Prod.fst (he ht)

theorem liftAmbient_geodesic_acceleration {γ : ℝ → Base.{u}} {s : Set ℝ}
    (hγ : IsGeodesicOn roundMetric γ s) {t : ℝ} (ht : t ∈ interior s)
    (c : Cover) (hc : γ t ∈ (localProject.{u} c).target)
    (hp : (𝓡∂ 3).IsInteriorPoint (γ t)) :
    let F := liftAmbient c ∘ γ
    deriv (deriv F) t = (-‖(deriv F t).1‖ ^ 2 • (F t).1, 0) := by
  let a := γ t
  let e := extChartAt (𝓡∂ 3) a
  let F := liftAmbient c ∘ γ
  let G := chartLift a ∘ (e ∘ γ)
  have ha : γ t ∈ e.source := mem_extChartAt_source a
  have ha' : γ t ∈ (localProject.{u} (representative a)).target := by
    rw [extChartAt_source] at ha
    exact ha.1
  have hγt := (hγ.1 t (interior_subset ht)).contMDiffAt (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨k, hk, hg⟩ := liftAmbient_overlap c (representative a) (γ t) hc ha'
  have he : F =ᶠ[𝓝 t] fun u => k • G u := by
    filter_upwards [hg.comp_tendsto hγt.continuousAt,
      hγt.continuousAt.eventually ((isOpen_extChartAt_source a).mem_nhds ha)] with u hu hu'
    change liftAmbient c (γ u) = k • liftAmbient (representative a) (e.symm (e (γ u)))
    rw [e.left_inv hu']
    exact hu
  have hG := geodesic_chart_acceleration hγ ht a ha hp
  change deriv (deriv G) t = (-‖(deriv G t).1‖ ^ 2 • (G t).1, 0) at hG
  change deriv (deriv F) t = (-‖(deriv F t).1‖ ^ 2 • (F t).1, 0)
  rcases hk with rfl | rfl
  · simp only [one_smul] at he
    rw [he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds]
    exact hG
  · simp only [neg_one_smul] at he
    rw [he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds]
    have hneg : deriv (-G) = -deriv G := funext fun _ => deriv.neg
    change deriv (deriv (-G)) t = _
    rw [hneg, deriv.neg, hG]
    simp

theorem liftAmbient_initial {γ : ℝ → Base.{u}} {s : Set ℝ} {c : Cover}
    {v : TangentSpace (𝓡∂ 3) (project.{u} c)} {t : ℝ}
    (hγ : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 3) ∞ γ s t) (hs : UniqueDiffWithinAt ℝ s t)
    (h : (⟨γ t, mfderivWithin 𝓘(ℝ) (𝓡∂ 3) γ s t 1⟩ : TangentBundle (𝓡∂ 3) Base.{u}) =
      ⟨project c, v⟩) :
    HasDerivWithinAt (liftAmbient c ∘ γ) (ambientVelocity.{u} c v) s t := by
  have h0 : γ t = project c := congrArg Bundle.TotalSpace.proj h
  have hl := (smooth_liftAmbient_at c).mdifferentiableAt (by simp)
  have hc := hγ.mdifferentiableWithinAt (by simp)
  have hm := mfderiv_comp_mfderivWithin_of_eq hl hc hs.uniqueMDiffWithinAt h0
  have hD := congrArg (fun f : ℝ →L[ℝ] Ambient => f 1) hm
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_derivWithin] at hD
  have he := congrArg (fun q : TangentBundle (𝓡∂ 3) Base.{u} =>
    mfderiv (𝓡∂ 3) 𝓘(ℝ, Ambient) (liftAmbient c) q.1 q.2) h
  rw [h0] at he
  have hd : DifferentiableWithinAt ℝ (liftAmbient c ∘ γ) s t :=
    (hl.comp_mdifferentiableWithinAt_of_eq t hc h0).differentiableWithinAt
  have he' : derivWithin (liftAmbient c ∘ γ) s t = ambientVelocity.{u} c v := hD.trans he
  have hd' := hd.hasDerivWithinAt
  rw [he'] at hd'
  exact hd'

theorem liftAmbient_injOn (c : Cover) :
    InjOn (liftAmbient.{u} c) (localProject.{u} c).target := by
  intro p hp q hq h
  let r := localProject.{u} c
  have he : r.symm p = r.symm q :=
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← r.right_inv hp, ← r.right_inv hq, he]

theorem geodesic_right_eq_of_lift {γ η : ℝ → Base.{u}} {s s' : Set ℝ} {t : ℝ}
    (hγ : IsGeodesicOn roundMetric γ s) (hη : IsGeodesicOn roundMetric η s')
    (ht : t ∈ s) (ht' : t ∈ s') (c : Cover) (he : γ t = η t)
    (hc : γ t ∈ (baseChart.{u} c).source)
    (hnear : ∀ᶠ u in 𝓝[>] t, u ∈ interior s ∧ u ∈ interior s' ∧
      (𝓡∂ 3).IsInteriorPoint (γ u) ∧ (𝓡∂ 3).IsInteriorPoint (η u))
    (v : Ambient)
    (hγv : HasDerivWithinAt (liftAmbient.{u} c ∘ γ) v (Ici t) t)
    (hηv : HasDerivWithinAt (liftAmbient.{u} c ∘ η) v (Ici t) t) :
    γ =ᶠ[𝓝[>] t] η := by
  let r := baseChart.{u} c
  have hc' : η t ∈ r.source := he ▸ hc
  have hγc := (hγ.1 t ht).continuousWithinAt.eventually (r.open_source.mem_nhds hc)
  have hηc := (hη.1 t ht').continuousWithinAt.eventually (r.open_source.mem_nhds hc')
  have hs : s ∈ 𝓝[>] t := hnear.mono fun _ h => interior_subset h.1
  have hs' : s' ∈ 𝓝[>] t := hnear.mono fun _ h => interior_subset h.2.1
  have hgerm := hnear.and ((hγc.filter_mono (le_inf nhdsWithin_le_nhds
    ((le_principal_iff).2 hs))).and (hηc.filter_mono (le_inf nhdsWithin_le_nhds
    ((le_principal_iff).2 hs'))))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgerm
  obtain ⟨a, ha, hab⟩ := exists_between (show t < b from hb)
  let k := Icc t a
  have hh : ∀ u ∈ k, u ≠ t →
      (u ∈ interior s ∧ u ∈ interior s' ∧
        (𝓡∂ 3).IsInteriorPoint (γ u) ∧ (𝓡∂ 3).IsInteriorPoint (η u)) ∧
      γ u ∈ r.source ∧ η u ∈ r.source :=
    fun _ hu hut => hsub ⟨lt_of_le_of_ne hu.1 (Ne.symm hut), hu.2.trans_lt hab⟩
  have hsk : k ⊆ s := fun u hu => by
    rcases eq_or_ne u t with rfl | h
    · exact ht
    · exact interior_subset (hh u hu h).1.1
  have hsk' : k ⊆ s' := fun u hu => by
    rcases eq_or_ne u t with rfl | h
    · exact ht'
    · exact interior_subset (hh u hu h).1.2.1
  have hγmap : MapsTo γ k (baseChart.{u} c).source := fun u hu => by
    rcases eq_or_ne u t with rfl | h
    · exact hc
    · exact (hh u hu h).2.1
  have hηmap : MapsTo η k (baseChart.{u} c).source := fun u hu => by
    rcases eq_or_ne u t with rfl | h
    · exact hc'
    · exact (hh u hu h).2.2
  let F := liftAmbient c ∘ γ
  let G := liftAmbient c ∘ η
  have hF : ContDiffOn ℝ 2 F k :=
    (((smooth_liftAmbient_on c).comp (hγ.1.mono hsk) hγmap).contDiffOn).of_le two_le_smooth
  have hG : ContDiffOn ℝ 2 G k :=
    (((smooth_liftAmbient_on c).comp (hη.1.mono hsk') hηmap).contDiffOn).of_le two_le_smooth
  have hD : UniqueDiffWithinAt ℝ k t := (uniqueDiffOn_Icc ha) t ⟨le_rfl, ha.le⟩
  have heq := ambient_solution_unique_on_Icc ha F G hF hG
    (fun u hu => by
      have h := hh u (Ioo_subset_Icc_self hu) hu.1.ne'
      exact liftAmbient_geodesic_acceleration hγ h.1.1 c h.2.1.1 h.1.2.2.1)
    (fun u hu => by
      have h := hh u (Ioo_subset_Icc_self hu) hu.1.ne'
      exact liftAmbient_geodesic_acceleration hη h.1.2.1 c h.2.2.1 h.1.2.2.2)
    (congrArg (liftAmbient c) he)
    (((hγv.mono Icc_subset_Ici_self).derivWithin hD).trans
      ((hηv.mono Icc_subset_Ici_self).derivWithin hD).symm)
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨a, ha, fun u hu => ?_⟩
  have h := hh u (Ioo_subset_Icc_self hu) hu.1.ne'
  exact liftAmbient_injOn c h.2.1.1 h.2.2.1 (heq (Ioo_subset_Icc_self hu))

theorem real_timeInterval (T : ℝ) : timeInterval (T : WithTop ℝ) = Icc 0 T := by
  ext t
  simp [timeInterval]

theorem right_timeInterval {U : WithTop ℝ} {t : ℝ} (ht : 0 ≤ t) (hU : (t : WithTop ℝ) < U) :
    timeInterval U ∈ 𝓝[Ici t] t := by
  induction U using WithTop.recTopCoe with
  | top =>
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨ht.trans hu, le_top⟩
  | coe L =>
    rw [real_timeInterval]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (WithTop.coe_lt_coe.mp hU))] with u hu hu'
    exact ⟨ht.trans hu, hu'.le⟩

theorem timeInterval_mono {T U : WithTop ℝ} (h : T ≤ U) : timeInterval T ⊆ timeInterval U :=
  fun _ ht => ⟨ht.1, ht.2.trans h⟩

theorem smooth_candidate (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (candidate.{u} x y hxy a b) (timeInterval (↑(4 / b))) := by
  have hsp : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.cos (a * t) • (x : E) + Real.sin (a * t) • (y : E)) := by fun_prop
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => greatCircle x y hxy (a * t)) :=
    hsp.contMDiff.codRestrict_sphere (fun t => (greatCircle x y hxy (a * t)).property)
  have haff : ContDiff ℝ ∞ (fun t : ℝ => 2 - b * t) := by fun_prop
  have hmap : MapsTo (fun t : ℝ => 2 - b * t) (timeInterval (↑(4 / b))) (Icc (-2 : ℝ) 2) := by
    intro t ht
    rw [real_timeInterval] at ht
    change 2 - b * t ∈ Icc (-2 : ℝ) 2
    rw [← height_val b t hb ht]
    exact (height b t).property
  have hh : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (height b) (timeInterval (↑(4 / b))) :=
    contMDiffOn_projIcc.comp haff.contMDiff.contMDiffOn hmap
  exact smooth_project.comp_contMDiffOn (hs.contMDiffOn.prodMk hh)

theorem continuous_lift_candidate (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0) (a b : ℝ) :
    Continuous (fun t => (greatCircle x y hxy (a * t), height b t)) := by
  have hs : Continuous (fun t : ℝ => Real.cos (a * t) • (x : E) +
      Real.sin (a * t) • (y : E)) := by fun_prop
  have hh : Continuous (fun t : ℝ => max (-2) (min 2 (2 - b * t))) := by fun_prop
  exact (hs.subtype_mk _).prodMk (hh.subtype_mk _)

def unfoldedCandidate (x y : S) (a b t : ℝ) : E × ℝ :=
  (Real.cos (a * t) • (x : E) + Real.sin (a * t) • (y : E), 2 - b * t)

theorem hasDerivAt_unfoldedCandidate (x y : S) (a b t : ℝ) :
    HasDerivAt (unfoldedCandidate x y a b)
      (((-Real.sin (a * t)) * a) • (x : E) + (Real.cos (a * t) * a) • (y : E), -b) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have h₁ := ((Real.hasDerivAt_cos (a * t)).comp t h).smul_const (x : E)
  have h₂ := ((Real.hasDerivAt_sin (a * t)).comp t h).smul_const (y : E)
  have hz : HasDerivAt (fun s : ℝ => 2 - b * s) (-b) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).const_sub 2
  exact (h₁.add h₂).prodMk hz

theorem hasDerivAt_unfoldedCandidate_velocity (x y : S) (a b t : ℝ) :
    HasDerivAt (deriv (unfoldedCandidate x y a b))
      (-(a ^ 2) • (unfoldedCandidate x y a b t).1, 0) t := by
  have he : deriv (unfoldedCandidate x y a b) = fun s =>
      (((-Real.sin (a * s)) * a) • (x : E) + (Real.cos (a * s) * a) • (y : E), -b) :=
    funext fun s => (hasDerivAt_unfoldedCandidate x y a b s).deriv
  rw [he]
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have h₁ := ((((Real.hasDerivAt_sin (a * t)).comp t h).neg).mul_const a).smul_const (x : E)
  have h₂ := (((Real.hasDerivAt_cos (a * t)).comp t h).mul_const a).smul_const (y : E)
  have hd := (h₁.add h₂).prodMk (hasDerivAt_const t (-b))
  convert hd using 1
  all_goals first | rfl | simp [unfoldedCandidate, smul_add, smul_smul] <;> congr 2 <;> ring

theorem chartLift_germ (c : Base.{u}) (γ : ℝ → Base.{u}) {t : ℝ}
    (ht : γ t ∈ (extChartAt (𝓡∂ 3) c).source) (hγ : ContinuousAt γ t)
    (L : ℝ → Cover) (hL : ContinuousAt L t) (hP : ∀ s, project.{u} (L s) = γ s)
    (hLt : L t ∈ (localProject.{u} (representative c)).source) :
    (chartLift c ∘ (extChartAt (𝓡∂ 3) c ∘ γ)) =ᶠ[𝓝 t]
      fun s => ((L s).1.val, (L s).2.val) := by
  let e := extChartAt (𝓡∂ 3) c
  let r := localProject.{u} (representative c)
  filter_upwards [hγ.preimage_mem_nhds ((isOpen_extChartAt_source c).mem_nhds ht),
    hL.preimage_mem_nhds (r.open_source.mem_nhds hLt)] with s hs hs'
  change liftAmbient (representative c) (e.symm (e (γ s))) = _
  rw [e.left_inv hs, ← hP s]
  change ((r.symm (r (L s))).1.val, (r.symm (r (L s))).2.val) = _
  rw [r.left_inv hs']

theorem candidate_isGeodesic (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGeodesicOn roundMetric.{u} (candidate.{u} x y hxy a b) (timeInterval (↑(4 / b))) := by
  let γ := candidate.{u} x y hxy a b
  let T : ℝ := 4 / b
  have hγ := smooth_candidate.{u} x y hxy a hb
  refine ⟨hγ, ?_⟩
  intro t ht c hc
  let e := extChartAt (𝓡∂ 3) c
  have hc' : γ t ∈ (chartAt (EuclideanHalfSpace 3) c).source := by
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact hc
  let X := e ∘ γ
  let L := fun s => (greatCircle x y hxy (a * s), height b s)
  have ht' : t ∈ Ioo 0 T := by rwa [real_timeInterval, interior_Icc] at ht
  have height_eq (s : ℝ) (hs : s ∈ Ioo 0 T) : (L s).2.val = 2 - b * s :=
    height_val b s hb ⟨hs.1.le, hs.2.le⟩
  have hinner : (𝓡∂ 3).IsInteriorPoint (γ t) := by
    change (𝓡∂ 3).IsInteriorPoint (project.{u} (L t))
    have h1 : 0 < b * t := mul_pos hb ht'.1
    have h2 : b * t < 4 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hb).mp ht'.2
    apply interior_project
    all_goals rw [height_eq t ht'] <;> linarith
  have hz : X t ∈ interior e.target := by
    apply ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 3) c) hc').mp hinner
  have hγt := (hγ t (interior_subset ht)).contMDiffAt (mem_interior_iff_mem_nhds.mp ht)
  have he : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ e (γ t) :=
    contMDiffAt_extChartAt' hc'
  have hX : ContDiffAt ℝ ∞ X t := (he.comp t hγt).contDiffAt
  let r := localProject.{u} (representative c)
  have htgt : γ t ∈ r.target := hc'.1
  have hCases := (project_eq_iff.{u} (L t) (r.symm (γ t))).mp (r.right_inv htgt).symm
  have hL := continuous_lift_candidate x y hxy a b
  let F := chartLift c ∘ X
  let g := unfoldedCandidate x y a b
  have hgerm : F =ᶠ[𝓝 t] g ∨ F =ᶠ[𝓝 t] -g := by
    rcases hCases with h | h
    · left
      have htL : L t ∈ r.source := by rw [h]; exact r.map_target htgt
      refine (chartLift_germ c γ hc hγt.continuousAt L hL.continuousAt (fun _ => rfl) htL).trans ?_
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact Prod.ext rfl (height_eq s hs)
    · right
      have htL : flip (L t) ∈ r.source := by rw [h]; exact r.map_target htgt
      refine (chartLift_germ c γ hc hγt.continuousAt (flip ∘ L)
        (continuous_flip.comp hL).continuousAt (fun s => project_flip (L s)) htL).trans ?_
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact Prod.ext rfl (congrArg Neg.neg (height_eq s hs))
  have hacc : deriv (deriv F) t = (-(a ^ 2) • (F t).1, 0) := by
    have hg := hasDerivAt_unfoldedCandidate_velocity x y a b t
    rcases hgerm with hp | hn
    · rw [hp.deriv.deriv_eq, hp.eq_of_nhds]
      exact hg.deriv
    · rw [hn.deriv.deriv_eq, hn.eq_of_nhds]
      have hd : deriv (-g) = -deriv g := funext fun s => deriv.neg
      rw [hd, deriv.neg, hg.deriv]
      simp [g]
  dsimp only
  intro w
  apply (chartEnergy_iff c X t hz hX w).2
  change ambientForm (deriv (deriv F) t) (fderiv ℝ (chartLift c) (X t) w) = 0
  rw [hacc, ambientForm_apply, ← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
  change inner ℝ (-(a ^ 2) • (chartLift c (X t)).1)
    (fderivWithin ℝ (chartLift c) e.target (X t) w).1 + 0 * _ = 0
  rw [real_inner_smul_left, chartLift_fderivWithin_tangent c (interior_subset hz), mul_zero,
    zero_mul, add_zero]

theorem candidate_noExtension (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    (a : ℝ) {b : ℝ} (hb : 0 < b) (U : WithTop ℝ) (η : ℝ → Base.{u})
    (hU : (↑(4 / b) : WithTop ℝ) < U)
    (hη : IsGeodesicOn roundMetric.{u} η (timeInterval U)) :
    ¬ EqOn η (candidate.{u} x y hxy a b) (timeInterval (↑(4 / b))) := by
  intro heq
  let T : ℝ := 4 / b
  have hT : 0 < T := by dsimp [T]; positivity
  have hmem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hmem' : T ∈ timeInterval (↑T) := by rwa [real_timeInterval]
  have hTint : T ∈ interior (timeInterval U) := by
    induction U using WithTop.recTopCoe with
    | top =>
      have htop : timeInterval (⊤ : WithTop ℝ) = Ici (0 : ℝ) := by ext; simp [timeInterval]
      rwa [htop, interior_Ici]
    | coe L =>
      rw [real_timeInterval, interior_Icc]
      exact ⟨hT, WithTop.coe_lt_coe.mp hU⟩
  let lift : ℝ → Cover := fun t => (greatCircle x y hxy (a * t), height b t)
  let z := lift T
  let r := localProject.{u} z
  let f : ℝ → ℝ := fun t => (r.symm (η t)).2.val
  have hηz : η T = project z := heq hmem'
  have hz : z ∈ r.source := mem_sheet z
  have hfT : f T = -2 := by
    change (r.symm (η T)).2.val = -2
    rw [hηz]
    change (r.symm (r z)).2.val = -2
    rw [r.left_inv hz]
    change (height b T).val = -2
    rw [height_val b T hb hmem]
    dsimp [T]
    field_simp
    <;> ring
  have hfmin : IsLocalMin f T := Filter.Eventually.of_forall fun t => by
    rw [hfT]
    exact (r.symm (η t)).2.property.1
  have hsη : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ η T :=
    (hη.1 T (interior_subset hTint)).contMDiffAt (mem_interior_iff_mem_nhds.mp hTint)
  have hl : ContMDiffAt (𝓡∂ 3) CoverModel ∞ r.symm (η T) := by
    rw [hηz]
    exact (smooth_localLift z _ (project_mem_baseChart z)).contMDiffAt
      ((baseChart z).open_source.mem_nhds (project_mem_baseChart z))
  have hf : DifferentiableAt ℝ f T := by
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f T :=
      interval_value_smooth.contMDiffAt.comp T
        (contMDiff_snd.contMDiffAt.comp T (hl.comp T hsη))
    exact hs.contDiffAt.differentiableAt (by simp)
  have hnear : ∀ᶠ t in 𝓝 T, lift t ∈ r.source :=
    (continuous_lift_candidate x y hxy a b).continuousAt.eventually
      (r.open_source.mem_nhds hz)
  have hevent : (fun t : ℝ => 2 - b * t) =ᶠ[𝓝[Icc 0 T] T] f := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    have ht'' : t ∈ timeInterval (↑T) := by rwa [real_timeInterval]
    change 2 - b * t = (r.symm (η t)).2.val
    rw [heq ht'']
    change 2 - b * t = (r.symm (r (lift t))).2.val
    rw [r.left_inv ht]
    exact (height_val b t hb ht').symm
  have hd : HasDerivAt (fun t : ℝ => 2 - b * t) (-b) T := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id T).const_mul b).const_sub 2
  have hdiff : UniqueDiffWithinAt ℝ (Icc 0 T) T := (uniqueDiffOn_Icc hT).uniqueDiffWithinAt hmem
  have he := (hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hevent.symm hmem).derivWithin hdiff
  rw [hf.derivWithin hdiff, hfmin.deriv_eq_zero] at he
  linarith

theorem candidate_zero (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0) (a b : ℝ) :
    candidate.{u} x y hxy a b 0 = project (upper x) := by
  apply congrArg project
  apply Prod.ext
  · apply Subtype.ext
    simp [greatCircle, upper]
  · apply Subtype.ext
    norm_num [height, upper]

theorem candidate_initial (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    (a : ℝ) {b : ℝ} (hb : 0 < b) (v : TangentSpace (𝓡∂ 3) (project.{u} (upper x)))
    (hv : ambientVelocity.{u} (upper x) v = (a • (y : E), -b)) :
    (⟨candidate.{u} x y hxy a b 0, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (candidate.{u} x y hxy a b) (timeInterval (↑(4 / b))) 0 1⟩ :
      TangentBundle (𝓡∂ 3) Base.{u}) = ⟨project (upper x), v⟩ := by
  let T : ℝ := 4 / b
  have hT : 0 < T := by dsimp [T]; positivity
  let γ := candidate.{u} x y hxy a b
  let c := upper x
  let r := localProject.{u} c
  let p := project.{u} c
  have hγ : γ 0 = p := candidate_zero x y hxy a b
  let s : Set ℝ := timeInterval (↑T)
  have hs : s = Icc 0 T := real_timeInterval T
  have h0 : 0 ∈ s := by rw [hs]; exact ⟨le_rfl, hT.le⟩
  have hdiff : UniqueDiffWithinAt ℝ s 0 := by
    rw [hs]
    exact (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ⟨le_rfl, hT.le⟩
  let C : ℝ → Cover := fun t => (greatCircle x y hxy (a * t), height b t)
  have hC : C 0 = c := by
    apply Prod.ext <;> apply Subtype.ext
    · simp [C, greatCircle, c, upper]
    · norm_num [C, height, c, upper]
  have hc₀ : C 0 ∈ r.source := by rw [hC]; exact mem_sheet c
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), C t ∈ r.source :=
    (continuous_lift_candidate x y hxy a b).continuousAt.eventually
      (r.open_source.mem_nhds hc₀)
  have he : (liftAmbient.{u} c ∘ γ) =ᶠ[𝓝[s] 0] unfoldedCandidate x y a b := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    rw [hs] at ht'
    change ((↑(r.symm (r (C t))).1 : E), (r.symm (r (C t))).2.val) =
      unfoldedCandidate x y a b t
    rw [r.left_inv ht]
    exact Prod.ext rfl (height_val b t hb ht')
  have hd : HasDerivWithinAt (liftAmbient.{u} c ∘ γ) (a • (y : E), -b) s 0 := by
    have H := (hasDerivAt_unfoldedCandidate x y a b 0).hasDerivWithinAt (s := s)
    have H' := H.congr_of_eventuallyEq_of_mem he h0
    simpa using H'
  have hm := mfderiv_comp_mfderivWithin_of_eq
    ((smooth_liftAmbient_at c).mdifferentiableAt (by simp))
    ((smooth_candidate x y hxy a hb 0 h0).mdifferentiableWithinAt (by simp))
    hdiff.uniqueMDiffWithinAt hγ
  have hmv := congrArg (fun f : ℝ →L[ℝ] E × ℝ => f 1) hm
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_derivWithin, hd.derivWithin hdiff] at hmv
  have hin := ambientVelocity_injective.{u} c
  have hv' : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) γ s 0 1 = v :=
    hin (hmv.symm.trans hv.symm)
  exact Bundle.TotalSpace.ext hγ (heq_of_eq hv')

theorem candidate_isMaximal (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : TangentSpace (𝓡∂ 3) (project.{u} (upper x)))
    (hv : ambientVelocity.{u} (upper x) v = (a • (y : E), -b)) :
    IsMaximalGeodesicFrom roundMetric.{u} (project (upper x)) v (↑(4 / b)) (candidate.{u} x y hxy a b) := by
  refine ⟨?_, candidate_isGeodesic x y hxy ha hb, ?_, ?_⟩
  · exact WithTop.coe_pos.mpr (by positivity)
  · exact candidate_initial x y hxy a hb v hv
  · exact candidate_noExtension x y hxy a hb

theorem liftAmbient_enters_interior {γ : ℝ → Base.{u}} (x : S) {v : Ambient}
    (h0 : γ 0 = project.{u} (upper x)) (hv : v.2 < 0)
    (hD : HasDerivWithinAt (liftAmbient.{u} (upper x) ∘ γ) v (Ici 0) 0)
    (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ (localProject.{u} (upper x)).target) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (𝓡∂ 3).IsInteriorPoint (γ t) := by
  let r := localProject.{u} (upper x)
  let f := fun t => (r.symm (γ t)).2.val
  have hf0 : f 0 = 2 := by
    change (r.symm (γ 0)).2.val = 2
    rw [h0]
    change (r.symm (r (upper x))).2.val = 2
    rw [r.left_inv (mem_sheet (upper x))]
    rfl
  have hfD : HasDerivWithinAt f v.2 (Ici 0) 0 :=
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hD
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), -2 < f t :=
    (((hfD.mono Ioi_subset_Ici_self).continuousWithinAt).eventually
      (Ioi_mem_nhds (by rw [hf0]; norm_num)))
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hfD.mono Ioi_subset_Ici_self)
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t < 0 := hs.eventually (Iio_mem_nhds hv)
  filter_upwards [hc, hpos, hneg, self_mem_nhdsWithin] with t ht hp hn ht0
  have hz : f t < 2 := by
    rw [slope_def_field, hf0, sub_zero, div_lt_iff₀ ht0, zero_mul] at hn
    linarith
  have hh : project.{u} (r.symm (γ t)) = γ t := r.right_inv ht
  rw [← hh]
  exact interior_project _ hp hz

theorem geodesic_eqOn_candidate (x y : S) (hxy : inner ℝ (x : E) (y : E) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : TangentSpace (𝓡∂ 3) (project.{u} (upper x)))
    (hv : ambientVelocity.{u} (upper x) v = (a • (y : E), -b)) (U : WithTop ℝ) (η : ℝ → Base.{u})
    (hη : IsMaximalGeodesicFrom roundMetric.{u} (project (upper x)) v U η) :
    EqOn η (candidate.{u} x y hxy a b) (timeInterval U ∩ timeInterval (↑(4 / b))) := by
  let T : ℝ := 4 / b
  let γ := candidate.{u} x y hxy a b
  let c := upper x
  have hT : 0 < T := by dsimp [T]; positivity
  have hg := candidate_isMaximal x y hxy ha hb v hv
  have hη0 : η 0 = project.{u} c := congrArg Bundle.TotalSpace.proj hη.2.2.1
  have hγ0 : γ 0 = project.{u} c := candidate_zero x y hxy a b
  let s := timeInterval U
  let r := timeInterval (↑T)
  obtain ⟨L, hL, hLset⟩ : ∃ L : ℝ, 0 < L ∧ s ∩ r = Icc 0 L := by
    induction U using WithTop.recTopCoe with
    | top =>
      refine ⟨T, hT, ?_⟩
      dsimp [s, r]
      rw [real_timeInterval]
      ext t
      simp [timeInterval, and_assoc]
    | coe R =>
      have hR : 0 < R := WithTop.coe_pos.mp hη.1
      refine ⟨min R T, lt_min hR hT, ?_⟩
      dsimp [s, r]
      rw [real_timeInterval, real_timeInterval]
      ext t
      simp [le_min_iff]
      tauto
  let k := Icc 0 L
  have hks : k ⊆ s := by dsimp [k]; rw [← hLset]; exact inter_subset_left
  have hkr : k ⊆ r := by dsimp [k]; rw [← hLset]; exact inter_subset_right
  have h0k : 0 ∈ k := ⟨le_rfl, hL.le⟩
  have hLk : L ∈ k := ⟨hL.le, le_rfl⟩
  have hDU : UniqueDiffWithinAt ℝ s 0 := ((uniqueDiffOn_Icc hL) 0 h0k).mono hks
  have hDT : UniqueDiffWithinAt ℝ r 0 := ((uniqueDiffOn_Icc hL) 0 h0k).mono hkr
  have hηv := liftAmbient_initial (hη.2.1.1 0 (hks h0k)) hDU hη.2.2.1
  have hγv := liftAmbient_initial (hg.2.1.1 0 (hkr h0k)) hDT hg.2.2.1
  rw [hv] at hηv hγv
  have hηv' := hηv.mono_of_mem_nhdsWithin (right_timeInterval le_rfl hη.1)
  have hγv' := hγv.mono_of_mem_nhdsWithin (right_timeInterval le_rfl hg.1)
  let D : Set ℝ := {t | η t = γ t}
  have hsclosed : IsClosed (D ∩ k) := by
    have h1 := (hη.2.1.1.continuousOn.mono hks).restrict
    have h2 := (hg.2.1.1.continuousOn.mono hkr).restrict
    let e : Set k := {t | η t = γ t}
    have he : IsClosed e := isClosed_eq h1 h2
    have himg : Subtype.val '' e = D ∩ k := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.property⟩
      · rintro ⟨ht, hk⟩
        exact ⟨⟨t, hk⟩, ht, rfl⟩
    rw [← himg]
    exact isClosed_Icc.isClosedMap_subtype_val e he
  have hint (t : ℝ) (ht : t ∈ Ioo 0 L) : t ∈ interior s ∧ t ∈ interior r := by
    have h := (Ioo_mem_nhds ht.1 ht.2 : Ioo (0 : ℝ) L ∈ 𝓝 t)
    exact ⟨mem_interior_iff_mem_nhds.mpr (mem_of_superset h (Ioo_subset_Icc_self.trans hks)),
      mem_interior_iff_mem_nhds.mpr (mem_of_superset h (Ioo_subset_Icc_self.trans hkr))⟩
  have hnear (t : ℝ) (ht : t ∈ Ico 0 L) : ∀ᶠ u in 𝓝[>] t,
      u ∈ interior s ∧ u ∈ interior r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with u hu hu'
    exact hint u ⟨lt_of_le_of_lt ht.1 hu, hu'⟩
  have hresult : k ⊆ D := hsclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (hη0.trans hγ0.symm) (fun t ht hprev => by
    have htk : t ∈ k := ⟨ht.1, ht.2.le⟩
    have hsη := hks htk
    have hsγ := hkr htk
    have he : η t = γ t := hprev ⟨ht.1, le_rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hc : η 0 ∈ (baseChart.{u} c).source := hη0.symm ▸ project_mem_baseChart c
      have hc' : γ 0 ∈ (baseChart.{u} c).source := he ▸ hc
      have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[k] 0 := by
        apply le_inf nhdsWithin_le_nhds
        rw [le_principal_iff]
        exact (hnear 0 ht).mono fun u hu => by
          have hh : u ∈ s ∩ r := ⟨interior_subset hu.1, interior_subset hu.2⟩
          rwa [hLset] at hh
      have hnη := ((hη.2.1.1.continuousOn.mono hks) 0 h0k).eventually
        ((baseChart c).open_source.mem_nhds hc)
      have hnγ := ((hg.2.1.1.continuousOn.mono hkr) 0 h0k).eventually
        ((baseChart c).open_source.mem_nhds hc')
      have hηi := liftAmbient_enters_interior x hη0 (neg_lt_zero.mpr hb) hηv'
        ((hnη.filter_mono hright).mono fun _ h => h.1)
      have hγi := liftAmbient_enters_interior x hγ0 (neg_lt_zero.mpr hb) hγv'
        ((hnγ.filter_mono hright).mono fun _ h => h.1)
      exact geodesic_right_eq_of_lift hη.2.1 hg.2.1 hsη hsγ c he hc
        ((hnear 0 ht).and (hηi.and hγi) |>.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
        _ hηv' hγv'
    · let c' := representative (γ t)
      have hcγ : γ t ∈ (baseChart.{u} c').source := mem_chart_source _ _
      have hcη : η t ∈ (baseChart.{u} c').source := he.symm ▸ hcγ
      have ht' := hint t ⟨ht0, ht.2⟩
      have hηt := (hη.2.1.1 t hsη).contMDiffAt (mem_interior_iff_mem_nhds.mp ht'.1)
      have hγt := (hg.2.1.1 t hsγ).contMDiffAt (mem_interior_iff_mem_nhds.mp ht'.2)
      have hηl := ((smooth_liftAmbient_on c' _ hcη).contMDiffAt
        ((baseChart c').open_source.mem_nhds hcη)).comp t hηt
      have hγl := ((smooth_liftAmbient_on c' _ hcγ).contMDiffAt
        ((baseChart c').open_source.mem_nhds hcγ)).comp t hγt
      have hdη := (hηl.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hdγ := (hγl.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hd := (uniqueDiffOn_Icc ht0) t (show t ∈ Icc 0 t from ⟨ht0.le, le_rfl⟩)
      have hh : EqOn (liftAmbient c' ∘ γ) (liftAmbient c' ∘ η) (Icc 0 t) :=
        fun _ hu => congrArg (liftAmbient c') (hprev hu).symm
      have hvel := ((hdη.hasDerivWithinAt.congr hh (congrArg (liftAmbient c') he.symm)).derivWithin hd).symm.trans
        (hdγ.hasDerivWithinAt.derivWithin hd)
      have hγi : (𝓡∂ 3).IsInteriorPoint (γ t) := by
        have hLT : L ≤ T := by
          have hh : L ∈ timeInterval (↑T) := hkr hLk
          rw [real_timeInterval] at hh
          exact hh.2
        have hTt : t < T := lt_of_lt_of_le ht.2 hLT
        change (𝓡∂ 3).IsInteriorPoint (project (greatCircle x y hxy (a * t), height b t))
        have hz := height_val b t hb ⟨ht0.le, hTt.le⟩
        have h1 := mul_pos hb ht0
        have h2 := (lt_div_iff₀ hb).mp hTt
        apply interior_project
        all_goals rw [hz] <;> nlinarith
      have hηi : (𝓡∂ 3).IsInteriorPoint (η t) := he.symm ▸ hγi
      have ho : IsOpen ((𝓡∂ 3).interior Base.{u}) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
      have h1 := hηt.continuousAt.eventually (ho.mem_nhds hηi)
      have h2 := hγt.continuousAt.eventually (ho.mem_nhds hγi)
      exact geodesic_right_eq_of_lift hη.2.1 hg.2.1 hsη hsγ c' he hcη
        ((hnear t ht).and ((h1.and h2).filter_mono nhdsWithin_le_nhds) |>.mono
          fun _ h => ⟨h.1.1, h.1.2, h.2⟩) _ hdη.hasDerivWithinAt
        (hvel.symm ▸ hdγ.hasDerivWithinAt))
  change EqOn η γ (s ∩ r)
  rw [hLset]
  exact hresult

end

end Mo322226

end OMA

open OMA.Mo322226 OMA.S_mo_322226 Set in
open scoped Manifold in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322226.main) := by
  classical
  intro h
  let x := axis 0
  let y := axis 1
  have hxy : inner ℝ (x : E) (y : E) = 0 := by
    simp [x, y, axis, EuclideanSpace.inner_single_left]
  obtain ⟨v, hv⟩ := ambientVelocity_surj (upper x) initialHorizontal (-(3 / 5)) initialHorizontal_tangent
  let a : ℝ := 4 / 5
  let b : ℝ := 3 / 5
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  let T : ℝ := 4 / b
  let γ := candidate x y hxy a b
  let p := project (upper x)
  let q := γ T
  have hp : p ∈ (𝓡∂ 3).boundary Base := boundary_project (upper x) (Or.inr rfl)
  have hq : q ∈ (𝓡∂ 3).boundary Base := by
    apply boundary_project
    left
    have hT : T ∈ Icc 0 (4 / b) := ⟨by dsimp [T]; positivity, le_rfl⟩
    change (height b T).val = -2
    rw [height_val b T hb hT]
    norm_num [T, b]
  have hvunit : roundMetric.inner p v v = 1 := by
    rw [roundMetric_sq, hv]
    norm_num [norm_initialHorizontal]
  have hγ : IsMaximalGeodesicFrom roundMetric p v (T : WithTop ℝ) γ :=
    candidate_isMaximal x y hxy ha hb v hv
  obtain ⟨w, U, η, _, hclose, hη, hinj⟩ :=
    @h 3 inferInstance Base inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance (by norm_num) base_orientable roundMetric p q hp hq v hvunit T γ hγ rfl
      (1 / 10) (by norm_num)
  rw [roundMetric_sq, map_sub, hv] at hclose
  let u := (ambientVelocity (upper x) w).1
  let z := (ambientVelocity (upper x) w).2
  obtain ⟨hu, hz, hcone⟩ : 0 < ‖u‖ ∧ 0 < -z ∧ Real.pi * (-z) < 4 * ‖u‖ :=
    collision_cone hclose
  let y' := normalized u hu
  have hxy' : inner ℝ (x : E) (y' : E) = 0 :=
    normalized_tangent x u hu (ambientVelocity_tangent (upper x) p rfl w)
  have hw : ambientVelocity (upper x) w = (‖u‖ • (y' : E), -(-z)) := by
    rw [smul_normalized u hu, neg_neg]
  have heq := geodesic_eqOn_candidate x y' hxy' hu hz w hw U η hη
  have hU : (↑(4 / (-z)) : WithTop ℝ) ≤ U := by
    by_contra! hlt
    refine hη.2.2.2 _ _ hlt (candidate_isGeodesic x y' hxy' hu hz) ?_
    intro t ht
    exact (heq ⟨ht, timeInterval_mono hlt.le ht⟩).symm
  obtain ⟨s, t, hs, ht, hst, hc⟩ := candidate_collision x y' hxy' hu hz hcone
  have hs' : s ∈ timeInterval (↑(4 / (-z))) := by
    rw [real_timeInterval]
    exact Ioo_subset_Icc_self hs
  have ht' : t ∈ timeInterval (↑(4 / (-z))) := by
    rw [real_timeInterval]
    exact Ioo_subset_Icc_self ht
  have hsU := timeInterval_mono hU hs'
  have htU := timeInterval_mono hU ht'
  exact hst.ne (hinj hsU htU ((heq ⟨hsU, hs'⟩).trans (hc.trans (heq ⟨htU, ht'⟩).symm)))
