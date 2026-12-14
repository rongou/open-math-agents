import OMAStatements.S_mo_373527

/- The graded contraction lemma is the crux.

For every field k, every internally integer-graded k-vector space M, and
every k-linear map d : M → M such that for every n : ℤ and x : M,
x ∈ Mₙ implies d x ∈ Mₙ₊₁, there exists a k-linear map h : M → M such
that for every n : ℤ and x : M, x ∈ Mₙ implies h x ∈ Mₙ₋₁, and for
every x : M, d (h (d x)) = d x.
-/

namespace OMA.S_mo_373527

open scoped DirectSum TensorProduct

noncomputable section

private def decompose {k : Type*} [Field k] (M : GradedSpace k) :
    (⨁ n : ℤ, M.grade n) ≃ₗ[k] M.total :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grade) M.directSum

private theorem decompose_lof {k : Type*} [Field k] (M : GradedSpace k)
    (n : ℤ) (x : M.grade n) :
    decompose M (DirectSum.lof k ℤ (fun n => M.grade n) n x) = x.val := by
  exact DirectSum.coeLinearMap_of M.grade n x

private theorem graded_ext {k : Type*} [Field k] (M : GradedSpace k)
    {V : Type*} [AddCommGroup V] [Module k V] {f g : M.total →ₗ[k] V}
    (h : ∀ n (x : M.grade n), f x.val = g x.val) : f = g := by
  have eq : f.comp (decompose M).toLinearMap = g.comp (decompose M).toLinearMap := by
    apply DirectSum.linearMap_ext
    intro n
    ext x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, decompose_lof] using (h n x)
  ext x
  obtain ⟨z, rfl⟩ := (decompose M).surjective x
  exact LinearMap.congr_fun eq z

private theorem component_apply {k : Type*} [Field k] (M : GradedSpace k)
    {V : Type*} [AddCommGroup V] [Module k V]
    (f : ∀ n, M.grade n →ₗ[k] V) (n : ℤ) (x : M.grade n) :
    ((DirectSum.toModule k ℤ V f).comp (decompose M).symm.toLinearMap) x.val = f n x := by
  change DirectSum.toModule k ℤ V f ((decompose M).symm x.val) = f n x
  rw [← decompose_lof M n x, LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]

private theorem split_map {k : Type*} [Field k]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) : ∃ g : W →ₗ[k] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  obtain ⟨l, hl⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  refine ⟨r.comp l, fun x => ?_⟩
  have h₁ : l (f x) = f.rangeRestrict x := LinearMap.congr_fun hl (f.rangeRestrict x)
  have h₂ := LinearMap.congr_fun hr (f.rangeRestrict x)
  change f.rangeRestrict (r (f.rangeRestrict x)) = f.rangeRestrict x at h₂
  change f (r (l (f x))) = f x
  rw [h₁]
  exact congrArg Subtype.val h₂

private theorem exists_contraction {k : Type*} [Field k] (M : GradedSpace k)
    (d : M.total →ₗ[k] M.total)
    (hd : ∀ {n : ℤ} {x : M.total}, x ∈ M.grade n → d x ∈ M.grade (n + 1)) :
    ∃ h : M.total →ₗ[k] M.total,
      (∀ {n : ℤ} {x : M.total}, x ∈ M.grade n → h x ∈ M.grade (n - 1)) ∧
      ∀ x, d (h (d x)) = d x := by
  classical
  let delta (n : ℤ) : M.grade (n - 1) →ₗ[k] M.grade n :=
    (d.comp (M.grade (n - 1)).subtype).codRestrict (M.grade n) (fun x => by
      change d x.val ∈ M.grade n
      have e : n - 1 + 1 = n := by omega
      simpa only [e] using hd x.property)
  let back (n : ℤ) := (split_map (delta n)).choose
  let maps (n : ℤ) := (M.grade (n - 1)).subtype.comp (back n)
  let h := (DirectSum.toModule k ℤ M.total maps).comp (decompose M).symm.toLinearMap
  have ha (n : ℤ) (x : M.grade n) : h x.val = (back n x).val :=
    component_apply M maps n x
  refine ⟨h, fun {n x} hx => ?_, ?_⟩
  · rw [ha n ⟨x, hx⟩]
    exact (back n ⟨x, hx⟩).property
  · have eq : d.comp (h.comp d) = d := by
      apply graded_ext M
      intro n x
      let y : M.grade (n + 1 - 1) := ⟨x.val, by simpa using x.property⟩
      change d (h (delta (n + 1) y).val) = (delta (n + 1) y).val
      rw [ha]
      exact congrArg Subtype.val ((split_map (delta (n + 1))).choose_spec y)
    exact LinearMap.congr_fun eq

private def parityMap {k : Type*} [Field k] (M : GradedSpace k) :
    M.total →ₗ[k] M.total :=
  LinearMap.id - (2 : k) • M.oddProjection

private theorem odd_apply {k : Type*} [Field k] (M : GradedSpace k)
    {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    M.oddProjection x = if Even n then 0 else x := by
  classical
  unfold GradedSpace.oddProjection
  change ((DirectSum.toModule k ℤ M.total _).comp (decompose M).symm.toLinearMap) x = _
  rw [show x = (⟨x, hx⟩ : M.grade n).val from rfl, component_apply]
  split <;> simp_all

private theorem parity_apply {k : Type*} [Field k] (M : GradedSpace k)
    {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    parityMap M x = koszulSign k n • x := by
  classical
  simp only [parityMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    odd_apply M hx, koszulSign]
  split
  · simp
  · rw [two_smul, neg_one_smul]
    abel

private theorem sign_flip {k : Type*} [Field k] (n : ℤ) :
    koszulSign k (n + 1) = -koszulSign k n := by
  classical
  have hh : Even (n + 1) ↔ ¬ Even n := by
    rw [Int.even_iff, Int.even_iff]
    omega
  by_cases hn : Even n <;> simp [koszulSign, hh, hn]

private theorem sign_sq {k : Type*} [Field k] (n : ℤ) :
    koszulSign k n * koszulSign k n = 1 := by
  classical
  by_cases hn : Even n <;> simp [koszulSign, hn]

private structure Split {k : Type*} [Field k] (M : GradedSpace k)
    (d : M.total →ₗ[k] M.total) where
  d_grade : ∀ {n : ℤ} {x : M.total}, x ∈ M.grade n → d x ∈ M.grade (n + 1)
  square : ∀ x, d (d x) = 0
  h : M.total →ₗ[k] M.total
  h_grade : ∀ {n : ℤ} {x : M.total}, x ∈ M.grade n → h x ∈ M.grade (n - 1)
  split : ∀ x, d (h (d x)) = d x
  h_norm : ∀ x, h (h (d x)) = 0

private def makeSplit {k : Type*} [Field k] (M : GradedSpace k)
    (d : M.total →ₗ[k] M.total)
    (hd : ∀ {n : ℤ} {x : M.total}, x ∈ M.grade n → d x ∈ M.grade (n + 1))
    (d2 : ∀ x, d (d x) = 0) : Split M d := by
  let h₀ := (exists_contraction M d hd).choose
  have hg : ∀ {n : ℤ} {x : M.total}, x ∈ M.grade n → h₀ x ∈ M.grade (n - 1) :=
    (exists_contraction M d hd).choose_spec.1
  have hs := (exists_contraction M d hd).choose_spec.2
  -- Normalize the splitting so that it vanishes on the image of h₀ ∘ d.
  let h : M.total →ₗ[k] M.total :=
    h₀.comp (LinearMap.id - h₀.comp d)
  have ha (x : M.total) : h x = h₀ (x - h₀ (d x)) := rfl
  have hh (x : M.total) : h (d x) = h₀ (d x) := by
    rw [ha, d2, map_zero, sub_zero]
  refine ⟨hd, d2, h, ?_, fun x => (congrArg d (hh x)).trans (hs x), ?_⟩
  · intro n x hx
    have hgd : h₀ (d x) ∈ M.grade n := by simpa using hg (hd hx)
    rw [ha]
    exact hg (Submodule.sub_mem _ hx hgd)
  · intro x
    rw [hh, ha, hs, sub_self, map_zero]

variable {k : Type*} [Field k] {M : GradedSpace k} {N : GradedSpace k}
variable {d : M.total →ₗ[k] M.total} {e : N.total →ₗ[k] N.total}

private def Split.proj (c : Split M d) : M.total →ₗ[k] M.total :=
  LinearMap.id - d.comp c.h - c.h.comp d

private theorem Split.proj_apply (c : Split M d) (x : M.total) :
    c.proj x = x - d (c.h x) - c.h (d x) := rfl

private theorem Split.d_proj (c : Split M d) (x : M.total) : d (c.proj x) = 0 := by
  simp [Split.proj_apply, c.square, c.split]

private theorem Split.proj_d (c : Split M d) (x : M.total) : c.proj (d x) = 0 := by
  simp [Split.proj_apply, c.square, c.split]

private theorem Split.proj_grade (c : Split M d) {n : ℤ} {x : M.total}
    (hx : x ∈ M.grade n) : c.proj x ∈ M.grade n := by
  have h₁ : d (c.h x) ∈ M.grade n := by simpa using c.d_grade (c.h_grade hx)
  have h₂ : c.h (d x) ∈ M.grade n := by simpa using c.h_grade (c.d_grade hx)
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hx h₁) h₂

private theorem class_eq_of_sub {V : Type*} [AddCommGroup V] [Module k V]
    (D : V →ₗ[k] V) {x y : LinearMap.ker D}
    (h : x.val - y.val ∈ LinearMap.range D) : cycleClass D x = cycleClass D y :=
  (Submodule.Quotient.eq _).2 h

private def Split.projCycle (c : Split M d) : M.total →ₗ[k] LinearMap.ker d :=
  LinearMap.codRestrict (LinearMap.ker d) c.proj c.d_proj

private def Split.toH (c : Split M d) : M.total →ₗ[k] Cohomology d :=
  (cycleClass d).comp c.projCycle

private theorem Split.toH_d (c : Split M d) (x : M.total) : c.toH (d x) = 0 := by
  have hh : c.projCycle (d x) = 0 := Subtype.ext (c.proj_d x)
  change cycleClass d (c.projCycle (d x)) = 0
  rw [hh, map_zero]

private theorem Split.toH_cycle (c : Split M d) (x : LinearMap.ker d) :
    c.toH x.val = cycleClass d x := by
  apply class_eq_of_sub
  change c.proj x.val - x.val ∈ LinearMap.range d
  refine ⟨-c.h x.val, ?_⟩
  rw [c.proj_apply, LinearMap.mem_ker.mp x.property, map_zero, sub_zero, map_neg]
  abel

private def Split.sectionMap (c : Split M d) : Cohomology d →ₗ[k] M.total :=
  ((LinearMap.range d).comap (LinearMap.ker d).subtype).liftQ
    (c.proj.domRestrict (LinearMap.ker d)) (by
      rintro x ⟨y, hy⟩
      change d y = x.val at hy
      change c.proj x.val = 0
      rw [← hy, c.proj_d])

private theorem Split.section_class (c : Split M d) (x : LinearMap.ker d) :
    c.sectionMap (cycleClass d x) = c.proj x.val := rfl

private theorem class_surj {V : Type*} [AddCommGroup V] [Module k V]
    (D : V →ₗ[k] V) : Function.Surjective (cycleClass D) :=
  Submodule.mkQ_surjective _

private theorem Split.d_section (c : Split M d) (x : Cohomology d) :
    d (c.sectionMap x) = 0 := by
  obtain ⟨y, rfl⟩ := class_surj d x
  rw [c.section_class, c.d_proj]

private theorem Split.proj_idem (c : Split M d) (x : M.total) :
    c.proj (c.proj x) = c.proj x := by
  have hh : d (c.proj x) = 0 := c.d_proj x
  have hz : d (c.h (c.proj x)) = 0 := by
    simp only [c.proj_apply, map_sub, c.split, c.h_norm, map_zero, sub_self]
  simp only [c.proj_apply (c.proj x), hh, hz, map_zero, sub_zero]

private theorem Split.section_toH (c : Split M d) (x : M.total) :
    c.sectionMap (c.toH x) = c.proj x :=
  (c.section_class (c.projCycle x)).trans (c.proj_idem x)

private theorem Split.toH_section (c : Split M d) (x : Cohomology d) :
    c.toH (c.sectionMap x) = x := by
  obtain ⟨y, rfl⟩ := class_surj d x
  rw [c.section_class]
  change cycleClass d (c.projCycle (c.proj y.val)) = cycleClass d y
  have hh : c.projCycle (c.proj y.val) = c.projCycle y.val :=
    Subtype.ext (c.proj_idem y.val)
  rw [hh]
  exact c.toH_cycle y

private theorem Split.section_grade (c : Split M d) {n : ℤ} {x : Cohomology d}
    (hx : x ∈ cohomologyGrade d (M.grade n)) : c.sectionMap x ∈ M.grade n := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [c.section_class]
  exact c.proj_grade hy

private theorem Split.toH_grade (c : Split M d) {n : ℤ} {x : M.total}
    (hx : x ∈ M.grade n) : c.toH x ∈ cohomologyGrade d (M.grade n) :=
  Submodule.mem_map.mpr ⟨c.projCycle x, c.proj_grade hx, rfl⟩

private theorem diff_tmul (x : M.total) (y : N.total) :
    tensorDiff d e (x ⊗ₜ[k] y) = d x ⊗ₜ[k] y + parityMap M x ⊗ₜ[k] e y := by
  simp only [tensorDiff, parityMap, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]

private def tensorH (c : Split M d) (b : Split N e) :
    (M.total ⊗[k] N.total) →ₗ[k] (M.total ⊗[k] N.total) :=
  TensorProduct.map c.h LinearMap.id +
    TensorProduct.map ((parityMap M).comp c.proj) b.h

private theorem tensorH_tmul (c : Split M d) (b : Split N e) (x : M.total) (y : N.total) :
    tensorH c b (x ⊗ₜ[k] y) =
      c.h x ⊗ₜ[k] y + parityMap M (c.proj x) ⊗ₜ[k] b.h y := by
  simp only [tensorH, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.comp_apply]

private theorem tmul_ext {V W U : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
    {f g : (V ⊗[k] W) →ₗ[k] U} (h : ∀ x y, f (x ⊗ₜ[k] y) = g (x ⊗ₜ[k] y)) :
    f = g := by
  apply TensorProduct.ext
  exact LinearMap.ext fun x => LinearMap.ext fun y => h x y

private theorem grade_tmul_ext {U : Type*} [AddCommGroup U] [Module k U]
    {f g : (M.total ⊗[k] N.total) →ₗ[k] U}
    (h : ∀ n (x : M.grade n) (y : N.total), f (x.val ⊗ₜ[k] y) = g (x.val ⊗ₜ[k] y)) :
    f = g := by
  apply tmul_ext
  intro x y
  exact LinearMap.congr_fun (graded_ext M
    (f := f.comp ((TensorProduct.mk k M.total N.total).flip y))
    (g := g.comp ((TensorProduct.mk k M.total N.total).flip y)) (fun n z => h n z y)) x

private theorem sign_flip_sub (n : ℤ) : koszulSign k (n - 1) = -koszulSign k n := by
  have hh := sign_flip (k := k) (n - 1)
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at hh
  rw [hh, neg_neg]

private theorem tensor_contraction (c : Split M d) (b : Split N e) :
    (tensorDiff d e).comp (tensorH c b) + (tensorH c b).comp (tensorDiff d e) =
      LinearMap.id - TensorProduct.map c.proj b.proj := by
  apply grade_tmul_ext
  intro n x y
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, TensorProduct.map_tmul]
  rw [tensorH_tmul, diff_tmul (d := d) (e := e) x.val y,
    parity_apply M (c.proj_grade x.property), parity_apply M x.property]
  simp only [← TensorProduct.smul_tmul', map_add, map_smul]
  simp only [diff_tmul, tensorH_tmul, map_smul]
  rw [parity_apply M (c.h_grade x.property), sign_flip_sub,
    parity_apply M (c.proj_grade x.property), c.d_proj, c.proj_d, map_zero]
  simp only [← TensorProduct.smul_tmul', TensorProduct.neg_tmul,
    TensorProduct.zero_tmul, zero_add, add_zero,
    smul_add, neg_smul, smul_smul, sign_sq, one_smul, smul_zero]
  simp only [b.proj_apply, TensorProduct.tmul_sub]
  rw [show c.proj x.val ⊗ₜ[k] y = _ from by
    rw [c.proj_apply, TensorProduct.sub_tmul, TensorProduct.sub_tmul]]
  abel

private def tensorProject (c : Split M d) (b : Split N e) :
    (M.total ⊗[k] N.total) →ₗ[k] (Cohomology d ⊗[k] Cohomology e) :=
  TensorProduct.map c.toH b.toH

private def tensorSection (c : Split M d) (b : Split N e) :
    (Cohomology d ⊗[k] Cohomology e) →ₗ[k] (M.total ⊗[k] N.total) :=
  TensorProduct.map c.sectionMap b.sectionMap

private theorem diff_section (c : Split M d) (b : Split N e) :
    (tensorDiff d e).comp (tensorSection c b) = 0 := by
  apply tmul_ext
  intro x y
  simp [tensorSection, diff_tmul, c.d_section, b.d_section]

private def tensorSectionCycle (c : Split M d) (b : Split N e) :
    (Cohomology d ⊗[k] Cohomology e) →ₗ[k] LinearMap.ker (tensorDiff d e) :=
  LinearMap.codRestrict _ (tensorSection c b) fun x => LinearMap.congr_fun (diff_section c b) x

private def compareF (c : Split M d) (b : Split N e) :
    (Cohomology d ⊗[k] Cohomology e) →ₗ[k] Cohomology (tensorDiff d e) :=
  (cycleClass _).comp (tensorSectionCycle c b)

private theorem project_diff (c : Split M d) (b : Split N e) :
    (tensorProject c b).comp (tensorDiff d e) = 0 := by
  apply tmul_ext
  intro x y
  simp [tensorProject, diff_tmul, map_add, c.toH_d, b.toH_d]

private def compareG (c : Split M d) (b : Split N e) :
    Cohomology (tensorDiff d e) →ₗ[k] (Cohomology d ⊗[k] Cohomology e) :=
  ((LinearMap.range (tensorDiff d e)).comap
    (LinearMap.ker (tensorDiff d e)).subtype).liftQ
    ((tensorProject c b).domRestrict _) (by
      rintro x ⟨y, hy⟩
      change tensorDiff d e y = x.val at hy
      change tensorProject c b x.val = 0
      rw [← hy]
      exact LinearMap.congr_fun (project_diff c b) y)

private theorem compareG_class (c : Split M d) (b : Split N e)
    (x : LinearMap.ker (tensorDiff d e)) :
    compareG c b (cycleClass _ x) = tensorProject c b x.val := rfl

private theorem section_project (c : Split M d) (b : Split N e) :
    (tensorSection c b).comp (tensorProject c b) = TensorProduct.map c.proj b.proj := by
  apply tmul_ext
  intro x y
  simp only [tensorSection, tensorProject, LinearMap.comp_apply, TensorProduct.map_tmul,
    c.section_toH, b.section_toH]

private theorem compare_cycle (c : Split M d) (b : Split N e)
    (x : LinearMap.ker (tensorDiff d e)) :
    compareF c b (tensorProject c b x.val) = cycleClass _ x := by
  apply class_eq_of_sub
  change tensorSection c b (tensorProject c b x.val) - x.val ∈ LinearMap.range (tensorDiff d e)
  refine ⟨-tensorH c b x.val, ?_⟩
  have hh := LinearMap.congr_fun (tensor_contraction c b) x.val
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.mem_ker.mp x.property, map_zero, add_zero] at hh
  rw [show tensorSection c b (tensorProject c b x.val) = _ from
    LinearMap.congr_fun (section_project c b) x.val, map_neg, hh]
  abel

private theorem compareFG (c : Split M d) (b : Split N e) :
    (compareF c b).comp (compareG c b) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := class_surj (tensorDiff d e) x
  change compareF c b (compareG c b (cycleClass _ z)) = cycleClass _ z
  rw [compareG_class, compare_cycle]

private theorem compareGF (c : Split M d) (b : Split N e) :
    (compareG c b).comp (compareF c b) = LinearMap.id := by
  apply tmul_ext
  intro x y
  change tensorProject c b (tensorSection c b (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
  simp only [tensorProject, tensorSection, TensorProduct.map_tmul, c.toH_section, b.toH_section]

private def comparison (c : Split M d) (b : Split N e) :
    (Cohomology d ⊗[k] Cohomology e) ≃ₗ[k] Cohomology (tensorDiff d e) :=
  LinearEquiv.ofLinear (compareF c b) (compareG c b) (compareFG c b) (compareGF c b)

private theorem compare_rep (c : Split M d) (b : Split N e)
    (x : LinearMap.ker d) (y : LinearMap.ker e) :
    Represents (tensorDiff d e) (x.val ⊗ₜ[k] y.val)
      (comparison c b (cycleClass d x ⊗ₜ[k] cycleClass e y)) := by
  have hxy : tensorDiff d e (x.val ⊗ₜ[k] y.val) = 0 := by
    simp [diff_tmul, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property]
  refine ⟨hxy, ?_⟩
  let z : LinearMap.ker (tensorDiff d e) := ⟨x.val ⊗ₜ[k] y.val, hxy⟩
  have hz : tensorProject c b z.val = cycleClass d x ⊗ₜ[k] cycleClass e y := by
    change TensorProduct.map c.toH b.toH (x.val ⊗ₜ[k] y.val) = _
    rw [TensorProduct.map_tmul, c.toH_cycle, b.toH_cycle]
  change cycleClass _ z = compareF c b (cycleClass d x ⊗ₜ[k] cycleClass e y)
  rw [← hz, compare_cycle]

private theorem tensor_map_grade {V V' W W' : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    {P : ℤ → Submodule k V} {P' : ℤ → Submodule k V'}
    {Q : ℤ → Submodule k W} {Q' : ℤ → Submodule k W'}
    (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (hf : ∀ {n x}, x ∈ P n → f x ∈ P' n)
    (hg : ∀ {n y}, y ∈ Q n → g y ∈ Q' n)
    {n : ℤ} {x : V ⊗[k] W} (hx : x ∈ tensorGrade P Q n) :
    TensorProduct.map f g x ∈ tensorGrade P' Q' n := by
  have hh : tensorGrade P Q n ≤ (tensorGrade P' Q' n).comap (TensorProduct.map f g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, q, a, b, h, ha, hb, rfl⟩
    change TensorProduct.map f g (a ⊗ₜ[k] b) ∈ tensorGrade P' Q' n
    rw [TensorProduct.map_tmul]
    exact Submodule.subset_span ⟨p, q, f a, g b, h, hf ha, hg hb, rfl⟩
  exact hh hx

private theorem compare_grade (c : Split M d) (b : Split N e) (n : ℤ) :
    (tensorGrade (fun p => cohomologyGrade d (M.grade p))
      (fun q => cohomologyGrade e (N.grade q)) n).map (comparison c b).toLinearMap =
      cohomologyGrade (tensorDiff d e) (tensorGrade M.grade N.grade n) := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨tensorSectionCycle c b z, ?_, rfl⟩
    exact tensor_map_grade c.sectionMap b.sectionMap c.section_grade b.section_grade hz
  · rintro _ ⟨z, hz, rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨tensorProject c b z.val, ?_, compare_cycle c b z⟩
    exact tensor_map_grade c.toH b.toH c.toH_grade b.toH_grade hz

private theorem tensor_comp_tmul {M₁ M₂ M₃ : GradedSpace k} {N₁ N₂ N₃ : GradedSpace k}
    (m : M₂.total →ₗ[k] M₁.total →ₗ[k] M₃.total)
    (j : N₂.total →ₗ[k] N₁.total →ₗ[k] N₃.total)
    (g : M₂.total) (h : N₂.total) (f : M₁.total) (i : N₁.total)
    {q r : ℤ} (hh : h ∈ N₂.grade q) (hf : f ∈ M₁.grade r) :
    tensorComp m j (g ⊗ₜ[k] h) (f ⊗ₜ[k] i) =
      koszulSign k (q * r) • (m g f ⊗ₜ[k] j h i) := by
  classical
  let t := (g ⊗ₜ[k] h) ⊗ₜ[k] (f ⊗ₜ[k] i)
  let twist : ((M₂.total ⊗[k] N₂.total) ⊗[k] (M₁.total ⊗[k] N₁.total)) →ₗ[k]
      ((M₂.total ⊗[k] N₂.total) ⊗[k] (M₁.total ⊗[k] N₁.total)) :=
    LinearMap.id - (2 : k) • TensorProduct.map
      (TensorProduct.map LinearMap.id N₂.oddProjection)
      (TensorProduct.map M₁.oddProjection LinearMap.id)
  have ht : twist t = koszulSign k (q * r) • t := by
    simp only [twist, t, LinearMap.sub_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, odd_apply N₂ hh, odd_apply M₁ hf]
    by_cases hq : Even q <;> by_cases hr : Even r <;>
      simp [hq, hr, koszulSign, Int.even_mul]
    change t - (2 : k) • t = (-1 : k) • t
    rw [two_smul, neg_one_smul k t]
    abel
  simp only [tensorComp, TensorProduct.curry_apply, LinearMap.comp_apply]
  change TensorProduct.map (TensorProduct.lift m) (TensorProduct.lift j)
    (TensorProduct.tensorTensorTensorComm k M₂.total N₂.total M₁.total N₁.total
      (twist t)) = _
  rw [ht]
  simp [t, TensorProduct.tensorTensorTensorComm_tmul]

private theorem Represents.scale {V : Type*} [AddCommGroup V] [Module k V]
    {D : V →ₗ[k] V} {x : V} {a : Cohomology D}
    (r : k) (h : Represents D x a) : Represents D (r • x) (r • a) := by
  obtain ⟨hx, rfl⟩ := h
  refine ⟨by simp [hx], ?_⟩
  exact (map_smul (cycleClass D) r (⟨x, hx⟩ : LinearMap.ker D))

private def dgSplit (C : DGCategory k) (X Y : C.Obj) :
    Split (C.Hom X Y) (C.d (X := X) (Y := Y)) :=
  makeSplit (C.Hom X Y) C.d C.d_grade C.d_squared

private def dgCompare (A : DGCategory k) (B : DGCategory k) (X Y : A.Obj × B.Obj) :
    comparisonSource X Y ≃ₗ[k] comparisonTarget X Y :=
  comparison (dgSplit A X.1 Y.1) (dgSplit B X.2 Y.2)

private theorem dg_preserves (A : DGCategory k) (B : DGCategory k) :
    PreservesComposition (dgCompare A B) := by
  intro X Y Z p q r s g h f j hg hh hf hj
  rw [tensor_comp_tmul A.comp B.comp g.val h.val f.val j.val hh hf, map_smul]
  apply Represents.scale
  let gf : LinearMap.ker (A.d (X := X.1) (Y := Z.1)) :=
    ⟨A.comp g.val f.val, by
      change A.d (A.comp g.val f.val) = 0
      rw [A.leibniz f.val hg, LinearMap.mem_ker.mp g.property,
        LinearMap.mem_ker.mp f.property]
      simp⟩
  let hj' : LinearMap.ker (B.d (X := X.2) (Y := Z.2)) :=
    ⟨B.comp h.val j.val, by
      change B.d (B.comp h.val j.val) = 0
      rw [B.leibniz j.val hh, LinearMap.mem_ker.mp h.property,
        LinearMap.mem_ker.mp j.property]
      simp⟩
  exact compare_rep (dgSplit A X.1 Z.1) (dgSplit B X.2 Z.2) gf hj'

end

end OMA.S_mo_373527

open OMA.S_mo_373527 in
theorem OMA.solution : type_of% @OMA.S_mo_373527.main := by
  intro k _ _ A B
  refine ⟨dgCompare A B, ?_, ?_, dg_preserves A B⟩
  · intro X Y f g
    exact compare_rep (dgSplit A X.1 Y.1) (dgSplit B X.2 Y.2) f g
  · intro X Y n
    exact compare_grade (dgSplit A X.1 Y.1) (dgSplit B X.2 Y.2) n
