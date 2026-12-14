import OMAStatements.S_mo_507582

namespace OMA.S_mo_507582

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

private noncomputable def reciprocal {U : Opens X} (f : C(U, ℝ)) (h : ∀ x, f x ≠ 0) : C(U, ℝ) :=
  ⟨fun x => (f x)⁻¹, f.continuous.inv₀ h⟩

private theorem unitNear_of_reciprocals {sections : ∀ U : Opens X, Subring C(U, ℝ)}
    (restrict_mem : ∀ {U V : Opens X} (i : V ≤ U) {f : C(U, ℝ)},
      f ∈ sections U → restrict i f ∈ sections V)
    (reciprocal_mem : ∀ {U : Opens X} {f : C(U, ℝ)}, f ∈ sections U →
      ∀ h : ∀ x, f x ≠ 0, reciprocal f h ∈ sections U)
    {U : Opens X} (x : U) {f : C(U, ℝ)} (hf : f ∈ sections U) (hx : f x ≠ 0) :
    UnitNear sections x f := by
  let V : Opens X := ⟨Subtype.val '' {y : U | f y ≠ 0},
    U.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun f.continuous continuous_const)⟩
  have i : V ≤ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have h (y : V) : restrict i f y ≠ 0 := by
    rcases y with ⟨a, ⟨z, hz, rfl⟩⟩
    exact hz
  refine ⟨V, i, ⟨x, hx, rfl⟩, reciprocal (restrict i f) h,
    reciprocal_mem (restrict_mem i hf) h, ?_⟩
  ext y
  exact mul_inv_cancel₀ (h y)

private theorem stalk_local_of_reciprocals {sections : ∀ U : Opens X, Subring C(U, ℝ)}
    (restrict_mem : ∀ {U V : Opens X} (i : V ≤ U) {f : C(U, ℝ)},
      f ∈ sections U → restrict i f ∈ sections V)
    (reciprocal_mem : ∀ {U : Opens X} {f : C(U, ℝ)}, f ∈ sections U →
      ∀ h : ∀ x, f x ≠ 0, reciprocal f h ∈ sections U)
    {U : Opens X} (x : U) {f : C(U, ℝ)} (hf : f ∈ sections U) :
    UnitNear sections x f ∨ UnitNear sections x (1 - f) := by
  by_cases hx : f x = 0
  · right
    apply unitNear_of_reciprocals restrict_mem reciprocal_mem x
      ((sections U).sub_mem (sections U).one_mem hf)
    change 1 - f x ≠ 0
    simp [hx]
  · exact Or.inl (unitNear_of_reciprocals restrict_mem reciprocal_mem x hf hx)

private def continuousSheaf : FunctionSheaf X where
  sections _ := ⊤
  restrict_mem := by
    intros
    exact Subring.mem_top _
  mem_of_locally := fun _ => Subring.mem_top _
  stalk_local := by
    apply stalk_local_of_reciprocals <;> intros <;> exact Subring.mem_top _

private def locallyConstantSections (U : Opens X) : Subring C(U, ℝ) where
  carrier := { f | IsLocallyConstant f }
  zero_mem' := IsLocallyConstant.const _
  one_mem' := IsLocallyConstant.const _
  add_mem' := fun hf hg => hf.comp₂ hg (· + ·)
  mul_mem' := fun hf hg => hf.comp₂ hg (· * ·)
  neg_mem' := fun hf => hf.comp Neg.neg

private theorem locallyConstant_restrict {U V : Opens X} (i : V ≤ U) {f : C(U, ℝ)}
    (hf : f ∈ locallyConstantSections U) : restrict i f ∈ locallyConstantSections V :=
  (show IsLocallyConstant f from hf).comp_continuous (ContinuousMap.inclusion i).continuous

private def locallyConstantSheaf : FunctionSheaf X where
  sections := locallyConstantSections
  restrict_mem := locallyConstant_restrict
  mem_of_locally := by
    intro U f h
    change IsLocallyConstant f
    intro s
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro x hx
    obtain ⟨V, i, hxV, hV⟩ := h x
    let j := ContinuousMap.inclusion i
    have hj : IsOpenMap j := V.isOpen.isOpenMap_inclusion i
    refine ⟨j '' ((restrict i f) ⁻¹' s), ?_, hj _ ((show IsLocallyConstant (restrict i f)
      from hV) s), ⟨⟨x.val, hxV⟩, hx, rfl⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  stalk_local := stalk_local_of_reciprocals locallyConstant_restrict
    (fun hf _ => (show IsLocallyConstant _ from hf).comp Inv.inv)

private theorem same_preservingHomeomorphisms :
    preservingHomeomorphisms (continuousSheaf (X := X)) =
      preservingHomeomorphisms (locallyConstantSheaf (X := X)) := by
  funext U V
  ext e
  constructor
  · intro _ f
    change IsLocallyConstant f ↔ IsLocallyConstant (f.comp ⟨e, e.continuous⟩)
    constructor
    · intro hf
      exact hf.comp_continuous e.continuous
    · intro hf
      have h := hf.comp_continuous e.symm.continuous
      convert h using 1
      ext y
      exact (congrArg f (e.apply_symm_apply y)).symm
  · intro _ f
    exact iff_of_true (Subring.mem_top f) (Subring.mem_top _)

private theorem sheaves_ne : continuousSheaf (X := ℝ) ≠ locallyConstantSheaf (X := ℝ) := by
  intro h
  let U : Opens ℝ := ⊤
  let f : C(U, ℝ) := ⟨fun x => (x.val : ℝ) ^ 2 + 1,
    (continuous_subtype_val.pow 2).add continuous_const⟩
  have hf : f ∈ (continuousSheaf (X := ℝ)).sections U := Subring.mem_top f
  rw [h] at hf
  have hf₀ : IsLocallyConstant (fun x : ℝ => x ^ 2 + 1) :=
    (show IsLocallyConstant f from hf).comp_continuous
      (show Continuous (fun x : ℝ => (⟨x, Set.mem_univ x⟩ : U)) from
        continuous_id.subtype_mk _)
  have heq := hf₀.apply_eq_of_preconnectedSpace 0 1
  norm_num at heq

end OMA.S_mo_507582

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507582.main) := by
  intro h
  exact OMA.S_mo_507582.sheaves_ne (h ℝ OMA.S_mo_507582.same_preservingHomeomorphisms)
