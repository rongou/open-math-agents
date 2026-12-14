import OMAStatements.S_mo_386292

/-
Crux. Let A be the DGA given by the field with two elements in degree zero.
For every perfect right DG A-module M, the ungraded homology H(M) = ker d_M / im d_M
is finite dimensional. Write value(M) for its dimension in ZMod 2.
For all perfect right DG A-modules M and N, a homotopy equivalence from M to N
implies value(M) = value(N). For all perfect right DG A-modules L, M, and N
and all DG maps i : L → M and p : M → N, graded-split exactness of i and p
implies value(M) = value(L) + value(N). The regular module has value 1.
-/

open scoped BigOperators
open OMA.S_mo_386292
open MulOpposite

namespace OMA.Mo386292
universe u
noncomputable section

private theorem internal_ranges {W : Type u} [AddCommGroup W]
    (p : ℤ → W →+ W) (s : Finset ℤ)
    (orth : ∀ i j x, p i (p j x) = if i = j then p j x else 0)
    (total : ∀ x, ∑ i ∈ s, p i x = x) :
    DirectSum.IsInternal (fun i => (p i).range) := by
  classical
  let grade := fun i => (p i).range
  let term : ℤ → W →+ DirectSum ℤ (fun i => grade i) := fun i =>
    (DirectSum.of (fun j => grade j) i).comp
      { toFun := fun x => ⟨p i x, ⟨x, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let d : W →+ DirectSum ℤ (fun i => grade i) := ∑ i ∈ s, term i
  have outside (i : ℤ) (hi : i ∉ s) (x : W) : p i x = 0 := by
    rw [← total x, map_sum]
    exact Finset.sum_eq_zero (fun j hj => by
      rw [orth, if_neg (show i ≠ j from fun h => hi (h.symm ▸ hj))])
  have hd : d.comp (DirectSum.coeAddMonoidHom grade) = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro j y
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    obtain ⟨x, hx⟩ := y.property
    have evalTerm (i : ℤ) : term i y =
        if i = j then DirectSum.of (fun i => grade i) j y else 0 := by
      by_cases h : i = j
      · subst i
        rw [if_pos rfl]
        apply congrArg (DirectSum.of _ j)
        apply Subtype.ext
        change p j y = (y : W)
        rw [← hx, orth, if_pos rfl]
      · rw [if_neg h]
        change DirectSum.of (fun j => grade j) i (⟨p i y, _⟩ : grade i) = 0
        rw [← map_zero (DirectSum.of _ i)]
        apply congrArg (DirectSum.of _ i)
        apply Subtype.ext
        change p i y = 0
        rw [← hx, orth, if_neg h]
    by_cases hj : j ∈ s
    · simp [d, AddMonoidHom.finsetSum_apply, evalTerm, hj]
    · have hy : y = 0 := Subtype.ext (hx ▸ outside j hj x)
      simp [hy]
  refine ⟨Function.LeftInverse.injective (fun a => DFunLike.congr_fun hd a), ?_⟩
  intro x
  refine ⟨d x, ?_⟩
  simp only [d, AddMonoidHom.finsetSum_apply, map_sum, term,
    AddMonoidHom.comp_apply]
  change ∑ i ∈ s, DirectSum.coeAddMonoidHom grade
    (DirectSum.of (fun j => grade j) i ⟨p i x, ⟨x, rfl⟩⟩) = x
  simpa only [DirectSum.coeAddMonoidHom_of] using total x

private abbrev K := ULift.{u} (ZMod 2)

private def component (i : ℤ) : K.{u} →+ K.{u} :=
  if i = 0 then AddMonoidHom.id _ else 0

private theorem component_orth (i j : ℤ) (x : K.{u}) :
    component i (component j x) = if i = j then component j x else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [component, eq_comm]

private theorem component_total (x : K.{u}) : ∑ i ∈ ({0} : Finset ℤ), component i x = x := by
  simp [component]

private theorem component_zero (x : K.{u}) : x ∈ (component 0).range := by
  simp [component, AddMonoidHom.mem_range]

private theorem component_else {i : ℤ} (h : i ≠ 0) {x : K.{u}} :
    x ∈ (component i).range → x = 0 := by
  simp [component, h]

private abbrev fieldDga : DGA.{u} where
  carrier := K.{u}
  ring := inferInstance
  grade i := (component i).range
  graded := internal_ranges component {0} component_orth component_total
  one_mem := component_zero 1
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        exact component_zero (x * y)
      · rw [component_else hj hy, mul_zero]
        exact AddSubgroup.zero_mem _
    · rw [component_else hi hx, zero_mul]
      exact AddSubgroup.zero_mem _
  d := 0
  d_mem := fun _ => AddSubgroup.zero_mem _
  d_sq := fun _ => rfl
  leibniz := by simp

private theorem field_coconnective : Coconnective (fieldDga.{u}) := by
  intro i hi x hx _
  refine ⟨0, AddSubgroup.zero_mem _, ?_⟩
  exact (component_else (ne_of_lt hi) hx).symm

private abbrev regular : DGModule (fieldDga.{u}) where
  carrier := K.{u}
  addGroup := inferInstance
  module := Semiring.toOppositeModule
  grade := fieldDga.grade
  graded := fieldDga.graded
  smul_mem := by
    intro i j a x ha hx
    exact fieldDga.mul_mem hx ha
  d := 0
  d_mem := fun _ => AddSubgroup.zero_mem _
  d_sq := fun _ => rfl
  leibniz := by simp

private def regularBasis : Module.Basis (Fin 1) K.{u}ᵐᵒᵖ K.{u} :=
  (Module.Basis.singleton (Fin 1) _).map
    { toEquiv := MulOpposite.opEquiv.symm
      map_add' := unop_add
      map_smul' := fun _ _ => rfl }

private theorem regular_semifree : FiniteSemifree (regular.{u}) := by
  refine ⟨1, regularBasis, fun _ => 0, fun j => component_zero _, fun j => ?_⟩
  exact Submodule.zero_mem _

private def regularPerfect : PerfectModule (fieldDga.{u}) := by
  let id : DGMap (regular.{u}) regular :=
    { hom := LinearMap.id
      grade_mem := id
      comm_d := fun _ => rfl }
  exact ⟨regular, regular, regular_semifree, id, id, 0,
    fun _ _ _ => AddSubgroup.zero_mem _, fun x => by simp [id]⟩

private theorem ring_kzero_eq_zero {R : Type u} [Ring R] (x : RingKzero R) : x = 0 := by
  let q : FreeAbelianGroup (FiniteProjective R) →+ RingKzero R := QuotientAddGroup.mk' _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddSubgroup.closure {x | RingRelation R x}) x
  change q y = 0
  have hgen (P : FiniteProjective R) : q (FreeAbelianGroup.of P) = 0 := by
    -- The pinned constructor takes a pair of a vector and a linear equivalence.
    have h := RingRelation.sum P P P (0, LinearEquiv.refl Rᵐᵒᵖ P.carrier)
    have hz : q _ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure h)
    simpa only [sub_self, zero_sub, map_neg, neg_eq_zero] using hz
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact q.map_zero
  | of P => exact hgen P
  | neg P _ => rw [map_neg, hgen, neg_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

open CategoryTheory

local instance fieldScalar : Field (fieldDga.{u}).carrierᵐᵒᵖ :=
  inferInstanceAs (Field K.{u}ᵐᵒᵖ)

local instance fieldModule (M : DGModule (fieldDga.{u})) :
    Module (fieldDga.{u}).carrierᵐᵒᵖ M.carrier := M.module

private def differential (M : DGModule (fieldDga.{u})) :
    M.carrier →ₗ[(fieldDga.{u}).carrierᵐᵒᵖ] M.carrier :=
  { M.d with
    map_smul' := by
      intro a x
      have h (y : M.carrier) (i : ℤ) (hy : y ∈ M.grade i) :
          M.d (a • y) = a • M.d y := by
        simpa only [op_unop, show fieldDga.d (unop a) = 0 from rfl, op_zero,
          zero_smul, smul_zero, add_zero] using M.leibniz hy (unop a)
      letI := M.graded.chooseDecomposition
      obtain ⟨z, rfl⟩ := (DirectSum.decompose M.grade).symm.surjective x
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i y => rw [DirectSum.decompose_symm_of]; exact h y i y.2
      | add y z hy hz =>
        change M.d (a • (DirectSum.decompose M.grade).symm y) =
          a • M.d ((DirectSum.decompose M.grade).symm y) at hy
        change M.d (a • (DirectSum.decompose M.grade).symm z) =
          a • M.d ((DirectSum.decompose M.grade).symm z) at hz
        change M.d (a • (DirectSum.decompose M.grade).symm (y + z)) =
          a • M.d ((DirectSum.decompose M.grade).symm (y + z))
        simp only [DirectSum.decompose_symm_add, smul_add, map_add, hy, hz] }

private abbrev periodic (M : DGModule (fieldDga.{u})) :
    HomologicalComplex (ModuleCat (fieldDga.{u}).carrierᵐᵒᵖ) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of _ M.carrier
  d _ _ := ModuleCat.ofHom (differential M)
  shape i j h := (h (Subsingleton.elim i j)).elim
  d_comp_d' _ _ _ _ _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext M.d_sq

private def periodicMap {M N : DGModule (fieldDga.{u})}
    (f : DGMap M N) : periodic M ⟶ periodic N where
  f _ := ModuleCat.ofHom f.hom
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => (f.comm_d x).symm)

private def periodicHomotopy {M N : DGModule (fieldDga.{u})}
    (f g : periodic M ⟶ periodic N)
    (h : M.carrier →ₗ[(fieldDga.{u}).carrierᵐᵒᵖ] N.carrier)
    (he : ∀ x : M.carrier, (f.f ()).hom x - (g.f ()).hom x =
      N.d (h x) + h (M.d x)) :
    _root_.Homotopy f g where
  hom _ _ := ModuleCat.ofHom h
  zero i j hij := (hij (Subsingleton.elim j i)).elim
  comm := by
    rintro ⟨⟩
    rw [dNext_eq _ (show (ComplexShape.refl Unit).Rel () () from rfl),
      prevD_eq _ (show (ComplexShape.refl Unit).Rel () () from rfl)]
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => by
      change (f.f ()).hom x = h (M.d x) + N.d (h x) + (g.f ()).hom x
      simpa only [add_comm (h (M.d x))] using (sub_eq_iff_eq_add.mp (he x)))

private abbrev totalHomology (M : DGModule (fieldDga.{u})) := (periodic M).homology ()

private theorem finite_totalHomology (M : PerfectModule (fieldDga.{u})) :
    FiniteDimensional (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology M.val) := by
  obtain ⟨F, ⟨n, basis, _, _, _⟩, i, r, h, _, he⟩ := M.property
  letI : FiniteDimensional (fieldDga.{u}).carrierᵐᵒᵖ F.carrier :=
    Module.Finite.of_basis basis
  letI : FiniteDimensional (fieldDga.{u}).carrierᵐᵒᵖ ((periodic F).cycles ()) :=
    FiniteDimensional.of_injective ((periodic F).iCycles ()).hom (ModuleCat.mono_iff_injective _ |>.mp
      (inferInstance : Mono ((periodic F).iCycles ())))
  letI : FiniteDimensional (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology F) :=
    FiniteDimensional.of_surjective ((periodic F).homologyπ ()).hom (ModuleCat.epi_iff_surjective _ |>.mp
      (inferInstance : Epi ((periodic F).homologyπ ())))
  let hi := periodicHomotopy (periodicMap i ≫ periodicMap r) (𝟙 (periodic M.val)) h he
  have hid := hi.homologyMap_eq ()
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hid
  apply FiniteDimensional.of_injective (HomologicalComplex.homologyMap (periodicMap i) ()).hom
  exact Function.LeftInverse.injective (fun x => by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hid) x)

private theorem exact_finrank {X Y Z : ModuleCat (fieldDga.{u}).carrierᵐᵒᵖ}
    [FiniteDimensional (fieldDga.{u}).carrierᵐᵒᵖ Y]
    {f : X ⟶ Y} {g : Y ⟶ Z} {hfg : f ≫ g = 0}
    (h : (ShortComplex.mk f g hfg).Exact) :
    Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ f.hom.range +
      Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ g.hom.range =
      Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ Y := by
  have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h
  change f.hom.range = g.hom.ker at hr
  rw [hr, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

private theorem total_additive (L M N : PerfectModule (fieldDga.{u}))
    (i : DGMap L.val M.val) (p : DGMap M.val N.val) (h : GradedSplitExact i p) :
    (Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology M.val) : ZMod 2) =
      (Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology L.val) : ZMod 2) +
      (Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology N.val) : ZMod 2) := by
  obtain ⟨hi, hex, s, hp⟩ := h
  let S := ShortComplex.mk (periodicMap i) (periodicMap p) (by
    apply HomologicalComplex.Hom.ext
    funext j
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => hex.apply_apply_eq_zero x))
  have hs : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro j
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply (ShortComplex.moduleCat_exact_iff _).mpr
      exact fun x hx => (hex x).mp hx
    · exact (ModuleCat.mono_iff_injective _).mpr hi
    · exact (ModuleCat.epi_iff_surjective _).mpr (fun x => ⟨s.hom x, hp x⟩)
  letI := finite_totalHomology L
  letI := finite_totalHomology M
  letI := finite_totalHomology N
  have ha := exact_finrank (hs.homology_exact₁ () () rfl)
  have hb := exact_finrank (hs.homology_exact₂ ())
  have hc := exact_finrank (hs.homology_exact₃ () () rfl)
  change _ + _ = Module.finrank _ (totalHomology L.val) at ha
  change _ + _ = Module.finrank _ (totalHomology M.val) at hb
  change _ + _ = Module.finrank _ (totalHomology N.val) at hc
  rw [← ha, ← hb, ← hc]
  push_cast
  -- The rank of the connecting map occurs twice on the right.
  have parity (x y z : ZMod 2) : y + z = (x + y) + (z + x) := by
    calc
      y + z = (x + x) + (y + z) := by rw [CharTwo.add_self_eq_zero, zero_add]
      _ = (x + y) + (z + x) := by ac_rfl
  exact parity _ _ _

private theorem total_equiv (M N : PerfectModule (fieldDga.{u}))
    (h : OMA.S_mo_386292.HomotopyEquiv M.val N.val) :
    Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology M.val) =
      Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology N.val) := by
  obtain ⟨f, g, ⟨a, _, ha⟩, ⟨b, _, hb⟩⟩ := h
  let e : _root_.HomotopyEquiv (periodic M.val) (periodic N.val) :=
    ⟨periodicMap f, periodicMap g, periodicHomotopy _ _ a ha, periodicHomotopy _ _ b hb⟩
  exact (e.toHomologyIso ()).toLinearEquiv.finrank_eq

private theorem total_regular :
    Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology regular.{u}) = 1 := by
  let S := (periodic (regular.{u})).sc ()
  have hz₁ : S.f = 0 := rfl
  have hz₂ : S.g = 0 := rfl
  let e := (ShortComplex.HomologyData.ofZeros S hz₁ hz₂).left.homologyIso
  exact e.toLinearEquiv.finrank_eq.trans (by
    have hb := Module.finrank_eq_card_basis regularBasis
    rw [Fintype.card_fin] at hb
    exact hb)

private theorem euler_invariant :
    ∃ value : PerfectModule (fieldDga.{u}) → ZMod 2,
      (∀ M N : PerfectModule (fieldDga.{u}), OMA.S_mo_386292.HomotopyEquiv M.val N.val →
        value M = value N) ∧
      (∀ (L M N : PerfectModule (fieldDga.{u}))
        (i : DGMap L.val M.val) (p : DGMap M.val N.val),
        GradedSplitExact i p → value M = value L + value N) ∧
      value regularPerfect.{u} = 1 := by
  refine ⟨fun M => Module.finrank (fieldDga.{u}).carrierᵐᵒᵖ (totalHomology M.val),
    fun M N h => congrArg (fun n : ℕ => (n : ZMod 2)) (total_equiv M N h),
    total_additive, ?_⟩
  exact (congrArg (fun n : ℕ => (n : ZMod 2)) total_regular).trans (Nat.cast_one (R := ZMod 2))

private theorem nonzero_dga_class :
    QuotientAddGroup.mk' _ (FreeAbelianGroup.of regularPerfect.{u}) ≠
      (0 : DgaKzero (fieldDga.{u})) := by
  obtain ⟨value, he, ha, hr⟩ := euler_invariant.{u}
  let lift : FreeAbelianGroup (PerfectModule (fieldDga.{u})) →+ ZMod 2 :=
    FreeAbelianGroup.lift value
  have hz : AddSubgroup.closure {x | DgaRelation fieldDga.{u} x} ≤ lift.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change DgaRelation fieldDga.{u} x at hx
    change lift x = 0
    cases hx with
    | equiv M N h =>
      simp only [map_sub, lift, FreeAbelianGroup.lift_apply_of, he M N h, sub_self]
    | exact L M N i p h =>
      simp only [map_sub, lift, FreeAbelianGroup.lift_apply_of, ha L M N i p h,
        add_sub_cancel_left, sub_self]
  let f : DgaKzero (fieldDga.{u}) →+ ZMod 2 := QuotientAddGroup.lift _ lift hz
  intro h
  have h' := congrArg f h
  change lift (FreeAbelianGroup.of regularPerfect.{u}) = f 0 at h'
  rw [map_zero] at h'
  exact one_ne_zero (hr.symm.trans (by simpa only [lift, FreeAbelianGroup.lift_apply_of] using h'))

theorem counterexample : ¬ Nonempty (DgaKzero (fieldDga.{u}) ≃+ RingKzero (Hzero (fieldDga.{u}))) := by
  rintro ⟨e⟩
  apply nonzero_dga_class.{u}
  apply e.injective
  rw [map_zero]
  exact ring_kzero_eq_zero _

end
end OMA.Mo386292

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386292.main) := by
  intro h
  exact OMA.Mo386292.counterexample (h OMA.Mo386292.fieldDga OMA.Mo386292.field_coconnective)
