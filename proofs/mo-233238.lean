import OMAStatements.S_mo_233238
import Mathlib

-- Problem: mo-233238
-- Upstream: https://mathoverflow.net/questions/233238
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_233238

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped DualNumber

universe u

private abbrev K := ULift.{u} (ZMod 2)
private abbrev A := K.{u}[ε]
private noncomputable abbrev X := Spec (CommRingCat.of A.{u})
private noncomputable abbrev p : X.{u} := IsLocalRing.closedPoint A.{u}
private abbrev e : A.{u} := ε
private abbrev I : Ideal A.{u} := Ideal.span {e}
private abbrev Q := A.{u} ⧸ I
private noncomputable abbrev F : X.{u}.Modules := tilde (ModuleCat.of A Q)

private theorem finiteA : Finite A.{u} :=
  Finite.of_injective (fun a : A.{u} => (a.fst, a.snd)) (by
    intro a b h
    exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem finiteQ : Finite Q.{u} := by
  have := finiteA.{u}
  exact Finite.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private theorem finitePresentation : F.{u}.IsFinitePresentation := by
  have := finiteA.{u}
  have := finiteQ.{u}
  let M := ModuleCat.of A.{u} Q.{u}
  let s : Set M := Set.univ
  have hs : Finite s := inferInstance
  have : Finite (s →₀ A.{u}) :=
    Finite.of_injective (fun f : s →₀ A.{u} => (f : s → A.{u})) DFunLike.coe_injective
  let t : Set (s →₀ A.{u}) := (LinearMap.ker (Finsupp.linearCombination A.{u} ((↑) : s → M)))
  let P := presentationTilde (R := CommRingCat.of A.{u}) M s Submodule.span_univ t (by
    change Submodule.span A.{u} t = _
    exact Submodule.span_eq _)
  constructor
  refine ⟨P.quasicoherentData, ?_⟩
  constructor
  intro x
  constructor
  · exact ⟨hs⟩
  · exact ⟨inferInstanceAs (Finite t)⟩

private theorem unitsAtPoint : p.{u}.asIdeal.primeCompl ≤ IsUnit.submonoid A.{u} := by
  intro a ha
  change IsUnit a
  by_contra hn
  exact ha ((IsLocalRing.mem_maximalIdeal a).2 hn)

private noncomputable def algebraAtPoint :
    A.{u} ≃ₐ[A.{u}] ((Spec.structureSheaf A.{u}).presheaf.stalk (IsLocalRing.closedPoint A.{u})) :=
  IsLocalization.atUnits A.{u} p.{u}.asIdeal.primeCompl unitsAtPoint

private noncomputable abbrev ringAtPoint : A.{u} ≃+* (X.{u}.presheaf.stalk p) :=
  algebraAtPoint.toRingEquiv

private theorem ringAtPoint_apply (a : A.{u}) :
    ringAtPoint a = StructureSheaf.toStalk A.{u} p a := by
  rfl

private noncomputable abbrev Stalk :=
  TopCat.Presheaf.stalk (moduleStructurePresheaf A.{u} Q.{u}).presheaf
    (IsLocalRing.closedPoint A.{u})

private noncomputable local instance : Module A.{u} Stalk.{u} :=
  StructureSheaf.instModuleCarrierStalkAbPresheafOpensCarrierTopModuleStructurePresheaf
    (R := A.{u}) (M := Q.{u}) (IsLocalRing.closedPoint A.{u})

private noncomputable abbrev toStalk : Q.{u} →ₗ[A.{u}] Stalk.{u} :=
  StructureSheaf.toStalkₗ A.{u} Q.{u} (IsLocalRing.closedPoint A.{u})

private theorem sectionStalkBijective : Function.Bijective toStalk.{u} := by
  let S : Submonoid A.{u} := p.{u}.asIdeal.primeCompl
  have : IsLocalizedModule S toStalk :=
    StructureSheaf.instIsLocalizedModuleCarrierStalkAbPresheafOpensCarrierTopModuleStructurePresheafPrimeComplAsIdealToStalkₗ
      (R := A.{u}) (M := Q.{u}) (IsLocalRing.closedPoint A.{u})
  have : IsLocalizedModule S (LinearMap.id : Q.{u} →ₗ[A.{u}] Q.{u}) := by
    constructor
    · intro s
      exact (unitsAtPoint s.2).map (algebraMap A.{u} (Module.End A.{u} Q.{u}))
    · intro x
      exact ⟨(x, 1), by simp⟩
    · intro x y h
      exact ⟨1, by simpa using h⟩
  have h (x : Q.{u}) : IsLocalizedModule.linearEquiv S LinearMap.id toStalk x = toStalk x :=
    IsLocalizedModule.linearEquiv_apply S LinearMap.id toStalk x
  rw [← funext h]
  exact (IsLocalizedModule.linearEquiv S LinearMap.id toStalk).bijective

private theorem compatible (a : A.{u}) (m : Q.{u}) :
    letI : Module (X.{u}.presheaf.stalk p) (F.{u}.presheaf.stalk p) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.{u}.presheaf) F.{u}.val p
    toStalk (a • m) = ringAtPoint a • (show (F.{u}.presheaf.stalk p : Type u) from toStalk m) := by
  rw [ringAtPoint_apply]
  exact toStalk.map_smul a m

private theorem eps_nonzero : e.{u} ≠ 0 := by
  simp [TrivSqZeroExt.ext_iff]

private theorem eps_smul_quotient (m : Q.{u}) : e.{u} • m = 0 := by
  change (Ideal.Quotient.mk I e) * m = 0
  have h : Ideal.Quotient.mk I e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton e))
  exact h ▸ (zero_mul m)

private noncomputable def quotientToRing : Q.{u} →ₗ[A.{u}] A.{u} :=
  Submodule.liftQ I ((LinearMap.id : A.{u} →ₗ[A.{u}] A.{u}).smulRight e) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change (e * b) * e = 0
    rw [mul_comm e b, mul_assoc, DualNumber.eps_mul_eps, mul_zero])

private theorem quotientToRing_one : quotientToRing.{u} (Ideal.Quotient.mk I 1) = e := by
  change (1 : A.{u}) * e = e
  exact one_mul _

private theorem nonflatAtPoint : ¬ OMA.S_mo_233238.doubleDualStalkFlat (𝟙 X.{u}) F p := by
  let R := X.{u}.presheaf.stalk p
  let M := F.{u}.presheaf.stalk p
  let : Module R M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.{u}.presheaf) F.{u}.val p
  let b : Q.{u} ≃ M := Equiv.ofBijective toStalk sectionStalkBijective
  let r : R := ringAtPoint e
  let D := Module.Dual R (Module.Dual R M)
  have he : r ≠ 0 := fun h => eps_nonzero (ringAtPoint.injective (h.trans ringAtPoint.map_zero.symm))
  have hm : ∀ m : M, r • m = 0 := by
    intro m
    obtain ⟨a, rfl⟩ := b.surjective m
    change r • (show (M : Type u) from toStalk a) = 0
    rw [← compatible, eps_smul_quotient]
    exact toStalk.map_zero
  have hd : ∀ d : D, r • d = 0 := by
    intro d
    ext l
    change r • d l = 0
    rw [← map_smul]
    suffices h : r • l = 0 by rw [h, map_zero]
    ext m
    change r • l m = 0
    rw [← map_smul, hm, map_zero]
  let l : Module.Dual R M :=
    { toFun := fun m => ringAtPoint (quotientToRing (b.symm m))
      map_add' := by
        intro m n
        obtain ⟨a, rfl⟩ := b.surjective m
        obtain ⟨c, rfl⟩ := b.surjective n
        have hab : b (a + c) = b a + b c := toStalk.map_add a c
        rw [← hab, b.symm_apply_apply, b.symm_apply_apply, b.symm_apply_apply, map_add, map_add]
      map_smul' := by
        intro s m
        obtain ⟨a, rfl⟩ := ringAtPoint.surjective s
        obtain ⟨c, rfl⟩ := b.surjective m
        have hab : b (a • c) = ringAtPoint a • b c := compatible a c
        rw [← hab, b.symm_apply_apply, b.symm_apply_apply, map_smul]
        exact ringAtPoint.map_mul _ _ }
  let m := b (Ideal.Quotient.mk I 1)
  have hnonzero : (Module.Dual.eval R M m : D) ≠ 0 := by
    intro h
    have hl := congrArg (fun d : D => d l) h
    change ringAtPoint (quotientToRing (b.symm m)) = 0 at hl
    rw [show b.symm m = Ideal.Quotient.mk I 1 from b.symm_apply_apply _, quotientToRing_one] at hl
    exact he hl
  have := finiteA.{u}
  have := finiteQ.{u}
  have : Finite R := Finite.of_equiv A.{u} ringAtPoint.toEquiv
  have : Finite M := Finite.of_equiv Q.{u} b
  have : Finite (Module.Dual R M) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite D := Finite.of_injective _ DFunLike.coe_injective
  have hreg : ¬ Module.Flat R D := by
    intro hflat
    have : Module.Free R D := Module.free_of_flat_of_isLocalRing
    let B := Module.Free.chooseBasis R D
    have hb : ∃ i, B.repr (Module.Dual.eval R M m) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hnonzero (B.repr.injective (by ext i; simpa using h i))
    obtain ⟨i, _⟩ := hb
    apply he
    have hh := congrArg (fun d : D => B.repr d i) (hd (B i))
    simpa using hh
  intro h
  apply hreg
  unfold OMA.S_mo_233238.doubleDualStalkFlat at h
  change @Module.Flat R D _ _ (Module.compHom D ((𝟙 X.{u} : X.{u} ⟶ X.{u}).stalkMap p).hom) at h
  rw [Scheme.Hom.stalkMap_id] at h
  exact h

private theorem nonzeroPullback {L : Type u} [Field L]
    (g : Spec (CommRingCat.of L) ⟶ X.{u}) : ¬ IsZero ((Scheme.Modules.pullback g).obj F) := by
  let S := Spec (CommRingCat.of L)
  let O : S.Modules := SheafOfModules.unit S.ringCatSheaf
  let N := (Scheme.Modules.pushforward g).obj O
  let T := (moduleSpecΓFunctor (R := CommRingCat.of A.{u})).obj N
  let B : CommRingCat := Γ(S, g ⁻¹ᵁ ⊤)
  let θ : A.{u} →+* B :=
    (g.app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom
  let E : B ≅ CommRingCat.of L :=
    eqToIso (show Γ(S, g ⁻¹ᵁ (⊤ : X.{u}.Opens)) = Γ(S, ⊤) from rfl) ≪≫
      Scheme.ΓSpecIso (CommRingCat.of L)
  let θ' : A.{u} →+* L := E.hom.hom.comp θ
  have he : θ e = 0 := by
    apply E.commRingCatIsoToRingEquiv.injective
    change θ' e = E.commRingCatIsoToRingEquiv 0
    rw [map_zero]
    exact (DualNumber.isNilpotent_eps.map θ').eq_zero
  have hsmul (a : A.{u}) (m : T) : a • m = (show (B : Type u) from θ a) *
      (show (B : Type u) from m) := rfl
  let v : A.{u} →ₗ[A.{u}] T :=
    { toFun := θ
      map_add' := θ.map_add
      map_smul' := fun a b => by
        change θ (a * b) = a • (show (T : Type u) from θ b)
        exact (θ.map_mul a b).trans (hsmul a (θ b)).symm }
  let w : Q.{u} →ₗ[A.{u}] T := Submodule.liftQ I v (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change θ (e * b) = 0
    rw [map_mul, he, zero_mul])
  let W : ModuleCat.of A.{u} Q.{u} ⟶ T := ModuleCat.ofHom (X := ModuleCat.of A.{u} Q.{u}) (Y := T) w
  have hw : W ≠ 0 := by
    intro h
    have hh := congrArg (fun f : ModuleCat.of A.{u} Q.{u} ⟶ T => f (Ideal.Quotient.mk I 1)) h
    change θ 1 = 0 at hh
    rw [map_one] at hh
    exact one_ne_zero (show (1 : L) = 0 by simpa using congrArg E.hom.hom hh)
  let adj := (tilde.adjunction (R := CommRingCat.of A.{u})).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  intro hz
  apply hw
  let φ := (adj.homEquiv (ModuleCat.of A.{u} Q.{u}) O).symm W
  have hφ : φ = 0 := hz.eq_of_src _ _
  calc
    W = adj.homEquiv _ _ φ := (Equiv.apply_symm_apply _ _).symm
    _ = 0 := by
      rw [hφ, Adjunction.homEquiv_apply]
      change adj.unit.app _ ≫ (0 : _ ⟶ T) = 0
      exact comp_zero

private theorem nonzeroFiber (y : X.{u}) :
    ¬ IsZero ((Scheme.Modules.pullback ((𝟙 X.{u} : X.{u} ⟶ X.{u}).fiberι y)).obj F) := by
  intro h
  let f : X.{u} ⟶ X.{u} := 𝟙 X.{u}
  let ι := f.fiberι y
  let g : Spec (X.{u}.residueField y) ⟶ f.fiber y := f.asFiberHom y
  have hg : g ≫ ι = X.{u}.fromSpecResidueField y := Scheme.Hom.asFiberHom_fiberι f y
  apply nonzeroPullback (L := X.{u}.residueField y) (X.{u}.fromSpecResidueField y)
  rw [← hg]
  exact ((Scheme.Modules.pullback g).map_isZero h).of_iso
    ((Scheme.Modules.pullbackComp g ι).app F).symm

end OMA.Aux_mo_233238

open OMA.Aux_mo_233238 CategoryTheory AlgebraicGeometry in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233238.main) := by
  intro h
  have := finitePresentation
  exact nonflatAtPoint (h (𝟙 X) F nonzeroFiber p)
