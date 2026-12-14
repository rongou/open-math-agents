import OMAStatements.S_mo_52714

open OMA.S_mo_52714
open CategoryTheory AlgebraicGeometry Limits

namespace OMA.P_mo_52714

universe u

lemma zeroIso {X Y : Scheme.{u}} (f : X ⟶ Y) {F : X.Modules}
    (I : InjectiveResolution F) :
    Nonempty ((Scheme.Modules.pushforward f).obj F ≅ higherDirectImage f I 0) := by
  let G := Scheme.Modules.pushforward f
  let K : CochainComplex Y.Modules ℕ := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have h₁ := KernelFork.mapIsLimit _ I.isLimitKernelFork G
  have h₂ := K.cyclesIsKernel 0 1 (by simp)
  exact ⟨(IsLimit.conePointUniqueUpToIso h₁ h₂) ≪≫ CochainComplex.isoHomologyπ₀ K⟩

lemma finiteApp {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y)
    (I : InjectiveResolution (SheafOfModules.unit X.ringCatSheaf))
    (h : Coherent (higherDirectImage f I 0)) : f.appTop.hom.Finite := by
  obtain ⟨e⟩ := zeroIso f I
  have hfin := h.2 ⊤ (isAffineOpen_top Y)
  let E := (SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).mapIso e
  letI : Module.Finite (Y.ringCatSheaf.obj.obj (Opposite.op (⊤ : Y.Opens)))
      ((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).obj
        (higherDirectImage f I 0)) := hfin
  have H := Module.Finite.equiv E.toLinearEquiv.symm
  exact H

lemma finiteSpec {R S : CommRingCat.{u}} (g : R ⟶ S)
    (h : (Spec.map g).appTop.hom.Finite) : g.hom.Finite := by
  let eR := Scheme.ΓSpecIso R
  let eS := Scheme.ΓSpecIso S
  have he : g = eR.inv ≫ (Spec.map g).appTop ≫ eS.hom := by
    simp [eR, eS]
  rw [he]
  exact (RingHom.Finite.of_surjective _ eS.commRingCatIsoToRingEquiv.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ eR.commRingCatIsoToRingEquiv.symm.surjective))

lemma fiberBound {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (y : Y) :
    topologicalKrullDim (f.fiber y : Type u) ≤ 0 := by
  letI : Subsingleton (f ⁻¹' {y} : Set X) := ⟨fun a b => Subtype.ext
    (f.isOpenEmbedding.injective (a.property.trans b.property.symm))⟩
  letI : Subsingleton (f.fiber y : Type u) :=
    (f.fiberHomeo y).injective.subsingleton
  letI : DiscreteTopology (f.fiber y : Type u) := Subsingleton.discreteTopology
  exact topologicalKrullDim_zero_of_discreteTopology _

end OMA.P_mo_52714

open OMA.P_mo_52714

universe u

set_option maxHeartbeats 800000 in
lemma refute : ¬ (∀ {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
      (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
      (n : ℕ),
    (∀ y : Y, topologicalKrullDim (f.fiber y : Type u) ≤ (n : WithBot ℕ∞)) →
    ∀ F : X.Modules, Coherent F →
    ∃ I : InjectiveResolution F, Coherent (higherDirectImage f I n)) := by
  classical
  intro H
  let R := ULift.{u} ℤ
  letI : IsNoetherianRing R := isNoetherianRing_of_ringEquiv ℤ
    (ULift.ringEquiv.symm : ℤ ≃+* R)
  letI : IsDomain R := (ULift.ringEquiv : R ≃+* ℤ).isDomain_iff.mpr inferInstance
  let r : R := 2
  let S := Localization.Away r
  let g : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let f := Spec.map g
  let F : (Spec (CommRingCat.of S)).Modules :=
    SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf
  have hf : Coherent F := by
    constructor
    · change (tilde (R := CommRingCat.of S) (ModuleCat.of S S)).IsQuasicoherent
      infer_instance
    · intro U _
      change Module.Finite _ (Γ(Spec (CommRingCat.of S), U))
      exact Module.Finite.self _
  have hb (y : Spec (CommRingCat.of R)) :
      topologicalKrullDim (f.fiber y : Type u) ≤ (0 : WithBot ℕ∞) :=
    fiberBound f y
  obtain ⟨I, hI⟩ := H f 0 hb F hf
  have hi := (finiteSpec g (finiteApp f I hI)).to_isIntegral
  have hr : r ≠ 0 := by
    intro hz
    have hz' := congrArg ULift.down hz
    norm_num [r] at hz'
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  letI : IsLocalHom (algebraMap R S) :=
    IsLocalHom.of_comap_surjective _ (hi.comap_surjective hinj)
  have hu : IsUnit r :=
    (isUnit_map_iff (algebraMap R S) r).mp (IsLocalization.Away.algebraMap_isUnit r)
  have hu' := hu.map (ULift.ringEquiv : R ≃+* ℤ)
  have hn : ¬ IsUnit (2 : ℤ) := by norm_num [Int.isUnit_iff_natAbs_eq]
  change IsUnit (2 : ℤ) at hu'
  exact hn hu'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52714.main) := refute
