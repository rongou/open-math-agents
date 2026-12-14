import OMAStatements.S_mo_487032

open OMA.S_mo_487032
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace OMA.P_mo_487032

lemma top_cartier (Y : Scheme.{u}) [IsAffine Y] :
    IsEffectiveCartier ((⊤ : Y.IdealSheafData).comap (𝟙 Y)) := by
  rw [Scheme.IdealSheafData.comap_top]
  intro x
  refine ⟨⟨⊤, isAffineOpen_top Y⟩, by simp, 1, by simp, ?_⟩
  simp [Scheme.IdealSheafData.ideal_top, Ideal.span_singleton_one]

lemma nonflat_cast :
    ¬ (((Int.castRingHom (ZMod 2)).ulift : ULift.{u} ℤ →+* ULift.{u} (ZMod 2))).Flat := by
  intro h
  let e : ℤ ≃+* ULift.{u} ℤ := ULift.ringEquiv.symm
  let e' : ULift.{u} (ZMod 2) ≃+* ZMod 2 := ULift.ringEquiv
  have he : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  have he' : e'.toRingHom.Flat := RingHom.Flat.of_bijective e'.bijective
  have hf : (Int.castRingHom (ZMod 2)).Flat := by
    convert he.comp (h.comp he') using 1
    ext x
    rfl
  rw [← algebraMap_int_eq, RingHom.flat_algebraMap_iff] at hf
  haveI : Module.Flat ℤ (ZMod 2) := hf
  have h2 : (2 : ℤ) ∈ nonZeroDivisors ℤ :=
    mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hi := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod 2) h2
  have hh : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by decide
  exact one_ne_zero (hi hh)

lemma counter : ¬ (type_of% @OMA.S_mo_487032.main.{u}) := by
  intro H
  let R := CommRingCat.of (ULift.{u} ℤ)
  let S := CommRingCat.of (ULift.{u} (ZMod 2))
  let Y := Spec R
  let Z := Spec S
  let r : R ⟶ S := CommRingCat.ofHom (Int.castRingHom (ZMod 2)).ulift
  let g : Z ⟶ Y := Spec.map r
  haveI : IsClosedImmersion g := by
    apply IsClosedImmersion.spec_of_surjective
    intro a
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective a.down
    refine ⟨ULift.up n, ?_⟩
    apply ULift.ext
    exact hn
  haveI : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  let X := Y ⨿ Z
  let i : Y ⟶ X := coprod.inl
  let j : Z ⟶ X := coprod.inr
  let f : X ⟶ Y := coprod.desc (𝟙 Y) g
  haveI : IsFinite f := by dsimp [f]; infer_instance
  haveI : IsLocallyNoetherian Y := by dsimp [Y, R]; infer_instance
  haveI : LocallyOfFinitePresentation f := inferInstance
  let U : X.Opens := i.opensRange
  have hi : i ≫ f = 𝟙 Y := coprod.inl_desc _ _
  have hj : j ≫ f = g := coprod.inr_desc _ _
  have hU : Flat (U.ι ≫ f) := by
    have he : U.ι ≫ f = i.isoOpensRange.inv := by
      change i.opensRange.ι ≫ f = i.isoOpensRange.inv
      rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, hi, Category.comp_id]
    rw [he]
    infer_instance
  obtain ⟨Y', b, I, -, hd, hb, -, hs⟩ := H X Y f U hU
  have hI : I = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    apply bot_unique
    intro y hy
    have hmem : y ∈ f '' (U : Set X) := by
      refine ⟨i y, ⟨y, rfl⟩, ?_⟩
      change (i ≫ f) y = y
      simp [hi]
    exact Set.disjoint_left.mp hd hmem hy
  subst I
  obtain ⟨l, hl, _⟩ := hb.2 Y (𝟙 Y) (top_cartier Y)
  obtain ⟨m, hm, hunique⟩ := hb.2 Y' b hb.1
  have hleft : b ≫ l = 𝟙 Y' := by
    calc
      b ≫ l = m := hunique _ (by simp [Category.assoc, hl])
      _ = 𝟙 Y' := (hunique _ (by simp)).symm
  haveI : IsIso b := ⟨⟨l, hleft, hl⟩⟩
  let P := pullback f b
  let p : P ⟶ Y' := pullback.snd f b
  let V : P.Opens := ⟨(p ≫ b) ⁻¹' ((⊤ : Y.IdealSheafData).support : Set Y)ᶜ,
    (⊤ : Y.IdealSheafData).support.isClosed.isOpen_compl.preimage (p ≫ b).continuous⟩
  change Flat (V.ι.imageι ≫ p) at hs
  have hV : V = ⊤ := by ext x; simp [V, Scheme.IdealSheafData.support_top]
  rw [hV] at hs
  haveI : IsIso (⊤ : P.Opens).ι := by
    change IsIso P.topIso.hom
    infer_instance
  haveI : IsIso (⊤ : P.Opens).ι.imageι := by
    change IsIso (⊤ : P.Opens).ι.ker.subschemeι
    rw [Scheme.Hom.ker_eq_bot_of_isIso]
    infer_instance
  let k := (⊤ : P.Opens).ι.imageι
  haveI : Flat (k ≫ p) := hs
  haveI : Flat p := by
    have hc : Flat (inv k ≫ (k ≫ p)) := inferInstance
    simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hc
  have hfp : Flat (pullback.fst f b ≫ f) := by
    rw [pullback.condition]
    change Flat (p ≫ b)
    infer_instance
  haveI : Flat (pullback.fst f b ≫ f) := hfp
  haveI : Flat f := by
    have hc : Flat (inv (pullback.fst f b) ≫ (pullback.fst f b ≫ f)) := inferInstance
    simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hc
  haveI : Flat (j ≫ f) := inferInstance
  rw [hj] at this
  exact nonflat_cast (Flat.SpecMap_iff.mp this)

end OMA.P_mo_487032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487032.main) :=
  OMA.P_mo_487032.counter
