import OMAStatements.S_mo_450147

open OMA.S_mo_450147

namespace OMA.P_mo_450147

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

lemma zmod_idem (z : ZMod 2) : z * z = z := by
  revert z
  decide

lemma boolean_hom {A T : Type} [CommRing A] (ψ : A →+* (T → ZMod 2)) (a : A) :
    ψ (a * a) = ψ a := by
  rw [map_mul]
  funext q
  exact zmod_idem _

lemma poly_ne : (Polynomial.X : Polynomial (ZMod 2)) * Polynomial.X ≠ Polynomial.X := by
  intro h
  rw [← pow_two] at h
  have h2 := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h2
  exact absurd h2 (by decide)

end OMA.P_mo_450147

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450147.main) := by
  intro H
  have hdom : IsDomain (CommRingCat.of (Polynomial (ZMod 2))) :=
    inferInstanceAs (IsDomain (Polynomial (ZMod 2)))
  have hnt : Nontrivial (CommRingCat.of (ZMod 2)) := inferInstanceAs (Nontrivial (ZMod 2))
  have h1 : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial (ZMod 2)))) :=
    inferInstance
  have h2 : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have h3 : QuasiCompact
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2))))) :=
    inferInstance
  have hs : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ZMod 2))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2)))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (Polynomial.evalRingHom (0 : ZMod 2)).comp
        (algebraMap (ZMod 2) (Polynomial (ZMod 2))) = RingHom.id _ := Subsingleton.elim _ _
    rw [hid]
    simp
  obtain ⟨Y, j, hemb, hrange, hstalk, hcpt, hchart⟩ := H (ZMod 2) _ _ h1 h2 h3
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (ZMod 2))) := inferInstance
  have hx : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ZMod 2)))).base p ∈
      rationalPoints (ZMod 2) _
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2))))) :=
    ⟨_, hs, p, rfl⟩
  rw [← hrange] at hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨U, hyU, n, V, hV, φ, e, hinj, hreg, hres, hconst⟩ := hchart y
  clear hreg hres hconst hV hemb hrange hcpt hchart H hs h1 h2 h3 hy
  have hle : U ≤ (Opens.map j.base).obj ⊤ := fun _ _ => trivial
  have key := hinj U (le_refl U) (OMA.P_mo_450147.boolean_hom ((e U (le_refl U)).comp
    (((Y.presheaf.map (homOfLE hle).op).hom).comp (j.c.app (op ⊤)).hom))
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod 2)))).inv.hom Polynomial.X))
  have hg := congrArg (Y.presheaf.germ U y hyU) key
  have hg2 := (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hle) y hyU _).symm.trans
    (hg.trans (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hle) y hyU _))
  have hg3 := (LocallyRingedSpace.stalkMap_germ_apply j ⊤ y trivial _).trans
    (hg2.trans (LocallyRingedSpace.stalkMap_germ_apply j ⊤ y trivial _).symm)
  have hiso := hstalk y
  have hg4 := (ConcreteCategory.bijective_of_isIso (LocallyRingedSpace.Hom.stalkMap j y)).1 hg3
  have hg5 := germ_injective_of_isIntegral
    (X := Spec (CommRingCat.of (Polynomial (ZMod 2)))) (U := ⊤) (j.base y) trivial hg4
  rw [← map_mul] at hg5
  exact OMA.P_mo_450147.poly_ne ((ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod 2)))).inv).1 hg5)
