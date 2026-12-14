import OMAStatements.S_mo_500747
import Mathlib

-- Problem: mo-500747
-- Upstream: https://mathoverflow.net/questions/500747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open AlgebraicGeometry CategoryTheory


namespace OMA.Aux_mo_500747

open OMA.S_mo_500747 Polynomial

abbrev K : Type := AlgebraicClosure ℚ

noncomputable abbrev A1 : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K[X])))

noncomputable def val {L : Type} [Field L] [Algebra K L] (p : Pts K L A1) : L :=
  (Spec.preimage p.left).hom Polynomial.X

noncomputable def pt (L : Type) [Field L] [Algebra K L] (c : L) : Pts K L A1 :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval c : K[X] →ₐ[K] L).toRingHom)) (by
    simp only [SpecOver, Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp)

lemma val_pt (L : Type) [Field L] [Algebra K L] (c : L) : val (pt L c) = c := by
  simp [val, pt, Spec.preimage_map]

lemma val_comp {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (ι : L →ₐ[K] L') (p : Pts K L A1) : val (specMap ι ≫ p) = ι (val p) := by
  have h : (specMap ι ≫ p).left =
      Spec.map (Spec.preimage p.left ≫ CommRingCat.ofHom ι.toRingHom) := by
    rw [Spec.map_comp, Spec.map_preimage]; rfl
  simp [val, h, Spec.preimage_map]

lemma pt_comp {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (ι : L →ₐ[K] L') (c : L) : specMap ι ≫ pt L c = pt L' (ι c) := by
  apply Over.OverMorphism.ext
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

lemma val_pt_comp (a : K) (f : A1 ⟶ A1) :
    val (pt K a ≫ f) = Polynomial.eval a ((Spec.preimage f.left).hom Polynomial.X) := by
  have h : (pt K a ≫ f).left =
      Spec.map (Spec.preimage f.left ≫
        CommRingCat.ofHom (Polynomial.aeval a : K[X] →ₐ[K] K).toRingHom) := by
    rw [Spec.map_comp, Spec.map_preimage]; rfl
  simp [val, h, Spec.preimage_map]

lemma smoothA1 : IsSmoothVariety K A1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show IsIntegral (Spec (CommRingCat.of K[X]))
    infer_instance
  · show IsSeparated (Spec.map _)
    infer_instance
  · show LocallyOfFiniteType (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  · show QuasiCompact (Spec.map _)
    infer_instance
  · show Smooth (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr
      (show Algebra.Smooth K K[X] from ⟨inferInstance, inferInstance⟩)

end OMA.Aux_mo_500747

open OMA.S_mo_500747 OMA.Aux_mo_500747 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500747.main) := by
  classical
  intro H
  obtain ⟨f, hf⟩ := H K A1 A1 smoothA1 smoothA1
    (fun L _ _ p => pt L (if val p = 0 then 1 else 0)) (by
      intro L L' _ _ _ _ ι p
      rw [val_comp, pt_comp]
      congr 1
      rw [map_eq_zero_iff ι ι.injective]
      split_ifs <;> simp)
  set q : Polynomial K := (Spec.preimage f.left).hom Polynomial.X with hq
  have key : ∀ a : K, Polynomial.eval a q = if a = 0 then 1 else 0 := by
    intro a
    have h := congrArg val (hf K (pt K a))
    rw [val_pt, val_pt_comp, val_pt] at h
    exact h.symm
  have hz : q * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro a
    by_cases ha : a = 0 <;> simp [key a, ha]
  have hq0 : q = 0 := by simpa using hz
  have := key 0
  simp [hq0] at this
