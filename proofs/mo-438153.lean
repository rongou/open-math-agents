import OMAStatements.S_mo_438153
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_438153.main := by
  intro C _ _ X Y f
  classical
  constructor
  · rintro ⟨I, objects, i, c, ⟨hc⟩, e, d, hf⟩
    let g : ∀ j, objects i ⟶ objects j := fun j =>
      if h : i = j then eqToHom (congrArg objects h) else 0
    let s0 : objects i ⟶ c.pt := hc.lift (Fan.mk (objects i) g)
    have hs0 : s0 ≫ c.π.app (Discrete.mk i) = 𝟙 _ := by
      have := hc.fac (Fan.mk (objects i) g) (Discrete.mk i)
      rw [this]
      simp [g]
    refine IsSplitEpi.mk' ⟨d.inv ≫ s0 ≫ e.inv, ?_⟩
    rw [← hf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hs0, Iso.inv_hom_id]
  · intro hf
    let i := kernelIsKernel f
    let b := binaryBiconeOfIsSplitEpiOfKernel i
    have hb := (isBilimitBinaryBiconeOfIsSplitEpiOfKernel i).isLimit
    refine ⟨WalkingPair, _, WalkingPair.right, (b.toCone : Fan _), ⟨hb⟩, Iso.refl _, Iso.refl _, ?_⟩
    exact (Category.id_comp _).trans ((Category.comp_id _).trans rfl)
