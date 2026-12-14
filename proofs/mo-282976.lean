import OMAStatements.S_mo_282976
import Mathlib

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace OMA.P_mo_282976

variable {C : Type*} [Category C] [Abelian C]

lemma d10 (X : SimplicialObject C) :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).d 1 0 =
      X.δ (0 : Fin 2) - X.δ (1 : Fin 2) := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_two, sub_eq_add_neg]

noncomputable def toCoeq (X : SimplicialObject C) :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).opcycles 0 ⟶
      coequalizer (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) :=
  ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).descOpcycles
    (coequalizer.π (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2))) 1 (by simp)
    (by rw [d10, Preadditive.sub_comp, coequalizer.condition, sub_self])

lemma cond (X : SimplicialObject C) :
    X.δ (0 : Fin 2) ≫ ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).pOpcycles 0 =
      X.δ (1 : Fin 2) ≫ ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).pOpcycles 0 := by
  have h := ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).d_pOpcycles 1 0
  rw [d10, Preadditive.sub_comp, sub_eq_zero] at h
  exact h

noncomputable def fromCoeq (X : SimplicialObject C) :
    coequalizer (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) ⟶
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).opcycles 0 :=
  coequalizer.desc _ (cond X)

@[simp] lemma π_fromCoeq (X : SimplicialObject C) :
    coequalizer.π _ _ ≫ fromCoeq X =
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).pOpcycles 0 :=
  coequalizer.π_desc _ _

@[simp] lemma p_toCoeq (X : SimplicialObject C) :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).pOpcycles 0 ≫ toCoeq X =
      coequalizer.π _ _ := by
  simp [toCoeq]

instance (X : SimplicialObject C) : IsIso (fromCoeq X) :=
  ⟨⟨toCoeq X, by
    constructor
    · rw [← cancel_epi (coequalizer.π _ _)]
      simp [← Category.assoc]
    · rw [← cancel_epi (((AlgebraicTopology.alternatingFaceMapComplex C).obj X).pOpcycles 0)]
      simp [← Category.assoc]⟩⟩

instance (X : SimplicialObject C) : IsIso (toCoeq X) :=
  ⟨⟨fromCoeq X, by
    constructor
    · rw [← cancel_epi (((AlgebraicTopology.alternatingFaceMapComplex C).obj X).pOpcycles 0)]
      simp [← Category.assoc]
    · rw [← cancel_epi (coequalizer.π _ _)]
      simp [← Category.assoc]⟩⟩

lemma key (X Y : SimplicialObject C) (f : X ⟶ Y)
    (hf : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex C).map f)) :
    ∃ g : coequalizer (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) ⟶
        coequalizer (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)),
      coequalizer.π _ _ ≫ g = f.app (op ⦋0⦌) ≫ coequalizer.π _ _ ∧ IsIso g := by
  set φ := (AlgebraicTopology.alternatingFaceMapComplex C).map f
  have h1 : IsIso (HomologicalComplex.homologyMap φ 0) :=
    (quasiIsoAt_iff_isIso_homologyMap φ 0).1 (hf.quasiIsoAt 0)
  have h2 : HomologicalComplex.opcyclesMap φ 0 =
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).isoHomologyι₀.inv ≫
        HomologicalComplex.homologyMap φ 0 ≫
        ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y).isoHomologyι₀.hom := by
    rw [← Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality]
    simp
  have h3 : IsIso (HomologicalComplex.opcyclesMap φ 0) := by
    rw [h2]; infer_instance
  refine ⟨fromCoeq X ≫ HomologicalComplex.opcyclesMap φ 0 ≫ toCoeq Y, ?_, inferInstance⟩
  rw [← Category.assoc, π_fromCoeq, HomologicalComplex.p_opcyclesMap_assoc, p_toCoeq]
  rfl

end OMA.P_mo_282976

theorem OMA.solution : type_of% @OMA.S_mo_282976.main := by
  intro R _ X Y f hf
  exact OMA.P_mo_282976.key X Y f hf
