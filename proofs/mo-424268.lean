import OMAStatements.S_mo_424268
import Mathlib

open CategoryTheory

noncomputable def OMA.Kc : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of ℤ ℤ)
    (fun n => if n = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0)
    (by intro n; by_cases h : n = 0 <;> simp [h])

noncomputable def OMA.hc :
    ∀ i j : ℤ, (ComplexShape.up ℤ).Rel j i → (OMA.Kc.X i ⟶ OMA.Kc.X j) :=
  fun _ _ _ => 𝟙 (ModuleCat.of ℤ ℤ)

theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro H
  have key := H OMA.Kc OMA.Kc OMA.Kc _ _ _ _
    (Homotopy.nullHomotopy' OMA.hc) (Homotopy.nullHomotopy' OMA.hc)
  have key2 := congrArg (fun γ => γ.hom 2 1) key
  have r01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have r12 : (ComplexShape.up ℤ).Rel 1 2 := by simp
  have r23 : (ComplexShape.up ℤ).Rel 2 3 := by simp
  have e1 := Homotopy.nullHomotopicMap'_f r01 r12 OMA.hc
  have e2 := Homotopy.nullHomotopicMap'_f r12 r23 OMA.hc
  have d01 : OMA.Kc.d 0 1 = 𝟙 (ModuleCat.of ℤ ℤ) := by
    simp [OMA.Kc, CochainComplex.of.d]
  have d12 : OMA.Kc.d 1 2 = 0 := by
    simp [OMA.Kc, CochainComplex.of.d] <;> rfl
  have d23 : OMA.Kc.d 2 3 = 0 := by
    simp [OMA.Kc, CochainComplex.of.d] <;> rfl
  simp only [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom,
    Homotopy.nullHomotopy'_hom, HomologicalComplex.zero_f_apply, e1, e2, d01, d12, d23] at key2
  rw [dif_pos r12] at key2
  simp only [OMA.hc] at key2
  have key2' : (𝟙 (ModuleCat.of ℤ ℤ) ≫ ((0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ≫ 𝟙 (ModuleCat.of ℤ ℤ)
      + 𝟙 (ModuleCat.of ℤ ℤ) ≫ 𝟙 (ModuleCat.of ℤ ℤ))
      + (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ≫ 𝟙 (ModuleCat.of ℤ ℤ) :
        ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) =
      ((0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ≫ 𝟙 (ModuleCat.of ℤ ℤ)
        + 𝟙 (ModuleCat.of ℤ ℤ) ≫ (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)) ≫ 𝟙 (ModuleCat.of ℤ ℤ)
        + 𝟙 (ModuleCat.of ℤ ℤ) ≫ (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := key2
  simp only [Limits.comp_zero, zero_add, add_zero, Category.comp_id] at key2'
  have key3 := congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ)) key2'
  simp at key3
