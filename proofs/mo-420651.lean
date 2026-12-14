import OMAStatements.S_mo_420651
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_420651

theorem OMA.helper_420651_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed (M * N) = cornerEmbed M * cornerEmbed N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_succ]

theorem OMA.helper_420651_star (M : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed (star M) = star (cornerEmbed M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.star_apply]

theorem OMA.helper_420651_one :
    cornerEmbed (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.one_apply]

theorem OMA.helper_420651_mem (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    cornerEmbed U.1 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ← OMA.helper_420651_star, ← OMA.helper_420651_mul]
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [h, OMA.helper_420651_one]

noncomputable def OMA.helper_420651_hom :
    Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun U := ⟨cornerEmbed U.1, OMA.helper_420651_mem U⟩
  map_one' := by
    apply Subtype.ext
    exact OMA.helper_420651_one
  map_mul' U V := by
    apply Subtype.ext
    exact OMA.helper_420651_mul U.1 V.1

theorem OMA.helper_420651_inj : Function.Injective OMA.helper_420651_hom := by
  intro U V h
  have h' : cornerEmbed U.1 = cornerEmbed V.1 := congrArg Subtype.val h
  apply Subtype.ext
  ext i j
  have e00 := congrFun (congrFun h' 0) 0
  have e02 := congrFun (congrFun h' 0) 2
  have e20 := congrFun (congrFun h' 2) 0
  have e22 := congrFun (congrFun h' 2) 2
  simp [cornerEmbed] at e00 e02 e20 e22
  fin_cases i <;> fin_cases j <;> simpa

theorem OMA.solution : type_of% @OMA.S_mo_420651.main := by
  refine ⟨⟨OMA.helper_420651_hom, fun U => rfl, OMA.helper_420651_inj⟩, ?_⟩
  intro H V W _ _ _ _ _ ρV ρW hirr T hT heq
  rcases hirr (LinearMap.range T) (by
    rintro h w ⟨v, rfl⟩
    exact ⟨ρV h v, heq h v⟩) with h | h
  · exact absurd (LinearMap.range_eq_bot.mp h) hT
  · exact LinearMap.range_eq_top.mp h
