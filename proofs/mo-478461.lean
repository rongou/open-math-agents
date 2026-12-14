import OMAStatements.S_mo_478461
import Mathlib

/-!
# Disproof for mo-478461: Dimension equality does not characterize relative bicartesian squares in Δ

The equality `A.len + B.len = N.len + K.len` is not sufficient for a commuting square
in `SimplexCategory` to satisfy `RelativeBicartesian α β φ ψ`.

Take the strictly monotone face inclusions `α = β = δ 2 : [1] ⟶ [2]` and
`φ = ψ = δ 3 : [2] ⟶ [3]`. Then `α ≫ φ = β ≫ ψ` and `2 + 2 = 3 + 1`, yet the proper
face `m = δ 3 : [2] ⟶ [3]` is a split monomorphism (retracted by `σ 2`) through which
both `φ` and `ψ` factor (`𝟙 [2] ≫ m = φ`), while `m` is not an isomorphism since `4 ≠ 3`.
-/

namespace OMA.P_mo_478461

open CategoryTheory SimplexCategory

private abbrev obj1 : SimplexCategory := mk 1
private abbrev obj2 : SimplexCategory := mk 2
private abbrev obj3 : SimplexCategory := mk 3

private lemma counterexample_not_bicartesian :
    ¬ OMA.S_mo_478461.RelativeBicartesian
        (δ (2 : Fin 3))
        (δ (2 : Fin 3))
        (δ (3 : Fin 4))
        (δ (3 : Fin 4)) := by
  rintro ⟨_, _, hmono⟩
  have hsplit :
      δ (3 : Fin 4) ≫ σ (2 : Fin 3) = 𝟙 obj2 := by
    ext i
    fin_cases i <;> rfl
  have hm : Mono (δ (3 : Fin 4)) := by
    refine ⟨fun {Z} f g hfg => ?_⟩
    have := congrArg (· ≫ σ (2 : Fin 3)) hfg
    simpa [Category.assoc, hsplit] using this
  have hiso : IsIso (δ (3 : Fin 4)) :=
    hmono obj2 (δ (3 : Fin 4)) (𝟙 obj2) (𝟙 obj2) hm (Category.id_comp _)
      (Category.id_comp _)
  have hinv :
      inv (δ (3 : Fin 4)) ≫ δ (3 : Fin 4) = 𝟙 obj3 :=
    IsIso.inv_hom_id _
  have hinj : Function.Injective (inv (δ (3 : Fin 4))).toOrderHom := by
    intro x y hxy
    have hx := congrArg (fun h : obj3 ⟶ obj3 => h.toOrderHom x) hinv
    have hy := congrArg (fun h : obj3 ⟶ obj3 => h.toOrderHom y) hinv
    change (δ (3 : Fin 4)).toOrderHom
        ((inv (δ (3 : Fin 4))).toOrderHom x) = x at hx
    change (δ (3 : Fin 4)).toOrderHom
        ((inv (δ (3 : Fin 4))).toOrderHom y) = y at hy
    rw [← hx, ← hy, hxy]
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective _ hinj
  simp at hcard

end OMA.P_mo_478461

/-- Disproof of `OMA.S_mo_478461.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro hmain
  have hiff := hmain OMA.P_mo_478461.obj1 OMA.P_mo_478461.obj2
    OMA.P_mo_478461.obj2 OMA.P_mo_478461.obj3
    (SimplexCategory.δ (2 : Fin 3))
    (SimplexCategory.δ (2 : Fin 3))
    (SimplexCategory.δ (3 : Fin 4))
    (SimplexCategory.δ (3 : Fin 4))
    rfl
  exact OMA.P_mo_478461.counterexample_not_bicartesian (hiff.mp rfl)
