import OMAStatements.S_mo_444604
import Mathlib
open OMA.S_mo_444604
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444604.main) := by
  intro H
  have := H ℚ (ℕ → ℚ) ℤˣ 1
  refine Infinite.not_finite (Finite.of_injective (fun n : ℕ => Quot.mk (change (1 : ℤˣ →* ((ℕ → ℚ) ≃ₐ[ℚ] (ℕ → ℚ)))) ⟨fun g => Units.map (MonoidHom.mulSingle _ n) (Units.map (Int.castRingHom ℚ) g), fun g h => by simp only [map_mul]; rfl⟩) fun n m e => ?_)
  have := congrFun (congrArg Units.val (congrArg (Quot.lift (fun c : Coc _ => c.val (-1)) fun a b ⟨u, hu⟩ => mul_right_cancel (hu (-1)).symm) e)) n
  simp [Pi.mulSingle_apply] at this
  exact of_not_not (mt this (by norm_num))
