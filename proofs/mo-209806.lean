import OMAStatements.S_mo_209806
import Mathlib

open OMA.S_mo_209806

theorem OMA.solution : type_of% @OMA.S_mo_209806.main := by
  intro n p _ _
  let T := tuples n p
  let R := relators n p
  have kill : ∀ w ∈ R, FreeGroup.lift (fun x : T => x) w = 1 := by
    rintro w ⟨x, y, z, h, rfl⟩
    simp [show x * y = z from Subtype.ext (funext h)]
  let f := PresentedGroup.toGroup kill
  let q := QuotientGroup.mk' (Subgroup.normalClosure R)
  have hmul (x y : T) : q (FreeGroup.of (x * y)) = q (FreeGroup.of x) * q (FreeGroup.of y) := by
    have hm : FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹ ∈ R :=
      ⟨x, y, x * y, fun _ => rfl, rfl⟩
    have hk : q (FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hm)
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at hk
    exact hk.symm
  let g : T →* PresentedGroup R := ⟨⟨fun x => q (FreeGroup.of x), by
      have h := hmul (1 : T) 1
      rw [one_mul] at h
      exact (mul_left_cancel (show q (FreeGroup.of (1 : T)) * 1 = _ by rw [mul_one, ← h])).symm⟩, hmul⟩
  have hfg (x : T) : f (g x) = x := PresentedGroup.toGroup.of kill
  have hgf : g.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    change g (f (PresentedGroup.of x)) = PresentedGroup.of x
    rw [show f (PresentedGroup.of x) = x from PresentedGroup.toGroup.of kill]
    rfl
  exact ⟨⟨⟨f, g, DFunLike.congr_fun hgf, hfg⟩, f.map_mul⟩⟩

