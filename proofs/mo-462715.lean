import OMAStatements.S_mo_462715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  intro p n _ _ E _ i π hi _ hp s γ _ hγ
  let _ : Module (ZMod p) E := AddCommGroup.zmodModule hp
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (i.toZModLinearMap p)
    (by rw [LinearMap.ker_eq_bot]; exact hi)
  have h2 : ∀ z, r.toAddMonoidHom (i z) = z := fun z => LinearMap.congr_fun hr z
  refine ⟨fun x => r.toAddMonoidHom (s x), fun x y => ?_⟩
  rw [← h2 (γ x y), hγ x y, map_sub, map_add]
