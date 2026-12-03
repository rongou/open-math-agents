import OMAStatements.S_mo_48164
import Mathlib
open OMA.S_mo_48164

theorem OMA.solution : type_of% @OMA.S_mo_48164.main := by
  refine ⟨?_, ?_, inferInstance, ?_, ?_, fun _ => rfl, ?_, isCoveringMap_npow 2 (by norm_num), ?_⟩
  · intro z
    simp [sigma]
  · simp only [sigma, star_star]
    fun_prop
  · unfold proj
    fun_prop
  · intro z
    exact IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  · intro z
    change deriv (fun w : ℂ => w ^ 2) z = 0 ↔ _
    rw [deriv_pow_field]
    simp
  · rintro ⟨t, ht, _, h⟩
    have a := h (1 : ℂ)
    have b := h (-1 : ℂ)
    norm_num [sigma, proj] at a b
    have e := ht.injective (a.trans b.symm)
    norm_num at e
