import OMAStatements.S_mo_262250
import Mathlib

namespace LabA

/-- The uniform statement fails at the scale one: a single entry equal to one, exponent one half,
level one and the prime two satisfy every hypothesis, while the required open interval is empty. -/
theorem not_main : ¬ (type_of% @OMA.S_mo_262250.main) := by
  intro h
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h1 := h 1 1 (fun _ => 1) (1 / 2) 1 2 (by norm_num) (by norm_num) Nat.one_pos Nat.one_pos
    (le_refl 1) (fun _ => ⟨le_refl 1, by norm_num⟩)
    (by
      intro d hd _ i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa [Fin.sum_univ_one] using hd)
    Nat.prime_two
    (by rw [Nat.cast_one, Real.one_rpow, e2]; norm_num)
    (by rw [Nat.cast_one, Real.one_rpow, e2]; norm_num)
  obtain ⟨m, hm1, hm2, _⟩ := h1
  rw [Nat.cast_one, Real.one_rpow] at hm1 hm2
  rw [e2] at hm2
  linarith

end LabA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262250.main) := LabA.not_main
