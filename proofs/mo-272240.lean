import OMAStatements.S_mo_272240
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_272240.main := by
  intro Γ X _ _ _ _ M rep ν ν' hν hν' hnorm hequi hinj hνM hrep hnot hν'M hinv hM
  rw [hM.closure_eq] at hν'M
  have h1 : rep ν' = fun _ => 1 := by
    funext γ
    have := hequi γ ν' γ
    rw [hinv γ, inv_mul_cancel] at this
    rw [this]
    exact hnorm ν' hν'
  have heq : ν = ν' := hinj ν ν' hν hν' hνM hν'M (by rw [hrep, h1])
  obtain ⟨g, hg⟩ := hnot
  exact hg (by rw [heq]; exact hinv g)
