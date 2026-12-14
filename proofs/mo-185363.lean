import OMAStatements.S_mo_185363
import Mathlib
open OMA.S_mo_185363 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_185363.main := by
  intro X _ _ _ _ _ μ _ _ N hN V E denseV trunc loc
  obtain ⟨g,hg,hclose⟩ := denseV (ContinuousMap.const X 2) 1 zero_lt_one
  have heq : (fun x => min 1 (max 0 (g x))) = (fun _ => 1) := by
    funext x
    have h := (abs_lt.mp (hclose x)).1
    change -1 < g x - 2 at h
    exact min_eq_left (le_trans (by linarith : 1 ≤ g x) (le_max_right _ _))
  have hv := heq ▸ trunc g hg
  have hE := loc 1 hv
  have hp : 0 < μ.real Set.univ := measureReal_univ_pos
  have hl : 0 < lhs μ N (fun _ => 1) := by
    simpa [lhs] using Real.rpow_pos_of_pos hp ((N-2)/N)
  constructor
  · rintro ⟨C,h⟩
    have hb := h _ hv (HasCompactSupport.of_compactSpace _)
    rw [hE,mul_zero] at hb
    exact hl.not_ge hb
  · rintro ⟨C,h⟩
    have hb := h _ hv 0
    simp [hE] at hb
    exact hl.not_ge hb
