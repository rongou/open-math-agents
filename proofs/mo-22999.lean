import OMAStatements.S_mo_22999
import Mathlib

-- Problem: mo-22999
-- Upstream: https://mathoverflow.net/questions/22999
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_22999

theorem OMA.solution : type_of% @OMA.S_mo_22999.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m W zeroW pull e ω hker
    refine ⟨hker ω, ?_⟩
    rintro ⟨i, hi⟩ c hc rfl
    exact hi (by simpa using hc i)
  · intro c ωTop hωTop
    exact ⟨mul_ne_zero_iff_right hωTop, by simp⟩
  · intro p hp
    have hReeb : hopfAlpha p (hopfReeb p) = 1 := by
      unfold hopfAlpha hopfReeb
      unfold onS3 dot4 at hp
      linear_combination hp
    have hCurvature : hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 := by
      unfold hopfDAlpha hopfHoriz1 hopfHoriz2
      unfold onS3 dot4 at hp
      linear_combination 2 * hp
    refine ⟨?_, ?_, ?_, hReeb, ?_, ?_, ?_, hCurvature, ?_⟩
    · unfold isTangentS3 dot4 hopfReeb
      ring
    · unfold isTangentS3 dot4 hopfHoriz1
      ring
    · unfold isTangentS3 dot4 hopfHoriz2
      ring
    · unfold hopfAlpha hopfHoriz1
      ring
    · unfold hopfAlpha hopfHoriz2
      ring
    · intro v hv
      unfold hopfDAlpha hopfReeb
      unfold isTangentS3 dot4 at hv
      linear_combination -2 * hv
    · intro c
      have hVolume :
          (c * hopfAlpha p (hopfReeb p)) *
            (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) = 2 * (c * c) := by
        rw [hReeb, hCurvature]
        ring
      refine ⟨hVolume, ?_⟩
      rw [hVolume]
      constructor
      · intro h hc
        exact h (by simp [hc])
      · intro hc
        exact mul_ne_zero (by norm_num) (mul_ne_zero hc hc)
