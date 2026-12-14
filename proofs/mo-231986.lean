import OMAStatements.S_mo_231986
import Mathlib

open MeasureTheory Metric Set in
theorem OMA.solution : type_of% @OMA.S_mo_231986.main := by
  intro n E Ω φ s G _ _ hs ⟨ρ, hρ, hball⟩ hG hG0 hsup r hr
  have hc : ContinuousAt (fun x : E => x - G x) 0 := continuousAt_id.sub hG
  have hm : 0 < min r 1 := lt_min hr one_pos
  have h0 : (fun x : E => x - G x) 0 = 0 := by simp [hG0]
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp hc (min r 1) hm
  have hsub : ball (0 : E) (min δ ρ) ⊆ s '' ball 0 (min r 1) := by
    intro x hx
    have hx1 : dist x 0 < δ := lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _)
    have hxΩ : x ∈ Ω := hball (ball_subset_ball (min_le_right _ _) hx)
    have hξ : x - G x ∈ ball (0 : E) (min r 1) := by
      have := hδb hx1
      rw [hG0, sub_zero] at this
      exact this
    have hξ1 : x - G x ∈ ball (0 : E) 1 := ball_subset_ball (min_le_right _ _) hξ
    obtain ⟨hsΩ, hmax⟩ := hs _ hξ1
    refine ⟨x - G x, hξ, ?_⟩
    have h1 := hmax x hxΩ
    have h2 := hsup x hxΩ _ hsΩ
    have e1 : x - (x - G x) = G x := by abel
    have e2 : s (x - G x) - (x - G x) = (s (x - G x) - x) + G x := by abel
    rw [e1, e2, norm_add_sq_real] at h1
    have h3 : ‖s (x - G x) - x‖ ^ 2 ≤ 0 := by nlinarith
    have h4 : ‖s (x - G x) - x‖ = 0 := by
      have := norm_nonneg (s (x - G x) - x)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h4)
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) (lt_min hδ hρ)) (measure_mono hsub)
