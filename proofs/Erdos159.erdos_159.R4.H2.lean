import OMAReductions.R_Erdos159_erdos_159_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4.H2 := by
  set f : ℕ → ℝ := fun n =>
    (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n)) : ℝ)
    with hf
  refine ⟨f 1 + f 2 + f 3, by positivity, ?_⟩
  intro n h1 h4
  have h0 : ∀ m, 0 ≤ f m := fun m => by rw [hf]; positivity
  change f n ≤ f 1 + f 2 + f 3
  interval_cases n
  · linarith [h0 2, h0 3]
  · linarith [h0 1, h0 3]
  · linarith [h0 1, h0 2]
