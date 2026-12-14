import OMAStatements.S_mo_267629
import Mathlib

namespace OMA.P_mo_267629

open Metric

universe u

/-- An open ball is a countable union of closed balls. -/
theorem ball_eq (E : Type u) [NormedAddCommGroup E] (x : E) (r : ℝ) :
    ball x r = ⋃ n : ℕ, closedBall x (r - 1 / ((n : ℝ) + 1)) := by
  ext y
  simp only [mem_ball, Set.mem_iUnion, mem_closedBall]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

end OMA.P_mo_267629

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_267629.main := by
  intro E _ _ _ _
  have hb : TopologicalSpace.IsTopologicalBasis
      {s : Set E | ∃ x r, s = ball x r} :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨x, r, rfl⟩; exact isOpen_ball)
      (by
        intro x U hx hU
        obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hU x hx
        exact ⟨ball x r, ⟨x, r, rfl⟩, mem_ball_self hr, h⟩)
  apply le_antisymm
  · rw [hb.borel_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨x, r, rfl⟩
    rw [OMA.P_mo_267629.ball_eq E x r]
    exact MeasurableSet.iUnion fun n =>
      MeasurableSpace.measurableSet_generateFrom ⟨isClosed_closedBall, convex_closedBall _ _⟩
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨hs, -⟩
    rw [borel]
    exact (MeasurableSpace.measurableSet_generateFrom hs.isOpen_compl).of_compl
