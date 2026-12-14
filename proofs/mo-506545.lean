import OMAStatements.S_mo_506545
import Mathlib
open Filter OMA.S_mo_506545
open scoped Topology
private theorem a (Q : Bases) : Normal Q 0 := by
  intro k hk B h
  have c : expected Q 0 B = fun _ => 0 := by
    funext n
    have e (j : ℕ) : ¬ ∀ i : Fin k, B i < digit Q 0 (j + i.val + 2) := by
      intro hh
      simpa [digit] using hh ⟨0, hk⟩
    simp [expected, e]
  rw [c] at h
  have f := (tendsto_atTop.1 h) (1 : ℝ)
  obtain ⟨n, m⟩ := f.exists
  norm_num at m
private theorem b (Q : Bases) : ¬ DistributionNormal Q 0 := by
  intro h
  have l := h (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
  have d (n : ℕ) : intervalCount Q 0 (1/2) 1 n = 0 := by
    norm_num [intervalCount, Set.mem_Ico, Int.fract]
  simp only [d, Nat.cast_zero, zero_div] at l
  have g := tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) l
  norm_num at g

theorem OMA.solution : type_of% @OMA.S_mo_506545.main := by
  have n : {Q : Bases | {x : ℝ | Normal Q x} = {x : ℝ | DistributionNormal Q x}} = ∅ := by
    ext Q
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hz : (0 : ℝ) ∈ {x : ℝ | Normal Q x} := a Q
    rw [h] at hz
    exact b Q hz
  rw [n]
  exact MeasurableSet.empty
