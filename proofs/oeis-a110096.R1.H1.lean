import OMAReductions.R_oeis_a110096_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n h1 h2
  have hex : ∃ k : ℕ, OMA.S_oeis_a110096.IsValid n k := by
    refine ⟨1605, by omega, fun i hi => ?_⟩
    simp only [Finset.mem_Icc] at hi
    have hi8 : i ≤ 8 := by omega
    have hi1 : 1 ≤ i := hi.1
    interval_cases i <;> norm_num
  classical
  unfold OMA.S_oeis_a110096.a
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1
