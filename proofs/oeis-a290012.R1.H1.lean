import OMAReductions.R_oeis_a290012_R1
import Mathlib

-- Step oeis-a290012.R1.H1: hypothesis H1 of reduction oeis-a290012.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a290012


namespace OMA.AuxStep
open OMA.S_oeis_a290012

theorem ne_set (n : ℕ) : {p : ℕ | p.Prime ∧ sumSq n ≤ p ^ 2}.Nonempty := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (sumSq n)
  exact ⟨p, hpp, hp.trans (Nat.le_self_pow (by norm_num) p)⟩

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a290012_R1.H1 := by
  unfold OMA.R_oeis_a290012_R1.H1
  intro n _
  have h1 := Nat.sInf_mem (OMA.AuxStep.ne_set n)
  have h2 := Nat.sInf_mem (OMA.AuxStep.ne_set (n + 1))
  refine ⟨h1.1, ?_⟩
  apply Nat.sInf_le
  refine ⟨h2.1, ?_⟩
  have hs : OMA.S_oeis_a290012.sumSq n ≤ OMA.S_oeis_a290012.sumSq (n + 1) := by
    unfold OMA.S_oeis_a290012.sumSq
    rw [Finset.sum_range_succ]
    omega
  exact hs.trans h2.2
