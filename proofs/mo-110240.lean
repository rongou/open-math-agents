import OMAStatements.S_mo_110240

open OMA.S_mo_110240 Set MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_110240.main := by
  classical
  intro p hp hsum
  have step (n : ℕ) : prefixMass p (n+1) = prefixMass p n + p n :=
    Finset.sum_range_succ p n
  have mono : Monotone (prefixMass p) :=
    monotone_nat_of_le_succ (fun n => by rw [step]; linarith [hp n])
  constructor
  · intro u hu
    have he : ∃ n, u < prefixMass p (n+1) := by
      obtain ⟨k, hk⟩ := (hsum.tendsto_sum_nat.eventually (lt_mem_nhds hu.2)).exists
      exact ⟨k, hk.trans_le (mono k.le_succ)⟩
    let n := Nat.find he
    have upper : u < prefixMass p (n+1) := Nat.find_spec he
    have lower : prefixMass p n ≤ u := by
      cases hn : n with
      | zero => simpa [prefixMass] using hu.1
      | succ m => exact le_of_not_gt (Nat.find_min he (show m < n by omega))
    refine ⟨n, ⟨lower, upper⟩, ?_⟩
    intro m hm
    change prefixMass p m ≤ u ∧ u < prefixMass p (m+1) at hm
    rcases lt_trichotomy m n with h | h | h
    · exact absurd hm.2 (Nat.find_min he h)
    · exact h
    · exact absurd upper (not_lt_of_ge (le_trans (mono h) hm.1))
  · intro n
    constructor
    · intro u ⟨hl, hr⟩
      refine ⟨(Finset.sum_nonneg (fun k _ => hp k)).trans hl, hr.trans_le ?_⟩
      exact sum_le_hasSum (Finset.range (n+1)) (fun k _ => hp k) hsum
    · rw [bin, Real.volume_Ico, step, add_sub_cancel_left]
