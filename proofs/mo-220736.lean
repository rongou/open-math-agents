import OMAStatements.S_mo_220736

open OMA.S_mo_220736

theorem OMA.solution : type_of% @OMA.S_mo_220736.main := by
  intro v e t s d n m
  constructor
  · intro hm
    unfold generate at hm
    exact (Finset.mem_filter.mp hm).2
  · intro hExpl
    have h_bound : ∀ r : Trace e t, m r ≤ bound n := by
      intro r
      by_cases hr : m r = 0
      · rw [hr]
        exact Nat.zero_le _
      · have hTrip : Trip s d r := hExpl.1 r hr
        rcases hTrip.1 with ⟨i0, hi0⟩
        cases hri : r i0 with
        | none =>
            have hfalse : False := by
              simpa [hri] using hi0
            exact False.elim hfalse
        | some a0 =>
            have hsum : m r ≤ ∑ r' : Trace e t, if r' i0 = some a0 then m r' else 0 := by
              have hterm : (if r i0 = some a0 then m r else 0) ≤
                  ∑ r' : Trace e t, if r' i0 = some a0 then m r' else 0 := by
                refine Finset.single_le_sum (s := Finset.univ) (a := r)
                  (f := fun r' : Trace e t => if r' i0 = some a0 then m r' else 0) ?_ ?_
                · intro x hx
                  exact Nat.zero_le _
                · exact Finset.mem_univ r
              simpa [hri] using hterm
            have h_eq := hExpl.2 i0 a0
            have hm_le_n : m r ≤ n i0 a0 := by
              simpa [h_eq] using hsum
            have hinner : n i0 a0 ≤ ∑ a : Fin e, n i0 a := by
              refine Finset.single_le_sum (s := Finset.univ) (a := a0)
                (f := fun a : Fin e => n i0 a) ?_ ?_
              · intro x hx
                exact Nat.zero_le _
              · exact Finset.mem_univ a0
            have houter : (∑ a : Fin e, n i0 a) ≤ bound n := by
              have hthis : (∑ a : Fin e, n i0 a) ≤ ∑ i : Fin t, ∑ a : Fin e, n i a := by
                refine Finset.single_le_sum (s := Finset.univ) (a := i0)
                  (f := fun i : Fin t => ∑ a : Fin e, n i a) ?_ ?_
                · intro x hx
                  exact Nat.zero_le _
                · exact Finset.mem_univ i0
              simpa [bound] using hthis
            exact le_trans hm_le_n (le_trans hinner houter)
    unfold generate
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, hExpl⟩
    refine ⟨fun r => ⟨m r, Nat.lt_succ_of_le (h_bound r)⟩, ?_, ?_⟩
    · exact Finset.mem_univ _
    · funext r
      rfl
