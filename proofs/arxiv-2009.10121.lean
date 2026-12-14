import OMAStatements.S_arxiv_2009_10121

open OMA.S_arxiv_2009_10121 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10121.main := by
  intro k w ⟨i, hi⟩
  refine ⟨(exponentSum i w).natAbs, Int.natAbs_pos.mpr hi, fun G _ g => ?_⟩
  have key : ∀ h : G, FreeGroup.lift (fun j => if j = i then h else 1) w
      = h ^ exponentSum i w := by
    intro h
    have e : FreeGroup.lift (fun j => if j = i then h else 1)
        = (zpowersHom G h).comp
          (FreeGroup.lift (fun j => if j = i then Multiplicative.ofAdd 1 else 1)) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [e]
    simp [exponentSum]
  rcases Int.natAbs_eq (exponentSum i w) with h | h
  · refine ⟨_, (key g).trans ?_⟩
    conv_lhs => rw [h]
    simp
    rw [← zpow_natCast, Int.natCast_natAbs]
  · refine ⟨_, (key g⁻¹).trans ?_⟩
    conv_lhs => rw [h]
    simp
    rw [← zpow_natCast, Int.natCast_natAbs]
