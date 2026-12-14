import OMAStatements.S_mo_204541

-- Shortens @marcusbuffett's proof in PR 96523 using one coordinate polynomial.

open MvPolynomial OMA.S_mo_204541

private def leftPoint : Fin 1 → ℝ := fun _ ↦ -1
private def rightPoint : Fin 1 → ℝ := fun _ ↦ 1

private lemma no_jumps (p : Fin 1 → ℝ) : jumps 1 p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨hs, hq, _⟩ := h
  rw [Fin.sum_univ_one] at hq
  rcases hs 0 with he | he | he <;> rw [he] at hq <;> norm_num at hq

private lemma sensitivity_zero (S T : Set (Fin 1 → ℝ)) : sensitivity 1 S T = 0 := by
  simp only [sensitivity, no_jumps, Set.empty_inter, Set.ncard_empty]
  exact le_antisymm (ciSup_le' (fun _ ↦ le_rfl)) (Nat.zero_le _)

private lemma degree_pos (P : MvPolynomial (Fin 1) ℝ)
    (h : eval leftPoint P ≠ eval rightPoint P) : 1 ≤ P.totalDegree := by
  by_contra! hz
  rw [totalDegree_eq_zero_iff_eq_C.mp (by omega : P.totalDegree = 0)] at h
  exact h (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_204541.main := by
  rintro ⟨c, hc, h⟩
  let S : Set (Fin 1 → ℝ) := {leftPoint}
  let T : Set (Fin 1 → ℝ) := {rightPoint}
  let P : MvPolynomial (Fin 1) ℝ := X 0
  have hcube : S ∪ T = cube 1 1 := by
    ext p
    simp [S, T, cube, leftPoint, rightPoint, funext_iff, Fin.forall_fin_one, or_comm]
  have hd : Disjoint S T := by
    apply Set.disjoint_singleton.mpr
    intro h
    have := congrFun h 0
    norm_num [leftPoint, rightPoint] at this
  have hf : fits (-1) 1 S T P P := by
    norm_num [fits, S, T, P, leftPoint, rightPoint]
  have hm : ∀ F G, fits (-1) 1 S T F G →
      P.totalDegree ≤ F.totalDegree ∧ P.totalDegree ≤ G.totalDegree := by
    intro F G ⟨hl, hr⟩
    obtain ⟨hF, hG⟩ := hl leftPoint (Set.mem_singleton _)
    obtain ⟨hF', hG'⟩ := hr rightPoint (Set.mem_singleton _)
    change (X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ F.totalDegree ∧
      (X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ G.totalDegree
    rw [totalDegree_X]
    exact ⟨degree_pos F (hF ▸ Ne.symm hF'), degree_pos G (hG' ▸ hG)⟩
  have hu := h 1 1 (-1) 1 S T P P (by norm_num) (by norm_num) hd hcube hf hm
  norm_num [P, totalDegree_X, sensitivity_zero, Real.zero_rpow (by linarith : c ≠ 0)] at hu
