import OMAStatements.S_mo_464110

/-!
Proof for mo-464110. With `S` the 0/1 diagonal of an index set `s`, the trace `tr(A S B S)` is
`∑_{i,j ∈ s} A i j * B j i`, the `score` of `s` (`mo464110_trace`). The expression
`(x + y + |x - y|) / 2` is `max x y` (`mo464110_halfMax`), so `value` is a left fold of `max`
starting from the score of an `m`-element set over the scores of all `m`-element sets. Such a fold
is one of the folded values and bounds all of them (`mo464110_foldl`), which gives both halves of
`IsGreatest`.
-/

namespace OMA.Helpers

open Matrix

theorem mo464110_halfMax (x y : ℝ) : (x + y + |x - y|) / 2 = max x y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

theorem mo464110_foldl (L : List ℝ) (a : ℝ) :
    L.foldl max a ∈ a :: L ∧ ∀ y ∈ a :: L, y ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => exact ⟨by simp, fun y hy => by simp at hy; simp [hy]⟩
  | cons b L ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp h1 with h | h
      · rw [h]
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; simp
        · rw [max_eq_left hab]; simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h ▸ (le_max_left a b).trans (h2 _ List.mem_cons_self)
      · rcases List.mem_cons.mp h with h' | h'
        · exact h' ▸ (le_max_right a b).trans (h2 _ List.mem_cons_self)
        · exact h2 _ (List.mem_cons_of_mem _ h')

theorem mo464110_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    trace (A * OMA.S_mo_464110.selector s * B * OMA.S_mo_464110.selector s) =
      OMA.S_mo_464110.score A B s := by
  classical
  have h : ∀ i, (A * OMA.S_mo_464110.selector s * B * OMA.S_mo_464110.selector s) i i =
      if i ∈ s then ∑ j ∈ s, A i j * B j i else 0 := by
    intro i
    rw [OMA.S_mo_464110.selector, Matrix.mul_diagonal, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    split_ifs with hi
    · rw [mul_one]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · rw [mul_zero]
  unfold trace diag OMA.S_mo_464110.score
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_464110.main := by
  intro n m _ A B _ _ initial hinit
  have hf : (fun x y : ℝ => (x + y + |x - y|) / 2) = max := by
    funext x y; exact mo464110_halfMax x y
  have hv : OMA.S_mo_464110.value m A B initial =
      ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map
        (OMA.S_mo_464110.score A B)).foldl max (OMA.S_mo_464110.score A B initial) := by
    unfold OMA.S_mo_464110.value; rw [hf]
  obtain ⟨hmem, hle⟩ := mo464110_foldl
    ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map
      (OMA.S_mo_464110.score A B)) (OMA.S_mo_464110.score A B initial)
  rw [hv]
  refine ⟨?_, ?_⟩
  · rcases List.mem_cons.mp hmem with h | h
    · exact ⟨initial, hinit, by rw [h, mo464110_trace]⟩
    · obtain ⟨s, hs, hse⟩ := List.mem_map.mp h
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hs
      exact ⟨s, hs.2, by rw [← hse, mo464110_trace]⟩
  · rintro r ⟨s, hs, rfl⟩
    rw [mo464110_trace]
    apply hle
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, ?_, rfl⟩)
    rw [Finset.mem_toList, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hs⟩
