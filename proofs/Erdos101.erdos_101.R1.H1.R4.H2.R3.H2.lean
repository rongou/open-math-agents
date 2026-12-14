import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3

/-! Count singular samples by replacing the rows of the identity one at a time. -/

open scoped Classical

private lemma row_functional {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) (h : M.det ≠ 0) :
    ∃ a : I → ℝ, a ≠ 0 ∧ ∀ u, (M.updateRow i u).det = ∑ j, a j * u j := by
  let a := M.transpose.adjugate i
  have f (u : I → ℝ) : (M.updateRow i u).det = ∑ j, a j * u j := by
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  refine ⟨a, ?_, f⟩
  intro hz
  have := f (M i)
  simp [hz, Matrix.updateRow_eq_self, h] at this

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3.H2 := by
  classical
  intro I X _ _ _ W hw v δ hδ hsing
  let : Nonempty W := hw.to_subtype
  let q := δ / (Fintype.card I : ℝ)
  have hq : 0 < q := div_pos hδ (by exact_mod_cast Fintype.card_pos)
  by_contra! hn
  let mat (s : Finset I) (t : I → W) : Matrix I I ℝ :=
    fun j => if j ∈ s then v (t j) else (1 : Matrix I I ℝ) j
  let bad (M : Matrix I I ℝ) : ℝ := if M.det = 0 then 1 else 0
  let total (s : Finset I) := ∑ t : I → W, bad (mat s t)
  let T : ℝ := Fintype.card (I → W)
  have step (s : Finset I) (i : I) (hi : i ∉ s) :
      total (insert i s) - total s < q * T := by
    let e := Equiv.funSplitAt i W
    let D (t : I → W) := bad (mat (insert i s) t) - bad (mat s t)
    have fiber (r : {j : I // j ≠ i} → W) :
        ∑ x : W, D (e.symm (x,r)) < q * W.card := by
      let M := mat s (e.symm (⟨hw.choose, hw.choose_spec⟩, r))
      have old (x : W) : mat s (e.symm (x,r)) = M := by
        ext j k
        by_cases hj : j = i
        · subst j
          simp [mat, M, hi]
        · simp [M, mat, e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
      have new (x : W) : mat (insert i s) (e.symm (x,r)) = M.updateRow i (v x) := by
        rw [← old x]
        ext j k
        by_cases hj : j = i
        · subst j
          simp [Matrix.updateRow, Function.update, mat, e, Equiv.funSplitAt, Equiv.piSplitAt]
        · simp [mat, Matrix.updateRow, Function.update, hj]
      simp only [D, old, new]
      by_cases hm : M.det = 0
      · have hz : ∑ x : W, (bad (M.updateRow i (v x)) - bad M) ≤ 0 := by
          apply Finset.sum_nonpos
          intro x _
          simp [bad, hm]
          split <;> norm_num
        exact hz.trans_lt (mul_pos hq (by exact_mod_cast hw.card_pos))
      · obtain ⟨a, ha, hf⟩ := row_functional M i hm
        simp only [bad, hm, if_false, sub_zero, hf]
        rw [← Finset.attach_eq_univ]
        rw [Finset.sum_attach W (fun x => if ∑ j, a j * v x j = 0 then (1 : ℝ) else 0)]
        simpa [q] using hn a ha
    have hc := Fintype.card_congr e
    have ht : T = (Fintype.card ({j : I // j ≠ i} → W) : ℝ) * W.card := by
      dsimp only [T]
      rw [hc, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_comm]
    change (∑ t, bad (mat (insert i s) t)) - (∑ t, bad (mat s t)) < _
    rw [← Finset.sum_sub_distrib]
    change (∑ t, D t) < _
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, ht]
    have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty (fun r _ => fiber r)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h.trans_eq (by ring)
  have bound (s : Finset I) : total s ≤ s.card * (q*T) := by
    induction s using Finset.induction_on with
    | empty => simp [total, mat, bad, show (fun j => (1 : Matrix I I ℝ) j) = (1 : Matrix I I ℝ) from rfl]
    | insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [step s i hi]
  obtain ⟨i⟩ := ‹Nonempty I›
  let s := Finset.univ.erase i
  have hs : i ∉ s := Finset.notMem_erase _ _
  have hu : insert i s = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have hlt := step s i hs
  have hb := bound s
  have hc : (Fintype.card I : ℝ) = s.card + 1 := by
    exact_mod_cast (show Fintype.card I = s.card + 1 by
      rw [← Finset.card_insert_of_notMem hs, hu, Finset.card_univ])
  rw [hu] at hlt
  have hfinal : total Finset.univ < δ * T := by
    have hq' : (Fintype.card I : ℝ) * q = δ := by
      dsimp [q]
      field_simp
    rw [← hq', hc]
    nlinarith [show ((s.card : ℝ) + 1) * q * T = s.card * (q*T) + q*T by ring]
  have ht : T = (W.card : ℝ) ^ Fintype.card I := by simp [T]
  rw [ht] at hfinal
  exact (not_lt_of_ge hsing) (by simpa [total, mat, bad] using hfinal)
