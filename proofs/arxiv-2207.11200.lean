import OMAStatements.S_arxiv_2207_11200

open OMA.S_arxiv_2207_11200

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11200.main := by
  intro R _ _ a
  have hp1 : ∀ m r : ℕ, Recurs a m r → (hankel a m r).det = 0 := fun m r ⟨c, hc⟩ => by
    let v : Fin (r + 1) → R := fun j => if h : j.val < r then c ⟨j.val, h⟩ else -1
    have hv0 : (hankel a m r).mulVec v = 0 := funext fun i => by
      dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; rw [Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin r, hankel a m r i j.castSucc * v j.castSucc = c j * a (m + i.val + j.val) := fun j => by
        dsimp only [hankel, v, Fin.val_castSucc]; rw [dif_pos j.isLt, mul_comm]
      have hlast : hankel a m r i (Fin.last r) * v (Fin.last r) = -a (m + i.val + r) := by
        dsimp only [hankel, v, Fin.val_last]; rw [dif_neg (lt_irrefl r), mul_neg_one]
      rw [Finset.sum_congr rfl (fun j _ => hcast j), hlast, hc (m + i.val) (Nat.le_add_right m i.val), add_neg_cancel]
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv0 (i := Fin.last r) (by
      rw [show v (Fin.last r) = -1 from dif_neg (lt_irrefl r)]; simp)
  refine ⟨hp1, fun hdet ⟨r, c, hc⟩ => ?_⟩
  rcases r with _ | _ | r
  · exact hdet 2 le_rfl (hp1 2 2 ⟨fun _ => 0, fun t ht => by simpa using hc (t + 2) (by omega)⟩)
  · refine hdet 2 le_rfl (hp1 2 2 ⟨![0, c 0], fun t ht => ?_⟩)
    rw [Fin.sum_univ_two]; have h1 := hc (t + 1) (by omega); rw [Fin.sum_univ_one] at h1
    rw [show t + 2 = t + 1 + 1 from rfl, h1]; simp
  · exact hdet (r + 2) (by omega) (hp1 2 (r + 2) ⟨c, hc⟩)
