import OMAStatements.S_oeis_a088199

open OMA.S_oeis_a088199

theorem OMA.solution : type_of% @OMA.S_oeis_a088199.main := by
  intro q p hq hp _ _ _ h
  classical
  unfold largestNonresidue at h
  have H := (Finset.sup_lt_iff hq.pos).1 (h.trans_lt ((Finset.sup_lt_iff hq.pos).2 (by simp +contextual)))
  have hp2 : p ≠ 2 := by omega
  have := hp.mod_two_eq_one_iff_ne_two.2 hp2
  have := hq.mod_two_eq_one_iff_ne_two.2 (by omega)
  have s : ∀ k : ℕ, 0 < k → k ≤ 2 → IsSquare (-k : ZMod p) := fun k _ _ => by
    by_contra hn
    exact absurd (H (p - k) (by simp [Nat.cast_sub (show k ≤ p by omega), hn] <;> omega)) (by simp; omega)
  haveI := Fact.mk hp
  have := ZMod.exists_sq_eq_neg_one_iff.mp (by simpa using s 1 one_pos one_le_two)
  have := (ZMod.exists_sq_eq_neg_two_iff hp2).mp (by simpa using s 2 two_pos le_rfl)
  omega
