import OMAStatements.S_arxiv_2107_09775

open OMA.S_arxiv_2107_09775

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09775.main := by
  intro E _ A S hS lam hlam flare x hx
  let u (i : ℕ) : ℝ := ‖A^[i] x‖
  have hlam0 : 0 ≤ lam := (zero_lt_one.trans hlam).le
  have hu (i : ℕ) : 0 ≤ u i := norm_nonneg _
  have hclosed (i : ℕ) : A^[i] x ∈ S := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hS ih
  have hflare (i : ℕ) : lam * u (i + 1) ≤ max (u (i + 2)) (u i) := by
    simpa only [u, Function.iterate_succ_apply'] using flare (A^[i] x) (hclosed i)
  have hweak (i : ℕ) : u i ≤ lam * u i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam.le (hu i)
  have pick (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ≤ b)
      (hf : lam * b ≤ max c a) : lam * b ≤ c := by
    rcases lt_or_eq_of_le hb with hb | hb
    · have hlt : b < lam * b := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hlam hb
      exact (le_max_iff.mp hf).resolve_right (not_le_of_gt (hab.trans_lt hlt))
    · simpa only [← hb, mul_zero] using hc
  have decayStep (i : ℕ) (h : lam * u (i + 2) ≤ u (i + 1)) :
      lam * u (i + 1) ≤ u i :=
    pick _ _ _ (hu _) (hu _) ((hweak _).trans h) (by rw [max_comm]; exact hflare i)
  have growStep (i : ℕ) (h : lam * u i ≤ u (i + 1)) :
      lam * u (i + 1) ≤ u (i + 2) :=
    pick _ _ _ (hu _) (hu _) ((hweak _).trans h) (hflare i)
  have decay : ∀ j : ℕ, lam * u (j + 1) ≤ u j → lam ^ (j + 1) * u (j + 1) ≤ u 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (pow_nonneg hlam0 _)).trans (ih (decayStep j h))
  have grow : ∀ j i : ℕ, lam * u i ≤ u (i + 1) →
      lam ^ (j + 1) * u i ≤ u (i + (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro i h
      simpa using h
    | succ j ih =>
      intro i h
      rw [pow_succ, mul_assoc]
      calc
        lam ^ (j + 1) * (lam * u i) ≤ lam ^ (j + 1) * u (i + 1) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hlam0 _)
        _ ≤ u ((i + 1) + (j + 1)) := ih (i + 1) (growStep i h)
        _ = u (i + (j.succ + 1)) := by
          congr 1
          omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact decay j
  · intro j hj
    cases j with
    | zero => omega
    | succ j => simpa [u] using grow j 0
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      change lam ^ (n + 1) * u (n + 1) ≤ max (u (2 * (n + 1))) (u 0)
      rcases le_max_iff.mp (hflare n) with h | h
      · have hg := grow n (n + 1) h
        rw [show (n + 1) + (n + 1) = 2 * (n + 1) by omega] at hg
        exact hg.trans (le_max_left _ _)
      · exact (decay n h).trans (le_max_right _ _)
