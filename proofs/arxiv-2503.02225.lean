import OMAStatements.S_arxiv_2503_02225

open OMA.S_arxiv_2503_02225

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_02225.main := by
  intro r δ g N T hT hr hδ hg hN hrec
  let m := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r
  change m ≤ g ^ T / (T : ℝ) * δ 0 + N
  have hgp : 0 ≤ g := by linarith
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  by_cases hm : m ≤ N
  · have hnon : 0 ≤ g ^ T / (T : ℝ) * δ 0 :=
      mul_nonneg (div_nonneg (pow_nonneg hgp _) hTp.le) (hδ 0)
    linarith
  · have hmn : 0 ≤ m - N := by linarith
    have hstep : ∀ t : ℕ, t ≤ T →
        δ t + (t : ℝ) * (m - N) ≤ g ^ t * δ 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have ht' : t < T := by omega
        have hmle : m ≤ r t := Finset.inf'_le r (Finset.mem_range.mpr ht')
        have hbound := hrec t ht'
        have hprevious := ih (Nat.le_of_lt ht')
        have hmul := mul_le_mul_of_nonneg_left hprevious hgp
        have hterm : (t : ℝ) * (m - N) ≤ g * ((t : ℝ) * (m - N)) :=
          le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hmn) hg.le
        rw [pow_succ, Nat.cast_succ]
        nlinarith only [hmle, hbound, hmul, hterm]
    have hf := hstep T le_rfl
    have hdiv : m - N ≤ g ^ T * δ 0 / (T : ℝ) :=
      (le_div_iff₀ hTp).2 (by nlinarith only [hf, hδ T])
    have heq : g ^ T / (T : ℝ) * δ 0 = g ^ T * δ 0 / (T : ℝ) := by ring
    rw [heq]
    linarith
