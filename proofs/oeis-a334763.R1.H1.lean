import OMAReductions.R_oeis_a334763_R1

-- Credit: @longvvy

open OMA.S_oeis_a334763 OMA.R_oeis_a334763_R1

private lemma next_eq (L : List ℕ) (m : ℕ)
    (h1 : L.getD 0 0 < m)
    (h2 : ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1)
    (h3 : ∀ k ∈ Finset.Ioo (L.getD 0 0) m,
      ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = k).card ≠ 1) :
    next L = m := by
  refine le_antisymm (Nat.sInf_le ⟨h1, h2⟩) (le_csInf ⟨m, h1, h2⟩ ?_)
  intro k hk
  by_contra! hlt
  exact h3 k (Finset.mem_Ioo.mpr ⟨hk.1, hlt⟩) hk.2

private lemma terms_20 :
    terms 20 = [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  have step (L : List ℕ) (m : ℕ)
      (h1 : L.getD 0 0 < m)
      (h2 : ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1)
      (h3 : ∀ k ∈ Finset.Ioo (L.getD 0 0) m,
        ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = k).card ≠ 1) :
      next L :: L = m :: L := congrArg (· :: L) (next_eq L m h1 h2 h3)
  have t0 : terms 0 = [2, 1] := rfl
  have t1 : terms 1 = [3, 2, 1] := by rw [terms, t0]; exact step _ 3 (by decide) (by decide) (by decide)
  have t2 : terms 2 = [4, 3, 2, 1] := by rw [terms, t1]; exact step _ 4 (by decide) (by decide) (by decide)
  have t3 : terms 3 = [6, 4, 3, 2, 1] := by rw [terms, t2]; exact step _ 6 (by decide) (by decide) (by decide)
  have t4 : terms 4 = [8, 6, 4, 3, 2, 1] := by rw [terms, t3]; exact step _ 8 (by decide) (by decide) (by decide)
  have t5 : terms 5 = [11, 8, 6, 4, 3, 2, 1] := by rw [terms, t4]; exact step _ 11 (by decide) (by decide) (by decide)
  have t6 : terms 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t5]; exact step _ 13 (by decide) (by decide) (by decide)
  have t7 : terms 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t6]; exact step _ 16 (by decide) (by decide) (by decide)
  have t8 : terms 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t7]; exact step _ 18 (by decide) (by decide) (by decide)
  have t9 : terms 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t8]; exact step _ 26 (by decide) (by decide) (by decide)
  have t10 : terms 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t9]; exact step _ 28 (by decide) (by decide) (by decide)
  have t11 : terms 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t10]; exact step _ 36 (by decide) (by decide) (by decide)
  have t12 : terms 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t11]; exact step _ 38 (by decide) (by decide) (by decide)
  have t13 : terms 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t12]; exact step _ 47 (by decide) (by decide) (by decide)
  have t14 : terms 14 = [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t13]; exact step _ 48 (by decide) (by decide) (by decide)
  have t15 : terms 15 = [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t14]; exact step _ 53 (by decide) (by decide) (by decide)
  have t16 : terms 16 = [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t15]; exact step _ 57 (by decide) (by decide) (by decide)
  have t17 : terms 17 = [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t16]; exact step _ 62 (by decide) (by decide) (by decide)
  have t18 : terms 18 = [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t17]; exact step _ 69 (by decide) (by decide) (by decide)
  have t19 : terms 19 = [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [terms, t18]; exact step _ 72 (by decide) (by decide) (by decide)
  rw [terms, t19]
  exact step _ 77 (by decide) (by decide) (by decide)

private lemma ulam_eq_list (m : ℕ) (hm1 : 1 ≤ m) (hm22 : m ≤ 22) :
    ulam m = [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38, 47, 48, 53, 57, 62, 69, 72, 77].getD (m - 1) 0 := by
  have hrev20 : (terms 20).reverse =
      [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38, 47, 48, 53, 57, 62, 69, 72, 77] := by
    rw [terms_20]; rfl
  rw [← hrev20]
  by_cases hm20 : m ≤ 20
  · have hs := rev_stable m (20 - m) (m - 1) (by omega)
    rw [show m + (20 - m) = 20 by omega] at hs
    exact hs.symm
  · have hs := rev_stable 20 (m - 20) (m - 1) (by omega)
    rw [show 20 + (m - 20) = m by omega] at hs
    exact hs

theorem OMA.solution : OMA.R_oeis_a334763_R1.H1 := by
  intro n hn1 hn20
  rw [ulam_eq_list (n + 2) (by omega) (by omega),
      ulam_eq_list n hn1 (by omega),
      ulam_eq_list (n + 1) (by omega) (by omega)]
  interval_cases n <;> decide
