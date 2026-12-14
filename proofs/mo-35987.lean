import OMAStatements.S_mo_35987

/-!
Pick t in (lo, hi) outside T = {1, -1} ∪ (first coordinates of S). The product w of
(p.1 - c) * (p.2 - c) over c in T vanishes on S and on the four lines and not at (t, t), so
F p = (dist p (t, t) / (dist p (t, t) + |w p|), p.1 - p.2) works; aesop does the bookkeeping.
-/

theorem OMA.solution : type_of% @OMA.S_mo_35987.main := by
  intro S _ _ _ h _
  set T := insert 1 (insert (-1) (S.image Prod.fst))
  obtain ⟨t, ht, htS⟩ := (Set.Ioo_infinite h).exists_notMem_finset T
  set w := fun p : ℝ × ℝ => ∏ c ∈ T, (p.1 - c) * (p.2 - c)
  have hd : ∀ p, dist p (t, t) + |w p| ≠ 0 := fun p => by aesop (add simp [w, add_eq_zero_iff_of_nonneg, Finset.prod_eq_zero_iff, sub_eq_zero])
  refine ⟨fun p => (dist p (t, t) / (dist p (t, t) + |w p|), p.1 - p.2), t, by fun_prop (disch := exact hd), ht.1, ht.2, fun p hp => ?_, fun p => ?_⟩
  · have : w p = 0 := by clear hd; aesop (add simp [w, T, Finset.prod_eq_zero_iff, sub_eq_zero])
    have := hd p
    simp_all
  · simp +contextual [div_eq_zero_iff, hd p]
