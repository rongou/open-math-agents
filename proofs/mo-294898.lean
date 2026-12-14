import OMAStatements.S_mo_294898

open Configuration OMA.S_mo_294898

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1) ^ 2 =
      (ProjectivePlane.order P L : ℝ) + 1 := Real.sq_sqrt hpos.le
  have hnorm (l : L) : ∑ p : P, vec P L l p ^ 2 = 1 := by
    have hcard : (Finset.univ.filter (· ∈ l)).card = ProjectivePlane.order P L + 1 := by
      rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    calc
      ∑ p : P, vec P L l p ^ 2
          = ∑ p : P, if p ∈ l then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p ∈ l <;> simp [vec, hp, div_pow, hsq]
      _ = ((Finset.univ.filter (· ∈ l)).card : ℝ) *
            (1 / ((ProjectivePlane.order P L : ℝ) + 1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by rw [hcard]; push_cast; exact mul_one_div_cancel hpos.ne'
  have hdot (l l' : L) (hne : l ≠ l') :
      ∑ p : P, vec P L l p * vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    obtain ⟨q, ⟨hql, hql'⟩, huniq⟩ := HasPoints.existsUnique_point P L l l' hne
    rw [Finset.sum_eq_single q]
    · simp [vec, hql, hql', ← sq, div_pow, hsq]
    · intro p _ hpq
      by_cases hpl : p ∈ l
      · have hpl' : p ∉ l' := fun h => hpq (huniq p ⟨hpl, h⟩)
        simp [vec, hpl, hpl']
      · simp [vec, hpl]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hinj : Function.Injective (vec P L) := by
    intro l l' hll'
    by_contra hne
    have h1 : (1 : ℝ) = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
      have := hdot l l' hne
      simp only [← hll', ← sq, hnorm l] at this
      exact this
    have ho : (1 : ℝ) < (ProjectivePlane.order P L : ℝ) := by
      exact_mod_cast ProjectivePlane.one_lt_order P L
    rw [eq_div_iff hpos.ne'] at h1
    linarith
  exact ⟨ProjectivePlane.card_points P L,
    (ProjectivePlane.card_points_eq_card_lines P L).symm.trans (ProjectivePlane.card_points P L),
    hinj, hnorm, hdot⟩
