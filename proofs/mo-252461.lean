import OMAStatements.S_mo_252461
open OMA.S_mo_252461
open Set

private lemma mo252461_continuous :
    ContinuousOn squarePower (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  -- Successive changes of slope are multiples of positive parts of linear functions.
  let f : ℝ × ℝ → ℝ × ℝ := fun p =>
    let a := max (2 * p.2 - p.1) 0
    let b := max (p.2 - p.1) 0
    let c := max (p.2 - 2 * p.1) 0
    (p.1 - 2 * a + 3 * b + 2 * c, 4 * p.2 - p.1 - 2 * a - 3 * b + 2 * c)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  refine hf.continuousOn.congr ?_
  rintro ⟨x, y⟩ ⟨⟨hx, _⟩, ⟨hy, _⟩⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [squarePower, f]
  by_cases h : y ≤ x
  · have hb : y - x ≤ 0 := by linarith
    have hc : y - 2 * x ≤ 0 := by linarith
    rw [if_pos h, max_eq_right hb, max_eq_right hc]
    by_cases h' : 2 * y ≤ x
    · have ha : 2 * y - x ≤ 0 := by linarith
      rw [if_pos h', max_eq_right ha]
      apply Prod.ext <;> (first | rfl | (dsimp; ring))
    · have ha : 0 ≤ 2 * y - x := by linarith
      rw [if_neg h', max_eq_left ha]
      apply Prod.ext <;> (first | rfl | (dsimp; ring))
  · have ha : 0 ≤ 2 * y - x := by linarith
    have hb : 0 ≤ y - x := by linarith
    rw [if_neg h, max_eq_left ha, max_eq_left hb]
    by_cases h' : y ≤ 2 * x
    · have hc : y - 2 * x ≤ 0 := by linarith
      rw [if_pos h', max_eq_right hc]
      apply Prod.ext <;> (first | rfl | (dsimp; ring))
    · have hc : 0 ≤ y - 2 * x := by linarith
      rw [if_neg h', max_eq_left hc]
      apply Prod.ext <;> (first | rfl | (dsimp; ring))

private lemma mo252461_image :
    squarePower '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) =
      Icc (-1 : ℝ) 1 ×ˢ Icc (-1) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    change (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) at hp
    rcases hp with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    simp only [squarePower]
    split_ifs with h h'
    all_goals
      simp only [mem_prod, mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨u, v⟩ hp
    change (-1 ≤ u ∧ u ≤ 1) ∧ (-1 ≤ v ∧ v ≤ 1) at hp
    rcases hp with ⟨⟨hu₀, hu₁⟩, ⟨hv₀, hv₁⟩⟩
    by_cases h : -u ≤ v
    · by_cases h' : v ≤ u
      · have hyx : (v + u) / 4 ≤ u := by linarith
        have h₂ : 2 * ((v + u) / 4) ≤ u := by linarith
        refine ⟨(u, (v + u) / 4), ?_, ?_⟩
        · exact ⟨⟨by linarith, hu₁⟩, ⟨by linarith, by linarith⟩⟩
        · simp only [squarePower, if_pos hyx, if_pos h₂]
          apply Prod.ext <;> (first | rfl | (dsimp; ring))
      · have hyx : (3 * v - u) / 4 ≤ v := by linarith
        have h₂ : ¬ 2 * ((3 * v - u) / 4) ≤ v := by linarith
        refine ⟨(v, (3 * v - u) / 4), ?_, ?_⟩
        · exact ⟨⟨by linarith, hv₁⟩, ⟨by linarith, by linarith⟩⟩
        · simp only [squarePower, if_pos hyx, if_neg h₂]
          apply Prod.ext <;> (first | rfl | (dsimp; ring))
    · by_cases h' : u ≤ v
      · have hyx : ¬ -u ≤ (v - 3 * u) / 4 := by linarith
        have h₂ : -u ≤ 2 * ((v - 3 * u) / 4) := by linarith
        refine ⟨((v - 3 * u) / 4, -u), ?_, ?_⟩
        · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · simp only [squarePower, if_neg hyx, if_pos h₂]
          apply Prod.ext <;> (first | rfl | (dsimp; ring))
      · have hyx : ¬ -v ≤ (-v - u) / 4 := by linarith
        have h₂ : ¬ -v ≤ 2 * ((-v - u) / 4) := by linarith
        refine ⟨((-v - u) / 4, -v), ?_, ?_⟩
        · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · simp only [squarePower, if_neg hyx, if_neg h₂]
          apply Prod.ext <;> (first | rfl | (dsimp; ring))

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  refine ⟨mo252461_continuous, mo252461_image, ?_, ?_⟩
  · norm_num [squarePower]
  · intro t ht
    have ht₀ : 0 ≤ t := ht.1
    by_cases h : t ≤ 0
    · have hzero : t = 0 := le_antisymm h ht₀
      subst t
      rfl
    · simp [squarePower, ht₀, h]
