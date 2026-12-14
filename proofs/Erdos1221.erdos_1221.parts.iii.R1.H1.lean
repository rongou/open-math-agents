import OMAReductions.R_Erdos1221_erdos_1221_parts_iii_R1

-- Credit: @Oceanswave
/-! Fractional-part `[0, 1)` normalization, finite `ciSup`/`ciInf` ratio transfer,
and `ENNReal` `limsup`/`iInf` lower bound for `Erdos1221.erdos_1221.parts.iii.R1.H1`. -/

open Filter
open scoped ENNReal

private lemma rSpan_fract_eq (a : ℕ → ℝ) (n r i : ℕ) :
    Erdos1221.rSpan (fun k => Int.fract (a k)) n r i = Erdos1221.rSpan a n r i := by
  have hpts : Erdos1221.pts (fun k => Int.fract (a k)) n = Erdos1221.pts a n := by
    funext j
    simp [Erdos1221.pts, Int.fract_fract]
  unfold Erdos1221.rSpan Erdos1221.unrolled Erdos1221.sortedPoint
  rw [hpts]

theorem OMA.solution : OMA.R_Erdos1221_erdos_1221_parts_iii_R1.H1 := by
  intro h2 K
  let M : ℕ := ⌈max K 0⌉₊
  have hKM : K ≤ (M : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
  obtain ⟨R, hR1, hR⟩ := h2 M
  rw [eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hR1.trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlt : ENNReal.ofReal (1 + K / (r : ℝ)) <
      ENNReal.ofReal (((r + M + 1 : ℕ) : ℝ) / (r : ℝ)) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hsplit : ((r + M + 1 : ℕ) : ℝ) / (r : ℝ) = 1 + ((M : ℝ) + 1) / (r : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hsplit]
    have hdiv : K / (r : ℝ) < ((M : ℝ) + 1) / (r : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hr_pos
    linarith
  refine lt_of_lt_of_le hlt ?_
  unfold Erdos1221.mu
  refine le_iInf fun a => le_iInf fun hainj => ?_
  let b : ℕ → ℝ := fun k => Int.fract (a k)
  have hb_range : ∀ k, 0 ≤ b k ∧ b k < 1 := fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine Filter.le_limsup_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hn1, i, j, hi_pos, hratio⟩ := hR r hr b hb_range hainj N
  refine ⟨n, hnN, ?_⟩
  rw [rSpan_fract_eq a n r i] at hi_pos hratio
  rw [rSpan_fract_eq a n r j] at hratio
  have hle_max : Erdos1221.rSpan a n r i ≤ Erdos1221.maxSpan a n r := by
    unfold Erdos1221.maxSpan
    exact le_ciSup (f := fun t : Fin n => Erdos1221.rSpan a n r t)
      (Set.Finite.bddAbove (Set.finite_range _)) i
  have hge_min : Erdos1221.minSpan a n r ≤ Erdos1221.rSpan a n r j := by
    unfold Erdos1221.minSpan
    exact ciInf_le (f := fun t : Fin n => Erdos1221.rSpan a n r t)
      (Set.Finite.bddBelow (Set.finite_range _)) j
  have hmax_pos : 0 < Erdos1221.maxSpan a n r := lt_of_lt_of_le hi_pos hle_max
  by_cases hmin_pos : 0 < Erdos1221.minSpan a n r
  · have hreal_div : ((r + M + 1 : ℕ) : ℝ) / (r : ℝ) ≤
        Erdos1221.maxSpan a n r / Erdos1221.minSpan a n r := by
      rw [div_le_div_iff₀ hr_pos hmin_pos]
      linarith [mul_le_mul_of_nonneg_left hge_min (by positivity :
          (0 : ℝ) ≤ ((r + M + 1 : ℕ) : ℝ)),
        mul_le_mul_of_nonneg_left hle_max hr_pos.le]
    rw [← ENNReal.ofReal_div_of_pos hmin_pos]
    exact ENNReal.ofReal_le_ofReal hreal_div
  · push Not at hmin_pos
    have hne : ENNReal.ofReal (Erdos1221.maxSpan a n r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hmax_pos).ne'
    rw [ENNReal.ofReal_eq_zero.mpr hmin_pos, ENNReal.div_zero hne]
    exact le_top

