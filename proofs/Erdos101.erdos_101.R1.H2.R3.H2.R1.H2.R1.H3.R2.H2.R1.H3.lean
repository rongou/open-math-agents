import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1

/-! Restrict the plane cubic to a univariate polynomial on the given line. -/

-- Credit: @pRizz
-- uses note #906348

open EuclideanGeometry MvPolynomial

private theorem cubicLine_substDegree (f : MvPolynomial (Fin 2) ℝ)
    (g : Fin 2 → Polynomial ℝ) (hg : ∀ i, (g i).natDegree ≤ 1) :
    (aeval g f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, aeval_monomial]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  change (Polynomial.C (f.coeff m) * m.prod fun i k => g i ^ k).natDegree ≤ _
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  exact (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      (by simpa using Nat.mul_le_mul_left (m i) (hg i))).trans (le_totalDegree hm))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H3 := by
  classical
  intro f hf x y _ p₁ p₂ p₃ p₄ hp₁ hp₂ hp₃ hp₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ z₁ z₂ z₃ z₄ q hq
  simp_rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp₁ hp₂ hp₃ hp₄ hq
  obtain ⟨a, rfl⟩ := hp₁
  obtain ⟨b, rfl⟩ := hp₂
  obtain ⟨c, rfl⟩ := hp₃
  obtain ⟨d, rfl⟩ := hp₄
  obtain ⟨t, rfl⟩ := hq
  let g (i : Fin 2) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)
  let P := aeval g f
  have degree : P.natDegree ≤ 3 := by
    refine (cubicLine_substDegree f g ?_).trans hf
    intro i
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have evaluate (s : ℝ) : P.eval s = eval (fun i => (AffineMap.lineMap x y s) i) f := by
    change Polynomial.aeval s (aeval g f) = _
    rw [MvPolynomial.comp_aeval_apply]
    change aeval _ f = aeval _ f
    apply congrArg (fun v : Fin 2 → ℝ => aeval v f)
    funext i
    simp [g, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply]
    ring
  have distinct {u v : ℝ} (h : AffineMap.lineMap x y u ≠ AffineMap.lineMap x y v) : u ≠ v :=
    fun e => h (congrArg _ e)
  have zero : P = 0 := by
    apply P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {a,b,c,d}
    · intro s hs
      rw [evaluate]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact z₁
      · exact z₂
      · exact z₃
      · exact z₄
    · simpa [distinct h₁₂, distinct h₁₃, distinct h₁₄, distinct h₂₃,
        distinct h₂₄, distinct h₃₄] using Nat.lt_succ_of_le degree
  rw [← evaluate, zero, Polynomial.eval_zero]
