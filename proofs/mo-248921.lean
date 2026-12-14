import OMAStatements.S_mo_248921

open OMA.S_mo_248921
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ ha _ hopt
  dsimp only
  obtain ⟨hsum, hmin⟩ := hopt
  have hzero : l1 u + t * l2 v ≤ l1 a := by
    simpa [l2] using hmin 0
  have htriangle : l1 a ≤ l1 u + l1 v := by
    calc
      l1 a = l1 (u + v) := by rw [hsum]
      _ ≤ l1 u + l1 v := by
        simp only [l1, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)
  have hnorm : l1 v ≤ Real.sqrt (n : ℝ) * l2 v := by
    simpa [l1, l2] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ))
        (fun i => |v i|)
  have hlo : 0 ≤ l1 a - (l1 u + t * l2 v) := sub_nonneg.mpr hzero
  have hhi : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt (n : ℝ) - t) * l2 v := by
    rw [sub_mul]
    linarith only [htriangle, hnorm]
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · intro δ hδ hδa
    have habs (i : Fin n) : |a i - δ| = |a i| - δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hδa i)), abs_of_pos (ha i)]
    have hsave : l1 (a - fun _ => δ) = l1 a - (n : ℝ) * δ := by
      simp [l1, habs, Finset.sum_sub_distrib, nsmul_eq_mul]
    have hconst : l2 (fun _ : Fin n => δ) = Real.sqrt (n : ℝ) * δ := by
      simp [l2, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    have htest := hmin (fun _ => δ)
    rw [hsave, hconst] at htest
    calc
      (Real.sqrt (n : ℝ) - t) * (Real.sqrt (n : ℝ) * δ) =
          (n : ℝ) * δ - t * (Real.sqrt (n : ℝ) * δ) := by
            rw [sub_mul, ← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ _ := by linarith only [htest]
  · intro ht
    have hy : l2 v = 0 := by
      by_contra hy
      have hypos : 0 < l2 v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)
      exact (not_lt_of_ge (hlo.trans hhi)) (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hypos)
    refine ⟨?_, hy⟩
    simp only [hy, mul_zero, add_zero] at hzero hhi
    exact le_antisymm hzero (sub_nonpos.mp hhi)
