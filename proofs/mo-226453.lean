import OMAStatements.S_mo_226453

open MeasureTheory OMA.S_mo_226453 Finset
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_226453.main := by
  intro ν _ w h
  let f (k) (x) := (x.val : ℂ) ^ k * w x
  have hf (k) : Integrable (f k) ν := h.mono
    (((Complex.continuous_ofReal.comp continuous_subtype_val).pow k).aestronglyMeasurable.mul h.1)
    (ae_of_all _ fun x => by
      dsimp [f]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.2 x.2)))
  have hk (n) (x y : I) : kernel n x y = ∑ k ∈ range n, ((x.val : ℂ) * y.val) ^ k := by
    dsimp only [kernel]; split_ifs with e
    · simp [e]
    · exact (geom_sum_eq e n).symm
  have he (n) : (∫ x, (∫ y, kernel n x y * w x * conj (w y) ∂ν) ∂ν).re = ∑ k ∈ range n, ‖moment ν w k‖ ^ 2 := by
    have hin (x) : (∫ y, kernel n x y * w x * conj (w y) ∂ν) = ∑ k ∈ range n, f k x * conj (moment ν w k) := by
      simp_rw [hk, sum_mul, show ∀ k y, ((x.val : ℂ) * y.val) ^ k * w x * conj (w y) = f k x * conj (f k y) by
        intro k y; simp [f, mul_pow, mul_comm, mul_assoc]]
      rw [integral_finsetSum _ (f := fun k y => f k x * conj (f k y)) fun k _ => (Complex.conjCLE.integrable_comp_iff.2 (hf k)).const_mul _]
      simp only [integral_const_mul, integral_conj, moment, f]
    simp_rw [hin]
    rw [integral_finsetSum _ fun k _ => (hf k).mul_const _]
    simp [integral_mul_const, f, moment, Complex.mul_conj, Complex.sq_norm, Complex.re_sum]
  simp_rw [he]
  exact ⟨fun hs => ⟨_, fun n => hs.sum_le_tsum _ fun _ _ => sq_nonneg _⟩,
    fun ⟨B, hB⟩ => summable_of_sum_le (fun _ => sq_nonneg _) fun s =>
      let ⟨n, hn⟩ := s.exists_nat_subset_range
      (sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => sq_nonneg _).trans (hB n)⟩

