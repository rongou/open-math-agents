import OMAStatements.S_arxiv_2403_17906

open OMA.S_arxiv_2403_17906

namespace OMA.P_arxiv_2403_17906

theorem key (A : Matrix (Fin 2) (Fin 2) ℂ) (u v w μ : ℂ) (h : v - u ≠ 0) :
    spectral A u v w μ =
      (v - u) ^ 2 * spectral A 0 1 (w / (v - u)) ((μ - Complex.I * u) / (v - u)) := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  unfold spectral
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.diagonal_apply_ne, ne_eq,
    Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, not_false_eq_true, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue,
    OfNat.ofNat_ne_one, one_ne_zero, zero_ne_one]
  field_simp
  ring

end OMA.P_arxiv_2403_17906

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17906.main := by
  intro A u v huv
  have hd : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  let φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p => (p.1 / (v - u), (p.2 - Complex.I * u) / (v - u))
      invFun := fun q => (q.1 * (v - u), q.2 * (v - u) + Complex.I * u)
      left_inv := by
        intro p
        show (p.1 / (v - u) * (v - u), (p.2 - Complex.I * u) / (v - u) * (v - u) + Complex.I * u) = p
        rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd, sub_add_cancel]
      right_inv := by
        intro q
        show ((q.1 * (v - u)) / (v - u), (q.2 * (v - u) + Complex.I * u - Complex.I * u) / (v - u)) = q
        rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ hd]
      linear := LinearEquiv.smulOfNeZero ℂ (ℂ × ℂ) (v - u)⁻¹ (inv_ne_zero hd)
      map_vadd' := by
        intro p w
        show ((w.1 + p.1) / (v - u), (w.2 + p.2 - Complex.I * u) / (v - u)) =
          ((v - u)⁻¹ • w) + (p.1 / (v - u), (p.2 - Complex.I * u) / (v - u))
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring }
  refine ⟨φ, fun p => rfl, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := hp
    refine ⟨div_ne_zero h1 hd, ?_⟩
    rw [OMA.P_arxiv_2403_17906.key A u v p.1 p.2 hd] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hd)
  · exact φ.injective.injOn
  · intro q hq
    obtain ⟨h1, h2⟩ := hq
    refine ⟨(q.1 * (v - u), q.2 * (v - u) + Complex.I * u), ⟨mul_ne_zero h1 hd, ?_⟩, ?_⟩
    · rw [OMA.P_arxiv_2403_17906.key A u v _ _ hd]
      simp only [add_sub_cancel_right, mul_div_cancel_right₀ _ hd]
      rw [h2, mul_zero]
    · show ((q.1 * (v - u)) / (v - u), (q.2 * (v - u) + Complex.I * u - Complex.I * u) / (v - u)) = q
      simp only [add_sub_cancel_right, mul_div_cancel_right₀ _ hd]
