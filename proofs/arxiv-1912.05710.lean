import OMAStatements.S_arxiv_1912_05710

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal d
  let Dinv : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun i => (d i)⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [D, Dinv, mul_inv_cancel₀ (hd i).ne']
    · simp [D, Dinv, h]
  have hAD : D * A.transpose = A * D := by
    have := hA.eq
    simpa [D, Matrix.transpose_mul, Matrix.diagonal_transpose] using this
  have hBD : D * B.transpose = B * D := by
    have := hB.eq
    simpa [D, Matrix.transpose_mul, Matrix.diagonal_transpose] using this
  have hnorm_symm : ∀ (X : Matrix (Fin n) (Fin n) ℚ) (z : ℚ),
      D * X.transpose = X * D →
      D * (OMA.S_arxiv_1912_05710.normalized X z).transpose =
        OMA.S_arxiv_1912_05710.normalized X z * D := by
    intro X z hXD
    simp only [OMA.S_arxiv_1912_05710.normalized, OMA.S_arxiv_1912_05710.interior,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hXD]
  have hprod_eq : ∀ z : ℚ,
      OMA.S_arxiv_1912_05710.normalized A z * D * (OMA.S_arxiv_1912_05710.normalized B z).transpose -
      OMA.S_arxiv_1912_05710.normalized B z * D * (OMA.S_arxiv_1912_05710.normalized A z).transpose =
      (A * B - B * A) * D := by
    intro z
    rw [Matrix.mul_assoc, hnorm_symm B z hBD, Matrix.mul_assoc, hnorm_symm A z hAD,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← sub_mul]
    congr 1
    simp only [OMA.S_arxiv_1912_05710.normalized, OMA.S_arxiv_1912_05710.interior,
      mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      smul_sub, sub_smul]
    abel
  constructor
  · rintro ⟨hcomm, hdisj⟩
    refine ⟨?_, hdisj⟩
    have h1 := hcomm 1 one_ne_zero
    have hsub : (A * B - B * A) * D = 0 := by
      rw [← hprod_eq 1, h1, sub_self]
    have h2 : (A * B - B * A) * D * Dinv = 0 := by rw [hsub, zero_mul]
    rw [Matrix.mul_assoc, hDDinv, mul_one] at h2
    exact sub_eq_zero.mp h2
  · rintro ⟨hAB, hdisj⟩
    refine ⟨fun z _ => ?_, hdisj⟩
    have hsub := hprod_eq z
    rw [hAB, sub_self, zero_mul] at hsub
    exact sub_eq_zero.mp hsub
