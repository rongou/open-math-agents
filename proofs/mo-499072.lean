import OMAStatements.S_mo_499072

open Matrix

namespace OMA.S_mo_499072

lemma aux_AA (R : Type) [CommRing R] (c : R) :
    (!![0, c; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, c; 1, 0] = c • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma aux_sq (R : Type) [CommRing R] (c : R) (A B : Matrix (Fin 2) (Fin 2) R)
    (hA : A * A = c • 1) (hB : A * B + B * A = (2 : R) • A * B) :
    (Matrix.fromBlocks A B 0 A : Matrix Index Index R) ^ 2
      = Matrix.fromBlocks (c • 1) ((2 : R) • A * B) 0 (c • 1) := by
  rw [pow_two, Matrix.fromBlocks_multiply]
  simp [hA, hB]

lemma aux_four (R : Type) [CommRing R] (c : R) (A B : Matrix (Fin 2) (Fin 2) R)
    (hA : A * A = c • 1) (hB : A * B + B * A = (2 : R) • A * B) :
    (Matrix.fromBlocks A B 0 A : Matrix Index Index R) ^ 4
      = c • Matrix.fromBlocks (c • 1) ((4 : R) • A * B) 0 (c • 1) := by
  have h4 : (Matrix.fromBlocks A B 0 A : Matrix Index Index R) ^ 4
      = ((Matrix.fromBlocks A B 0 A : Matrix Index Index R) ^ 2) ^ 2 := by
    rw [← pow_mul]
  rw [h4, aux_sq R c A B hA hB, pow_two, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  congr 1
  · simp [smul_smul]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      ← add_smul]
    congr 1
    ring
  · simp
  · simp [smul_smul]

lemma aux_dvd (R : Type) [CommRing R] (c : R) (M N : Matrix Index Index R) (h : M = c • N)
    (i j : Index) : c ∣ M i j := by
  subst h
  exact ⟨N i j, by simp⟩

end OMA.S_mo_499072

open OMA.S_mo_499072 in
theorem OMA.solution : type_of% @OMA.S_mo_499072.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · intro n F F' U h
    have : F' = (U : Matrix (Fin n) (Fin n) ℤ_[p]) * F * (U⁻¹ : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ) := by
      rw [h, mul_assoc, Units.mul_inv, mul_one]
    rw [this, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  · intro A F₀ F₁ V₁
    have hA : A * A = (p : ℤ_[p]) • 1 := aux_AA _ _
    have h00 : F₀ * F₀ = (p : ℤ_[p]) • 1 := by
      show Matrix.fromBlocks A 0 0 A * Matrix.fromBlocks A 0 0 A = _
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp [hA]
    have h11 : F₁ ^ 2 = Matrix.fromBlocks ((p : ℤ_[p]) • 1) ((2 : ℤ_[p]) • A * 1) 0
        ((p : ℤ_[p]) • 1) :=
      aux_sq _ _ A 1 hA (by simp [two_smul])
    refine ⟨⟨h00, h00, 2, fun i j => ?_⟩, ⟨?_, ?_, 4, fun i j => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · rw [pow_two, h00]
      exact ⟨aux_dvd _ _ _ 1 rfl i j, aux_dvd _ _ _ 1 rfl i j⟩
    · show Matrix.fromBlocks A 1 0 A * Matrix.fromBlocks A (-1) 0 A = _
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp [hA]
    · show Matrix.fromBlocks A (-1) 0 A * Matrix.fromBlocks A 1 0 A = _
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp [hA]
    · exact aux_dvd _ _ _ _ (aux_four _ _ A 1 hA (by simp [two_smul])) i j
    · exact aux_dvd _ _ _ _ (aux_four _ _ A (-1) hA (by simp [two_smul])) i j
    · show (Matrix.fromBlocks A 0 0 A).charpoly = (Matrix.fromBlocks A 1 0 A).charpoly
      rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁]
    · rintro ⟨U, hU⟩
      have h1 : (U : Matrix Index Index ℤ_[p]) * (F₀ * F₀) = F₁ ^ 2 * U := by
        rw [← mul_assoc, hU, mul_assoc, hU, ← mul_assoc, pow_two]
      rw [h00, h11] at h1
      have h2 : ((p : ℤ_[p]) • 1 : Matrix Index Index ℤ_[p]) = Matrix.fromBlocks ((p : ℤ_[p]) • 1) ((2 : ℤ_[p]) • A * 1) 0
        ((p : ℤ_[p]) • 1) := by
        have := congrArg (fun M => M * ((U⁻¹ : (Matrix Index Index ℤ_[p])ˣ) : Matrix Index Index ℤ_[p])) h1
        simpa [mul_assoc] using this
      have h3 := congrFun (congrFun h2 (Sum.inl 1)) (Sum.inr 0)
      simp [A] at h3
