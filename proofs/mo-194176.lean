import OMAStatements.S_mo_194176
open Matrix ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  set G : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) with hG
  have hGu : IsUnit G := Units.isUnit g
  have hA : (Gᴴ * G).PosDef := PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit hGu)
  set U := hA.1.eigenvectorUnitary with hU
  have spec := hA.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at spec
  rw [← hU] at spec
  set lam := hA.1.eigenvalues with hlam
  have hpos : ∀ i, 0 < lam i := fun i => hA.eigenvalues_pos i
  have hUU : star (U : Matrix (Fin n) (Fin n) ℂ) * U = 1 := Unitary.coe_star_mul_self U
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal (RCLike.ofReal ∘ lam) with hD
  set W := G * (U : Matrix (Fin n) (Fin n) ℂ) with hW
  have hWW : Wᴴ * W = D := by
    have : Wᴴ * W = star (U : Matrix (Fin n) (Fin n) ℂ) * (Gᴴ * G) * U := by
      rw [hW, conjTranspose_mul]; simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [this, spec]
    simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  set S : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) with hS
  have hSh : Sᴴ = S := by
    rw [hS, diagonal_conjTranspose]; congr 1; ext i; simp
  have hSDS : S * D * S = 1 := by
    rw [hS, hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    simp only [Function.comp]
    have h1 := hpos i
    have h2 : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt h1.le
    have : ((Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ : ℝ) = 1 := by
      have e : ((Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ : ℝ)
          = lam i / (Real.sqrt (lam i)) ^ 2 := by ring
      rw [e, h2, div_self h1.ne']
    have := congrArg (fun x : ℝ => (x : ℂ)) this
    push_cast at this ⊢
    simpa using this
  set V := W * S with hV
  refine ⟨star V, ?_, U, U.2, fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * lam i, ?_⟩
  · rw [mem_unitaryGroup_iff, star_star, star_eq_conjTranspose, hV, conjTranspose_mul, hSh]
    calc S * Wᴴ * (W * S) = S * (Wᴴ * W) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWW, hSDS]
  · rw [star_eq_conjTranspose, hV, conjTranspose_mul, hSh]
    calc S * Wᴴ * G * (U : Matrix (Fin n) (Fin n) ℂ) = S * (Wᴴ * W) := by
          rw [hW]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, hS, hD, diagonal_mul_diagonal]; rfl
