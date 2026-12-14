import OMAReductions.R_mo_407625_R1

open OMA.S_mo_407625
open scoped Matrix

private lemma draft_left_quaternion_commutes (r s t u : ℝ) :
    let L : Mat4 := !![r, -s, -t, -u; s, r, -u, t; t, u, r, -s; u, -t, s, r]
    let K : Mat4 := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
    L * K = K * L := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private lemma draft_quaternion_coordinates (Γ : Subgroup SO4) (p : O4)
    (hp : ∀ a : Γ,
      let A : Mat4 := p.val * (a.val : Mat4) * p.valᵀ
      let K : Mat4 := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
      A * K = K * A) : IsConjugateIntoU2 Γ := by
  let D : Mat4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
  let K : Mat4 := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  have hD : D * Dᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  let d : O4 := ⟨D, (Matrix.mem_orthogonalGroup_iff (A := D)).2 hD⟩
  have hDK : D * K = complexStructure * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, K, complexStructure, Matrix.mul_apply, Fin.sum_univ_succ]
  have hKD : K * Dᵀ = Dᵀ * complexStructure := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, K, complexStructure, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨d * p, ?_⟩
  intro a
  let A : Mat4 := p.val * (a.val : Mat4) * p.valᵀ
  let B : Mat4 := (D * p.val) * (a.val : Mat4) * (D * p.val)ᵀ
  change B * complexStructure = complexStructure * B
  have hB : B = D * A * Dᵀ := by
    simp only [B, A, Matrix.transpose_mul, mul_assoc]
  have hA : A * K = K * A := hp a
  rw [hB]
  calc
    (D * A * Dᵀ) * complexStructure = D * (A * (Dᵀ * complexStructure)) := by
      simp only [mul_assoc]
    _ = D * (A * K) * Dᵀ := by
      rw [← hKD]
      simp only [mul_assoc]
    _ = D * (K * A) * Dᵀ := by rw [hA]
    _ = (D * K) * A * Dᵀ := by simp only [mul_assoc]
    _ = complexStructure * (D * A * Dᵀ) := by
      rw [hDK]
      simp only [mul_assoc]

theorem OMA.solution : OMA.R_mo_407625_R1.H1 := by
  intro Γ h
  obtain ⟨p, hp⟩ := h
  apply draft_quaternion_coordinates Γ p
  intro a
  obtain ⟨r, s, t, u, _, ha⟩ := hp a
  dsimp only
  rw [ha]
  exact draft_left_quaternion_commutes r s t u
