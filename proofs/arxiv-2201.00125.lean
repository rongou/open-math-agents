import OMAStatements.S_arxiv_2201_00125

open OMA.S_arxiv_2201_00125

-- On a line every nonzero vector attains every functional's norm.
lemma scalar_norm (f : ℝ →L[ℝ] ℝ) (v : ℝ) : ‖f v‖ = ‖f‖ * ‖v‖ := by
  have h (x : ℝ) : f x = x * f 1 := by
    simpa using f.map_smul x 1
  have he : ‖f‖ = ‖f 1‖ := by
    apply le_antisymm
    · apply f.opNorm_le_bound (norm_nonneg _)
      intro x
      rw [h, norm_mul, mul_comm]
    · simpa using f.le_opNorm 1
  rw [h v, norm_mul, he, mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_00125.main) := by
  intro h
  have bal (v : Fin 1 → ℝ) : balanced 1 v 1 := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  obtain ⟨f,v,c₀,-,-,hv⟩ := (h ℝ ℝ 1 1 (by simp) (by decide) (by decide) (fun _ => 1) (fun _ => 1) (fun _ => 1/2)
    (by norm_num)).mpr ⟨1,1,1,one_pos,one_pos,one_pos,bal _,bal _,bal _⟩
  obtain ⟨hf,hv',he⟩ := hv 0
  rw [scalar_norm, hf, hv'] at he
  norm_num at he
