import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R2
-- Credit: @alecsadl3r-eng
-- Pure affine incidence: the polynomial F plays no role.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro F p q v1 v2 w _ _ hpq _ _ _ hwv1 hwv2 hw hw1 hw2
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst h
    apply hw
    have c1 : Collinear ℝ ({w, p, v1} : Set _) :=
      collinear_insert_of_mem_affineSpan_pair hw1
    have c2 : Collinear ℝ ({w, q, v1} : Set _) :=
      collinear_insert_of_mem_affineSpan_pair hw2
    have hp : p ∈ line[ℝ, w, v1] :=
      c1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hwv1
    have hq : q ∈ line[ℝ, w, v1] :=
      c2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hwv1
    have c3 : Collinear ℝ ({p, q, w, v1} : Set _) :=
      collinear_insert_insert_of_mem_affineSpan_pair hp hq
    have := c3.mem_affineSpan_of_mem_of_ne (p₁ := p) (p₂ := q) (p₃ := w)
      (by simp) (by simp) (by simp) hpq
    exact this
  · intro h
    apply hw
    have hle : line[ℝ, p, v1] ≤ line[ℝ, p, q] :=
      affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q) h
    exact hle hw1
  · intro h
    apply hw
    have hle : line[ℝ, q, v2] ≤ line[ℝ, p, q] :=
      affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ p q) h
    exact hle hw2
