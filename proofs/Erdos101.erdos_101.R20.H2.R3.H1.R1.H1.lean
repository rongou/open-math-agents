import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H1_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H1 := by
  classical
  intro T
  let S : Finset ℝ := (T ×ˢ T).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
  let x : ℝ² →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).toLinearMap +
      t • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).toLinearMap
  refine ⟨x, ?_⟩
  intro p hp q hq hpq
  have e : p 0 + t * p 1 = q 0 + t * q 1 := by simpa [x] using hpq
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at e; linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ht
    rw [Finset.mem_image]
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp
    linarith
