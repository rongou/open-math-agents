import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H2_R2

/-! A maximal endpoint of shifted divisibility divides the seed. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H2_R2.H1 := by
  classical
  intro S u v hprime balance p hp q hq hpq
  have ascend (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (h : x ∣ 1 + y) : x < y := by
    obtain ⟨hxprime, hx3⟩ := hprime x hx
    obtain ⟨hyprime, hy3⟩ := hprime y hy
    obtain ⟨i, hi⟩ := hxprime.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := hyprime.odd_of_ne_two (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + y) h
    have hne : x ≠ y := by
      rintro rfl
      have hone : x ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl x)).mpr h
      have := Nat.le_of_dvd Nat.zero_lt_one hone
      omega
    omega
  let ends := S.filter fun t => ∃ r ∈ S, p ≤ r ∧ r ∣ 1 + t
  have hqend : q ∈ ends := Finset.mem_filter.mpr ⟨hq, p, hp, le_rfl, hpq⟩
  let t := ends.max' ⟨q, hqend⟩
  have htend : t ∈ ends := Finset.max'_mem _ _
  obtain ⟨ht, r, hr, hpr, hrt⟩ := Finset.mem_filter.mp htend
  refine ⟨r, hr, t, ht, hpr, hrt, ?_⟩
  have hd : t ∣ u * ∏ z ∈ S, (1 + z) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun z => z) ht) _
  rcases (hprime t ht).1.dvd_mul.mp hd with htu | hprod
  · exact htu
  · obtain ⟨z, hz, htz⟩ := ((hprime t ht).1.prime.dvd_finsetProd_iff _).mp hprod
    have hzend : z ∈ ends := Finset.mem_filter.mpr
      ⟨hz, t, ht, hpr.trans (ascend r t hr ht hrt).le, htz⟩
    exact False.elim ((ascend t z ht hz htz).not_ge (Finset.le_max' ends z hzend))
