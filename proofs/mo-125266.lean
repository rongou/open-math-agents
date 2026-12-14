import OMAStatements.S_mo_125266

open OMA.S_mo_125266

theorem OMA.solution : type_of% @OMA.S_mo_125266.main := by
  intro C u v
  have hdot : ∀ (x : V) (j : Fin 2), dotProduct x (e j) = x j := by
    intro x j
    fin_cases j <;> simp [dotProduct, e, Fin.sum_univ_two]
  have hskew : ∀ (a b : V) (i j : Fin 2), C.R a b (e i) j = -(C.R a b (e j) i) := by
    intro a b i j
    have h := C.skew a b (e i) (e j)
    rwa [hdot, hdot] at h
  have hsym : ∀ w, C.R (e 1) (e 0) w = -C.R (e 0) (e 1) w := by
    intro w
    have h := C.alternate (e 0 + e 1) w
    have h2 : e 0 + e 1 = (1:ℝ) • e 0 + (1:ℝ) • e 1 := by simp
    rw [h2, C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using h
  have hR : ∀ w, C.R u v w = area u v • C.R (e 0) (e 1) w := by
    intro w
    have hu : u = u 0 • e 0 + u 1 • e 1 := by
      ext i; fin_cases i <;> simp [e]
    have hv : v = v 0 • e 0 + v 1 • e 1 := by
      ext i; fin_cases i <;> simp [e]
    conv_lhs => rw [hu, hv]
    rw [C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate, hsym, area]
    module
  have k1 : C.R u v (e 0) 1 = -(area u v * gaussian C) := by
    rw [hR, Pi.smul_apply, smul_eq_mul, hskew (e 0) (e 1) 0 1, gaussian]
    ring
  have k2 : C.R u v (e 1) 0 = area u v * gaussian C := by
    rw [hR, Pi.smul_apply, smul_eq_mul, gaussian]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp [pairingMatrix, outputMatrix, hdot]
  · ext i j
    simp only [pairingMatrix, outputMatrix, Matrix.neg_apply, hdot]
    exact hskew u v i j
  · simp only [pf, Matrix.smul_apply, pairingMatrix, hdot, smul_eq_mul, k1, k2]
    ring
  · simp only [pf, Matrix.smul_apply, outputMatrix, smul_eq_mul, k1, k2]
    ring
