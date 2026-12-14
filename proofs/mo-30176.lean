import OMAStatements.S_mo_30176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := by
  intro h
  letI : LieRing ℚ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  obtain ⟨U, _, _, _, i, -, hU⟩ := h ℚ (LinearMap.mul ℚ ℚ) (fun x y => by simp [mul_comm])
    (fun x hx => by simpa using hx 1) (fun x y z => by simp [Ring.lie_def, mul_comm])
  obtain ⟨P, hPm, hP⟩ := IsIntegral.of_finite ℚ (i 1)
  have hP0 : P ≠ 0 := hPm.ne_zero
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  obtain ⟨g, hg, -⟩ := hU ℚ (r • LinearMap.id) (fun x y => by simp [Ring.lie_def, mul_comm])
  apply hr
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
  have h1 : g (i 1) = r := by simpa using hg 1
  have h2 := congrArg g hP
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply, h1, map_zero] at h2
  simpa [Polynomial.coe_aeval_eq_eval] using h2
