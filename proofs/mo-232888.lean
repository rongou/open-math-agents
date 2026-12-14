import OMAStatements.S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have h1 : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := fun ε =>
    (hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)).deriv
  simp_rw [h1]
  have h2 : HasDerivAt (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x)) _ 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const (v x)).const_add (u x)).mul
      (((hasDerivAt_id' (0:ℝ)).mul_const (deriv v x)).const_add (deriv u x))
  rw [h2.deriv]
  ring
