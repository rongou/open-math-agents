import OMAStatements.S_mo_458870

-- Term-mode CliffordAlgebra.induction and TensorProduct.induction_on; the scalar case uses hd 0
-- (algebraMap lands in exterior power 0 by simp), the add and mul steps rewrite and close by noncomm_ring.
theorem OMA.solution : type_of% @OMA.S_mo_458870.main := fun Q c e q A N d b L _ a g i j p s u t v =>
  have H (a) : A*c a-c a*A = N a := a.induction (fun r => by simpa [i, j] using s 0 ⟨_, by simp⟩) v
    (fun x y hx hy => by simp only [map_mul, p, ← hx, ← hy]; noncomm_ring) fun x y hx hy => by simp only [map_add, ← hx, ← hy]; noncomm_ring
  ⟨a, fun v => by simp [g], H, fun k x => x.induction_on (by simp) (fun w a => by rw [u, t, ← s, ← H]; noncomm_ring)
    fun x y hx hy => by simp only [map_add, ← hx, ← hy]; noncomm_ring⟩

