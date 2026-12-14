import OMAStatements.S_mo_298616

theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hs hm hg hn β a c d p q M v f
  have hne x := pow_ne_zero 2 (hn x)
  have hp : Continuous p := by fun_prop
  have hq : Continuous q := by fun_prop
  have hM x : HasDerivAt M (M x * p x) x := (hp.integral_hasStrictDerivAt a x).hasDerivAt.exp
  have hMn x : M x ≠ 0 := Real.exp_ne_zero _
  have hv x : HasDerivAt v (q x - p x * v x) x := by
    convert (((((continuous_iff_continuousAt.mpr fun y => (hM y).continuousAt).mul hq).integral_hasStrictDerivAt a x).hasDerivAt.const_add d).div (hM x) (hMn x)) using 1 <;> try rfl
    simp only [v, Pi.mul_apply]; field_simp [hMn x]
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hf : deriv f = v := funext fun x => ((hvc.integral_hasStrictDerivAt a x).hasDerivAt.const_add c).deriv
  refine ⟨by simp [f], by simp [hf, v, M], fun x => ?_⟩
  rw [hf, (hv x).deriv]; simp [p, q]; field_simp [hn x]; ring
