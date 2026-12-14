import OMAStatements.S_mo_61848

set_option synthInstance.maxSize 2048 in
theorem OMA.solution : type_of% @OMA.S_mo_61848.main := by
  intro p hp q hq hpp hqp
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow, hpp, hqp]
  revert p q; decide +kernel
