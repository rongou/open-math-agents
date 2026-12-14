import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hsq : (n ^ 2 / 2) ^ 2 ≤ (C * Real.sqrt (n ^ 3)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h1 : n ^ 3 * (4 * C ^ 2 - n) ≥ 0 := by nlinarith
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  nlinarith
