import OMAStatements.S_arxiv_1804_01480

open OMA.S_arxiv_1804_01480

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01480.main := by
  intro R inst d leibniz g h
  rw [Units.val_mul, leibniz, mul_inv_rev, Units.val_mul, add_mul, add_comm]
  simp only [mul_assoc, Units.mul_inv_cancel_left]
