import OMAStatements.S_mo_294241

theorem OMA.solution : type_of% @OMA.S_mo_294241.main := by
  intro a b c u v x y t ht hl h
  constructor <;> nlinarith [mul_nonneg ht hl, mul_nonneg (sq_nonneg t) h]