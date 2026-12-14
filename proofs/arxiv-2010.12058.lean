import OMAStatements.S_arxiv_2010_12058

theorem gram_key {n s : ℕ} (A P : Matrix (Fin n) (Fin s) ℝ) (B : Matrix (Fin s) (Fin s) ℝ)
    (hA : A = P * B) (h : P.transpose * P = 1) :
    B.transpose * B = A.transpose * A := by
  subst hA
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, h, Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_12058.main := by
  intro n s X Y Z _ _ _ hadd horth
  have h2 : Z.transpose * Y = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have part1 : X.transpose * X = Y.transpose * Y + Z.transpose * Z := by
    subst hadd
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth, h2]
    abel
  refine ⟨part1, ?_⟩
  intro Q U V R S T hX hY hZ hQ hU hV _ _ _
  rw [gram_key X Q R hX hQ, gram_key Y U S hY hU, gram_key Z V T hZ hV]
  exact part1
