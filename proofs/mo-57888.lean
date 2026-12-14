import OMAStatements.S_mo_57888

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_57888.main := by
  intro n k U v i j
  change dotProduct (star (U.1.mulVec (v i))) (U.1.mulVec (v j)) = dotProduct (star (v i)) (v j)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hU : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [hU, Matrix.vecMul_one]
