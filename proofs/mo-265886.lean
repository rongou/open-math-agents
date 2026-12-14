import OMAStatements.S_mo_265886

/-!
# MathOverflow 265886: disproof

The bound `T` is allowed to be negative, which makes the lower bounds on `c, d`
vacuous while `T ^ 2` stays positive. Take `m = 2`, `T = -1`, `c = d = (1, 1)`,
`e = (2, 3)`, `f = (3, 2)` and `v = (1, 0, -1)`. The rows of the first matrix are
`(1, -1, 0), (0, 1, -1)` and of the second `(2, -3, 0), (0, 3, -2)`; `v` is the sum of
the first pair and half the sum of the second pair, yet no `|v i|` exceeds `T ^ 2 = 1`.
-/

open OMA.S_mo_265886 Submodule

-- Same counterexample, written as e i = 2 + i, f i = 3 - i, v i = 1 - i; every side condition
-- is closed by one norm_num call (linearIndependent_fin2, explicit span coefficients 1 and 1/2).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265886.main) := fun h => by
  refine (h 2 (-1) 1 1 (2 + ·) (3 - ·) ?_ ?_ ?_ ?_ ?_ (1 - ·) ?_
    ((mem_span_range_iff_exists_fun _).2 ⟨1, ?_⟩) ((mem_span_range_iff_exists_fun _).2 ⟨2⁻¹, ?_⟩)).elim ?_ <;>
  norm_num [linearIndependent_fin2, funext_iff, Fin.forall_fin_succ, bidiagonalRows]
