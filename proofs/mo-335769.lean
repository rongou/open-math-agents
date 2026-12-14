import OMAStatements.S_mo_335769

-- Credit: @Aranduil
open Matrix Polynomial OMA.S_mo_335769

theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  classical
  intro n m A D B hid u hu
  let q : ℝ[X] := 1 - X ^ 2
  have hq : q ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    norm_num [q] at this
  have hf : full B ≠ 0 := by
    have hc : (evalRingHom 0) (full B) = 1 := by
      unfold full
      rw [RingHom.map_det]
      have he : (evalRingHom (0 : ℝ)).mapMatrix
          ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
        ext i j
        by_cases hij : i = j <;> simp [RingHom.mapMatrix, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, hij]
      rw [he, Matrix.det_one]
    intro h
    simp [h] at hc
  change q ^ n * full B = q ^ m * reduced A D at hid
  have hl := mul_ne_zero (pow_ne_zero n hq) hf
  have hr : q ^ m * reduced A D ≠ 0 := hid ▸ hl
  have hsimple : q.rootMultiplicity u = 1 := by
    have hpos : 0 < q.rootMultiplicity u := (rootMultiplicity_pos hq).mpr (by
      rcases hu with rfl | rfl <;> norm_num [q, IsRoot])
    have hn : ¬ 1 < q.rootMultiplicity u := by
      rw [one_lt_rootMultiplicity_iff_isRoot hq]
      rcases hu with rfl | rfl <;> norm_num [q, IsRoot, derivative_pow]
    omega
  have hp (k : ℕ) : (q ^ k).rootMultiplicity u = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hq) hq), ih, hsimple]
  simpa only [rootMultiplicity_mul hl, rootMultiplicity_mul hr, hp] using
    congrArg (rootMultiplicity u) hid
