import OMAStatements.S_mo_396619

open OMA.S_mo_396619

private def ιFun {R : Type} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Option (Fin n)) (Option (Fin n)) R :=
  fun a b => match a, b with
    | some i, some j => X i j
    | none, none => -Matrix.trace X
    | _, _ => 0

private def πFun {R : Type} [CommRing R] {n : ℕ}
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => Y (some i) (some j)

theorem OMA.solution : type_of% @OMA.S_mo_396619.main := by
  intro R _ n
  let ι : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Option (Fin n)) (Option (Fin n)) R :=
    { toFun := ιFun
      map_add' := fun X Y => by
        ext a b
        cases a <;> cases b <;> simp [ιFun, Matrix.add_apply, Matrix.trace_add, add_comm]
      map_smul' := fun r X => by
        ext a b
        cases a <;> cases b <;> simp [ιFun, Matrix.smul_apply, Matrix.trace_smul] }
  let π : Matrix (Option (Fin n)) (Option (Fin n)) R →ₗ[R] Matrix (Fin n) (Fin n) R :=
    { toFun := πFun
      map_add' := fun Y Z => by ext i j; rfl
      map_smul' := fun r Y => by ext i j; rfl }
  have hι : ∀ X a b, ι X a b = ιFun X a b := fun _ _ _ => rfl
  have hπ : ∀ Y i j, π Y i j = Y (some i) (some j) := fun _ _ _ => rfl
  refine ⟨ι, π, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    simp [Matrix.trace, Matrix.diag, hι, ιFun, Fintype.sum_option]
  · intro X Y
    ext a b
    cases a <;> cases b
    · simp only [hι, ιFun, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_option,
        Matrix.trace_sub, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [Matrix.trace_mul_comm]
      ring
    · simp [hι, ιFun, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_option]
    · simp [hι, ιFun, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_option]
    · simp [hι, ιFun, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_option]
  · intro X
    ext i j
    rfl
  · intro g X
    have hdet : Matrix.det g.inv * Matrix.det g.1 = 1 := by
      rw [← Matrix.det_mul, g.inv_val, Matrix.det_one]
    have htr : Matrix.trace (g.1 * X * g.inv) = Matrix.trace X := by
      rw [Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul]
    ext a b
    cases a <;> cases b
    · simp only [hι, ιFun, embedGL, Matrix.mul_apply, Fintype.sum_option,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [htr]
      calc (g.inv.det * -X.trace) * (g.1).det
          = -(X.trace * (g.inv.det * (g.1).det)) := by ring
        _ = -X.trace := by rw [hdet, mul_one]
    · simp [hι, ιFun, embedGL, Matrix.mul_apply, Fintype.sum_option]
    · simp [hι, ιFun, embedGL, Matrix.mul_apply, Fintype.sum_option]
    · simp [hι, ιFun, embedGL, Matrix.mul_apply, Fintype.sum_option]
  · intro g Y
    ext i j
    simp [hπ, embedGL, Matrix.mul_apply, Fintype.sum_option]
