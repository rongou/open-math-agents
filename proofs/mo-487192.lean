import OMAStatements.S_mo_487192

open OMA.S_mo_487192

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487192.main) := by
  intro h
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; Complex.I, -1]
  have hN2 : N * N = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hNt : N.transpose = N := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let A := 1 + N
  let S := jointCentralizer ℂ A
  let : IsSemisimpleRing S := h.2.2 ℂ 2 (by decide) A (IsNilpotent.isUnit_one_add ⟨2, by simpa [sq] using hN2⟩)
  let x : S := ⟨N, (Subalgebra.mem_centralizer_iff ℂ).2 fun B hB => by
    rcases Set.mem_insert_iff.1 hB with rfl | hB
    · dsimp only [A]; simp [add_mul, mul_add]
    · rw [Set.mem_singleton_iff.1 hB]; dsimp only [A]; rw [Matrix.transpose_add, Matrix.transpose_one, hNt]; simp [add_mul, mul_add]⟩
  have hxc (y : S) : y * x = x * y := Subtype.ext <| add_left_cancel (a := (y : Matrix (Fin 2) (Fin 2) ℂ)) <| by
    have hy := ((Subalgebra.mem_centralizer_iff ℂ).1 y.2 A (by simp)).symm
    dsimp only [A] at hy; simpa [add_mul, mul_add] using hy
  have hxj : x ∈ Ideal.jacobson (⊥ : Ideal S) := Ideal.mem_jacobson_iff.2 fun y => ⟨1 - y * x, by
    have hz : y * (x * (y * x)) = 0 := by
      rw [← mul_assoc x y x, ← hxc y, mul_assoc y x x, show x * x = 0 from Subtype.ext hN2, mul_zero, mul_zero]
    simp only [Submodule.mem_bot, sub_mul, one_mul, mul_assoc, hz]
    abel⟩
  rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, Submodule.mem_bot] at hxj
  simpa [x, N] using congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) (congrArg Subtype.val hxj)
