import OMAStatements.S_oeis_a038261

set_option maxHeartbeats 400000 in
open OMA.S_oeis_a038261 PowerSeries Matrix in
theorem OMA.solution : type_of% @OMA.S_oeis_a038261.main := by
  let M : Matrix (Fin 5) (Fin 5) ℤ :=
    !![0,0,0,0,1; 0,0,0,1,1; 0,0,1,1,1; 0,1,1,1,1; 1,1,1,1,1]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1,1,1,1,1; 1,2,2,2,2; 1,2,3,3,3; 1,2,3,4,4; 1,2,3,4,5]
  let V (m : ℕ) (i : Fin 5) : ℤ := w (4*m+i)
  have c (m : ℕ) : V (m+1) = M *ᵥ V m := by
    have n :
        w (4*m+5) = w (4*m+4) + w (4*m+3) ∧
        w (4*m+6) = w (4*m+5) + w (4*m+2) ∧
        w (4*m+7) = w (4*m+6) + w (4*m+1) ∧
        w (4*m+8) = w (4*m+7) + w (4*m) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [w] <;> split_ifs <;> first | rfl | omega
    funext i
    fin_cases i <;>
      norm_num [V, M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_add, add_assoc] <;>
      omega
  have d : M * M = B := by decide +kernel
  have e (m k : ℕ) : V (2*(m+k)) = B^k *ᵥ V (2*m) := by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k o =>
      rw [show 2*(m+(k+1)) = 2*(m+k)+1+1 by omega, c, c,
        Matrix.mulVec_mulVec, d, o, Matrix.mulVec_mulVec, pow_succ']
  have f : B^5 = (15 : ℤ) • B^4 - (35 : ℤ) • B^3 + (28 : ℤ) • B^2 - (9 : ℤ) • B + 1 := by
    decide +kernel
  have h (n : ℕ) : (a (n+5) : ℤ) = 15*a (n+4) - 35*a (n+3) + 28*a (n+2) - 9*a (n+1) + a n := by
    have g (k : ℕ) : (B^k *ᵥ V (2*n)) 0 = (a (n+k) : ℤ) := by
      rw [← e]
      simp only [V, a, Fin.val_zero, add_zero, ← mul_assoc, Nat.reduceMul]
    have i : (B *ᵥ V (2*n)) 0 = (a (n+1) : ℤ) := by
      simpa only [pow_one] using g 1
    have j : V (2*n) 0 = (a n : ℤ) := by
      simpa only [pow_zero, Matrix.one_mulVec, add_zero] using g 0
    clear_value B
    have l := congrArg (fun T : Matrix (Fin 5) (Fin 5) ℤ => (T *ᵥ V (2*n)) 0) f
    change (B^5 *ᵥ V (2*n)) 0 =
      (((15 : ℤ) • B^4 - (35 : ℤ) • B^3 + (28 : ℤ) • B^2 - (9 : ℤ) • B + 1) *ᵥ V (2*n)) 0 at l
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at l
    simp only [zsmul_eq_mul] at l
    rwa [g 5, g 4, g 3, g 2, i, j] at l
  ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | decide +kernel

