import OMAReductions.R_mo_515472_R2

/-!
# Step H1 of reduction R2 for mo-515472: the case n = 2

Credit: @bigdegenenergy

Powers of `[[1,0],[1,1]]` and `[[1,1],[0,1]]` give all transvections `[[1,0],[t,1]]` and
`[[1,t],[0,1]]`. A matrix `[[a,b],[c,d]]` of determinant one with `c ≠ 0` equals
`U((a-1)/c) * L(c) * U((d-1)/c)`; when `c = 0`, first multiply by `L(1)`.
-/

namespace OMA.H1Proof

theorem pascal_eq (p : ℕ) :
    (Matrix.of fun i j : Fin 2 => ((Nat.choose i j : ℕ) : ZMod p)) = !![1, 0; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pascalT_eq (p : ℕ) :
    (Matrix.of fun i j : Fin 2 => ((Nat.choose i j : ℕ) : ZMod p)).transpose
      = !![1, 1; 0, 1] := by
  rw [pascal_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem L_pow (p : ℕ) (n : ℕ) :
    (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ n = !![1, 0; (n : ZMod p), 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem U_pow (p : ℕ) (n : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ n = !![1, (n : ZMod p); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem memL {p : ℕ} [NeZero p] (t : ZMod p) :
    !![1, 0; t, 1] ∈ Submonoid.closure
      ({!![1, 0; 1, 1], !![1, 1; 0, 1]} : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  rw [← ZMod.natCast_zmod_val t, ← L_pow]
  exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _

theorem memU {p : ℕ} [NeZero p] (t : ZMod p) :
    !![1, t; 0, 1] ∈ Submonoid.closure
      ({!![1, 0; 1, 1], !![1, 1; 0, 1]} : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  rw [← ZMod.natCast_zmod_val t, ← U_pow]
  exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _

theorem key {p : ℕ} [Fact p.Prime] (a b c d : ZMod p) (hc : c ≠ 0) (h : a * d - b * c = 1) :
    !![a, b; c, d] ∈ Submonoid.closure
      ({!![1, 0; 1, 1], !![1, 1; 0, 1]} : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  have e : !![a, b; c, d] =
      !![1, (a - 1) / c; 0, 1] * !![1, 0; c, 1] * !![1, (d - 1) / c; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; ring
    · field_simp; linear_combination (-1 : ZMod p) * h
    · field_simp; ring
  rw [e]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (memU _) (memL _)) (memU _)

end OMA.H1Proof

theorem OMA.solution : OMA.R_mo_515472_R2.H1 := by
  intro p hp2 hp A
  have := Fact.mk hp
  rw [OMA.H1Proof.pascalT_eq, OMA.H1Proof.pascal_eq]
  constructor
  · intro hA
    rw [Matrix.det_fin_two] at hA
    by_cases hc : A 1 0 = 0
    · have ha : A 0 0 ≠ 0 := by
        intro h0; rw [h0, hc] at hA; simp at hA
      have e : A = !![1, 0; -1, 1] * !![A 0 0, A 0 1; A 0 0 + A 1 0, A 0 1 + A 1 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e]
      refine Submonoid.mul_mem _ (OMA.H1Proof.memL _) (OMA.H1Proof.key _ _ _ _ ?_ ?_)
      · rwa [hc, add_zero]
      · rw [hc] at hA ⊢; linear_combination hA
    · rw [Matrix.eta_fin_two A]
      exact OMA.H1Proof.key _ _ _ _ hc hA
  · intro hA
    induction hA using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> simp [Matrix.det_fin_two_of]
    | one => simp
    | mul x y _ _ hx hy => rw [Matrix.det_mul, hx, hy, one_mul]
