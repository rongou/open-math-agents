import OMAReductions.R_mo_445673_R2

-- Credit: @bigdegenenergy

open Polynomial
open OMA.S_mo_445673 (f U)

namespace OMA.BinomialLowDegree

private noncomputable def q2 {R : Type*} [CommRing R] : R[X] :=
  X ^ 2 - 6 * X + 6

private noncomputable def q3 {R : Type*} [CommRing R] : R[X] :=
  X ^ 3 - 8 * X ^ 2 - X + 16

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      (-1)^0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
        A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
        A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
      (-1)^1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
        A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
        A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      (-1)^2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
        A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
        A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
      (-1)^3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
        A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
        A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  rfl

private lemma f2_eq : f 2 = X * q2 := by
  have hU : U 2 = !![2, 1, 1; 1, 2, 2; 1, 2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, Nat.choose]
  rw [f, hU, Matrix.charpoly, Matrix.det_fin_three]
  simp (disch := decide) [C_ofNat, q2]
  ring

private lemma f3_eq : f 3 = X * q3 := by
  have hU : U 3 = !![2, 1, 1, 1; 1, 2, 2, 3; 1, 2, 2, 3; 1, 3, 3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, Nat.choose]
  rw [f, hU, Matrix.charpoly, det_fin_four]
  simp (disch := decide) [C_ofNat, q3]
  ring

private lemma irreducible_q2 : Irreducible (q2 : ℚ[X]) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : (q2 : ℤ[X]).Monic := by
    unfold q2
    monicity!
  have hi : Irreducible ((q2 : ℤ[X]).map (Int.castRingHom (ZMod 5))) := by
    have he : (q2 : ℤ[X]).map (Int.castRingHom (ZMod 5)) = q2 := by simp [q2]
    rw [he]
    have hd : (q2 : (ZMod 5)[X]).natDegree = 2 := by
      unfold q2
      compute_degree!
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (p := (q2 : (ZMod 5)[X]))
      (by omega) (by omega)).2
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have h := (isRoot_of_mem_roots ha).eq_zero
    simp only [q2, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h
    have hn : ∀ x : Fin 5, (x : ZMod 5) ^ 2 - 6 * x + 6 ≠ 0 := by decide
    exact hn a h
  have hir := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _ hm hi
  simpa [q2] using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hir

private lemma irreducible_q3 : Irreducible (q3 : ℚ[X]) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm : (q3 : ℤ[X]).Monic := by
    unfold q3
    monicity!
  have hi : Irreducible ((q3 : ℤ[X]).map (Int.castRingHom (ZMod 3))) := by
    have he : (q3 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = q3 := by simp [q3]
    rw [he]
    have hd : (q3 : (ZMod 3)[X]).natDegree = 3 := by
      unfold q3
      compute_degree!
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (p := (q3 : (ZMod 3)[X]))
      (by omega) (by omega)).2
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have h := (isRoot_of_mem_roots ha).eq_zero
    simp only [q3, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h
    have hn : ∀ x : Fin 3, (x : ZMod 3) ^ 3 - 8 * x ^ 2 - x + 16 ≠ 0 := by decide
    exact hn a h
  have hir := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ hm hi
  simpa [q3] using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hir

end OMA.BinomialLowDegree

open OMA.BinomialLowDegree in
theorem OMA.solution : OMA.R_mo_445673_R2.H1 := by
  intro n hlo hhi
  have h : n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl
  · rw [f2_eq, mul_divByMonic_cancel_left _ monic_X]
    exact ⟨dvd_mul_right _ _, irreducible_q2⟩
  · rw [f3_eq, mul_divByMonic_cancel_left _ monic_X]
    exact ⟨dvd_mul_right _ _, irreducible_q3⟩
