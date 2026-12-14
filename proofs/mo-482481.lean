import OMAStatements.S_mo_482481
import Mathlib

open Polynomial Matrix

theorem OMA.key482 {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
    (B : Matrix n n K) (ev : n → K) (hB : B.charpoly = ∏ i, (X - C (ev i))) (t : K[X]) :
    (scalar n t + (Bᵀ.map C)).det = ∏ j, (t + C (ev j)) := by
  have h := Matrix.eval_charpoly (Bᵀ.map (C : K →+* K[X])) (-t)
  rw [Matrix.charpoly_map, charpoly_transpose, hB] at h
  have h2 : scalar n (-t) - Bᵀ.map (C : K →+* K[X]) = -(scalar n t + Bᵀ.map (C : K →+* K[X])) := by
    rw [map_neg]; abel
  rw [h2, det_neg] at h
  simp only [Polynomial.map_prod, eval_prod, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X,
    eval_C] at h
  have h3 : ∏ j, (-t - C (ev j)) = (-1) ^ Fintype.card n * ∏ j, (t + C (ev j)) := by
    rw [← Finset.card_univ, ← Finset.prod_neg]
    apply Finset.prod_congr rfl; intros; ring
  rw [h3] at h
  have h4 : ((-1 : K[X]) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ (by simp)
  exact (mul_left_cancel₀ h4 h).symm

theorem OMA.repr482 {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n F) (i j : n) : (Matrix.stdBasis F n n).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

theorem OMA.entry482 {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (i j k l : n) :
    LinearMap.toMatrix (Matrix.stdBasis F n n) (Matrix.stdBasis F n n)
      (LinearMap.mulLeft F A - LinearMap.mulRight F A) (i, j) (k, l)
      = (if j = l then A i k else 0) - (if i = k then A l j else 0) := by
  rw [LinearMap.toMatrix_apply, OMA.repr482, Matrix.stdBasis_eq_single]
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.sub_apply]
  congr 1
  · by_cases h : j = l
    · subst h; simp
    · rw [if_neg h]; exact mul_single_apply_of_ne (c := 1) k l i j h A
  · by_cases h : i = k
    · subst h; simp
    · rw [if_neg h]; exact single_mul_apply_of_ne (c := 1) k l i j h A

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  classical
  set B := A.map (algebraMap F K) with hBdef
  have hB : B.charpoly = ∏ i, (X - C (ev i)) := by rw [hBdef, Matrix.charpoly_map]; exact h
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)), ← Matrix.charpoly_map]
  let f : K[X][X] →+* Matrix (Fin n) (Fin n) K[X] :=
    eval₂RingHom' (scalar (Fin n)) (scalar (Fin n) X + Bᵀ.map C)
      (fun a => Matrix.scalar_commute a (fun _ => Commute.all _ _) _)
  have hfX : f X = scalar (Fin n) X + Bᵀ.map C := eval₂_X _ _
  have hfC : ∀ r, f (C r) = scalar (Fin n) r := fun r => eval₂_C _ _
  have hcm : charmatrix ((LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n))
      (Matrix.stdBasis F (Fin n) (Fin n)) (LinearMap.mulLeft F A - LinearMap.mulRight F A)).map
        (algebraMap F K)) = Matrix.comp _ _ _ _ _ ((charmatrix (B.map C)).map f) := by
    refine Matrix.ext ?_
    rintro ⟨i, j⟩ ⟨k, l⟩
    rw [charmatrix_apply, Matrix.map_apply, OMA.entry482, Matrix.comp_apply, Matrix.map_apply,
      charmatrix_apply]
    simp only [map_sub, Matrix.map_apply, hfC]
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        simp [hfX, hBdef]
        ring
      · have : (i, j) ≠ (i, l) := by simp [hjl]
        simp [hfX, hBdef, hjl, this]
    · have : (i, j) ≠ (k, l) := by simp [hik]
      by_cases hjl : j = l
      · simp [hik, this, hBdef, hjl]
      · simp [hik, this, hBdef, hjl]
  unfold Matrix.charpoly
  rw [hcm, ← Matrix.det_det]
  change (f (B.map C).charpoly).det = _
  rw [Matrix.charpoly_map, hB]
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have hdet : ∀ s : Finset (Fin n), (f (∏ x ∈ s, (X - C (C (ev x))))).det
      = ∏ x ∈ s, ∏ j, (X - C (ev x - ev j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, det_mul, ih]
      congr 1
      rw [map_sub, hfX, hfC]
      have hk := OMA.key482 B ev hB (X - C (ev a))
      rw [show scalar (Fin n) X + Bᵀ.map C - scalar (Fin n) (C (ev a))
        = scalar (Fin n) (X - C (ev a)) + Bᵀ.map C by rw [map_sub]; abel, hk]
      apply Finset.prod_congr rfl
      intros
      rw [C_sub]; ring
  exact hdet Finset.univ
