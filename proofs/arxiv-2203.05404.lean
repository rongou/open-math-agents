import OMAStatements.S_arxiv_2203_05404
import Mathlib

namespace KdvAux

theorem detUnit {n : Type*} [Fintype n] [DecidableEq n] (p q : Matrix n n ℝ)
    (hp : p.PosDef) (hq : q.PosDef) (a : ℝ) (ha : 0 < a) :
    IsUnit (1 + a • (p * q)).det := by
  have hA : (q⁻¹ + a • p).PosDef := hq.inv.add_posSemidef (hp.posSemidef.smul ha.le)
  have hqu : IsUnit q.det := (Matrix.isUnit_iff_isUnit_det q).mp hq.isUnit
  have hP : 1 + a • (p * q) = (q⁻¹ + a • p) * q := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ hqu, Matrix.smul_mul]
  rw [hP, Matrix.det_mul]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit).mul hqu

theorem key {n : Type*} [Fintype n] [DecidableEq n] (x y : Matrix n n ℝ)
    (hx : x.PosDef) (hy : y.PosDef) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y))).PosDef := by
  set A := y⁻¹ + a • x with hA_def
  have hA : A.PosDef := hy.inv.add_posSemidef (hx.posSemidef.smul ha.le)
  have hyu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hP : 1 + a • (x * y) = A * y := by
    rw [hA_def, Matrix.add_mul, Matrix.nonsing_inv_mul _ hyu, Matrix.smul_mul]
  have hM : ((1 + b • (x * y)) * A).PosDef := by
    have e : (1 + b • (x * y)) * A = y⁻¹ + (a + b) • x + (a * b) • (Matrix.conjTranspose x * y * x) := by
      rw [hx.isHermitian.eq, hA_def]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hyu,
        Matrix.mul_one, add_smul]
      module
    rw [e]
    exact (hy.inv.add_posSemidef (hx.posSemidef.smul (by positivity))).add_posSemidef
      ((hy.posSemidef.conjTranspose_mul_mul_same x).smul (by positivity))
  have heq : y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y)) =
      star A⁻¹ * ((1 + b • (x * y)) * A) * A⁻¹ := by
    rw [hP, Matrix.mul_inv_rev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      hA.isHermitian.eq]
    rw [← Matrix.mul_assoc y, Matrix.mul_nonsing_inv _ hyu, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
  rw [heq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hA.inv.isUnit).mpr hM

theorem comm {n : Type*} [Fintype n] [DecidableEq n] (x y : Matrix n n ℝ) (c : ℝ) :
    x * (1 + c • (y * x)) = (1 + c • (x * y)) * x := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

theorem swap {n : Type*} [Fintype n] [DecidableEq n] (P P' X : Matrix n n ℝ)
    (hP : IsUnit P.det) (hP' : IsUnit P'.det) (h : X * P' = P * X) :
    P⁻¹ * X = X * P'⁻¹ := by
  calc P⁻¹ * X = P⁻¹ * (X * P') * P'⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP', Matrix.mul_one]
    _ = X * P'⁻¹ := by
        rw [h, Matrix.nonsing_inv_mul_cancel_left _ _ hP]

end KdvAux

open OMA.S_arxiv_2203_05404 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  have hP := KdvAux.detUnit x y hx hy α hα
  have hQ := KdvAux.detUnit x y hx hy β hβ
  have hP' := KdvAux.detUnit y x hy hx α hα
  have hQ' := KdvAux.detUnit y x hy hx β hβ
  have hF : F r α β x y = (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)),
      x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) := rfl
  rw [hF]
  refine ⟨KdvAux.key x y hx hy α β hα hβ, KdvAux.key y x hy hx β α hβ hα, ?_⟩
  have c1 : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      (1 + β • (x * y)) * (x * Z) = x * ((1 + β • (y * x)) * Z) := by
    intro Z; rw [← Matrix.mul_assoc, ← KdvAux.comm, Matrix.mul_assoc]
  have c2 : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      (1 + α • (y * x)) * (y * Z) = y * ((1 + α • (x * y)) * Z) := by
    intro Z; rw [← Matrix.mul_assoc, ← KdvAux.comm, Matrix.mul_assoc]
  have s1 : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      (1 + α • (x * y))⁻¹ * (x * Z) = x * ((1 + α • (y * x))⁻¹ * Z) := by
    intro Z
    rw [← Matrix.mul_assoc, KdvAux.swap _ _ _ hP hP' (KdvAux.comm x y α), Matrix.mul_assoc]
  have s2 : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      (1 + β • (y * x))⁻¹ * (y * Z) = y * ((1 + β • (x * y))⁻¹ * Z) := by
    intro Z
    rw [← Matrix.mul_assoc, KdvAux.swap _ _ _ hQ' hQ (KdvAux.comm y x β), Matrix.mul_assoc]
  have huv : y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) *
      (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) = y * x := by
    simp only [Matrix.mul_assoc]
    rw [c1, Matrix.mul_nonsing_inv_cancel_left _ _ hQ', s1, Matrix.nonsing_inv_mul _ hP',
      Matrix.mul_one]
  have hvu : x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) *
      (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) = x * y := by
    simp only [Matrix.mul_assoc]
    rw [c2, Matrix.mul_nonsing_inv_cancel_left _ _ hP, s2, Matrix.nonsing_inv_mul _ hQ,
      Matrix.mul_one]
  simp only [F]
  rw [huv, hvu]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hP', Matrix.nonsing_inv_mul _ hQ', Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_left _ _ hQ, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
