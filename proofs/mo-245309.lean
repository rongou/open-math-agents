import OMAStatements.S_mo_245309

/-
Crux. For every universe u and every commutative ring K : Type u,
there exists P : GL (Fin 4) K[X] such that evaluation at zero gives the
identity, and B := GeneralLinearGroup.map (Polynomial.aeval (1 : K)).toRingHom P
satisfies PreservesStandardFlag (n := 3) B and
quotientBasisMultiplier (n := 3) (by decide) B *
  determinantBasisMultiplier (n := 3) (by decide) B = -1.
-/

open Matrix Polynomial OMA.S_mo_245309

private def framePathMatrix {R : Type*} [CommRing R] (t : R) :
    Matrix (Fin 4) (Fin 4) R :=
  (transvection 2 3 t * transvection 3 2 (-t) * transvection 2 3 t)^2

private lemma framePathMatrix_det {R : Type*} [CommRing R] (t : R) :
    (framePathMatrix t).det = 1 := by
  simp [framePathMatrix, Matrix.det_pow, Matrix.det_mul,
    show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide]

private lemma framePathMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : (framePathMatrix t).map f = framePathMatrix (f t) := by
  have mapTransvection (i j : Fin 4) (r : R) :
      (transvection i j r).map f = transvection i j (f r) := by
    ext a b
    simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, map_add,
      Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp
  simp [framePathMatrix, Matrix.map_pow, Matrix.map_mul, mapTransvection]

private lemma framePathMatrix_zero {R : Type*} [CommRing R] :
    framePathMatrix (0 : R) = 1 := by
  simp [framePathMatrix]

private lemma framePathMatrix_one {R : Type*} [CommRing R] :
    framePathMatrix (1 : R) = diagonal (fun i : Fin 4 => if i.val < 2 then 1 else -1) := by
  have applyTransvection (i j a b : Fin 4) (r : R) (M : Matrix (Fin 4) (Fin 4) R) :
      (transvection i j r * M) a b = M a b + (if a = i then r * M j b else 0) := by
    by_cases h : a = i
    · subst a
      simp
    · simp [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [framePathMatrix, pow_two, mul_assoc,
      applyTransvection, if_pos, if_neg] <;>
    simp (disch := decide) only [Matrix.diagonal_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, if_pos, if_neg] <;> ring

private lemma flagPath {K : Type*} [CommRing K] :
    ∃ P : GL (Fin 4) K[X],
      GeneralLinearGroup.map (Polynomial.aeval (0 : K)).toRingHom P = 1 ∧
      PreservesStandardFlag (n := 3)
        (GeneralLinearGroup.map (Polynomial.aeval (1 : K)).toRingHom P) ∧
      quotientBasisMultiplier (n := 3) (by decide)
          (GeneralLinearGroup.map (Polynomial.aeval (1 : K)).toRingHom P) *
        determinantBasisMultiplier (n := 3) (by decide)
          (GeneralLinearGroup.map (Polynomial.aeval (1 : K)).toRingHom P) = -1 := by
  let P : GL (Fin 4) K[X] := GeneralLinearGroup.mk'' (framePathMatrix X)
    (by rw [framePathMatrix_det]; exact isUnit_one)
  have hmap (t : K) :
      (GeneralLinearGroup.map (Polynomial.aeval t).toRingHom P).val = framePathMatrix t := by
    change (framePathMatrix X).map (Polynomial.aeval t).toRingHom = framePathMatrix t
    rw [framePathMatrix_map]
    simp
  let B := GeneralLinearGroup.map (Polynomial.aeval (1 : K)).toRingHom P
  have hB (i j : Fin 4) : B i j = if i = j then (if i.val < 2 then 1 else -1) else 0 := by
    change B.val i j = _
    rw [show B.val = _ from (hmap 1).trans framePathMatrix_one, Matrix.diagonal_apply]
  refine ⟨P, Units.ext ((hmap 0).trans framePathMatrix_zero), ?_, ?_⟩
  · change PreservesStandardFlag (n := 3) B
    constructor <;> intro i j hi hj <;>
      exact (hB i j).trans (if_neg (by rintro rfl; omega))
  · change quotientBasisMultiplier (n := 3) (by decide) B *
      determinantBasisMultiplier (n := 3) (by decide) B = _
    have hQuotient : quotientBasisMultiplier (n := 3) (by decide) B = -1 := by
      change B 2 2 = _
      simp (disch := decide) only [hB, if_pos, if_neg]
    have hDet : determinantBasisMultiplier (n := 3) (by decide) B = 1 := by
      let leading : Matrix (Fin 2) (Fin 2) K :=
        fun i j => B (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)
      change leading.det = 1
      refine (Matrix.det_fin_two leading).trans ?_
      dsimp only [leading]
      simp (disch := decide) only [hB, if_pos, if_neg, mul_one, mul_zero, sub_zero]
    rw [hQuotient, hDet, mul_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245309.main) := by
  intro asserted
  let K := ULift ℚ
  obtain ⟨coefficient, hNatural, hFlag⟩ := asserted K 3 (by decide)
  obtain ⟨P, hP0, hFlagP1, hP1⟩ := flagPath (K := K)
  let B := GeneralLinearGroup.map (Polynomial.aeval (1 : K)).toRingHom P
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (coefficient K[X] P).isUnit
  have hconst (t : K) :
      (coefficient K (GeneralLinearGroup.map (Polynomial.aeval t).toRingHom P) : K) = c := by
    refine (congrArg Units.val (hNatural K[X] K (Polynomial.aeval t) P)).trans ?_
    change Polynomial.aeval t (coefficient K[X] P : K[X]) = c
    rw [← hc]
    simp
  have hzero : (coefficient K 1 : K) = c := by
    simpa only [hP0] using hconst 0
  have hEq : (coefficient K B : K) = coefficient K 1 := (hconst 1).trans hzero.symm
  have h := hFlag K 1 B hFlagP1
  rw [one_mul, hP1] at h
  have hSign : (1 : K) = -1 := mul_right_cancel₀ (Units.ne_zero (coefficient K 1)) <|
    calc
      1 * (coefficient K 1 : K) = coefficient K 1 := one_mul _
      _ = coefficient K B := hEq.symm
      _ = -1 * (coefficient K 1 : K) := h
  have hRat : (1 : ℚ) = -1 := congrArg ULift.down hSign
  norm_num at hRat
