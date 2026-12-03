import OMAStatements.S_mo_432340

-- Problem: mo-432340 (statement written in this run, statements/mo-432340.lean)
-- Credit: @julianibarz

namespace OMA.Mo432340
open MvPolynomial S_mo_432340

noncomputable def line : MvPolynomial (Fin 2) ℂ := X 0 + X 1

lemma line_homogeneous : line.IsHomogeneous 1 :=
  (isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)

lemma line_symmetric : line.IsSymmetric := by
  intro e
  have h : line = ∑ i : Fin 2, X i := by simp [line, Fin.sum_univ_two]
  rw [h, map_sum]
  simp only [rename_X]
  exact Equiv.sum_comp e X

lemma subst_line (U : Matrix (Fin 2) (Fin 2) ℂ) :
    subst U line = C (U 0 0 + U 1 0) * X 0 + C (U 0 1 + U 1 1) * X 1 := by
  simp [line, subst, Fin.sum_univ_two, map_add, add_mul]
  ring

-- The sum and difference directions have eigenvalues z and its conjugate.
noncomputable def phaseMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z + star z) / 2, (z - star z) / 2;
     (z - star z) / 2, (z + star z) / 2]

lemma phaseMatrix_mem (z : ℂ) (hz : z * star z = 1) :
    phaseMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let a := (z + star z) / 2
  let b := (z - star z) / 2
  have htwo : (starRingEnd ℂ) 2 = 2 := by
    simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 2
  have ha : (starRingEnd ℂ) a = a := by
    simp [a, htwo, add_comm]
  have hb : (starRingEnd ℂ) b = -b := by
    simp [b, htwo]
    ring
  have hab : a * a - b * b = 1 := by
    calc
      a * a - b * b = z * star z := by dsimp [a, b]; ring
      _ = 1 := hz
  change (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℂ) ∈ _
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;>
      first | (ring; done) | linear_combination hab
  · simpa [Matrix.det_fin_two] using hab

lemma subst_phaseMatrix (z : ℂ) : subst (phaseMatrix z) line = z • line := by
  have h : (z + star z) / 2 + (z - star z) / 2 = z := by ring
  have h' : (z - star z) / 2 + (z + star z) / 2 = z := by ring
  rw [subst_line]
  change C ((z + star z) / 2 + (z - star z) / 2) * X 0 +
    C ((z - star z) / 2 + (z + star z) / 2) * X 1 = z • line
  rw [h, h']
  simp [line, smul_eq_C_mul]

lemma infinite_unit_phases : {z : ℂ | z * star z = 1}.Infinite := by
  let arc (x : ℝ) : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have hsuch : (arc '' Set.Icc (0 : ℝ) 1).Infinite :=
    hinf.image (fun _ _ _ _ h => congrArg Complex.re h)
  apply hsuch.mono
  rintro z ⟨x, hx, rfl⟩
  change arc x * star (arc x) = 1
  rw [Complex.star_def, Complex.mul_conj]
  have hnorm : Complex.normSq (arc x) = 1 := by
    rw [Complex.normSq_apply]
    change x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by
      have hlow := hx.1
      have hhigh := hx.2
      nlinarith [mul_nonneg hlow (sub_nonneg.mpr hhigh)])
    nlinarith
  exact_mod_cast hnorm

lemma eval_coeffs_on_line (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ)
    (L : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C (fun d => Polynomial.C (coeff d L) * Polynomial.X)
      P).eval z = evalCoeffs P (z • L) := by
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by
    ext x
    simp
  rw [hC]
  change MvPolynomial.eval₂ (RingHom.id ℂ)
    (fun d => Polynomial.evalRingHom z (Polynomial.C (coeff d L) * Polynomial.X)) P =
      MvPolynomial.eval₂ (RingHom.id ℂ) (fun d => coeff d (z • L)) P
  congr 1
  funext d
  change (Polynomial.C (coeff d L) * Polynomial.X).eval z = coeff d (z • L)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, coeff_smul, smul_eq_mul]
  exact mul_comm _ _

lemma first_column_norm (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  change (star U * U) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h00
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, if_pos rfl] at h00
  change star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 at h00
  rw [mul_comm (star (U 0 0)), mul_comm (star (U 1 0)),
    Complex.star_def, Complex.mul_conj, Complex.mul_conj] at h00
  exact_mod_cast h00

lemma first_column_sum_norm (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖U 0 0 + U 1 0‖ ≤ 2 := by
  have hcol := first_column_norm U hU
  have h₀ : ‖U 0 0‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, one_pow]
    linarith [Complex.normSq_nonneg (U 1 0)]
  have h₁ : ‖U 1 0‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, one_pow]
    linarith [Complex.normSq_nonneg (U 0 0)]
  exact (norm_add_le _ _).trans (by linarith)

lemma coeff_first_linear (a b : ℂ) :
    coeff (Finsupp.single 0 1) (C a * X (0 : Fin 2) + C b * X 1) = a := by
  have h : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro he
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 0) he
    norm_num [Finsupp.single_apply] at hh
  simp [coeff_X, h]

lemma smul_homogeneous {f : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hf : f.IsHomogeneous n) (z : ℂ) : (z • f).IsHomogeneous n := by
  rw [smul_eq_C_mul]
  simpa only [zero_add] using (isHomogeneous_C (σ := Fin 2) z).mul hf

lemma invariant_on_line (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ)
    (hP : IsInvariant 2 1 P) (z : ℂ) :
    evalCoeffs P (z • line) = evalCoeffs P line := by
  -- Restrict the coefficient invariant to scalar multiples of the form.
  let q := MvPolynomial.eval₂ Polynomial.C
    (fun d => Polynomial.C (coeff d line) * Polynomial.X) P
  have hq : q = Polynomial.C (evalCoeffs P line) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_unit_phases.mono
    intro w hw
    change q.eval w = (Polynomial.C (evalCoeffs P line)).eval w
    rw [Polynomial.eval_C, show q.eval w = evalCoeffs P (w • line) from
      eval_coeffs_on_line P line w, ← subst_phaseMatrix]
    exact hP (phaseMatrix w) (phaseMatrix_mem w hw) line line_homogeneous
  calc
    evalCoeffs P (z • line) = q.eval z := (eval_coeffs_on_line P line z).symm
    _ = evalCoeffs P line := by rw [hq, Polynomial.eval_C]

end OMA.Mo432340

open MvPolynomial OMA.S_mo_432340 OMA.Mo432340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432340.main) := by
  intro h
  obtain ⟨U, hU, heq⟩ := h 2 1 ((3 : ℂ) • line) line
    (smul_homogeneous line_homogeneous 3) line_homogeneous
    (line_symmetric.smul 3) line_symmetric (fun P hP => invariant_on_line P hP 3)
  have hscale : (3 : ℂ) • line = C 3 * X 0 + C 3 * X 1 := by
    simp [line, smul_eq_C_mul]
  have hc := congrArg (coeff (Finsupp.single (0 : Fin 2) 1)) heq
  rw [hscale, subst_line, coeff_first_linear, coeff_first_linear] at hc
  have hb := first_column_sum_norm U hU
  rw [← hc] at hb
  norm_num at hb
