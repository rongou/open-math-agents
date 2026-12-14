import OMAStatements.S_mo_501779

/-!
# Voronoi cells of the Valentiner group in SU(3)

Proof of `OMA.S_mo_501779.main`: every closed Voronoi cell of an embedded central
triple cover `H ≤ SU(3)` of `A₆` is simply connected.
-/

namespace OMA.P_mo_501779

open OMA.S_mo_501779
open scoped BigOperators

section PhaseAndAngleMatrix

lemma phase_zero : phase 0 = 1 := by
  simp [phase]

lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_neg (t : ℝ) : phase (-t) = (phase t)⁻¹ := by
  have h : phase t * phase (-t) = 1 := by
    rw [← phase_add, add_neg_cancel, phase_zero]
  exact (inv_eq_of_mul_eq_one_right h).symm

lemma star_phase (t : ℝ) : star (phase t) = phase (-t) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  simp only [phase]
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma phase_add_int (t : ℝ) (k : ℤ) : phase (t + (k : ℝ)) = phase t := by
  rw [phase_add, phase_int, mul_one]

lemma phase_eq_one_iff (t : ℝ) : phase t = 1 ↔ ∃ k : ℤ, t = k := by
  simp only [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him : ((((2 * Real.pi * t : ℝ) : ℂ) * Complex.I).im) =
        (((k : ℂ) * (2 * Real.pi * Complex.I)).im) := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact mul_left_cancel₀ hpi (by linarith)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

lemma phase_one_third_pow_three : phase (1 / 3) ^ 3 = 1 := by
  rw [phase, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (((2 * Real.pi * (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma phase_two_thirds_eq_sq : phase (2 / 3) = phase (1 / 3) ^ 2 := by
  rw [show (2 / 3 : ℝ) = 1 / 3 + 1 / 3 by norm_num, phase_add, sq]

lemma phase_neg_one_third_eq_sq : phase (-1 / 3) = phase (1 / 3) ^ 2 := by
  rw [show (-1 / 3 : ℝ) = 2 / 3 + ((-1 : ℤ) : ℝ) by norm_num, phase_add_int,
    phase_two_thirds_eq_sq]

lemma phase_one_third_ne_one : phase (1 / 3) ≠ 1 := by
  intro h
  rw [phase_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hk' : (3 : ℝ) * (k : ℝ) = 1 := by linarith
  have hkZ : (3 : ℤ) * k = 1 := by exact_mod_cast hk'
  omega

lemma phase_one_third_sq_ne_one : phase (1 / 3) ^ 2 ≠ 1 := by
  intro h
  rw [← phase_two_thirds_eq_sq, phase_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hk' : (3 : ℝ) * (k : ℝ) = 2 := by linarith
  have hkZ : (3 : ℤ) * k = 2 := by exact_mod_cast hk'
  omega

lemma phase_one_third_sum : 1 + phase (1 / 3) + phase (1 / 3) ^ 2 = 0 := by
  have hfac : (phase (1 / 3) - 1) * (1 + phase (1 / 3) + phase (1 / 3) ^ 2) =
      phase (1 / 3) ^ 3 - 1 := by ring
  rw [phase_one_third_pow_three, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr phase_one_third_ne_one)

lemma cube_root_mem_finset {x : ℂ} (hx : x ^ 3 = 1) :
    x ∈ ({1, phase (1 / 3), phase (1 / 3) ^ 2} : Finset ℂ) := by
  have hsum := phase_one_third_sum
  have hcube := phase_one_third_pow_three
  have hmul : (x - 1) * (x - phase (1 / 3)) * (x - phase (1 / 3) ^ 2) = 0 := by
    calc (x - 1) * (x - phase (1 / 3)) * (x - phase (1 / 3) ^ 2)
      _ = x ^ 3 - (1 + phase (1 / 3) + phase (1 / 3) ^ 2) * x ^ 2 +
            (phase (1 / 3) + phase (1 / 3) ^ 2 + phase (1 / 3) ^ 3) * x -
            phase (1 / 3) ^ 3 := by ring
      _ = x ^ 3 - 0 * x ^ 2 + (phase (1 / 3) + phase (1 / 3) ^ 2 + 1) * x - 1 := by
            rw [hsum, hcube]
      _ = x ^ 3 - 1 := by
            have h0 : phase (1 / 3) + phase (1 / 3) ^ 2 + 1 = 0 := by linear_combination hsum
            rw [h0]
            ring
      _ = 0 := sub_eq_zero.mpr hx
  rcases mul_eq_zero.mp hmul with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · simp [sub_eq_zero.mp h1]
    · simp [sub_eq_zero.mp h2]
  · simp [sub_eq_zero.mp h3]

lemma star_u3_mul_self (u : U3) : star u.val * u.val = 1 := u.prop.1

lemma u3_mul_star_self (u : U3) : u.val * star u.val = 1 := u.prop.2

lemma conj_u3_mul (u : U3) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (star u.val * A * u.val) * (star u.val * B * u.val) = star u.val * (A * B) * u.val := by
  calc (star u.val * A * u.val) * (star u.val * B * u.val)
    _ = star u.val * A * ((u.val * star u.val) * B) * u.val := by
        simp only [Matrix.mul_assoc]
    _ = star u.val * (A * B) * u.val := by
        rw [u3_mul_star_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

lemma conj_u3_inv_mul (u : U3) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (u.val * A * star u.val) * (u.val * B * star u.val) = u.val * (A * B) * star u.val := by
  calc (u.val * A * star u.val) * (u.val * B * star u.val)
    _ = u.val * A * ((star u.val * u.val) * B) * star u.val := by
        simp only [Matrix.mul_assoc]
    _ = u.val * (A * B) * star u.val := by
        rw [star_u3_mul_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

lemma angleMatrix_add (u : U3) (a b : Fin 3 → ℝ) :
    angleMatrix u a * angleMatrix u b = angleMatrix u (fun j => a j + b j) := by
  simp only [angleMatrix, conj_u3_inv_mul, Matrix.diagonal_mul_diagonal]
  simp_rw [phase_add]

lemma star_angleMatrix (u : U3) (a : Fin 3 → ℝ) :
    star (angleMatrix u a) = angleMatrix u (fun j => -a j) := by
  simp only [angleMatrix, star_mul]
  rw [star_involutive]
  have hdiag : star (Matrix.diagonal (fun j => phase (a j))) =
      Matrix.diagonal (fun j => phase (-a j)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.star_apply, star_phase]
    · simp [Matrix.star_apply, hij, Ne.symm hij]
  rw [hdiag, Matrix.mul_assoc]

lemma angleMatrix_mem_unitaryGroup (u : U3) (a : Fin 3 → ℝ) :
    angleMatrix u a ∈ U3 := by
  rw [Matrix.mem_unitaryGroup_iff, star_angleMatrix, angleMatrix_add]
  have hz : (fun j => phase (a j + -a j)) = fun _ => 1 :=
    funext fun j => by rw [add_neg_cancel, phase_zero]
  rw [angleMatrix, hz, Matrix.diagonal_one, Matrix.mul_one, u3_mul_star_self]

lemma det_angleMatrix (u : U3) (a : Fin 3 → ℝ) (ha : (∑ j, a j) = 0) :
    (angleMatrix u a).det = 1 := by
  simp only [angleMatrix, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin 3, phase (a j)) = 1 := by
    simp only [phase, ← Complex.exp_sum]
    have hsum : (∑ j : Fin 3, ((2 * Real.pi * a j : ℝ) : ℂ) * Complex.I) = 0 := by
      calc (∑ j : Fin 3, ((2 * Real.pi * a j : ℝ) : ℂ) * Complex.I)
        _ = (2 * Real.pi * Complex.I) * ∑ j : Fin 3, (a j : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            ring
        _ = (2 * Real.pi * Complex.I) * ((∑ j : Fin 3, a j : ℝ) : ℂ) := by
            congr 1
            push_cast
            rfl
        _ = 0 := by rw [ha]; simp
    rw [hsum, Complex.exp_zero]
  rw [hprod, mul_one]
  calc u.val.det * (star u.val).det = (u.val * star u.val).det := (Matrix.det_mul _ _).symm
    _ = 1 := by rw [u3_mul_star_self, Matrix.det_one]

lemma angleMatrix_mem_SU3 (u : U3) (a : Fin 3 → ℝ) (ha : (∑ j, a j) = 0) :
    angleMatrix u a ∈ SU3 :=
  ⟨angleMatrix_mem_unitaryGroup u a, det_angleMatrix u a ha⟩

lemma exists_angleMatrix_of_inv (x : SU3) {r : ℝ} (hr : r ∈ angleLengths x⁻¹) :
    ∃ (u : U3) (a : Fin 3 → ℝ), (∑ j, a j) = 0 ∧ x.val = angleMatrix u a ∧
      r = ∑ j, a j ^ 2 := by
  rcases hr with ⟨u, b, hb_sum, hx_inv, hr_eq⟩
  refine ⟨u, fun j => -b j, ?_, ?_, ?_⟩
  · simp [hb_sum]
  · have hstar : x.val = star (x⁻¹).val := by
      change x.val = star (star x).val
      simp
    rw [hstar, hx_inv, star_angleMatrix]
  · simp [hr_eq]

end PhaseAndAngleMatrix

section KernelAnalysis

lemma unitary_cube_eq_one_diagonalize (Z : SU3) (hZ3 : Z ^ 3 = 1) :
    ∃ (U : U3) (μ : Fin 3 → ℂ),
      Z.val = U.val * Matrix.diagonal μ * star U.val ∧
      (∀ i, μ i ^ 3 = 1) ∧ (∏ i, μ i) = 1 := by
  let z : Matrix (Fin 3) (Fin 3) ℂ := Z.val
  have hz_star : z * star z = 1 := Z.prop.1.2
  have hstar_z : star z * z = 1 := Z.prop.1.1
  have hz3 : z ^ 3 = 1 := congrArg Subtype.val hZ3
  have hstar_z3 : star z ^ 3 = 1 := by
    calc star z ^ 3 = star (z ^ 3) := (star_pow z 3).symm
      _ = star (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rw [hz3]
      _ = 1 := star_one _
  have hz_det : z.det = 1 := Z.prop.2
  let X : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (z + star z)
  let Y : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I / 2 : ℂ) • (z - star z)
  have hY_herm : Y.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    dsimp [Y]
    rw [star_smul, star_sub, star_involutive]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      map_div₀, map_neg, Complex.conj_I, map_ofNat]
    ring
  have hz_eq : z = X + Complex.I • Y := by
    dsimp [X, Y]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (z i j / 2 - star z i j / 2) * hI2
  have hsz_eq : star z = X - Complex.I • Y := by
    dsimp [X, Y]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-z i j / 2 + star z i j / 2) * hI2
  have hXY : Commute X Y := by
    dsimp [Commute, SemiconjBy, X, Y]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hz_star, hstar_z]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hXY_sq : X ^ 2 + Y ^ 2 = 1 := by
    have hmul : (X + Complex.I • Y) * (X - Complex.I • Y) = X ^ 2 + Y ^ 2 := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hXY.eq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Y * Y) i j * hI2
    rw [← hz_eq, ← hsz_eq, hz_star] at hmul
    exact hmul.symm
  have hz3_expand : z ^ 3 = (X ^ 3 - (3 : ℂ) • (X * Y ^ 2)) +
      Complex.I • ((3 : ℂ) • (X ^ 2 * Y) - Y ^ 3) := by
    rw [hz_eq]
    have h2 : (X + Complex.I • Y) ^ 2 = (X ^ 2 - Y ^ 2) + (2 * Complex.I) • (X * Y) := by
      rw [pow_two]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hXY.eq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (Y * Y) i j * hI2
    rw [pow_succ, h2]
    have hX3 : X ^ 2 * X = X ^ 3 := (pow_succ X 2).symm
    have hY3 : Y ^ 2 * Y = Y ^ 3 := (pow_succ Y 2).symm
    have hXY2 : (X * Y) * X = X ^ 2 * Y := by
      calc (X * Y) * X = X * (Y * X) := Matrix.mul_assoc _ _ _
        _ = X * (X * Y) := by rw [hXY.eq]
        _ = X ^ 2 * Y := by rw [← Matrix.mul_assoc, pow_two]
    have hY2X : Y ^ 2 * X = X * Y ^ 2 := (hXY.pow_right 2).symm.eq
    have hXY_Y : (X * Y) * Y = X * Y ^ 2 := by rw [Matrix.mul_assoc, pow_two]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, hX3, hY3, hXY2, hY2X, hXY_Y]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hsz3_expand : star z ^ 3 = (X ^ 3 - (3 : ℂ) • (X * Y ^ 2)) -
      Complex.I • ((3 : ℂ) • (X ^ 2 * Y) - Y ^ 3) := by
    rw [hsz_eq]
    have h2 : (X - Complex.I • Y) ^ 2 = (X ^ 2 - Y ^ 2) - (2 * Complex.I) • (X * Y) := by
      rw [pow_two]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hXY.eq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [pow_succ, h2]
    have hX3 : X ^ 2 * X = X ^ 3 := (pow_succ X 2).symm
    have hY3 : Y ^ 2 * Y = Y ^ 3 := (pow_succ Y 2).symm
    have hXY2 : (X * Y) * X = X ^ 2 * Y := by
      calc (X * Y) * X = X * (Y * X) := Matrix.mul_assoc _ _ _
        _ = X * (X * Y) := by rw [hXY.eq]
        _ = X ^ 2 * Y := by rw [← Matrix.mul_assoc, pow_two]
    have hY2X : Y ^ 2 * X = X * Y ^ 2 := (hXY.pow_right 2).symm.eq
    have hXY_Y : (X * Y) * Y = X * Y ^ 2 := by rw [Matrix.mul_assoc, pow_two]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      hX3, hY3, hXY2, hY2X, hXY_Y]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hreal_part : X ^ 3 - (3 : ℂ) • (X * Y ^ 2) = 1 := by
    have hadd : (2 : ℂ) • (X ^ 3 - (3 : ℂ) • (X * Y ^ 2)) =
        (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      calc (2 : ℂ) • (X ^ 3 - (3 : ℂ) • (X * Y ^ 2))
        _ = z ^ 3 + star z ^ 3 := by
            rw [hz3_expand, hsz3_expand]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = 1 + 1 := by rw [hz3, hstar_z3]
        _ = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hadd
  have himag_part : (3 : ℂ) • (X ^ 2 * Y) - Y ^ 3 = 0 := by
    have hsub : (2 * Complex.I) • ((3 : ℂ) • (X ^ 2 * Y) - Y ^ 3) =
        (2 * Complex.I) • (0 : Matrix (Fin 3) (Fin 3) ℂ) := by
      calc (2 * Complex.I) • ((3 : ℂ) • (X ^ 2 * Y) - Y ^ 3)
        _ = z ^ 3 - star z ^ 3 := by
            rw [hz3_expand, hsz3_expand]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = 1 - 1 := by rw [hz3, hstar_z3]
        _ = (2 * Complex.I) • (0 : Matrix (Fin 3) (Fin 3) ℂ) := by rw [sub_self, smul_zero]
    exact smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsub
  have hX_inv : X * (1 - (4 : ℂ) • Y ^ 2) = 1 := by
    have h1 : 1 - (4 : ℂ) • Y ^ 2 = X ^ 2 - (3 : ℂ) • Y ^ 2 := by
      rw [← hXY_sq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, Matrix.mul_sub, Matrix.mul_smul, ← pow_succ' X 2, hreal_part]
  have hY_poly : Y * ((3 : ℂ) • 1 - (4 : ℂ) • Y ^ 2) = 0 := by
    have h1 : (3 : ℂ) • 1 - (4 : ℂ) • Y ^ 2 = (3 : ℂ) • X ^ 2 - Y ^ 2 := by
      rw [← hXY_sq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, Matrix.mul_sub, Matrix.mul_smul, (hXY.pow_left 2).symm.eq, ← pow_succ' Y 2,
      himag_part]
  let U : U3 := hY_herm.eigenvectorUnitary
  let y : Fin 3 → ℝ := hY_herm.eigenvalues
  have hY_spec : Y = U.val * Matrix.diagonal (fun i => (y i : ℂ)) * star U.val := by
    simpa [U, y, Unitary.conjStarAlgAut_apply, Function.comp_def] using hY_herm.spectral_theorem
  have hY_conj : star U.val * Y * U.val = Matrix.diagonal (fun i => (y i : ℂ)) := by
    rw [hY_spec]
    simp only [Matrix.mul_assoc, star_u3_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, star_u3_mul_self, Matrix.one_mul]
  let X' : Matrix (Fin 3) (Fin 3) ℂ := star U.val * X * U.val
  let Y' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (y i : ℂ))
  have hY2_conj : star U.val * Y ^ 2 * U.val = Y' ^ 2 := by
    rw [pow_two, ← conj_u3_mul U Y Y, hY_conj, pow_two]
  have hY'_poly : Y' * ((3 : ℂ) • 1 - (4 : ℂ) • Y' ^ 2) = 0 := by
    have hmid : star U.val * ((3 : ℂ) • 1 - (4 : ℂ) • Y ^ 2) * U.val =
        (3 : ℂ) • 1 - (4 : ℂ) • Y' ^ 2 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        star_u3_mul_self, hY2_conj]
    conv_lhs =>
      arg 1
      rw [show Y' = star U.val * Y * U.val from hY_conj.symm]
    rw [← hmid, conj_u3_mul, hY_poly, Matrix.mul_zero, Matrix.zero_mul]
  have h_denom_ne : ∀ i : Fin 3, (1 - (4 : ℂ) * (y i : ℂ) ^ 2) ≠ 0 := by
    intro i h0
    have hent : (Y' * ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (4 : ℂ) • Y' ^ 2)) i i = 0 := by
      rw [hY'_poly]
      rfl
    have hdiag : (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (4 : ℂ) • Y' ^ 2 =
        Matrix.diagonal (fun j => (3 : ℂ) - 4 * (y j : ℂ) ^ 2) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Y', pow_two]
      · simp [Y', pow_two, hab]
    rw [hdiag, Matrix.diagonal_mul_diagonal] at hent
    simp only [Matrix.diagonal_apply_eq] at hent
    have hy4 : 4 * (y i : ℂ) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have hent' : (y i : ℂ) * (3 - 1) = 0 := by linear_combination hent + (y i : ℂ) * hy4
    have hy0 : (y i : ℂ) = 0 := (mul_eq_zero.mp hent').resolve_right (by norm_num)
    rw [hy0] at hy4
    norm_num at hy4
  have hX'_inv : X' * ((1 : Matrix (Fin 3) (Fin 3) ℂ) - (4 : ℂ) • Y' ^ 2) = 1 := by
    have hmid : star U.val * ((1 : Matrix (Fin 3) (Fin 3) ℂ) - (4 : ℂ) • Y ^ 2) * U.val =
        1 - (4 : ℂ) • Y' ^ 2 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        star_u3_mul_self, hY2_conj]
    rw [← hmid]
    dsimp [X']
    rw [conj_u3_mul, hX_inv, Matrix.mul_one, star_u3_mul_self]
  have hX'_diag : X' = Matrix.diagonal (fun i => (1 - (4 : ℂ) * (y i : ℂ) ^ 2)⁻¹) := by
    have hdiag : (1 : Matrix (Fin 3) (Fin 3) ℂ) - (4 : ℂ) • Y' ^ 2 =
        Matrix.diagonal (fun i => 1 - (4 : ℂ) * (y i : ℂ) ^ 2) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Y', pow_two]
      · simp [Y', pow_two, hab]
    rw [hdiag] at hX'_inv
    have hmul_inv := congrArg
      (fun M => M * Matrix.diagonal (fun i => (1 - (4 : ℂ) * (y i : ℂ) ^ 2)⁻¹)) hX'_inv
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal] at hmul_inv
    have hid : Matrix.diagonal
        (fun i => (1 - (4 : ℂ) * (y i : ℂ) ^ 2) * (1 - (4 : ℂ) * (y i : ℂ) ^ 2)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1
      ext i
      exact mul_inv_cancel₀ (h_denom_ne i)
    rw [hid, Matrix.mul_one, Matrix.one_mul] at hmul_inv
    exact hmul_inv
  let μ : Fin 3 → ℂ := fun i => (1 - (4 : ℂ) * (y i : ℂ) ^ 2)⁻¹ + Complex.I * (y i : ℂ)
  have hW_diag : star U.val * z * U.val = Matrix.diagonal μ := by
    calc star U.val * z * U.val
      _ = star U.val * (X + Complex.I • Y) * U.val := by rw [hz_eq]
      _ = X' + Complex.I • Y' := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hY_conj]
      _ = Matrix.diagonal μ := by
          rw [hX'_diag]
          ext a b
          by_cases hab : a = b
          · subst hab; simp [Y', μ]
          · simp [Y', μ, hab]
  have hz_diag : z = U.val * Matrix.diagonal μ * star U.val := by
    calc z = (U.val * star U.val) * z * (U.val * star U.val) := by
          rw [u3_mul_star_self, Matrix.one_mul, Matrix.mul_one]
      _ = U.val * (star U.val * z * U.val) * star U.val := by
          simp only [Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal μ * star U.val := by rw [hW_diag]
  refine ⟨U, μ, hz_diag, ?_, ?_⟩
  · have hD3 : (Matrix.diagonal μ) ^ 3 = 1 := by
      have hconj3 : (star U.val * z * U.val) ^ 3 = star U.val * z ^ 3 * U.val := by
        rw [pow_three, conj_u3_mul, conj_u3_mul, ← pow_three]
      rw [← hW_diag, hconj3, hz3, Matrix.mul_one, star_u3_mul_self]
    intro i
    have hi : ((Matrix.diagonal μ) ^ 3) i i = (1 : Matrix (Fin 3) (Fin 3) ℂ) i i := by rw [hD3]
    simpa [Matrix.diagonal_pow] using hi
  · have hdet : (Matrix.diagonal μ).det = (star U.val * z * U.val).det := by rw [hW_diag]
    rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, hz_det, mul_one] at hdet
    have hdetU : (star U.val).det * U.val.det = 1 := by
      rw [← Matrix.det_mul, star_u3_mul_self, Matrix.det_one]
    rw [hdet, hdetU]

lemma cube_roots_all_eq_or_inj (μ : Fin 3 → ℂ) (hμ3 : ∀ i, μ i ^ 3 = 1)
    (hprod : (∏ i, μ i) = 1) :
    (∀ i j, μ i = μ j) ∨ Function.Injective μ := by
  by_cases hinj : Function.Injective μ
  · exact Or.inr hinj
  · left
    simp only [Function.Injective, not_forall, exists_prop] at hinj
    rcases hinj with ⟨i, j, hij, hne⟩
    have hprod' : μ 0 * μ 1 * μ 2 = 1 := by simpa [Fin.prod_univ_three, mul_assoc] using hprod
    have hne0 : ∀ k, μ k ≠ 0 := fun k hk => by
      have := hμ3 k
      rw [hk] at this
      norm_num at this
    fin_cases i <;> fin_cases j <;> simp at hne hij
    · have h3 := hμ3 0
      have h02 : μ 0 ^ 2 * μ 2 = μ 0 ^ 3 := by
        rw [h3, ← hprod', hij]
        ring
      have h20 : μ 2 = μ 0 := mul_left_cancel₀ (pow_ne_zero 2 (hne0 0)) (by linear_combination h02)
      intro a b; fin_cases a <;> fin_cases b <;> simp [hij, h20]
    · have h3 := hμ3 0
      have h01 : μ 0 ^ 2 * μ 1 = μ 0 ^ 3 := by
        rw [h3, ← hprod', hij]
        ring
      have h10 : μ 1 = μ 0 := mul_left_cancel₀ (pow_ne_zero 2 (hne0 0)) (by linear_combination h01)
      intro a b; fin_cases a <;> fin_cases b <;> simp [hij, h10]
    · have h3 := hμ3 1
      have h12 : μ 1 ^ 2 * μ 2 = μ 1 ^ 3 := by
        rw [h3, ← hprod', ← hij]
        ring
      have h21 : μ 2 = μ 1 := mul_left_cancel₀ (pow_ne_zero 2 (hne0 1)) (by linear_combination h12)
      intro a b; fin_cases a <;> fin_cases b <;> simp [hij, h21]
    · have h3 := hμ3 1
      have h10 : μ 1 ^ 2 * μ 0 = μ 1 ^ 3 := by
        rw [h3, ← hprod', hij]
        ring
      have h01 : μ 0 = μ 1 := mul_left_cancel₀ (pow_ne_zero 2 (hne0 1)) (by linear_combination h10)
      intro a b; fin_cases a <;> fin_cases b <;> simp [hij, h01]
    · have h3 := hμ3 2
      have h21 : μ 2 ^ 2 * μ 1 = μ 2 ^ 3 := by
        rw [h3, ← hprod', ← hij]
        ring
      have h12 : μ 1 = μ 2 := mul_left_cancel₀ (pow_ne_zero 2 (hne0 2)) (by linear_combination h21)
      intro a b; fin_cases a <;> fin_cases b <;> simp [hij, h12]
    · have h3 := hμ3 2
      have h20 : μ 2 ^ 2 * μ 0 = μ 2 ^ 3 := by
        rw [h3, ← hprod', ← hij]
        ring
      have h02 : μ 0 = μ 2 := mul_left_cancel₀ (pow_ne_zero 2 (hne0 2)) (by linear_combination h20)
      intro a b; fin_cases a <;> fin_cases b <;> simp [hij, h02]

lemma alternatingGroup_six_nonabelian :
    ∃ a b : alternatingGroup (Fin 6), a * b ≠ b * a := by
  let a : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2
  let b : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 3
  have ha : a ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  have hb : b ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  intro h
  have h0 : (a * b) 0 = (b * a) 0 :=
    congrArg (fun x : alternatingGroup (Fin 6) => (x : Equiv.Perm (Fin 6)) 0) h
  revert h0
  decide

lemma exists_scalar_cube_roots_in_subgroup (H : Subgroup SU3) (hH : IsCentralTripleCover H) :
    ∃ z₁ z₂ : H, z₁.val.val = phase (1 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      z₂.val.val = phase (-1 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rcases hH with ⟨p, hp_surj, hp_card, hp_center⟩
  have hfin : Finite p.ker := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype p.ker := Fintype.ofFinite p.ker
  have hcard : Fintype.card p.ker = 3 := by rwa [← Nat.card_eq_fintype_card]
  let S : Finset (Matrix (Fin 3) (Fin 3) ℂ) :=
    {1, phase (1 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ),
      (phase (1 / 3) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)}
  have hmem : ∀ z : p.ker, z.val.val.val ∈ S := by
    intro z
    have hz3 : z ^ 3 = 1 := by simpa [hcard] using (pow_card_eq_one (x := z))
    have hZ3 : (z.val.val : SU3) ^ 3 = 1 := congrArg (fun x : p.ker => (x.val.val : SU3)) hz3
    rcases unitary_cube_eq_one_diagonalize z.val.val hZ3 with ⟨U, μ, hz_diag, hμ3, hprod⟩
    rcases cube_roots_all_eq_or_inj μ hμ3 hprod with hall | hinj
    · have hz_scal : z.val.val.val = μ 0 • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [hz_diag]
        have hD : Matrix.diagonal μ = μ 0 • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [hall i 0]
          · simp [hij]
        rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, u3_mul_star_self]
      have hμ_mem := cube_root_mem_finset (hμ3 0)
      rw [hz_scal]
      simp only [Finset.mem_insert, Finset.mem_singleton, S] at hμ_mem ⊢
      rcases hμ_mem with h1 | h2 | h3
      · exact Or.inl (by rw [h1, one_smul])
      · exact Or.inr (Or.inl (by rw [h2]))
      · exact Or.inr (Or.inr (by rw [h3]))
    · exfalso
      have hH_diag : ∀ g : H, ∃ d : Fin 3 → ℂ, star U.val * g.val.val * U.val = Matrix.diagonal d := by
        intro g
        have hcomm : g * z.val = z.val * g := ((hp_center z.prop).comm g).symm
        have hcomm_mat : g.val.val * z.val.val.val = z.val.val.val * g.val.val :=
          congrArg (fun x : H => x.val.val) hcomm
        let g' : Matrix (Fin 3) (Fin 3) ℂ := star U.val * g.val.val * U.val
        have hW : star U.val * z.val.val.val * U.val = Matrix.diagonal μ := by
          rw [hz_diag]
          simp only [Matrix.mul_assoc, star_u3_mul_self, Matrix.mul_one]
          rw [← Matrix.mul_assoc, star_u3_mul_self, Matrix.one_mul]
        have hg'_comm : g' * Matrix.diagonal μ = Matrix.diagonal μ * g' := by
          rw [← hW]
          dsimp [g']
          rw [conj_u3_mul, hcomm_mat, ← conj_u3_mul]
        refine ⟨fun i => g' i i, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst hij; simp [g']
        · have hent : (g' * Matrix.diagonal μ) i j = (Matrix.diagonal μ * g') i j := by
            rw [hg'_comm]
          simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
          have hsub : (μ j - μ i) * g' i j = 0 := by linear_combination hent
          have hne : μ j - μ i ≠ 0 := sub_ne_zero.mpr (hinj.ne (Ne.symm hij))
          have h0 : g' i j = 0 := (mul_eq_zero.mp hsub).resolve_left hne
          change g' i j = Matrix.diagonal (fun k => g' k k) i j
          rw [h0]
          simp [hij]
      have hH_comm : ∀ g₁ g₂ : H, g₁ * g₂ = g₂ * g₁ := by
        intro g₁ g₂
        rcases hH_diag g₁ with ⟨d₁, hd₁⟩
        rcases hH_diag g₂ with ⟨d₂, hd₂⟩
        apply Subtype.ext
        apply Subtype.ext
        have hconj : star U.val * (g₁ * g₂).val.val * U.val =
            star U.val * (g₂ * g₁).val.val * U.val := by
          have h12 : star U.val * (g₁.val.val * g₂.val.val) * U.val =
              Matrix.diagonal d₁ * Matrix.diagonal d₂ := by
            rw [← conj_u3_mul, hd₁, hd₂]
          have h21 : star U.val * (g₂.val.val * g₁.val.val) * U.val =
              Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
            rw [← conj_u3_mul, hd₁, hd₂]
          change star U.val * (g₁.val.val * g₂.val.val) * U.val =
            star U.val * (g₂.val.val * g₁.val.val) * U.val
          rw [h12, h21, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          simp_rw [mul_comm]
        calc (g₁ * g₂).val.val
          _ = U.val * (star U.val * (g₁ * g₂).val.val * U.val) * star U.val := by
              simp only [Matrix.mul_assoc]
              rw [u3_mul_star_self, Matrix.mul_one, ← Matrix.mul_assoc, u3_mul_star_self,
                Matrix.one_mul]
          _ = U.val * (star U.val * (g₂ * g₁).val.val * U.val) * star U.val := by rw [hconj]
          _ = (g₂ * g₁).val.val := by
              simp only [Matrix.mul_assoc]
              rw [u3_mul_star_self, Matrix.mul_one, ← Matrix.mul_assoc, u3_mul_star_self,
                Matrix.one_mul]
      rcases alternatingGroup_six_nonabelian with ⟨a, b, hab⟩
      rcases hp_surj a with ⟨g₁, rfl⟩
      rcases hp_surj b with ⟨g₂, rfl⟩
      apply hab
      rw [← map_mul, ← map_mul, hH_comm g₁ g₂]
  have himg_eq : Finset.univ.image (fun z : p.ker => z.val.val.val) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro M hM
      rcases Finset.mem_image.mp hM with ⟨z, _, rfl⟩
      exact hmem z
    · have hinj_val : Function.Injective (fun z : p.ker => z.val.val.val) :=
        fun z w h => Subtype.ext (Subtype.ext (Subtype.ext h))
      rw [Finset.card_image_of_injective _ hinj_val, Finset.card_univ, hcard]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
  have h1_mem : phase (1 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈
      Finset.univ.image (fun z : p.ker => z.val.val.val) := by
    rw [himg_eq]; simp [S]
  have h2_mem : (phase (1 / 3) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈
      Finset.univ.image (fun z : p.ker => z.val.val.val) := by
    rw [himg_eq]; simp [S]
  rcases Finset.mem_image.mp h1_mem with ⟨z₁, _, hz₁⟩
  rcases Finset.mem_image.mp h2_mem with ⟨z₂, _, hz₂⟩
  refine ⟨z₁.val, z₂.val, hz₁, ?_⟩
  rw [hz₂, phase_neg_one_third_eq_sq]

end KernelAnalysis

section AngleBound

lemma exists_angles_le_one_third (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (z₁ z₂ : H)
    (hz₁ : z₁.val.val = phase (1 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hz₂ : z₂.val.val = phase (-1 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    {x : SU3} (hx : x ∈ cell m H 1) :
    ∃ (u : U3) (a : Fin 3 → ℝ), (∑ j, a j) = 0 ∧ x.val = angleMatrix u a ∧
      m.dist x 1 ^ 2 = ∑ j, a j ^ 2 ∧ ∀ j, |a j| ≤ 1 / 3 := by
  have hx1 : m.dist x 1 ^ 2 ∈ angleLengths (x⁻¹ * 1) := (hm x 1).1
  rw [mul_one] at hx1
  rcases exists_angleMatrix_of_inv x hx1 with ⟨u, a, ha_sum, hx_eq, hdist_sq⟩
  refine ⟨u, a, ha_sum, hx_eq, hdist_sq, fun i => ?_⟩
  have hshift_bound : ∀ (z : H) (s : ℝ),
      z.val.val = phase s • (1 : Matrix (Fin 3) (Fin 3) ℂ) →
      ∀ (k : Fin 3 → ℤ), 3 * s + ∑ j, (k j : ℝ) = 0 →
      ∑ j, a j ^ 2 ≤ ∑ j, (s - a j + (k j : ℝ)) ^ 2 := by
    intro z s hz k hk_sum
    let b : Fin 3 → ℝ := fun j => s - a j + (k j : ℝ)
    have hb_sum : (∑ j, b j) = 0 := by
      simp only [b, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ha_sum, sub_zero]
      push_cast
      linarith
    have hxz_mat : (x⁻¹ * z.val).val = angleMatrix u b := by
      have hx_inv : (x⁻¹).val = angleMatrix u (fun j => -a j) := by
        have h1 : (x⁻¹).val = star x.val := rfl
        rw [h1, hx_eq, star_angleMatrix]
      have hscal : phase s • (1 : Matrix (Fin 3) (Fin 3) ℂ) = angleMatrix u (fun _ => s) := by
        simp only [angleMatrix]
        have hdiag : Matrix.diagonal (fun _ : Fin 3 => phase s) =
            phase s • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          ext p q
          by_cases hpq : p = q <;> simp [hpq]
        rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, u3_mul_star_self]
      calc (x⁻¹ * z.val).val = (x⁻¹).val * z.val.val := rfl
        _ = angleMatrix u (fun j => -a j) * angleMatrix u (fun _ => s) := by
            rw [hx_inv, hz, hscal]
        _ = angleMatrix u (fun j => -a j + s) := angleMatrix_add u _ _
        _ = angleMatrix u b := by
            simp only [angleMatrix]
            congr 2
            ext j p
            by_cases hjp : j = p
            · subst hjp
              simp only [Matrix.diagonal_apply_eq, b]
              rw [show -a j + s = s - a j by ring, phase_add_int]
            · simp [hjp]
    have hb_mem : ∑ j, b j ^ 2 ∈ angleLengths (x⁻¹ * z.val) :=
      ⟨u, b, hb_sum, hxz_mat, rfl⟩
    have hdist_z : m.dist x z.val ^ 2 ≤ ∑ j, b j ^ 2 := (hm x z.val).2 hb_mem
    have hcell_z : m.dist x 1 ≤ m.dist x z.val := hx z
    have hsq_le : m.dist x 1 ^ 2 ≤ m.dist x z.val ^ 2 :=
      pow_le_pow_left₀ (@dist_nonneg _ m.toPseudoMetricSpace x 1) hcell_z 2
    linarith
  have ha_sum3 : a 0 + a 1 + a 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using ha_sum
  have h_lower : -(1 / 3 : ℝ) ≤ a i := by
    let k : Fin 3 → ℤ := fun j => if j = i then -1 else 0
    have hk : 3 * (1 / 3 : ℝ) + ∑ j, (k j : ℝ) = 0 := by
      fin_cases i <;> simp [k]
    have hle := hshift_bound z₁ (1 / 3) hz₁ k hk
    fin_cases i <;> dsimp [k] at hle ⊢ <;> simp [Fin.sum_univ_three] at hle
    · have hid : (3⁻¹ - a 0 + -1) ^ 2 + (3⁻¹ - a 1) ^ 2 + (3⁻¹ - a 2) ^ 2 -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = 2 * a 0 + 2 / 3 := by
        linear_combination -(2 / 3 : ℝ) * ha_sum3
      linarith
    · have hid : (3⁻¹ - a 0) ^ 2 + (3⁻¹ - a 1 + -1) ^ 2 + (3⁻¹ - a 2) ^ 2 -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = 2 * a 1 + 2 / 3 := by
        linear_combination -(2 / 3 : ℝ) * ha_sum3
      linarith
    · have hid : (3⁻¹ - a 0) ^ 2 + (3⁻¹ - a 1) ^ 2 + (3⁻¹ - a 2 + -1) ^ 2 -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = 2 * a 2 + 2 / 3 := by
        linear_combination -(2 / 3 : ℝ) * ha_sum3
      linarith
  have h_upper : a i ≤ 1 / 3 := by
    let k : Fin 3 → ℤ := fun j => if j = i then 1 else 0
    have hk : 3 * (-1 / 3 : ℝ) + ∑ j, (k j : ℝ) = 0 := by
      fin_cases i <;> simp [k] <;> norm_num
    have hle := hshift_bound z₂ (-1 / 3) hz₂ k hk
    fin_cases i <;> dsimp [k] at hle ⊢ <;> simp [Fin.sum_univ_three] at hle
    · have hid : (-3⁻¹ - a 0 + 1) ^ 2 + (-3⁻¹ - a 1) ^ 2 + (-3⁻¹ - a 2) ^ 2 -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = -2 * a 0 + 2 / 3 := by
        linear_combination (2 / 3 : ℝ) * ha_sum3
      linarith
    · have hid : (-3⁻¹ - a 0) ^ 2 + (-3⁻¹ - a 1 + 1) ^ 2 + (-3⁻¹ - a 2) ^ 2 -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = -2 * a 1 + 2 / 3 := by
        linear_combination (2 / 3 : ℝ) * ha_sum3
      linarith
    · have hid : (-3⁻¹ - a 0) ^ 2 + (-3⁻¹ - a 1) ^ 2 + (-3⁻¹ - a 2 + 1) ^ 2 -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = -2 * a 2 + 2 / 3 := by
        linear_combination (2 / 3 : ℝ) * ha_sum3
      linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

end AngleBound

section LogMatrixAndContraction

lemma slitPlane_segment (t : ℝ) (ht : |t| ≤ 1 / 3) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - (s : ℂ)) + (s : ℂ) * phase t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne t 0 with rfl | ht0
  · left
    simp [phase_zero]
  · rcases hs.1.eq_or_lt with hs0 | hs_pos
    · left
      rw [← hs0]
      simp
    · right
      have him : ((1 - (s : ℂ)) + (s : ℂ) * phase t).im = s * Real.sin (2 * Real.pi * t) := by
        rw [phase]
        simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero,
          Complex.mul_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        ring
      rw [him]
      refine mul_ne_zero hs_pos.ne' ?_
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · have h1 : 2 * Real.pi * t < 0 := by nlinarith
        have h2 : -Real.pi < 2 * Real.pi * t := by
          have : -(1 / 3 : ℝ) ≤ t := (abs_le.mp ht).1
          nlinarith
        exact (Real.sin_neg_of_neg_of_neg_pi_lt h1 h2).ne
      · have h1 : 0 < 2 * Real.pi * t := by nlinarith
        have h2 : 2 * Real.pi * t < Real.pi := by
          have : t ≤ 1 / 3 := (abs_le.mp ht).2
          nlinarith
        exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

lemma seg_entry_ne_zero (t : ℝ) (ht : |t| ≤ 1 / 3) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - (s : ℂ)) + (s : ℂ) * phase t ≠ 0 := by
  intro h0
  have hmem := slitPlane_segment t ht hs
  rw [h0] at hmem
  exact Complex.zero_notMem_slitPlane hmem

noncomputable def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

lemma clamp01_mem (s : ℝ) : clamp01 s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp01 s = s := by
  simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

noncomputable def segMatrix (M : Matrix (Fin 3) (Fin 3) ℂ) (s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (1 - (s : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (s : ℂ) • M

noncomputable def logIntegrand (M : Matrix (Fin 3) (Fin 3) ℂ) (s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (M - 1) * (segMatrix M (clamp01 s))⁻¹

noncomputable def logMatrix (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => ∫ s in (0 : ℝ)..1, logIntegrand M s i j

lemma segMatrix_angleMatrix (u : U3) (a : Fin 3 → ℝ) (s : ℝ) :
    segMatrix (angleMatrix u a) s =
      u.val * Matrix.diagonal (fun j => (1 - (s : ℂ)) + (s : ℂ) * phase (a j)) * star u.val := by
  simp only [segMatrix, angleMatrix]
  have hdiag1 : Matrix.diagonal (fun _ : Fin 3 => 1 - (s : ℂ)) =
      (1 - (s : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext p q
    by_cases hpq : p = q <;> simp [hpq]
  have h1 : (1 - (s : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      u.val * Matrix.diagonal (fun _ => 1 - (s : ℂ)) * star u.val := by
    rw [hdiag1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, u3_mul_star_self]
  have h2 : (s : ℂ) • (u.val * Matrix.diagonal (fun j => phase (a j)) * star u.val) =
      u.val * Matrix.diagonal (fun j => (s : ℂ) * phase (a j)) * star u.val := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

lemma det_segMatrix_ne_zero (u : U3) (a : Fin 3 → ℝ) (ha : ∀ j, |a j| ≤ 1 / 3)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (segMatrix (angleMatrix u a) s).det ≠ 0 := by
  rw [segMatrix_angleMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hdetU : u.val.det * (star u.val).det = 1 := by
    rw [← Matrix.det_mul, u3_mul_star_self, Matrix.det_one]
  rw [mul_comm (u.val.det * _) _, ← mul_assoc, mul_comm (star u.val).det u.val.det, hdetU, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => seg_entry_ne_zero (a j) (ha j) hs

lemma segMatrix_inv_angleMatrix (u : U3) (a : Fin 3 → ℝ) (ha : ∀ j, |a j| ≤ 1 / 3)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (segMatrix (angleMatrix u a) s)⁻¹ =
      u.val * Matrix.diagonal (fun j => ((1 - (s : ℂ)) + (s : ℂ) * phase (a j))⁻¹) * star u.val := by
  apply Matrix.inv_eq_right_inv
  rw [segMatrix_angleMatrix, conj_u3_inv_mul, Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal
      (fun j => ((1 - (s : ℂ)) + (s : ℂ) * phase (a j)) *
        ((1 - (s : ℂ)) + (s : ℂ) * phase (a j))⁻¹) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (seg_entry_ne_zero (a j) (ha j) hs)
  rw [hdiag1, Matrix.mul_one, u3_mul_star_self]

lemma continuous_logMatrix {X : Type*} [TopologicalSpace X] (f : X → Matrix (Fin 3) (Fin 3) ℂ)
    (hf : Continuous f)
    (hdet : ∀ x s, s ∈ Set.Icc (0 : ℝ) 1 → (segMatrix (f x) s).det ≠ 0) :
    Continuous fun x => logMatrix (f x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hs1 : Continuous fun p : X × ℝ => 1 - (clamp01 p.2 : ℂ) :=
    continuous_const.sub (Complex.continuous_ofReal.comp (continuous_clamp01.comp continuous_snd))
  have hs2 : Continuous fun p : X × ℝ => (clamp01 p.2 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_clamp01.comp continuous_snd)
  have hseg : Continuous fun p : X × ℝ => segMatrix (f p.1) (clamp01 p.2) :=
    (hs1.smul (continuous_const : Continuous fun _ : X × ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ))).add
      (hs2.smul (hf.comp continuous_fst))
  have hinv : Continuous fun p : X × ℝ => (segMatrix (f p.1) (clamp01 p.2))⁻¹ := by
    have hformula : (fun p : X × ℝ => (segMatrix (f p.1) (clamp01 p.2))⁻¹) =
        fun p : X × ℝ => (segMatrix (f p.1) (clamp01 p.2)).det⁻¹ •
          (segMatrix (f p.1) (clamp01 p.2)).adjugate := by
      ext p a b
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hformula]
    have hdet_inv : Continuous fun p : X × ℝ => (segMatrix (f p.1) (clamp01 p.2)).det⁻¹ :=
      Continuous.inv₀ hseg.matrix_det fun p => hdet p.1 (clamp01 p.2) (clamp01_mem p.2)
    exact hdet_inv.smul hseg.matrix_adjugate
  have hint : Continuous (Function.uncurry fun x s => logIntegrand (f x) s i j) := by
    have hmat : Continuous fun p : X × ℝ => (f p.1 - 1) * (segMatrix (f p.1) (clamp01 p.2))⁻¹ :=
      ((hf.comp continuous_fst).sub continuous_const).matrix_mul hinv
    exact ((continuous_apply j).comp (continuous_apply i)).comp hmat
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint 0 1

lemma logMatrix_angleMatrix (u : U3) (a : Fin 3 → ℝ) (ha : ∀ j, |a j| ≤ 1 / 3) :
    logMatrix (angleMatrix u a) =
      u.val * Matrix.diagonal (fun j => ((2 * Real.pi * a j : ℝ) : ℂ) * Complex.I) * star u.val := by
  ext i j
  let g : Fin 3 → ℝ → ℂ := fun k s =>
    (phase (a k) - 1) / ((1 - (s : ℂ)) + (s : ℂ) * phase (a k))
  have hg_cont : ∀ k : Fin 3, ContinuousOn (g k) (Set.uIcc 0 1) := by
    intro k
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    · intro s hs
      exact seg_entry_ne_zero (a k) (ha k) hs
  have hcongr : Set.EqOn (fun s => logIntegrand (angleMatrix u a) s i j)
      (fun s => ∑ k : Fin 3, u.val i k * g k s * (star u.val) k j) (Set.uIcc 0 1) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    dsimp [logIntegrand]
    rw [clamp01_of_mem hs, segMatrix_inv_angleMatrix u a ha hs]
    have hsub : angleMatrix u a - 1 =
        u.val * Matrix.diagonal (fun k => phase (a k) - 1) * star u.val := by
      simp only [angleMatrix]
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          u.val * Matrix.diagonal (fun _ => (1 : ℂ)) * star u.val := by
        rw [Matrix.diagonal_one, Matrix.mul_one, u3_mul_star_self]
      conv_lhs => rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have hprod : (angleMatrix u a - 1) *
        (u.val * Matrix.diagonal (fun k => ((1 - (s : ℂ)) + (s : ℂ) * phase (a k))⁻¹) * star u.val) =
        u.val * Matrix.diagonal (fun k => g k s) * star u.val := by
      rw [hsub, conj_u3_inv_mul, Matrix.diagonal_mul_diagonal]
      dsimp [g]
      simp_rw [div_eq_mul_inv]
    rw [hprod, Matrix.mul_assoc]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
  have hint_g : ∀ k : Fin 3, IntervalIntegrable (g k) MeasureTheory.volume 0 1 :=
    fun k => (hg_cont k).intervalIntegrable
  have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      IntervalIntegrable (fun s => u.val i k * g k s * (star u.val) k j) MeasureTheory.volume 0 1 :=
    fun k _ => ((hint_g k).const_mul (u.val i k)).mul_const ((star u.val) k j)
  have hval : ∀ k : Fin 3, ∫ s in (0 : ℝ)..1, g k s =
      ((2 * Real.pi * a k : ℝ) : ℂ) * Complex.I := by
    intro k
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.log ((1 - (t : ℂ)) + (t : ℂ) * phase (a k))) (g k s) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hlin : HasDerivAt (fun w : ℂ => 1 - w + w * phase (a k)) (phase (a k) - 1) (s : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) (s : ℂ) :=
          (hasDerivAt_id (s : ℂ)).const_sub 1
        have h2 : HasDerivAt (fun w : ℂ => w * phase (a k)) (1 * phase (a k)) (s : ℂ) :=
          (hasDerivAt_id (s : ℂ)).mul_const (phase (a k))
        exact (h1.add h2).congr_deriv (by ring)
      have hlog : HasDerivAt Complex.log ((1 - (s : ℂ)) + (s : ℂ) * phase (a k))⁻¹
          ((1 - (s : ℂ)) + (s : ℂ) * phase (a k)) :=
        Complex.hasDerivAt_log (slitPlane_segment (a k) (ha k) hs)
      have hcomp := (hlog.comp (s : ℂ) hlin).comp_ofReal
      refine hcomp.congr_deriv ?_
      dsimp [g]
      rw [div_eq_inv_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_g k)]
    simp only [Complex.ofReal_one, sub_self, zero_add, one_mul, Complex.ofReal_zero,
      sub_zero, zero_mul, add_zero, Complex.log_one]
    rw [phase, Complex.log_exp]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      have hle : -(1 / 3 : ℝ) ≤ a k := (abs_le.mp (ha k)).1
      have hpi := Real.pi_pos
      nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      have hle : a k ≤ 1 / 3 := (abs_le.mp (ha k)).2
      have hpi := Real.pi_pos
      nlinarith
  dsimp [logMatrix]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum hint_term]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hval]
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

lemma exp_smul_logMatrix (u : U3) (a : Fin 3 → ℝ) (ha : ∀ j, |a j| ≤ 1 / 3) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • logMatrix (angleMatrix u a)) =
      angleMatrix u (fun j => t * a j) := by
  rw [logMatrix_angleMatrix u a ha]
  have hsmul : (t : ℂ) • (u.val * Matrix.diagonal (fun j => ((2 * Real.pi * a j : ℝ) : ℂ) * Complex.I) * star u.val) =
      u.val * Matrix.diagonal (fun j => ((2 * Real.pi * (t * a j) : ℝ) : ℂ) * Complex.I) * u.val⁻¹ := by
    have hinv : star u.val = u.val⁻¹ := (Matrix.inv_eq_right_inv (u3_mul_star_self u)).symm
    rw [← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · simp [hjk]
  have hunit : IsUnit u.val := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.UnitaryGroup.det_isUnit u)
  rw [hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal]
  have hinv : u.val⁻¹ = star u.val := Matrix.inv_eq_right_inv (u3_mul_star_self u)
  rw [hinv]
  simp only [angleMatrix]
  congr 2
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.diagonal_apply_eq, phase, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 3 => ℂ) j) (continuous_apply j) _
  · simp [hjk]

end LogMatrixAndContraction

section MainProof

lemma dist_left_invariant (m : MetricSpace SU3) (hm : IsFrobeniusDistance m) (g x y : SU3) :
    m.dist (g * x) (g * y) = m.dist x y := by
  have hmul : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g y, inv_mul_cancel, one_mul]
  have h1 : IsLeast (angleLengths (x⁻¹ * y)) (m.dist (g * x) (g * y) ^ 2) := by
    simpa [hmul] using hm (g * x) (g * y)
  have h2 : IsLeast (angleLengths (x⁻¹ * y)) (m.dist x y ^ 2) := hm x y
  have hsq : m.dist (g * x) (g * y) ^ 2 = m.dist x y ^ 2 := h1.unique h2
  nlinarith [@dist_nonneg _ m.toPseudoMetricSpace (g * x) (g * y),
    @dist_nonneg _ m.toPseudoMetricSpace x y]

lemma cell_one_simplyConnected (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (hH : IsCentralTripleCover H) :
    SimplyConnectedSpace (cell m H 1) := by
  rcases exists_scalar_cube_roots_in_subgroup H hH with ⟨z₁, z₂, hz₁, hz₂⟩
  have h1_mem : (1 : SU3) ∈ cell m H 1 := fun h => by
    change m.dist 1 1 ≤ m.dist 1 h.val
    rw [@dist_self _ m.toPseudoMetricSpace (1 : SU3)]
    exact @dist_nonneg _ m.toPseudoMetricSpace (1 : SU3) h.val
  let base : cell m H 1 := ⟨1, h1_mem⟩
  have hlog_cont : Continuous fun x : cell m H 1 => logMatrix x.val.val := by
    refine continuous_logMatrix (fun x : cell m H 1 => x.val.val)
      (continuous_subtype_val.comp continuous_subtype_val) ?_
    intro x s hs
    rcases exists_angles_le_one_third m hm H z₁ z₂ hz₁ hz₂ x.prop with ⟨u, a, _, hx_eq, _, ha⟩
    rw [hx_eq]
    exact det_segMatrix_ne_zero u a ha hs
  let Hmat : unitInterval × cell m H 1 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun p => NormedSpace.exp ((p.1.val : ℂ) • logMatrix p.2.val.val)
  have hHmat_cont : Continuous Hmat := by
    have hexp : Continuous (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) := by
      open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous
    have hs : Continuous fun p : unitInterval × cell m H 1 => (p.1.val : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact hexp.comp (hs.smul (hlog_cont.comp continuous_snd))
  have hH_mem : ∀ (t : unitInterval) (x : cell m H 1), Hmat (t, x) ∈ SU3 := by
    intro t x
    rcases exists_angles_le_one_third m hm H z₁ z₂ hz₁ hz₂ x.prop with
      ⟨u, a, ha_sum, hx_eq, _, ha⟩
    change NormedSpace.exp (((t : ℝ) : ℂ) • logMatrix x.val.val) ∈ SU3
    rw [hx_eq, exp_smul_logMatrix u a ha (t : ℝ)]
    refine angleMatrix_mem_SU3 u (fun j => (t : ℝ) * a j) ?_
    simp_rw [← Finset.mul_sum, ha_sum, mul_zero]
  let Hsu3 : unitInterval × cell m H 1 → SU3 := fun p => ⟨Hmat p, hH_mem p.1 p.2⟩
  have hHsu3_cont : Continuous Hsu3 := hHmat_cont.subtype_mk _
  have hH_cell : ∀ (t : unitInterval) (x : cell m H 1), Hsu3 (t, x) ∈ cell m H 1 := by
    intro t x h
    rcases exists_angles_le_one_third m hm H z₁ z₂ hz₁ hz₂ x.prop with
      ⟨u, a, ha_sum, hx_eq, hdist_sq, ha⟩
    let y : SU3 := Hsu3 (t, x)
    change m.dist y 1 ≤ m.dist y h.val
    have hy_eq : y.val = angleMatrix u (fun j => (t : ℝ) * a j) := by
      change NormedSpace.exp (((t : ℝ) : ℂ) • logMatrix x.val.val) = _
      rw [hx_eq, exp_smul_logMatrix u a ha (t : ℝ)]
    have hy1_sq : m.dist y 1 ^ 2 ≤ ((t : ℝ) * m.dist x.val 1) ^ 2 := by
      have hy1_mat : (y⁻¹ * 1).val = angleMatrix u (fun j => -((t : ℝ) * a j)) := by
        have hinv : (y⁻¹).val = star y.val := rfl
        rw [mul_one, hinv, hy_eq, star_angleMatrix]
      have hb_sum : (∑ j, -((t : ℝ) * a j)) = 0 := by
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ha_sum, mul_zero, neg_zero]
      have hb_mem : ((t : ℝ) * m.dist x.val 1) ^ 2 ∈ angleLengths (y⁻¹ * 1) := by
        refine ⟨u, fun j => -((t : ℝ) * a j), hb_sum, hy1_mat, ?_⟩
        simp_rw [neg_sq, mul_pow, ← Finset.mul_sum, ← hdist_sq]
      exact (hm y 1).2 hb_mem
    have hy1 : m.dist y 1 ≤ (t : ℝ) * m.dist x.val 1 := by
      nlinarith [@dist_nonneg _ m.toPseudoMetricSpace y 1,
        mul_nonneg t.prop.1 (@dist_nonneg _ m.toPseudoMetricSpace x.val 1)]
    have hxy_sq : m.dist x.val y ^ 2 ≤ ((1 - (t : ℝ)) * m.dist x.val 1) ^ 2 := by
      have hxy_mat : (x.val⁻¹ * y).val = angleMatrix u (fun j => ((t : ℝ) - 1) * a j) := by
        have hinv : (x.val⁻¹).val = star x.val.val := rfl
        change (x.val⁻¹).val * y.val = _
        rw [hinv, hx_eq, hy_eq, star_angleMatrix, angleMatrix_add]
        congr 2
        ext j
        ring
      have hc_sum : (∑ j, ((t : ℝ) - 1) * a j) = 0 := by
        simp_rw [← Finset.mul_sum, ha_sum, mul_zero]
      have hc_mem : ((1 - (t : ℝ)) * m.dist x.val 1) ^ 2 ∈ angleLengths (x.val⁻¹ * y) := by
        refine ⟨u, fun j => ((t : ℝ) - 1) * a j, hc_sum, hxy_mat, ?_⟩
        simp_rw [mul_pow, ← Finset.mul_sum, ← hdist_sq]
        ring
      exact (hm x.val y).2 hc_mem
    have hxy : m.dist x.val y ≤ (1 - (t : ℝ)) * m.dist x.val 1 := by
      nlinarith [@dist_nonneg _ m.toPseudoMetricSpace x.val y,
        mul_nonneg (sub_nonneg.mpr t.prop.2) (@dist_nonneg _ m.toPseudoMetricSpace x.val 1)]
    have hsum : (t : ℝ) * m.dist x.val 1 + (1 - (t : ℝ)) * m.dist x.val 1 = m.dist x.val 1 := by ring
    have htri1 : m.dist x.val 1 ≤ m.dist x.val y + m.dist y 1 :=
      @dist_triangle _ m.toPseudoMetricSpace x.val y 1
    have htrih : m.dist x.val h.val ≤ m.dist x.val y + m.dist y h.val :=
      @dist_triangle _ m.toPseudoMetricSpace x.val y h.val
    have hx_h : m.dist x.val 1 ≤ m.dist x.val h.val := x.prop h
    linarith only [hy1, hxy, hsum, htri1, htrih, hx_h]
  let Hmap : C(unitInterval × cell m H 1, cell m H 1) :=
    ⟨fun p => ⟨Hsu3 p, hH_cell p.1 p.2⟩, hHsu3_cont.subtype_mk _⟩
  have h_homotopy : (ContinuousMap.const (cell m H 1) base).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨Hmap, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change NormedSpace.exp (((0 : ℝ) : ℂ) • logMatrix x.val.val) = (1 : Matrix (Fin 3) (Fin 3) ℂ)
      simp [NormedSpace.exp_zero]
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      rcases exists_angles_le_one_third m hm H z₁ z₂ hz₁ hz₂ x.prop with ⟨u, a, _, hx_eq, _, ha⟩
      change NormedSpace.exp (((1 : ℝ) : ℂ) • logMatrix x.val.val) = x.val.val
      rw [hx_eq, exp_smul_logMatrix u a ha 1]
      simp
  have h_contractible : ContractibleSpace (cell m H 1) :=
    (_root_.contractible_iff_id_nullhomotopic (cell m H 1)).mpr ⟨base, h_homotopy.symm⟩
  exact SimplyConnectedSpace.ofContractible _

end MainProof

end OMA.P_mo_501779

theorem OMA.solution : type_of% @OMA.S_mo_501779.main := by
  intro m hm H hH c
  let Lc : OMA.S_mo_501779.SU3 ≃ₜ OMA.S_mo_501779.SU3 :=
    { toFun := fun x => c.val * x
      invFun := fun y => c.val⁻¹ * y
      left_inv := fun x => inv_mul_cancel_left c.val x
      right_inv := fun y => mul_inv_cancel_left c.val y
      continuous_toFun :=
        (continuous_const.matrix_mul
          (continuous_subtype_val : Continuous fun x : OMA.S_mo_501779.SU3 => x.val)).subtype_mk _
      continuous_invFun :=
        (continuous_const.matrix_mul
          (continuous_subtype_val : Continuous fun x : OMA.S_mo_501779.SU3 => x.val)).subtype_mk _ }
  have himage : Lc '' OMA.S_mo_501779.cell m H 1 = OMA.S_mo_501779.cell m H c := by
    ext y
    simp only [Set.mem_image, OMA.S_mo_501779.cell, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ h
      change m.dist (c.val * x) c.val ≤ m.dist (c.val * x) h.val
      have h1 : m.dist (c.val * x) c.val = m.dist x 1 := by
        simpa [mul_one] using OMA.P_mo_501779.dist_left_invariant m hm c.val x 1
      have h2 : m.dist (c.val * x) h.val = m.dist x (c⁻¹ * h).val := by
        have hc : (c.val * (c⁻¹ * h).val : OMA.S_mo_501779.SU3) = h.val := by
          change c.val * (c.val⁻¹ * h.val) = h.val
          exact mul_inv_cancel_left c.val h.val
        rw [← hc]
        exact OMA.P_mo_501779.dist_left_invariant m hm c.val x (c⁻¹ * h).val
      rw [h1, h2]
      exact hx (c⁻¹ * h)
    · intro hy
      refine ⟨c.val⁻¹ * y, fun h => ?_, mul_inv_cancel_left c.val y⟩
      change m.dist (c.val⁻¹ * y) 1 ≤ m.dist (c.val⁻¹ * y) h.val
      have h1 : m.dist (c.val⁻¹ * y) 1 = m.dist y c.val := by
        rw [← OMA.P_mo_501779.dist_left_invariant m hm c.val⁻¹ y c.val, inv_mul_cancel]
      have h2 : m.dist (c.val⁻¹ * y) h.val = m.dist y (c * h).val := by
        have hch : (c.val⁻¹ * (c * h).val : OMA.S_mo_501779.SU3) = h.val := by
          change c.val⁻¹ * (c.val * h.val) = h.val
          exact inv_mul_cancel_left c.val h.val
        conv_lhs => rw [← hch]
        exact OMA.P_mo_501779.dist_left_invariant m hm c.val⁻¹ y (c * h).val
      rw [h1, h2]
      exact hy (c * h)
  have hsc1 : IsSimplyConnected (OMA.S_mo_501779.cell m H 1) :=
    OMA.P_mo_501779.cell_one_simplyConnected m hm H hH
  rw [← himage] at *
  exact (Lc.isSimplyConnected_image.mpr hsc1).simplyConnectedSpace
