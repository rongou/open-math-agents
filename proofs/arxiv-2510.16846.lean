import OMAStatements.S_arxiv_2510_16846

namespace OMA.S_arxiv_2510_16846.Disproof

open OMA.S_arxiv_2510_16846
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private def A0 : M2 := !![182, 84; 39, 18]
private def A1 : M2 := !![182, -84; -39, 18]
private def P0 : M2 := !![169, 78; 78, 36]
private def P1 : M2 := !![169, -78; -78, 36]
private def B0 : M2 := !![13, 6; 0, 0]
private def B1 : M2 := !![13, -6; 0, 0]

private lemma q1 : P0 = B0.conjTranspose * B0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P0, B0, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num

private lemma q2 : P1 = B1.conjTranspose * B1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P1, B1, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num

private lemma q3 : star A0 * A0 = P0 * P0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A0, P0, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      map_ofNat] <;>
    norm_num

private lemma q4 : star A1 * A1 = P1 * P1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A1, P1, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      map_ofNat] <;>
    norm_num

private lemma q5 : CFC.abs A0 = P0 := by
  have z38 : (0 : M2) ≤ P0 := by
    rw [Matrix.nonneg_iff_posSemidef, q1]
    exact Matrix.posSemidef_conjTranspose_mul_self B0
  show CFC.sqrt (star A0 * A0) = P0
  rw [q3]
  exact CFC.sqrt_mul_self P0 z38

private lemma q6 : CFC.abs A1 = P1 := by
  have z39 : (0 : M2) ≤ P1 := by
    rw [Matrix.nonneg_iff_posSemidef, q2]
    exact Matrix.posSemidef_conjTranspose_mul_self B1
  show CFC.sqrt (star A1 * A1) = P1
  rw [q4]
  exact CFC.sqrt_mul_self P1 z39

private lemma q7 {p d0 d1 : ℝ} (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    schatten p !![(d0 : ℂ), 0; 0, (d1 : ℂ)] =
      (d0 ^ p + d1 ^ p) ^ (1 / p) := by
  set D : M2 := !![(d0 : ℂ), 0; 0, (d1 : ℂ)]
  set H : M2 := D.conjTranspose * D
  have hH : H.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self D).isHermitian
  set μ0 : ℝ := hH.eigenvalues 0
  set μ1 : ℝ := hH.eigenvalues 1
  have z2 : H = !![((d0 ^ 2 : ℝ) : ℂ), 0; 0, ((d1 ^ 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, D, Matrix.mul_apply, Matrix.conjTranspose_apply, sq]
  have z37 : H.trace = (μ0 : ℂ) + (μ1 : ℂ) := by
    have h := hH.trace_eq_sum_eigenvalues
    simpa [Fin.sum_univ_two, μ0, μ1] using h
  have z22 : H.det = (μ0 : ℂ) * (μ1 : ℂ) := by
    have h := hH.det_eq_prod_eigenvalues
    simpa [Fin.prod_univ_two, μ0, μ1] using h
  have z44 : μ0 + μ1 = d0 ^ 2 + d1 ^ 2 := by
    have h1 : H.trace = ((d0 ^ 2 + d1 ^ 2 : ℝ) : ℂ) := by
      rw [z2, Matrix.trace_fin_two]
      simp
    have h2 : ((μ0 + μ1 : ℝ) : ℂ) = ((d0 ^ 2 + d1 ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, ← z37, h1]
    exact Complex.ofReal_injective h2
  have z32 : μ0 * μ1 = d0 ^ 2 * d1 ^ 2 := by
    have h1 : H.det = ((d0 ^ 2 * d1 ^ 2 : ℝ) : ℂ) := by
      rw [z2, Matrix.det_fin_two]
      simp
    have h2 : ((μ0 * μ1 : ℝ) : ℂ) = ((d0 ^ 2 * d1 ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← z22, h1]
    exact Complex.ofReal_injective h2
  have z16 : (μ0 = d0 ^ 2 ∧ μ1 = d1 ^ 2) ∨ (μ0 = d1 ^ 2 ∧ μ1 = d0 ^ 2) := by
    have z26 : (μ0 - d0 ^ 2) * (μ0 - d1 ^ 2) = 0 := by
      calc (μ0 - d0 ^ 2) * (μ0 - d1 ^ 2)
          = μ0 ^ 2 - (d0 ^ 2 + d1 ^ 2) * μ0 + d0 ^ 2 * d1 ^ 2 := by ring
        _ = μ0 ^ 2 - (μ0 + μ1) * μ0 + μ0 * μ1 := by rw [← z44, ← z32]
        _ = 0 := by ring
    rcases mul_eq_zero.mp z26 with h0 | h1
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have z36 :
      (Real.sqrt μ0) ^ p + (Real.sqrt μ1) ^ p = d0 ^ p + d1 ^ p := by
    rcases z16 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, Real.sqrt_sq hd0, Real.sqrt_sq hd1]
    · rw [h0, h1, Real.sqrt_sq hd1, Real.sqrt_sq hd0, add_comm]
  unfold schatten
  have z27 :
      (∑ i : Fin 2,
          Real.rpow (Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self D).isHermitian.eigenvalues i)) p) =
        d0 ^ p + d1 ^ p := by
    simpa [Fin.sum_univ_two, H, hH, μ0, μ1] using z36
  exact congr_arg (fun z : ℝ => z ^ (1 / p)) z27

private lemma q8 : A0 + A1 = !![((364 : ℝ) : ℂ), 0; 0, ((36 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, A1] <;> norm_num

private lemma q9 : P0 + P1 = !![((338 : ℝ) : ℂ), 0; 0, ((72 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P0, P1] <;> norm_num

private lemma q10 {a : ℝ} (ha : 0 ≤ a) :
    a ^ (4 / 3 : ℝ) = a * a ^ (1 / 3 : ℝ) := by
  have h1 : (4 / 3 : ℝ) = 1 + 1 / 3 := by norm_num
  rw [h1, Real.rpow_add' ha (by norm_num), Real.rpow_one]

private lemma q11 {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma q12 {a r : ℝ} (ha : 0 ≤ a) (h : r ^ 3 < a) :
    r < a ^ (1 / 3 : ℝ) := by
  by_contra hle
  have z35 : a ^ (1 / 3 : ℝ) ≤ r := le_of_not_gt hle
  have z0 : (a ^ (1 / 3 : ℝ)) ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg ha _) z35 3
  rw [q11 ha] at z0
  linarith

private lemma q13 {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : a < r ^ 3) :
    a ^ (1 / 3 : ℝ) < r := by
  by_contra hge
  have z34 : r ≤ a ^ (1 / 3 : ℝ) := le_of_not_gt hge
  have z0 : r ^ 3 ≤ (a ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hr z34 3
  rw [q11 ha] at z0
  linarith

private lemma q14 {x : ℝ} (hx : 0 < x) (heq : x ^ (4 / 3 : ℝ) = 2 * x + 1) :
    x < 47 / 5 := by
  have z54 : x ^ 4 = (2 * x + 1) ^ 3 := by
    have h1 : (x ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [← h1, heq]
  by_contra hge
  have hy : 0 ≤ x - 47 / 5 := by linarith
  have z51 : 0 < x ^ 4 - (2 * x + 1) ^ 3 := by
    set y : ℝ := x - 47 / 5
    have z45 : x = y + 47 / 5 := by dsimp [y]; ring
    rw [z45]
    have z33 :
        (y + 47 / 5) ^ 4 - (2 * (y + 47 / 5) + 1) ^ 3 =
          y ^ 4 + (148 / 5) * y ^ 3 + (14628 / 50) * y ^ 2 + (121262 / 125) * y + 28186 / 625 := by
      ring
    rw [z33]
    have h1 : 0 ≤ y ^ 4 := by positivity
    have h2 : 0 ≤ y ^ 3 := pow_nonneg hy 3
    have h3 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  linarith

private lemma main_disproof : ¬ (type_of% @OMA.S_arxiv_2510_16846.main) := by
  intro z23
  obtain ⟨x, hx_pos, hx_eq, hc_least⟩ := z23 (4 / 3 : ℝ) (by norm_num) 2 (le_refl 2)
  have z4 : x ^ (4 / 3 : ℝ) = 2 * x + 1 := by
    change x ^ (4 / 3 : ℝ) = 2 * x + (((2 : ℕ) : ℝ) - 1) at hx_eq
    norm_num at hx_eq
    exact hx_eq
  have z47 : x < 47 / 5 := q14 hx_pos z4
  set c : ℝ :=
    Real.sqrt (x * (x + (((2 : ℕ) : ℝ) - 1))) /
      Real.rpow (Real.rpow x (4 / 3 : ℝ) + (((2 : ℕ) : ℝ) - 1)) (1 / (4 / 3 : ℝ))
  have z5 :
      schatten (4 / 3 : ℝ) (∑ i : Fin 2, (![A0, A1] : Fin 2 → M2) i) ≤
        c * schatten (4 / 3 : ℝ) (∑ i : Fin 2, CFC.abs ((![A0, A1] : Fin 2 → M2) i)) :=
    hc_least.1 2 (by norm_num) ![A0, A1]
  have z28 : (∑ i : Fin 2, (![A0, A1] : Fin 2 → M2) i) = !![((364 : ℝ) : ℂ), 0; 0, ((36 : ℝ) : ℂ)] := by
    simpa [Fin.sum_univ_two] using q8
  have z9 :
      (∑ i : Fin 2, CFC.abs ((![A0, A1] : Fin 2 → M2) i)) = !![((338 : ℝ) : ℂ), 0; 0, ((72 : ℝ) : ℂ)] := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, q5, q6]
    exact q9
  rw [z28, z9, q7 (by norm_num) (by norm_num),
    q7 (by norm_num) (by norm_num)] at z5
  -- Exact expression for c^4 = x^2 / (8 * (x + 1))
  have z40 : c ^ 4 = x ^ 2 / (8 * (x + 1)) := by
    have z29 : 0 < x + 1 := by linarith
    have z7 : Real.rpow x (4 / 3 : ℝ) + (((2 : ℕ) : ℝ) - 1) = 2 * (x + 1) := by
      have : x ^ (4 / 3 : ℝ) = 2 * x + 1 := z4
      change x ^ (4 / 3 : ℝ) + (((2 : ℕ) : ℝ) - 1) = 2 * (x + 1)
      rw [this]; ring
    have z8 : x * (x + (((2 : ℕ) : ℝ) - 1)) = x * (x + 1) := by norm_num
    have z20 : c = Real.sqrt (x * (x + 1)) / (2 * (x + 1)) ^ (3 / 4 : ℝ) := by
      dsimp only [c]
      rw [z8, z7]
      change Real.sqrt (x * (x + 1)) / (2 * (x + 1)) ^ (1 / (4 / 3 : ℝ)) = _
      norm_num
    rw [z20, div_pow]
    have z24 : (Real.sqrt (x * (x + 1))) ^ 4 = (x * (x + 1)) ^ 2 := by
      have z43 : (Real.sqrt (x * (x + 1))) ^ 2 = x * (x + 1) :=
        Real.sq_sqrt (by positivity)
      calc (Real.sqrt (x * (x + 1))) ^ 4 = ((Real.sqrt (x * (x + 1))) ^ 2) ^ 2 := by ring
        _ = (x * (x + 1)) ^ 2 := by rw [z43]
    have z21 : ((2 * (x + 1)) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (2 * (x + 1)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [z24, z21]
    have z18 : x + 1 ≠ 0 := z29.ne'
    field_simp [z18]
    ring
  have z15 : c ^ 4 < 2209 / 2080 := by
    rw [z40]
    have z29 : 0 < x + 1 := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Raise hineq to the 4th power: N^3 ≤ c^4 * D^3
  set N : ℝ := (364 : ℝ) ^ (4 / 3 : ℝ) + (36 : ℝ) ^ (4 / 3 : ℝ)
  set D : ℝ := (338 : ℝ) ^ (4 / 3 : ℝ) + (72 : ℝ) ^ (4 / 3 : ℝ)
  have z3 : 0 < N := add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have z12 : 0 < D := add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have z17 : N ^ 3 ≤ c ^ 4 * D ^ 3 := by
    have z0 := pow_le_pow_left₀ (Real.rpow_nonneg z3.le _) z5 4
    rw [mul_pow] at z0
    have z30 : (N ^ (1 / (4 / 3 : ℝ))) ^ (4 : ℕ) = N ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul z3.le]
      norm_num
    have z31 : (D ^ (1 / (4 / 3 : ℝ))) ^ (4 : ℕ) = D ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul z12.le]
      norm_num
    rw [z30, z31] at z0
    exact z0
  -- Factor out 2^(4/3) from N and D
  set N0 : ℝ := (182 : ℝ) ^ (4 / 3 : ℝ) + (18 : ℝ) ^ (4 / 3 : ℝ)
  set D0 : ℝ := (169 : ℝ) ^ (4 / 3 : ℝ) + (36 : ℝ) ^ (4 / 3 : ℝ)
  have z6 : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have z14 : N = (2 : ℝ) ^ (4 / 3 : ℝ) * N0 := by
    dsimp only [N, N0]
    rw [mul_add, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have z11 : D = (2 : ℝ) ^ (4 / 3 : ℝ) * D0 := by
    dsimp only [D, D0]
    rw [mul_add, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have z42 : N0 ^ 3 ≤ c ^ 4 * D0 ^ 3 := by
    rw [z14, z11, mul_pow, mul_pow] at z17
    have z25 : 0 < ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 := pow_pos z6 3
    have h1 : ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * N0 ^ 3 ≤
        ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * (c ^ 4 * D0 ^ 3) := by linarith
    exact le_of_mul_le_mul_left h1 z25
  -- Bound N0 from below and D0 from above using rational cube bounds
  have z49 : (566 / 100 : ℝ) < (182 : ℝ) ^ (1 / 3 : ℝ) :=
    q12 (by norm_num) (by norm_num)
  have z52 : (262 / 100 : ℝ) < (18 : ℝ) ^ (1 / 3 : ℝ) :=
    q12 (by norm_num) (by norm_num)
  have z48 : (169 : ℝ) ^ (1 / 3 : ℝ) < (553 / 100 : ℝ) :=
    q13 (by norm_num) (by norm_num) (by norm_num)
  have z53 : (36 : ℝ) ^ (1 / 3 : ℝ) < (331 / 100 : ℝ) :=
    q13 (by norm_num) (by norm_num) (by norm_num)
  have z13 : (107728 / 100 : ℝ) < N0 := by
    dsimp only [N0]
    rw [q10 (by norm_num), q10 (by norm_num)]
    linarith
  have z10 : D0 < (105373 / 100 : ℝ) := by
    dsimp only [D0]
    rw [q10 (by norm_num), q10 (by norm_num)]
    linarith
  have z1 : 0 < D0 := add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have z46 : (107728 / 100 : ℝ) ^ 3 < N0 ^ 3 :=
    pow_lt_pow_left₀ z13 (by norm_num) (by norm_num)
  have z19 : D0 ^ 3 < (105373 / 100 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ z10 z1.le (by norm_num)
  have z41 : c ^ 4 * D0 ^ 3 < (2209 / 2080 : ℝ) * (105373 / 100 : ℝ) ^ 3 := by
    have h1 : c ^ 4 * D0 ^ 3 < (2209 / 2080 : ℝ) * D0 ^ 3 :=
      mul_lt_mul_of_pos_right z15 (pow_pos z1 3)
    have h2 : (2209 / 2080 : ℝ) * D0 ^ 3 < (2209 / 2080 : ℝ) * (105373 / 100 : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_left z19 (by norm_num)
    linarith
  have z50 : (2209 / 2080 : ℝ) * (105373 / 100 : ℝ) ^ 3 < (107728 / 100 : ℝ) ^ 3 := by
    norm_num
  linarith

end OMA.S_arxiv_2510_16846.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_16846.main) :=
  OMA.S_arxiv_2510_16846.Disproof.main_disproof
