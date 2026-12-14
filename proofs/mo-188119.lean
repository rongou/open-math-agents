import OMAStatements.S_mo_188119
import Mathlib.Analysis.Matrix.Spectrum

open scoped RealInnerProductSpace

private lemma one_sub_pow_le_mul (x : ℝ) (hx : |x| ≤ 1) :
    ∀ n : ℕ, 1 - x ^ n ≤ (n : ℝ) * (1 - x)
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_mul x hx n
    have h1 : x ≤ 1 := (abs_le.mp hx).2
    have hpow : x ^ n ≤ 1 := by
      calc x ^ n ≤ |x ^ n| := le_abs_self _
        _ = |x| ^ n := abs_pow x n
        _ ≤ 1 ^ n := pow_le_pow_left₀ (abs_nonneg x) hx n
        _ = 1 := one_pow n
    rw [pow_succ]
    push_cast
    nlinarith

private lemma pow_transpose_eq {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.transpose = P) :
    ∀ n : ℕ, (P ^ n).transpose = P ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Matrix.transpose_mul, hP, pow_transpose_eq P hP n, ← pow_succ', ← pow_succ]

private lemma pow_row_sum {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) : ∀ n : ℕ, ∀ i, ∑ j, (P ^ n) i j = 1
  | 0, i => by simp [Matrix.one_apply]
  | n + 1, i => by
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    exact pow_row_sum P hrow n i

private lemma sum_dist_sq_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQt : Q.transpose = Q)
    (hQrow : ∀ i, ∑ j, Q i j = 1) (f : Fin m → H) :
    ∑ i, ∑ j, Q i j * ‖f i - f j‖ ^ 2 =
      2 * ∑ i, ‖f i‖ ^ 2 - 2 * ∑ i, ∑ j, Q i j * ⟪f i, f j⟫ := by
  have hQcol : ∀ j, ∑ i, Q i j = 1 := fun j => by
    have hsym : ∀ i, Q i j = Q j i := fun i => congrFun (congrFun hQt j) i
    simp_rw [hsym]
    exact hQrow j
  have h1 : ∀ i j, Q i j * ‖f i - f j‖ ^ 2 =
      Q i j * ‖f i‖ ^ 2 + Q i j * ‖f j‖ ^ 2 - 2 * (Q i j * ⟪f i, f j⟫) := fun i j => by
    rw [norm_sub_sq_real]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i, ∑ j, Q i j * ‖f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hQrow i, one_mul]
  have s2 : ∑ i, ∑ j, Q i j * ‖f j‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hQcol j, one_mul]
  rw [s1, s2]
  ring

private lemma abs_eigenvalue_le_one {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : P.IsHermitian) (hnn : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (k : Fin m) : |hP.eigenvalues k| ≤ 1 := by
  set v : Fin m → ℝ := ⇑(hP.eigenvectorBasis k)
  have hne : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hv0 : hP.eigenvectorBasis k = 0 := by
      ext i
      exact hall i
    have hnorm := hP.eigenvectorBasis.orthonormal.1 k
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
    let ⟨i, _⟩ := hne; ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne_univ
  have hpos : 0 < |v i₀| := by
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hi₀ i (Finset.mem_univ i))
  have heig : ∑ j, P i₀ j * v j = hP.eigenvalues k * v i₀ := by
    have h := congrFun (hP.mulVec_eigenvectorBasis k) i₀
    simpa [Matrix.mulVec, dotProduct, v] using h
  have hle : |hP.eigenvalues k| * |v i₀| ≤ 1 * |v i₀| := by
    calc |hP.eigenvalues k| * |v i₀|
        = |hP.eigenvalues k * v i₀| := (abs_mul _ _).symm
      _ = |∑ j, P i₀ j * v j| := by rw [heig]
      _ ≤ ∑ j, |P i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, P i₀ j * |v j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hnn i₀ j)]
      _ ≤ ∑ j, P i₀ j * |v i₀| := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hnn i₀ j)
      _ = (∑ j, P i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |v i₀| := by rw [hrow i₀]
  exact le_of_mul_le_mul_right hle hpos

private lemma pow_eq_spectral {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsHermitian) :
    ∀ n : ℕ, P ^ n =
      (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.diagonal (fun k => (hP.eigenvalues k) ^ n) *
        (star (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ))
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_eq_spectral P hP n]
    have hspec : P = (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.diagonal hP.eigenvalues *
        (star (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) := by
      simpa [Unitary.conjStarAlgAut_apply] using hP.spectral_theorem
    conv_lhs => arg 2; rw [hspec]
    have hUU : (star (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) *
        (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      Unitary.coe_star_mul_self hP.eigenvectorUnitary
    calc _ = (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
              Matrix.diagonal (fun k => hP.eigenvalues k ^ n) *
              ((star (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) *
                (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) *
              Matrix.diagonal hP.eigenvalues *
              (star (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
            (Matrix.diagonal (fun k => hP.eigenvalues k ^ n) * Matrix.diagonal hP.eigenvalues) *
            (star (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]

private lemma spectral_quad_form {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsHermitian) (f : Fin m → H) (n : ℕ) :
    ∑ i, ∑ j, (P ^ n) i j * ⟪f i, f j⟫ =
      ∑ k, (hP.eigenvalues k) ^ n *
        ‖∑ i, (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k • f i‖ ^ 2 := by
  set U : Matrix (Fin m) (Fin m) ℝ := hP.eigenvectorUnitary.1
  have hentry : ∀ i j, (P ^ n) i j = ∑ k, U i k * (hP.eigenvalues k) ^ n * U j k := fun i j => by
    rw [pow_eq_spectral P hP n]
    simp [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply]
  simp_rw [hentry, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : ∀ i, ∑ j, ∑ k, U i k * hP.eigenvalues k ^ n * U j k * ⟪f i, f j⟫ =
      ∑ k, ∑ j, U i k * hP.eigenvalues k ^ n * U j k * ⟪f i, f j⟫ := fun _ => Finset.sum_comm
  have h1 : ∑ i, ∑ j, ∑ k, U i k * hP.eigenvalues k ^ n * U j k * ⟪f i, f j⟫ =
      ∑ k, ∑ i, ∑ j, U i k * hP.eigenvalues k ^ n * U j k * ⟪f i, f j⟫ := by
    simp_rw [hswap]
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_188119.main := by
  intro H _ _ m P hPt hnn hrow f n
  have hP : P.IsHermitian := by
    ext i j
    exact congrFun (congrFun hPt i) j
  have h0 : ∑ i, ‖f i‖ ^ 2 =
      ∑ k, ‖∑ i, (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k • f i‖ ^ 2 := by
    have hq := spectral_quad_form P hP f 0
    simp [Matrix.one_apply] at hq
    exact hq
  have hdist (r : ℕ) :
      ∑ i, ∑ j, (P ^ r) i j * ‖f i - f j‖ ^ 2 =
        2 * ∑ k, (1 - (hP.eigenvalues k) ^ r) *
          ‖∑ i, (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k • f i‖ ^ 2 := by
    rw [sum_dist_sq_eq (P ^ r) (pow_transpose_eq P hPt r) (pow_row_sum P hrow r) f,
      h0, spectral_quad_form P hP f r]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hdist n]
  have h1 := hdist 1
  simp only [pow_one] at h1
  rw [h1]
  have hrhs : (n : ℝ) * (2 * ∑ k, (1 - hP.eigenvalues k) *
      ‖∑ i, (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k • f i‖ ^ 2) =
      2 * ∑ k, ((n : ℝ) * (1 - hP.eigenvalues k)) *
      ‖∑ i, (hP.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k • f i‖ ^ 2 := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (one_sub_pow_le_mul (hP.eigenvalues k) (abs_eigenvalue_le_one P hP hnn hrow k) n)
    (sq_nonneg _)
