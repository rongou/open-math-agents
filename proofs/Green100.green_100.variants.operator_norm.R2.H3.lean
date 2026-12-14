import OMAReductions.R_Green100_green_100_variants_operator_norm_R2
import Mathlib

/-!
Proof of Green100.green_100.variants.operator_norm.R2.H3.
Upgrades Hilbert-Schmidt collapse to operator-norm collapse for a central involution
via spectral-corner compression onto the negative eigenspace of (U + Uᴴ)/2 and polar rounding.
-/

namespace OMA.P_Green100_green_100_variants_operator_norm_R2_H3

open Filter Green100
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable abbrev q0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖

private lemma q1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ q0 A :=
  norm_nonneg _

private lemma q2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    q0 (A + B) ≤ q0 A + q0 B := by
  simpa [q0] using norm_add_le
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A)
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B)

private lemma q3 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    q0 (A - B) ≤ q0 A + q0 B := by
  simpa [q0] using norm_sub_le
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A)
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B)

private lemma q4 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    q0 (A * B) ≤ q0 A * q0 B := by
  simpa [q0] using norm_mul_le
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A)
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B)

private lemma q5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : q0 (-A) = q0 A := by
  simp [q0]

private lemma q6 {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    q0 (c • A) = ‖c‖ * q0 A := by
  simp [q0, norm_smul]

private lemma q7 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    q0 Aᴴ = q0 A := by
  simpa [q0, Matrix.l2_opNorm_toEuclideanCLM] using Matrix.l2_opNorm_conjTranspose A

private lemma q8 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    q0 (Aᴴ * A) = q0 A ^ 2 := by
  rw [q0, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose_mul_self,
    q0, Matrix.l2_opNorm_toEuclideanCLM, sq]

private lemma q9 {n : ℕ} : q0 (1 : Matrix (Fin n) (Fin n) ℂ) ≤ 1 := by
  simp only [q0, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma q10 {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    q0 (U : Matrix (Fin n) (Fin n) ℂ) ≤ 1 := by
  have hsq : q0 (U : Matrix (Fin n) (Fin n) ℂ) ^ 2 ≤ 1 := by
    rw [← q8]
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hU]
    exact q9
  nlinarith [q1 (U : Matrix (Fin n) (Fin n) ℂ)]

private lemma q11 {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    q0 ((U : Matrix (Fin n) (Fin n) ℂ) * A) = q0 A := by
  refine le_antisymm ?_ ?_
  · calc q0 ((U : Matrix (Fin n) (Fin n) ℂ) * A)
        ≤ q0 (U : Matrix (Fin n) (Fin n) ℂ) * q0 A := q4 _ _
      _ ≤ 1 * q0 A := mul_le_mul_of_nonneg_right (q10 U) (q1 A)
      _ = q0 A := one_mul _
  · have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    calc q0 A
        = q0 (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) * A) := by
          rw [hU, one_mul]
      _ = q0 ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((U : Matrix (Fin n) (Fin n) ℂ) * A)) := by
          rw [Matrix.mul_assoc]
      _ ≤ q0 (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * q0 ((U : Matrix (Fin n) (Fin n) ℂ) * A) :=
          q4 _ _
      _ = q0 (U : Matrix (Fin n) (Fin n) ℂ) * q0 ((U : Matrix (Fin n) (Fin n) ℂ) * A) := by
          rw [q7]
      _ ≤ 1 * q0 ((U : Matrix (Fin n) (Fin n) ℂ) * A) :=
          mul_le_mul_of_nonneg_right (q10 U) (q1 _)
      _ = q0 ((U : Matrix (Fin n) (Fin n) ℂ) * A) := one_mul _

private lemma q12 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    q0 (A * (U : Matrix (Fin n) (Fin n) ℂ)) = q0 A := by
  refine le_antisymm ?_ ?_
  · calc q0 (A * (U : Matrix (Fin n) (Fin n) ℂ))
        ≤ q0 A * q0 (U : Matrix (Fin n) (Fin n) ℂ) := q4 _ _
      _ ≤ q0 A * 1 := mul_le_mul_of_nonneg_left (q10 U) (q1 A)
      _ = q0 A := mul_one _
  · have hU : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    calc q0 A
        = q0 (A * ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)) := by
          rw [hU, mul_one]
      _ = q0 ((A * (U : Matrix (Fin n) (Fin n) ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          rw [Matrix.mul_assoc]
      _ ≤ q0 (A * (U : Matrix (Fin n) (Fin n) ℂ)) * q0 (U : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
          q4 _ _
      _ = q0 (A * (U : Matrix (Fin n) (Fin n) ℂ)) * q0 (U : Matrix (Fin n) (Fin n) ℂ) := by
          rw [q7]
      _ ≤ q0 (A * (U : Matrix (Fin n) (Fin n) ℂ)) * 1 :=
          mul_le_mul_of_nonneg_left (q10 U) (q1 _)
      _ = q0 (A * (U : Matrix (Fin n) (Fin n) ℂ)) := mul_one _

private lemma q13 {n : ℕ} (d : Fin n → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, ‖d i‖ ≤ c) : q0 (Matrix.diagonal d) ≤ c := by
  rw [q0, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).mpr hd

private lemma q14 {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    ‖d i‖ ≤ q0 (Matrix.diagonal d) := by
  rw [q0, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  exact norm_le_pi_norm d i

private noncomputable def q15 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / m)

private lemma q16 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    q15 (-A) = q15 A := by
  simp [q15]

private lemma q17 {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    q15 (A + B) ≤ q15 A + q15 B := by
  by_cases hm : m = 0
  · subst hm
    simp [q15]
  let x : EuclideanSpace ℂ (Fin m × Fin m) := WithLp.toLp 2 (fun p : Fin m × Fin m ↦ A p.1 p.2)
  let y : EuclideanSpace ℂ (Fin m × Fin m) := WithLp.toLp 2 (fun p : Fin m × Fin m ↦ B p.1 p.2)
  have hx : ‖x‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fintype.sum_prod_type]
  have hy : ‖y‖ = Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [y, Fintype.sum_prod_type]
  have hxy : ‖x + y‖ = Real.sqrt (∑ i, ∑ j, ‖(A + B) i j‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [x, y, Fintype.sum_prod_type]
  have hle := norm_add_le x y
  rw [hx, hy, hxy] at hle
  rw [q15, q15, q15, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)

private lemma q18 {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℂ) :
    q15 A ≤ q0 A := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcol : ∀ j : Fin m, ∑ i : Fin m, ‖A i j‖ ^ 2 ≤ q0 A ^ 2 := by
    intro j
    let e : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have he_norm : ‖e‖ = 1 := by
      simp [e]
    have hAe : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A e =
        WithLp.toLp 2 (fun i ↦ A i j) := by
      ext i
      simp [e, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have hsq : ∑ i : Fin m, ‖A i j‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A e‖ ^ 2 := by
      rw [hAe, EuclideanSpace.norm_sq_eq]
    rw [hsq]
    have hle := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A).le_opNorm e
    rw [he_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ (m : ℝ) * q0 A ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ i : Fin m, ‖A i j‖ ^ 2
        ≤ ∑ _j : Fin m, q0 A ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (m : ℝ) * q0 A ^ 2 := by simp
  have hdiv : (∑ i, ∑ j, ‖A i j‖ ^ 2) / m ≤ q0 A ^ 2 := by
    rwa [div_le_iff₀ hm_pos, mul_comm]
  calc q15 A
      = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / m) := rfl
    _ ≤ Real.sqrt (q0 A ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = q0 A := Real.sqrt_sq (q1 A)

private lemma q19 {m : ℕ} (hm : 0 < m) :
    q15 ((2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) = 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinner : ∀ i : Fin m, ∑ j : Fin m,
      ‖((2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2 = 4 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply_eq]
      norm_num
    · intro j _ hij
      simp [Matrix.one_apply_ne hij.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsum : ∑ i : Fin m, ∑ j : Fin m,
      ‖((2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2 = 4 * m := by
    simp_rw [hinner]
    simp [mul_comm]
  rw [q15, hsum, mul_div_cancel_right₀ _ hm_ne]
  norm_num

private lemma q20 {m : ℕ} (hm : 0 < m) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    2 - q0 ((U : Matrix (Fin m) (Fin m) ℂ) + 1) ≤ Green100.hsDist U 1 := by
  let Um : Matrix (Fin m) (Fin m) ℂ := (U : Matrix (Fin m) (Fin m) ℂ)
  have hsplit : (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) = (Um + 1) + (1 - Um) := by
    ext i j
    simp
    ring
  have h1 : 2 = q15 ((Um + 1) + (1 - Um)) := by
    rw [← hsplit, q19 hm]
  have h2 : q15 ((Um + 1) + (1 - Um)) ≤ q15 (Um + 1) + q15 (1 - Um) :=
    q17 _ _
  have h3 : q15 (1 - Um) = Green100.hsDist U 1 := by
    rw [← q16]
    have hneg : -(1 - Um) = Um - 1 := by abel
    rw [hneg]
    rfl
  have h4 : q15 (Um + 1) ≤ q0 (Um + 1) := q18 hm _
  linarith

private lemma q21 {a : ℝ} (ha : 1 / 2 ≤ a) :
    |(Real.sqrt a)⁻¹ - 1| ≤ |a - 1| := by
  set s := Real.sqrt a
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s * s = a := Real.mul_self_sqrt (by linarith)
  have hs_gt : 1 / 2 < s := by nlinarith
  have hprod : 1 ≤ s * (1 + s) := by nlinarith
  have hid : (s⁻¹ - 1) * (s * (1 + s)) = 1 - a := by
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    field_simp
    nlinarith
  have hEq : |s⁻¹ - 1| * (s * (1 + s)) = |a - 1| := by
    calc
      |s⁻¹ - 1| * (s * (1 + s))
          = |s⁻¹ - 1| * |s * (1 + s)| := by rw [abs_of_nonneg (show 0 ≤ s * (1 + s) by positivity)]
      _ = |(s⁻¹ - 1) * (s * (1 + s))| := (abs_mul _ _).symm
      _ = |1 - a| := by rw [hid]
      _ = |a - 1| := abs_sub_comm 1 a
  calc
    |s⁻¹ - 1| ≤ |s⁻¹ - 1| * (s * (1 + s)) :=
      le_mul_of_one_le_right (abs_nonneg _) hprod
    _ = |a - 1| := hEq

private lemma q22 {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (hB : q0 (Bᴴ * B - 1) ≤ 1 / 2) :
    ∃ U : Matrix.unitaryGroup (Fin m) ℂ,
      q0 ((U : Matrix (Fin m) (Fin m) ℂ) - B) ≤ 2 * q0 (Bᴴ * B - 1) := by
  have hH : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  let W : Matrix.unitaryGroup (Fin m) ℂ := hH.eigenvectorUnitary
  let α : Fin m → ℝ := hH.eigenvalues
  let Wmat : Matrix (Fin m) (Fin m) ℂ := W
  have hW1 : Wmatᴴ * Wmat = 1 := by
    simpa [Wmat, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self W
  have hW2 : Wmat * Wmatᴴ = 1 := by
    simpa [Wmat, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self W
  have hspec : Bᴴ * B = Wmat * Matrix.diagonal (fun i => (α i : ℂ)) * Wmatᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hdiag_diff : Wmatᴴ * (Bᴴ * B - 1) * Wmat =
      Matrix.diagonal (fun i => ((α i - 1 : ℝ) : ℂ)) := by
    calc
      Wmatᴴ * (Bᴴ * B - 1) * Wmat
          = Wmatᴴ * (Bᴴ * B) * Wmat - Wmatᴴ * 1 * Wmat := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Wmatᴴ * (Wmat * Matrix.diagonal (fun i => (α i : ℂ)) * Wmatᴴ) * Wmat -
            Wmatᴴ * Wmat := by
            rw [hspec, Matrix.mul_one]
      _ = (Wmatᴴ * Wmat) * Matrix.diagonal (fun i => (α i : ℂ)) * (Wmatᴴ * Wmat) -
            (Wmatᴴ * Wmat) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (α i : ℂ)) - 1 := by
            rw [hW1, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => (α i : ℂ)) - Matrix.diagonal (fun _ => (1 : ℂ)) := by
            rw [Matrix.diagonal_one]
      _ = Matrix.diagonal (fun i => ((α i - 1 : ℝ) : ℂ)) := by
            rw [Matrix.diagonal_sub]
            refine congrArg Matrix.diagonal (funext fun i => ?_)
            simp
  have hnorm_diag : q0 (Matrix.diagonal (fun i => ((α i - 1 : ℝ) : ℂ))) =
      q0 (Bᴴ * B - 1) := by
    rw [← hdiag_diff]
    have hWstar : Wmatᴴ = ((star W : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
      simp [Wmat, Matrix.star_eq_conjTranspose]
    rw [hWstar, q12, q11]
  have heig_bound : ∀ i : Fin m, |α i - 1| ≤ q0 (Bᴴ * B - 1) := by
    intro i
    have h1 : ‖((α i - 1 : ℝ) : ℂ)‖ ≤ q0 (Matrix.diagonal (fun j => ((α j - 1 : ℝ) : ℂ))) :=
      q14 (fun j => ((α j - 1 : ℝ) : ℂ)) i
    rw [hnorm_diag, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hα_half : ∀ i : Fin m, 1 / 2 ≤ α i := by
    intro i
    have h := le_trans (heig_bound i) hB
    linarith [abs_le.mp h]
  have hα_pos : ∀ i : Fin m, 0 < α i := fun i => by linarith [hα_half i]
  let R : Matrix (Fin m) (Fin m) ℂ :=
    Wmat * Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) * Wmatᴴ
  have hR_herm : Rᴴ = R := by
    have hdiag_herm : (Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)))ᴴ =
        Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    calc
      Rᴴ = (Wmat * Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) * Wmatᴴ)ᴴ := rfl
      _ = (Wmatᴴ)ᴴ * (Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)))ᴴ * Wmatᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = R := by rw [Matrix.conjTranspose_conjTranspose, hdiag_herm]
  have hBR_unitary_eq : (B * R)ᴴ * (B * R) = 1 := by
    have hD : Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) *
        Matrix.diagonal (fun i => (α i : ℂ)) *
        Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      have hs0 : Real.sqrt (α i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hα_pos i))
      have hss : Real.sqrt (α i) * Real.sqrt (α i) = α i :=
        Real.mul_self_sqrt (le_of_lt (hα_pos i))
      have hreal : (Real.sqrt (α i))⁻¹ * α i * (Real.sqrt (α i))⁻¹ = 1 := by
        field_simp
        nlinarith [hss]
      exact_mod_cast hreal
    calc
      (B * R)ᴴ * (B * R)
          = Rᴴ * Bᴴ * (B * R) := by rw [Matrix.conjTranspose_mul]
      _ = R * (Bᴴ * B) * R := by rw [hR_herm]; simp only [Matrix.mul_assoc]
      _ = (Wmat * Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) * Wmatᴴ) *
            (Wmat * Matrix.diagonal (fun i => (α i : ℂ)) * Wmatᴴ) *
            (Wmat * Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) * Wmatᴴ) := by
            rw [hspec]
      _ = Wmat * (Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) *
            (Wmatᴴ * Wmat) * Matrix.diagonal (fun i => (α i : ℂ)) *
            (Wmatᴴ * Wmat) * Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ))) * Wmatᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Wmat * (Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) *
            Matrix.diagonal (fun i => (α i : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ))) * Wmatᴴ := by
            simp only [hW1, Matrix.mul_one]
      _ = Wmat * 1 * Wmatᴴ := by rw [hD]
      _ = 1 := by rw [Matrix.mul_one, hW2]
  have hBR_mem : B * R ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hBR_unitary_eq
  refine ⟨⟨B * R, hBR_mem⟩, ?_⟩
  have hB_norm : q0 B ≤ 2 := by
    have hsq : q0 B ^ 2 ≤ 3 / 2 := by
      rw [← q8]
      have hsplit : Bᴴ * B = (Bᴴ * B - 1) + 1 := by abel
      rw [hsplit]
      calc
        q0 ((Bᴴ * B - 1) + 1) ≤ q0 (Bᴴ * B - 1) + q0 1 := q2 _ _
        _ ≤ 1 / 2 + 1 := add_le_add hB q9
        _ = 3 / 2 := by norm_num
    nlinarith [q1 B]
  have hR_sub : q0 (R - 1) ≤ q0 (Bᴴ * B - 1) := by
    have hRW : R - 1 = Wmat * Matrix.diagonal (fun i => (((Real.sqrt (α i))⁻¹ - 1 : ℝ) : ℂ)) *
        Wmatᴴ := by
      calc
        R - 1 = Wmat * Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) * Wmatᴴ -
            Wmat * 1 * Wmatᴴ := by rw [Matrix.mul_one, hW2]
        _ = Wmat * (Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) - 1) * Wmatᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = Wmat * (Matrix.diagonal (fun i => ((Real.sqrt (α i))⁻¹ : ℂ)) -
              Matrix.diagonal (fun _ => (1 : ℂ))) * Wmatᴴ := by rw [Matrix.diagonal_one]
        _ = Wmat * Matrix.diagonal (fun i => (((Real.sqrt (α i))⁻¹ - 1 : ℝ) : ℂ)) * Wmatᴴ := by
            rw [Matrix.diagonal_sub]
            congr 2
            refine congrArg Matrix.diagonal (funext fun i => ?_)
            simp
    rw [hRW]
    have hWstar : Wmatᴴ = ((star W : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
      simp [Wmat, Matrix.star_eq_conjTranspose]
    rw [hWstar, q12, q11]
    refine q13 _ (q1 _) (fun i => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (q21 (hα_half i)) (heig_bound i)
  have hsub : (B * R - B : Matrix (Fin m) (Fin m) ℂ) = B * (R - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
  change q0 (B * R - B) ≤ 2 * q0 (Bᴴ * B - 1)
  rw [hsub]
  calc
    q0 (B * (R - 1)) ≤ q0 B * q0 (R - 1) := q4 _ _
    _ ≤ 2 * q0 (R - 1) := mul_le_mul_of_nonneg_right hB_norm (q1 _)
    _ ≤ 2 * q0 (Bᴴ * B - 1) := mul_le_mul_of_nonneg_left hR_sub (by norm_num)

private lemma q23 {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℂ)
    (hV : Vᴴ * V = 1) (x : EuclideanSpace ℂ (Fin m)) :
    ‖(WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n))‖ = ‖x‖ := by
  have hinner :
      inner ℂ (WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n))
        (WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n)) =
      inner ℂ x x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (V *ᵥ x.ofLp) ⬝ᵥ star (V *ᵥ x.ofLp) = x.ofLp ⬝ᵥ star x.ofLp
    rw [Matrix.star_mulVec, dotProduct_comm (V *ᵥ x.ofLp), ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, dotProduct_comm]
  have hsq :
      ‖(WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n))‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : (inner ℂ (WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n))
        (WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n))).re =
        ‖(WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (inner ℂ x x).re = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h1, ← h2, hinner]
  nlinarith [norm_nonneg (WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ (Fin n)), norm_nonneg x]

private lemma q24 {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℂ)
    (hV : Vᴴ * V = 1) (w : EuclideanSpace ℂ (Fin n)) :
    ‖(WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin m))‖ ≤ ‖w‖ := by
  set u : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp)
  set Vu : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (V *ᵥ u.ofLp)
  have hVu : ‖Vu‖ = ‖u‖ := q23 V hV u
  have hinner : inner ℂ Vu w = inner ℂ u u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change w.ofLp ⬝ᵥ star (V *ᵥ u.ofLp) = u.ofLp ⬝ᵥ star u.ofLp
    rw [Matrix.star_mulVec, dotProduct_comm w.ofLp, ← Matrix.dotProduct_mulVec]
    change star u.ofLp ⬝ᵥ u.ofLp = u.ofLp ⬝ᵥ star u.ofLp
    rw [dotProduct_comm]
  have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ‖w‖ := by
    have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    calc
      ‖u‖ ^ 2 = (inner ℂ Vu w).re := by rw [← h1, hinner]
      _ ≤ ‖inner ℂ Vu w‖ := Complex.re_le_norm _
      _ ≤ ‖Vu‖ * ‖w‖ := norm_inner_le_norm _ _
      _ = ‖u‖ * ‖w‖ := by rw [hVu]
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact norm_nonneg w
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith

private lemma q25 {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℂ)
    (hV : Vᴴ * V = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    q0 (Vᴴ * X * V) ≤ q0 X := by
  unfold q0
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  set y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (V *ᵥ x.ofLp)
  have hy : ‖y‖ = ‖x‖ := q23 V hV x
  have hcomp :
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Vᴴ * X * V) x =
        WithLp.toLp 2 (Vᴴ *ᵥ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X y).ofLp) := by
    ext i
    simp only [y, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hcomp]
  calc
    ‖(WithLp.toLp 2 (Vᴴ *ᵥ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X y).ofLp) :
        EuclideanSpace ℂ (Fin m))‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X y‖ :=
          q24 V hV _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X‖ * ‖x‖ := by rw [hy]

private lemma q26 {n : ℕ} (u a P H : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (hu_mul : u * uᴴ = 1) (hu_mul' : uᴴ * u = 1) (huH_norm : q0 uᴴ ≤ 1)
    (ha_norm : q0 a ≤ 1) (hH : H = (1 / 2 : ℂ) • (u + uᴴ))
    (hPQ_norm : q0 (P - (1 / 2 : ℂ) • (1 - H)) ≤ ε / 4) :
    q0 (P * a - a * P) ≤ ε + q0 (u * a - a * u) := by
  let Q : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (1 - H)
  have hsplit : P * a - a * P = (P - Q) * a - a * (P - Q) + (Q * a - a * Q) := by
    simp only [sub_mul, mul_sub]
    abel
  have hQa : Q * a - a * Q = (-(1 / 4 : ℂ)) • ((u * a - a * u) + (uᴴ * a - a * uᴴ)) := by
    have h1 : Q * a - a * Q = (-(1 / 2 : ℂ)) • (H * a - a * H) := by
      simp only [Q, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub, one_mul,
        mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, hH]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have huH_comm : q0 (uᴴ * a - a * uᴴ) ≤ q0 (u * a - a * u) := by
    have hid : uᴴ * a - a * uᴴ = uᴴ * (-(u * a - a * u)) * uᴴ := by
      calc
        uᴴ * a - a * uᴴ = uᴴ * a * (u * uᴴ) - (uᴴ * u) * a * uᴴ := by
            rw [hu_mul, hu_mul', mul_one, one_mul]
        _ = uᴴ * (a * u - u * a) * uᴴ := by
            simp only [mul_sub, sub_mul, Matrix.mul_assoc]
        _ = uᴴ * (-(u * a - a * u)) * uᴴ := by congr 2; abel
    rw [hid]
    calc
      q0 (uᴴ * (-(u * a - a * u)) * uᴴ)
          ≤ q0 (uᴴ * (-(u * a - a * u))) * q0 uᴴ := q4 _ _
      _ ≤ (q0 uᴴ * q0 (-(u * a - a * u))) * q0 uᴴ :=
            mul_le_mul_of_nonneg_right (q4 _ _) (q1 _)
      _ = (q0 uᴴ * q0 (u * a - a * u)) * q0 uᴴ := by rw [q5]
      _ ≤ (1 * q0 (u * a - a * u)) * 1 := by
            refine mul_le_mul ?_ huH_norm (q1 _)
              (mul_nonneg zero_le_one (q1 _))
            exact mul_le_mul_of_nonneg_right huH_norm (q1 _)
      _ = q0 (u * a - a * u) := by ring
  have hQa_norm : q0 (Q * a - a * Q) ≤ (1 / 2) * q0 (u * a - a * u) := by
    have hq : ‖-(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have htri : q0 ((u * a - a * u) + (uᴴ * a - a * uᴴ)) ≤ 2 * q0 (u * a - a * u) := by
      calc
        q0 ((u * a - a * u) + (uᴴ * a - a * uᴴ))
            ≤ q0 (u * a - a * u) + q0 (uᴴ * a - a * uᴴ) := q2 _ _
        _ ≤ q0 (u * a - a * u) + q0 (u * a - a * u) :=
            add_le_add (le_refl _) huH_comm
        _ = 2 * q0 (u * a - a * u) := by ring
    calc
      q0 (Q * a - a * Q)
          = q0 ((-(1 / 4 : ℂ)) • ((u * a - a * u) + (uᴴ * a - a * uᴴ))) := by rw [hQa]
      _ = ‖-(1 / 4 : ℂ)‖ * q0 ((u * a - a * u) + (uᴴ * a - a * uᴴ)) := q6 _ _
      _ = (1 / 4) * q0 ((u * a - a * u) + (uᴴ * a - a * uᴴ)) := by rw [hq]
      _ ≤ (1 / 4) * (2 * q0 (u * a - a * u)) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = (1 / 2) * q0 (u * a - a * u) := by ring
  have hPQa : q0 ((P - Q) * a) ≤ ε / 4 := by
    calc
      q0 ((P - Q) * a) ≤ q0 (P - Q) * q0 a := q4 _ _
      _ ≤ (ε / 4) * 1 := mul_le_mul hPQ_norm ha_norm (q1 _)
          (le_trans (q1 _) hPQ_norm)
      _ = ε / 4 := mul_one _
  have haPQ : q0 (a * (P - Q)) ≤ ε / 4 := by
    calc
      q0 (a * (P - Q)) ≤ q0 a * q0 (P - Q) := q4 _ _
      _ ≤ 1 * (ε / 4) := mul_le_mul ha_norm hPQ_norm (q1 _) zero_le_one
      _ = ε / 4 := one_mul _
  rw [hsplit]
  calc
    q0 ((P - Q) * a - a * (P - Q) + (Q * a - a * Q))
        ≤ q0 ((P - Q) * a - a * (P - Q)) + q0 (Q * a - a * Q) := q2 _ _
    _ ≤ (q0 ((P - Q) * a) + q0 (a * (P - Q))) + q0 (Q * a - a * Q) :=
          add_le_add (q3 _ _) (le_refl _)
    _ ≤ (ε / 4 + ε / 4) + (1 / 2) * q0 (u * a - a * u) :=
          add_le_add (add_le_add hPQa haPQ) hQa_norm
    _ ≤ ε + q0 (u * a - a * u) := by
          linarith [q1 (u * a - a * u), q1 (P - Q)]

private lemma q27 {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℂ)
    (u H : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (hV_iso : Vᴴ * V = 1)
    (h1 : q0 (Vᴴ * (u - H) * V) ≤ ε / 2)
    (h2 : q0 (Vᴴ * (H + 1) * V) ≤ ε / 2) :
    q0 (Vᴴ * u * V + 1) ≤ ε := by
  have hsplit : Vᴴ * u * V + 1 = Vᴴ * (u - H) * V + Vᴴ * (H + 1) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV_iso]
    abel
  rw [hsplit]
  calc
    q0 (Vᴴ * (u - H) * V + Vᴴ * (H + 1) * V)
        ≤ q0 (Vᴴ * (u - H) * V) + q0 (Vᴴ * (H + 1) * V) := q2 _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

private lemma q28 {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hU : δ ≤ q0 ((U : Matrix (Fin n) (Fin n) ℂ) - 1))
    (hsq : q0 ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) - 1) <
      min δ (1 / 2)) :
    ∃ (m : ℕ) (_ : 0 < m) (V : Matrix (Fin n) (Fin m) ℂ),
      Vᴴ * V = 1 ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, q0 (Vᴴ * X * V) ≤ q0 X) ∧
      (∀ A : Matrix.unitaryGroup (Fin n) ℂ,
        q0 ((V * Vᴴ) * (A : Matrix (Fin n) (Fin n) ℂ) -
          (A : Matrix (Fin n) (Fin n) ℂ) * (V * Vᴴ)) ≤
          q0 ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) - 1) +
          q0 ((U : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) -
                  (A : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ))) ∧
      q0 (Vᴴ * (U : Matrix (Fin n) (Fin n) ℂ) * V + 1) ≤
        q0 ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) - 1) := by
  have _ := hδ
  let u : Matrix (Fin n) (Fin n) ℂ := U
  let ε : ℝ := q0 (u * u - 1)
  have hε_nonneg : 0 ≤ ε := q1 _
  have hε_lt_δ : ε < δ := lt_of_lt_of_le hsq (min_le_left _ _)
  have hε_lt_half : ε < 1 / 2 := lt_of_lt_of_le hsq (min_le_right _ _)
  have hu_mul : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  have hu_mul' : uᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hu_norm : q0 u ≤ 1 := q10 U
  have huH_norm : q0 uᴴ ≤ 1 := by rw [q7]; exact hu_norm
  let H : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (u + uᴴ)
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf, add_comm]
  have hu_sub_uH : u - uᴴ = uᴴ * (u * u - 1) := by
    rw [mul_sub, ← mul_assoc, hu_mul', one_mul, mul_one]
  have hu_sub_uH_norm : q0 (u - uᴴ) ≤ ε := by
    rw [hu_sub_uH]
    calc
      q0 (uᴴ * (u * u - 1)) ≤ q0 uᴴ * ε := q4 _ _
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right huH_norm hε_nonneg
      _ = ε := one_mul _
  have hu_sub_H : u - H = (1 / 2 : ℂ) • (u - uᴴ) := by
    ext i j
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    ring
  have hu_sub_H_norm : q0 (u - H) ≤ ε / 2 := by
    rw [hu_sub_H, q6]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith
  have hHH_sub_one : H * H - 1 = (1 / 4 : ℂ) • ((u * u - 1) + (u * u - 1)ᴴ) := by
    have h1 : H * H = (1 / 4 : ℂ) • (u * u + 1 + 1 + uᴴ * uᴴ) := by
      simp only [H, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have hq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
      rw [hq]
      congr 1
      calc
        (u + uᴴ) * (u + uᴴ) = u * u + u * uᴴ + (uᴴ * u + uᴴ * uᴴ) := by
          rw [add_mul, mul_add, mul_add, add_assoc]
        _ = u * u + 1 + 1 + uᴴ * uᴴ := by rw [hu_mul, hu_mul']; simp only [add_assoc]
    have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) =
        (1 / 4 : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) + 1 + 1 + 1) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    calc
      H * H - 1
          = (1 / 4 : ℂ) • (u * u + 1 + 1 + uᴴ * uᴴ) -
              (1 / 4 : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) + 1 + 1 + 1) := by
            rw [h1]; conv_lhs => rhs; rw [h2]
      _ = (1 / 4 : ℂ) • ((u * u + 1 + 1 + uᴴ * uᴴ) -
              ((1 : Matrix (Fin n) (Fin n) ℂ) + 1 + 1 + 1)) := (smul_sub _ _ _).symm
      _ = (1 / 4 : ℂ) • ((u * u - 1) + (u * u - 1)ᴴ) := by
            congr 1
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
            abel
  have hHH_norm : q0 (H * H - 1) ≤ ε / 2 := by
    rw [hHH_sub_one, q6]
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hq]
    have htri : q0 ((u * u - 1) + (u * u - 1)ᴴ) ≤ ε + ε := by
      calc
        q0 ((u * u - 1) + (u * u - 1)ᴴ) ≤ q0 (u * u - 1) + q0 (u * u - 1)ᴴ :=
          q2 _ _
        _ = ε + ε := by rw [q7]
    nlinarith
  let W : Matrix.unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary
  let w : Matrix (Fin n) (Fin n) ℂ := W
  let μ : Fin n → ℝ := hH.eigenvalues
  have hw_mul : w * wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.prop
  have hw_mul' : wᴴ * w = 1 := Matrix.mem_unitaryGroup_iff'.mp W.prop
  have hw_norm : q0 w ≤ 1 := q10 W
  have hwH_norm : q0 wᴴ ≤ 1 := by rw [q7]; exact hw_norm
  have hspec : H = w * Matrix.diagonal (fun i => (μ i : ℂ)) * wᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hdiag_H : wᴴ * H * w = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    rw [hspec]
    calc
      wᴴ * (w * Matrix.diagonal (fun i => (μ i : ℂ)) * wᴴ) * w
          = (wᴴ * w) * Matrix.diagonal (fun i => (μ i : ℂ)) * (wᴴ * w) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by rw [hw_mul', one_mul, mul_one]
  have hdiag_HH :
      wᴴ * (H * H - 1) * w = Matrix.diagonal (fun i => ((μ i ^ 2 - 1 : ℝ) : ℂ)) := by
    calc
      wᴴ * (H * H - 1) * w
          = wᴴ * H * (w * wᴴ) * H * w - wᴴ * w := by
              rw [hw_mul, mul_one, mul_sub, sub_mul, mul_one]
              simp only [Matrix.mul_assoc]
      _ = (wᴴ * H * w) * (wᴴ * H * w) - 1 := by
              rw [hw_mul']
              simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) * Matrix.diagonal (fun i => (μ i : ℂ)) - 1 := by
              rw [hdiag_H]
      _ = Matrix.diagonal (fun i => ((μ i ^ 2 - 1 : ℝ) : ℂ)) := by
              ext i j
              simp only [Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
                Matrix.one_apply, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
              split_ifs <;> ring
  have heig_sq : ∀ i : Fin n, |μ i ^ 2 - 1| ≤ ε / 2 := by
    intro i
    have h1 : ‖((μ i ^ 2 - 1 : ℝ) : ℂ)‖ ≤ q0 (wᴴ * (H * H - 1) * w) := by
      rw [hdiag_HH]
      exact q14 (fun j => ((μ j ^ 2 - 1 : ℝ) : ℂ)) i
    have h2 : q0 (wᴴ * (H * H - 1) * w) ≤ q0 (H * H - 1) := by
      calc
        q0 (wᴴ * (H * H - 1) * w) ≤ q0 (wᴴ * (H * H - 1)) * q0 w := q4 _ _
        _ ≤ (q0 wᴴ * q0 (H * H - 1)) * q0 w :=
          mul_le_mul_of_nonneg_right (q4 _ _) (q1 _)
        _ ≤ (1 * q0 (H * H - 1)) * 1 := by
          refine mul_le_mul ?_ hw_norm (q1 _) (mul_nonneg zero_le_one (q1 _))
          exact mul_le_mul_of_nonneg_right hwH_norm (q1 _)
        _ = q0 (H * H - 1) := by ring
    have h3 : ‖((μ i ^ 2 - 1 : ℝ) : ℂ)‖ = |μ i ^ 2 - 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have heig_neg : ∀ i : Fin n, μ i < 0 → |μ i + 1| ≤ ε / 2 := by
    intro i hi
    have hsqi := heig_sq i
    have hlt : |μ i ^ 2 - 1| < 1 / 4 := lt_of_le_of_lt hsqi (by linarith)
    have hgt : 3 / 4 < μ i ^ 2 := by linarith [abs_lt.mp hlt]
    have hle : μ i ≤ -1 / 2 := by nlinarith
    have habs : 1 ≤ |μ i - 1| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hprod : |μ i + 1| * |μ i - 1| = |μ i ^ 2 - 1| := by
      rw [← abs_mul]
      congr 1
      ring
    calc
      |μ i + 1| = |μ i + 1| * 1 := (mul_one _).symm
      _ ≤ |μ i + 1| * |μ i - 1| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |μ i ^ 2 - 1| := hprod
      _ ≤ ε / 2 := hsqi
  have heig_nonneg : ∀ i : Fin n, 0 ≤ μ i → |μ i - 1| ≤ ε / 2 := by
    intro i hi
    have hsqi := heig_sq i
    have hlt : |μ i ^ 2 - 1| < 1 / 4 := lt_of_le_of_lt hsqi (by linarith)
    have hgt : 3 / 4 < μ i ^ 2 := by linarith [abs_lt.mp hlt]
    have hge : 1 / 2 ≤ μ i := by nlinarith
    have habs : 1 ≤ |μ i + 1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hprod : |μ i - 1| * |μ i + 1| = |μ i ^ 2 - 1| := by
      rw [← abs_mul]
      congr 1
      ring
    calc
      |μ i - 1| = |μ i - 1| * 1 := (mul_one _).symm
      _ ≤ |μ i - 1| * |μ i + 1| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |μ i ^ 2 - 1| := hprod
      _ ≤ ε / 2 := hsqi
  let S : Finset (Fin n) := Finset.univ.filter (fun i => μ i < 0)
  have hS : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hpos : ∀ i : Fin n, 0 ≤ μ i := by
      intro i
      by_contra hlt
      push Not at hlt
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hS_empty] at hi
      exact Finset.notMem_empty i hi
    have hH_sub_one : H - 1 = w * Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ)) * wᴴ := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = w * 1 * wᴴ := by rw [mul_one, hw_mul]
      rw [hspec]
      nth_rw 1 [h1]
      rw [← sub_mul, ← mul_sub]
      congr 2
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_sub,
        Complex.ofReal_one]
      split_ifs <;> ring
    have hH_sub_one_norm : q0 (H - 1) ≤ ε / 2 := by
      rw [hH_sub_one]
      have hd : q0 (Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ))) ≤ ε / 2 := by
        refine q13 _ (by linarith) fun i => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact heig_nonneg i (hpos i)
      calc
        q0 (w * Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ)) * wᴴ)
            ≤ q0 (w * Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ))) * q0 wᴴ :=
              q4 _ _
        _ ≤ (q0 w * q0 (Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ)))) * q0 wᴴ :=
              mul_le_mul_of_nonneg_right (q4 _ _) (q1 _)
        _ ≤ (1 * (ε / 2)) * 1 := by
              refine mul_le_mul ?_ hwH_norm (q1 _) (mul_nonneg zero_le_one (by linarith))
              exact mul_le_mul hw_norm hd (q1 _) zero_le_one
        _ = ε / 2 := by ring
    have hu_sub_one : q0 (u - 1) ≤ ε := by
      have hsplit : u - 1 = (u - H) + (H - 1) := by abel
      rw [hsplit]
      calc
        q0 ((u - H) + (H - 1)) ≤ q0 (u - H) + q0 (H - 1) := q2 _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hu_sub_H_norm hH_sub_one_norm
        _ = ε := by ring
    linarith
  let m : ℕ := S.card
  have hm : 0 < m := Finset.Nonempty.card_pos hS
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let V : Matrix (Fin n) (Fin m) ℂ := fun r c => w r (e c).val
  have hV_iso : Vᴴ * V = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ r : Fin n, Vᴴ a r * V r b) = (wᴴ * w) (e a).val (e b).val := by
      rw [Matrix.mul_apply]
      rfl
    rw [hsum, hw_mul', Matrix.one_apply]
    have hinj : (e a).val = (e b).val ↔ a = b := by
      constructor
      · intro h
        exact e.injective (Subtype.ext h)
      · intro h
        rw [h]
    simp [hinj]
  have hV_comp : ∀ X : Matrix (Fin n) (Fin n) ℂ, q0 (Vᴴ * X * V) ≤ q0 X :=
    fun X => q25 V hV_iso X
  let P : Matrix (Fin n) (Fin n) ℂ := V * Vᴴ
  have hP_diag :
      P = w * Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) * wᴴ := by
    ext r s
    simp only [P, Matrix.mul_apply, Matrix.diagonal_apply]
    have hR :
        (∑ x : Fin n, (∑ x_1 : Fin n, w r x_1 *
          (if x_1 = x then if x_1 ∈ S then (1 : ℂ) else 0 else 0)) * wᴴ x s) =
          ∑ x : Fin n, if x ∈ S then w r x * wᴴ x s else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · by_cases hxS : x ∈ S <;> simp [hxS]
      · intro y _ hy
        simp [hy]
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    rw [hR, ← Finset.sum_filter]
    have hL :
        (∑ x : Fin m, V r x * Vᴴ x s) = ∑ x : Fin m, w r (e x).val * wᴴ (e x).val s := by
      rfl
    rw [hL]
    have heq :
        (∑ x : Fin m, w r (e x).val * wᴴ (e x).val s) =
          ∑ x : S, w r x.val * wᴴ x.val s := by
      exact Equiv.sum_comp e (fun (x : S) => w r x.val * wᴴ x.val s)
    rw [heq, Finset.sum_coe_sort S (fun i => w r i * wᴴ i s)]
    congr 1
    ext i
    simp [S]
  let Q : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (1 - H)
  have hPQ :
      P - Q = w * Matrix.diagonal (fun i =>
        if i ∈ S then (((1 + μ i) / 2 : ℝ) : ℂ) else (-((1 - μ i) / 2 : ℝ) : ℂ)) * wᴴ := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = w * 1 * wᴴ := by rw [mul_one, hw_mul]
    have hQ : Q = w * Matrix.diagonal (fun i => (((1 - μ i) / 2 : ℝ) : ℂ)) * wᴴ := by
      have h1H : 1 - H = w * (1 - Matrix.diagonal (fun i => (μ i : ℂ))) * wᴴ := by
        rw [hspec]
        nth_rw 1 [h1]
        rw [← sub_mul, ← mul_sub]
      calc
        Q = (1 / 2 : ℂ) • (w * (1 - Matrix.diagonal (fun i => (μ i : ℂ))) * wᴴ) := by
              simp only [Q, h1H]
        _ = w * ((1 / 2 : ℂ) • (1 - Matrix.diagonal (fun i => (μ i : ℂ)))) * wᴴ := by
              rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
        _ = w * Matrix.diagonal (fun i => (((1 - μ i) / 2 : ℝ) : ℂ)) * wᴴ := by
              congr 2
              ext i j
              simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
                Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> push_cast <;> ring
    rw [hP_diag, hQ, ← sub_mul, ← mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs with hij hi <;> push_cast <;> ring
  have hPQ_norm : q0 (P - Q) ≤ ε / 4 := by
    rw [hPQ]
    have hd :
        q0 (Matrix.diagonal (fun i =>
          if i ∈ S then (((1 + μ i) / 2 : ℝ) : ℂ) else (-((1 - μ i) / 2 : ℝ) : ℂ))) ≤ ε / 4 := by
      refine q13 _ (by linarith) fun i => ?_
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        have hlt : μ i < 0 := (Finset.mem_filter.mp hi).2
        have hbound := heig_neg i hlt
        rw [show (1 + μ i) / 2 = (μ i + 1) / 2 by ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith
      · simp only [hi, ↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hge : 0 ≤ μ i := by
          by_contra hlt
          push Not at hlt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        have hbound := heig_nonneg i hge
        rw [show (1 - μ i) / 2 = -(μ i - 1) / 2 by ring, abs_div, abs_neg,
          show |(2 : ℝ)| = 2 by norm_num]
        linarith
    calc
      q0 (w * Matrix.diagonal _ * wᴴ)
          ≤ q0 (w * Matrix.diagonal _) * q0 wᴴ := q4 _ _
      _ ≤ (q0 w * q0 (Matrix.diagonal _)) * q0 wᴴ :=
            mul_le_mul_of_nonneg_right (q4 _ _) (q1 _)
      _ ≤ (1 * (ε / 4)) * 1 := by
            refine mul_le_mul ?_ hwH_norm (q1 _) (mul_nonneg zero_le_one (by linarith))
            exact mul_le_mul hw_norm hd (q1 _) zero_le_one
      _ = ε / 4 := by ring
  have hcomm : ∀ A : Matrix.unitaryGroup (Fin n) ℂ,
      q0 (P * (A : Matrix (Fin n) (Fin n) ℂ) - (A : Matrix (Fin n) (Fin n) ℂ) * P) ≤
        ε + q0 (u * (A : Matrix (Fin n) (Fin n) ℂ) - (A : Matrix (Fin n) (Fin n) ℂ) * u) :=
    fun A => q26 u A P H ε hu_mul hu_mul' huH_norm (q10 A) rfl hPQ_norm
  have hdiag_V :
      Vᴴ * (H + 1) * V = Matrix.diagonal (fun c : Fin m => ((μ (e c).val + 1 : ℝ) : ℂ)) := by
    have hH1 : H + 1 = w * Matrix.diagonal (fun i => ((μ i + 1 : ℝ) : ℂ)) * wᴴ := by
      have h1' : (1 : Matrix (Fin n) (Fin n) ℂ) = w * 1 * wᴴ := by rw [mul_one, hw_mul]
      rw [hspec]
      nth_rw 1 [h1']
      rw [← add_mul, ← mul_add]
      congr 2
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_add,
        Complex.ofReal_one]
      split_ifs <;> ring
    have hVw : ∀ a i, (Vᴴ * w) a i = if (e a).val = i then (1 : ℂ) else 0 := by
      intro a i
      rw [Matrix.mul_apply]
      have hsum : (∑ r : Fin n, Vᴴ a r * w r i) = (wᴴ * w) (e a).val i := rfl
      rw [hsum, hw_mul', Matrix.one_apply]
    have hwV : ∀ i b, (wᴴ * V) i b = if i = (e b).val then (1 : ℂ) else 0 := by
      intro i b
      rw [Matrix.mul_apply]
      have hsum : (∑ r : Fin n, wᴴ i r * V r b) = (wᴴ * w) i (e b).val := rfl
      rw [hsum, hw_mul', Matrix.one_apply]
    rw [hH1, show Vᴴ * (w * Matrix.diagonal (fun i => ((μ i + 1 : ℝ) : ℂ)) * wᴴ) * V =
        ((Vᴴ * w) * Matrix.diagonal (fun i => ((μ i + 1 : ℝ) : ℂ))) * (wᴴ * V) by
          simp only [Matrix.mul_assoc]]
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.mul_diagonal, hVw, hwV]
    have hsimp :
        (∑ x : Fin n, (if (e a).val = x then 1 else 0) * ((μ x + 1 : ℝ) : ℂ) *
          (if x = (e b).val then 1 else 0)) =
          ∑ x : Fin n, if (e a).val = x then
            (if x = (e b).val then ((μ x + 1 : ℝ) : ℂ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsimp, Finset.sum_ite_eq Finset.univ (e a).val]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hinj : (e a).val = (e b).val ↔ a = b :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
    by_cases hab : a = b <;> simp [hab, hinj]
  have h1 : q0 (Vᴴ * (u - H) * V) ≤ ε / 2 :=
    le_trans (hV_comp (u - H)) hu_sub_H_norm
  have h2 : q0 (Vᴴ * (H + 1) * V) ≤ ε / 2 := by
    rw [hdiag_V]
    refine q13 _ (by linarith) fun c => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hc : (e c).val ∈ S := (e c).prop
    exact heig_neg (e c).val (Finset.mem_filter.mp hc).2
  have hcorner : q0 (Vᴴ * u * V + 1) ≤ ε :=
    q27 V u H ε hV_iso h1 h2
  exact ⟨m, hm, V, hV_iso, hV_comp, hcomm, hcorner⟩

private lemma q29 {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hnot : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ δ ≤ f j := by
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨j, hjN, hdj⟩ := hfreq N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf j)] at hdj
  exact ⟨j, hjN, hdj⟩

theorem main : OMA.R_Green100_green_100_variants_operator_norm_R2.H3 := by
  classical
  intro G _ _ z hz2 hcomm hHS d φ h1 hmul
  by_contra hnot
  obtain ⟨δ, hδ, hfreq⟩ := q29 (fun j => norm_nonneg _) hnot
  have hsq_tendsto :
      Tendsto (fun j ↦ q0 ((φ j z).1 * (φ j z).1 - 1)) atTop (𝓝 0) := by
    have hzz := hmul z z
    have heq : (fun j ↦ opDist (φ j (z * z)) (φ j z * φ j z)) =
        (fun j ↦ q0 ((φ j z).1 * (φ j z).1 - 1)) := by
      funext j
      rw [hz2, h1 j]
      unfold opDist q0
      have hsub : ((1 : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
          ((φ j z * φ j z : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) =
          -((φ j z).1 * (φ j z).1 - 1) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hsub, map_neg, norm_neg]
    rwa [← heq]
  have hmin_pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsq_tendsto) (min δ (1 / 2)) hmin_pos
  have hN₀' : ∀ j ≥ N₀, q0 ((φ j z).1 * (φ j z).1 - 1) < min δ (1 / 2) := by
    intro j hj
    have h := hN₀ j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (q1 _)] at h
  let step : ℕ → ℕ := fun N => Classical.choose (hfreq N)
  have hstep_ge : ∀ N, N ≤ step N := fun N => (Classical.choose_spec (hfreq N)).1
  have hstep_δ : ∀ N, δ ≤ opDist (φ (step N) z) 1 :=
    fun N => (Classical.choose_spec (hfreq N)).2
  let s : ℕ → ℕ := Nat.rec (step N₀) (fun _ prev => step (prev + 1))
  have hs_ge_N₀ : ∀ k, N₀ ≤ s k := by
    intro k
    induction k with
    | zero => exact hstep_ge N₀
    | succ k ih => exact le_trans ih (le_trans (Nat.le_succ _) (hstep_ge (s k + 1)))
  have hs_strict : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact lt_of_lt_of_le (Nat.lt_succ_self (s k)) (hstep_ge (s k + 1))
  have hs_tendsto : Tendsto s atTop atTop := hs_strict.tendsto_atTop
  have hs_δ : ∀ k, δ ≤ q0 ((φ (s k) z).1 - 1) := by
    intro k
    cases k with
    | zero => exact hstep_δ N₀
    | succ k => exact hstep_δ (s k + 1)
  have hcorner_ex : ∀ k : ℕ,
      ∃ (m : ℕ) (_ : 0 < m) (V : Matrix (Fin (d (s k))) (Fin m) ℂ),
        Vᴴ * V = 1 ∧
        (∀ X : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ, q0 (Vᴴ * X * V) ≤ q0 X) ∧
        (∀ A : Matrix.unitaryGroup (Fin (d (s k))) ℂ,
          q0 ((V * Vᴴ) * A.1 - A.1 * (V * Vᴴ)) ≤
            q0 ((φ (s k) z).1 * (φ (s k) z).1 - 1) +
            q0 ((φ (s k) z).1 * A.1 - A.1 * (φ (s k) z).1)) ∧
        q0 (Vᴴ * (φ (s k) z).1 * V + 1) ≤
          q0 ((φ (s k) z).1 * (φ (s k) z).1 - 1) :=
    fun k => q28 (φ (s k) z) hδ (hs_δ k) (hN₀' (s k) (hs_ge_N₀ k))
  let m : ℕ → ℕ := fun k => Classical.choose (hcorner_ex k)
  have hm : ∀ k, 0 < m k := fun k => Classical.choose (Classical.choose_spec (hcorner_ex k))
  let V : ∀ k, Matrix (Fin (d (s k))) (Fin (m k)) ℂ :=
    fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hcorner_ex k)))
  have hV_spec : ∀ k,
      (V k)ᴴ * (V k) = 1 ∧
      (∀ X : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ, q0 ((V k)ᴴ * X * (V k)) ≤ q0 X) ∧
      (∀ A : Matrix.unitaryGroup (Fin (d (s k))) ℂ,
        q0 (((V k) * (V k)ᴴ) * A.1 - A.1 * ((V k) * (V k)ᴴ)) ≤
          q0 ((φ (s k) z).1 * (φ (s k) z).1 - 1) +
          q0 ((φ (s k) z).1 * A.1 - A.1 * (φ (s k) z).1)) ∧
      q0 ((V k)ᴴ * (φ (s k) z).1 * (V k) + 1) ≤
        q0 ((φ (s k) z).1 * (φ (s k) z).1 - 1) :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcorner_ex k)))
  let B : ∀ k, G → Matrix (Fin (m k)) (Fin (m k)) ℂ :=
    fun k a => (V k)ᴴ * (φ (s k) a).1 * (V k)
  let ψ : ∀ k, G → Matrix.unitaryGroup (Fin (m k)) ℂ := fun k a =>
    if a = 1 then 1
    else if h : q0 ((B k a)ᴴ * (B k a) - 1) ≤ 1 / 2 then
      Classical.choose (q22 (B k a) h)
    else 1
  have hψ1 : ∀ k, ψ k 1 = 1 := fun k => by simp [ψ]
  have hε_tendsto :
      Tendsto (fun k ↦ q0 ((φ (s k) z).1 * (φ (s k) z).1 - 1)) atTop (𝓝 0) :=
    hsq_tendsto.comp hs_tendsto
  have hcomm_tendsto : ∀ a : G,
      Tendsto (fun k ↦
        q0 ((φ (s k) z).1 * (φ (s k) a).1 - (φ (s k) a).1 * (φ (s k) z).1)) atTop (𝓝 0) := by
    intro a
    have hza : Tendsto (fun k ↦ opDist (φ (s k) (z * a)) (φ (s k) z * φ (s k) a)) atTop (𝓝 0) :=
      (hmul z a).comp hs_tendsto
    have haz : Tendsto (fun k ↦ opDist (φ (s k) (a * z)) (φ (s k) a * φ (s k) z)) atTop (𝓝 0) :=
      (hmul a z).comp hs_tendsto
    have hsum : Tendsto (fun k ↦
        opDist (φ (s k) (z * a)) (φ (s k) z * φ (s k) a) +
        opDist (φ (s k) (a * z)) (φ (s k) a * φ (s k) z)) atTop (𝓝 0) := by
      simpa using hza.add haz
    refine squeeze_zero (fun k => q1 _) (fun k => ?_) hsum
    have hsplit :
        (φ (s k) z).1 * (φ (s k) a).1 - (φ (s k) a).1 * (φ (s k) z).1 =
        ((φ (s k) (a * z)).1 - (φ (s k) a).1 * (φ (s k) z).1) -
        ((φ (s k) (z * a)).1 - (φ (s k) z).1 * (φ (s k) a).1) := by
      rw [hcomm a]
      abel
    rw [hsplit]
    calc
      q0 (((φ (s k) (a * z)).1 - (φ (s k) a).1 * (φ (s k) z).1) -
          ((φ (s k) (z * a)).1 - (φ (s k) z).1 * (φ (s k) a).1))
          ≤ q0 ((φ (s k) (a * z)).1 - (φ (s k) a).1 * (φ (s k) z).1) +
            q0 ((φ (s k) (z * a)).1 - (φ (s k) z).1 * (φ (s k) a).1) := q3 _ _
      _ = opDist (φ (s k) (z * a)) (φ (s k) z * φ (s k) a) +
          opDist (φ (s k) (a * z)) (φ (s k) a * φ (s k) z) := by
            rw [add_comm]
            rfl
  have hP_comm_tendsto : ∀ a : G,
      Tendsto (fun k ↦
        q0 (((V k) * (V k)ᴴ) * (φ (s k) a).1 - (φ (s k) a).1 * ((V k) * (V k)ᴴ)))
          atTop (𝓝 0) := by
    intro a
    refine squeeze_zero (fun k => q1 _) (fun k => (hV_spec k).2.2.1 (φ (s k) a)) ?_
    simpa using hε_tendsto.add (hcomm_tendsto a)
  have hB_unitary_tendsto : ∀ a : G,
      Tendsto (fun k ↦ q0 ((B k a)ᴴ * (B k a) - 1)) atTop (𝓝 0) := by
    intro a
    refine squeeze_zero (fun k => q1 _) (fun k => ?_) (hP_comm_tendsto a)
    let A : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ := (φ (s k) a).1
    have hA_mul' : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (φ (s k) a).prop
    have hV_iso := (hV_spec k).1
    have hid : (B k a)ᴴ * (B k a) - 1 =
        (V k)ᴴ * (Aᴴ * (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ))) * (V k) := by
      have hBA : (B k a)ᴴ * (B k a) = (V k)ᴴ * (Aᴴ * (((V k) * (V k)ᴴ) * A)) * (V k) := by
        simp only [B, A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have h1V : (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) =
          (V k)ᴴ * (Aᴴ * (A * ((V k) * (V k)ᴴ))) * (V k) := by
        calc
          (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) = (V k)ᴴ * (V k) := hV_iso.symm
          _ = (V k)ᴴ * (1 : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ) * (V k) := by rw [Matrix.mul_one]
          _ = (V k)ᴴ * (Aᴴ * A) * (V k) := by rw [hA_mul']
          _ = (V k)ᴴ * (Aᴴ * A) * ((V k) * ((V k)ᴴ * (V k))) := by rw [hV_iso, Matrix.mul_one]
          _ = (V k)ᴴ * (Aᴴ * (A * ((V k) * (V k)ᴴ))) * (V k) := by simp only [Matrix.mul_assoc]
      rw [hBA, h1V, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [hid]
    calc
      q0 ((V k)ᴴ * (Aᴴ * (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ))) * (V k))
          ≤ q0 (Aᴴ * (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ))) :=
            (hV_spec k).2.1 _
      _ ≤ q0 Aᴴ * q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) := q4 _ _
      _ = q0 A * q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) := by
            rw [q7]
      _ ≤ 1 * q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) :=
            mul_le_mul_of_nonneg_right (q10 (φ (s k) a)) (q1 _)
      _ = q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) := one_mul _
  have hψ_sub_B_tendsto : ∀ a : G,
      Tendsto (fun k ↦ q0 ((ψ k a).1 - B k a)) atTop (𝓝 0) := by
    intro a
    by_cases ha1 : a = 1
    · subst ha1
      have hzero : (fun k ↦ q0 ((ψ k 1).1 - B k 1)) = fun _ => 0 := by
        funext k
        simp only [ψ, ↓reduceIte, B, h1 (s k), Submonoid.coe_one, Matrix.mul_one, (hV_spec k).1,
          sub_self, q0, map_zero, norm_zero]
      rw [hzero]
      exact tendsto_const_nhds
    · have h2 : Tendsto (fun k ↦ 2 * q0 ((B k a)ᴴ * (B k a) - 1)) atTop (𝓝 0) := by
        simpa using (hB_unitary_tendsto a).const_mul 2
      have hev : ∀ᶠ k in atTop, q0 ((B k a)ᴴ * (B k a) - 1) ≤ 1 / 2 := by
        have hlt := (Metric.tendsto_atTop.mp (hB_unitary_tendsto a)) (1 / 2) (by norm_num)
        obtain ⟨K, hK⟩ := hlt
        filter_upwards [eventually_ge_atTop K] with k hk
        have h := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (q1 _)] at h
        exact h.le
      refine squeeze_zero' (Eventually.of_forall fun k => q1 _) ?_ h2
      filter_upwards [hev] with k hk
      simp only [ψ, ha1, ↓reduceIte, hk, ↓reduceDIte]
      exact Classical.choose_spec (q22 (B k a) hk)
  have hB_mul_tendsto : ∀ a b : G,
      Tendsto (fun k ↦ q0 (B k (a * b) - B k a * B k b)) atTop (𝓝 0) := by
    intro a b
    have hsum : Tendsto (fun k ↦
        q0 (((V k) * (V k)ᴴ) * (φ (s k) a).1 - (φ (s k) a).1 * ((V k) * (V k)ᴴ)) +
        opDist (φ (s k) (a * b)) (φ (s k) a * φ (s k) b)) atTop (𝓝 0) := by
      simpa using (hP_comm_tendsto a).add ((hmul a b).comp hs_tendsto)
    refine squeeze_zero (fun k => q1 _) (fun k => ?_) hsum
    let A : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ := (φ (s k) a).1
    let A' : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ := (φ (s k) b).1
    let A'' : Matrix (Fin (d (s k))) (Fin (d (s k))) ℂ := (φ (s k) (a * b)).1
    have hV_iso := (hV_spec k).1
    have hid : B k (a * b) - B k a * B k b =
        (V k)ᴴ * ((((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * A' + (A'' - A * A')) * (V k) := by
      have hVP : (V k)ᴴ * ((V k) * (V k)ᴴ) = (V k)ᴴ := by
        rw [← Matrix.mul_assoc, hV_iso, Matrix.one_mul]
      calc
        B k (a * b) - B k a * B k b
            = (V k)ᴴ * A'' * (V k) - (V k)ᴴ * (A * ((V k) * (V k)ᴴ) * A') * (V k) := by
              simp only [B, A, A', A'', Matrix.mul_assoc]
        _ = (V k)ᴴ * ((((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * A' +
              (A'' - A * A')) * (V k) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
                ← Matrix.mul_assoc, hVP]
              simp only [Matrix.mul_assoc]
              abel
    rw [hid]
    calc
      q0 ((V k)ᴴ * ((((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * A' +
            (A'' - A * A')) * (V k))
          ≤ q0 ((((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * A' + (A'' - A * A')) :=
            (hV_spec k).2.1 _
      _ ≤ q0 ((((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * A') + q0 (A'' - A * A') :=
            q2 _ _
      _ ≤ q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * q0 A' +
            q0 (A'' - A * A') :=
            add_le_add (q4 _ _) le_rfl
      _ ≤ q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) * 1 + q0 (A'' - A * A') :=
            add_le_add (mul_le_mul_of_nonneg_left (q10 (φ (s k) b)) (q1 _))
              le_rfl
      _ = q0 (((V k) * (V k)ᴴ) * A - A * ((V k) * (V k)ᴴ)) +
            opDist (φ (s k) (a * b)) (φ (s k) a * φ (s k) b) := by
            rw [mul_one]
            rfl
  have hψ_mul : ∀ a b : G,
      Tendsto (fun k ↦ opDist (ψ k (a * b)) (ψ k a * ψ k b)) atTop (𝓝 0) := by
    intro a b
    have hsum : Tendsto (fun k ↦
        q0 ((ψ k (a * b)).1 - B k (a * b)) +
        q0 (B k (a * b) - B k a * B k b) +
        q0 ((ψ k a).1 - B k a) +
        q0 ((ψ k b).1 - B k b)) atTop (𝓝 0) := by
      simpa using (((hψ_sub_B_tendsto (a * b)).add (hB_mul_tendsto a b)).add
        (hψ_sub_B_tendsto a)).add (hψ_sub_B_tendsto b)
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum
    have hsplit :
        (ψ k (a * b)).1 - (ψ k a).1 * (ψ k b).1 =
        ((ψ k (a * b)).1 - B k (a * b)) +
        (B k (a * b) - B k a * B k b) +
        (-(((ψ k a).1 - B k a) * B k b)) +
        (-((ψ k a).1 * ((ψ k b).1 - B k b))) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hBb_norm : q0 (B k b) ≤ 1 :=
      le_trans ((hV_spec k).2.1 _) (q10 (φ (s k) b))
    have hψa_norm : q0 (ψ k a).1 ≤ 1 := q10 (ψ k a)
    change q0 ((ψ k (a * b)).1 - (ψ k a).1 * (ψ k b).1) ≤ _
    rw [hsplit]
    have h12 : q0 (((ψ k (a * b)).1 - B k (a * b)) +
        (B k (a * b) - B k a * B k b)) ≤
        q0 ((ψ k (a * b)).1 - B k (a * b)) +
        q0 (B k (a * b) - B k a * B k b) := q2 _ _
    have h3 : q0 (-(((ψ k a).1 - B k a) * B k b)) ≤
        q0 ((ψ k a).1 - B k a) := by
      rw [q5]
      calc
        q0 (((ψ k a).1 - B k a) * B k b)
            ≤ q0 ((ψ k a).1 - B k a) * q0 (B k b) := q4 _ _
        _ ≤ q0 ((ψ k a).1 - B k a) * 1 :=
              mul_le_mul_of_nonneg_left hBb_norm (q1 _)
        _ = q0 ((ψ k a).1 - B k a) := mul_one _
    have h4 : q0 (-((ψ k a).1 * ((ψ k b).1 - B k b))) ≤
        q0 ((ψ k b).1 - B k b) := by
      rw [q5]
      calc
        q0 ((ψ k a).1 * ((ψ k b).1 - B k b))
            ≤ q0 (ψ k a).1 * q0 ((ψ k b).1 - B k b) := q4 _ _
        _ ≤ 1 * q0 ((ψ k b).1 - B k b) :=
              mul_le_mul_of_nonneg_right hψa_norm (q1 _)
        _ = q0 ((ψ k b).1 - B k b) := one_mul _
    calc
      q0 (((ψ k (a * b)).1 - B k (a * b)) +
            (B k (a * b) - B k a * B k b) +
            (-(((ψ k a).1 - B k a) * B k b)) +
            (-((ψ k a).1 * ((ψ k b).1 - B k b))))
          ≤ q0 (((ψ k (a * b)).1 - B k (a * b)) +
              (B k (a * b) - B k a * B k b) +
              (-(((ψ k a).1 - B k a) * B k b))) +
            q0 (-((ψ k a).1 * ((ψ k b).1 - B k b))) :=
            q2 _ _
      _ ≤ (q0 (((ψ k (a * b)).1 - B k (a * b)) +
              (B k (a * b) - B k a * B k b)) +
            q0 (-(((ψ k a).1 - B k a) * B k b))) +
            q0 (-((ψ k a).1 * ((ψ k b).1 - B k b))) :=
            add_le_add (q2 _ _) le_rfl
      _ ≤ (q0 ((ψ k (a * b)).1 - B k (a * b)) +
            q0 (B k (a * b) - B k a * B k b) +
            q0 ((ψ k a).1 - B k a)) +
            q0 ((ψ k b).1 - B k b) :=
            add_le_add (add_le_add h12 h3) h4
  have hhs_tendsto : Tendsto (fun k ↦ hsDist (ψ k z) 1) atTop (𝓝 0) :=
    hHS m ψ hψ1 hψ_mul
  have hψz_plus_one : Tendsto (fun k ↦ q0 ((ψ k z).1 + 1)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦
        q0 ((ψ k z).1 - B k z) +
        q0 ((φ (s k) z).1 * (φ (s k) z).1 - 1)) atTop (𝓝 0) := by
      simpa using (hψ_sub_B_tendsto z).add hε_tendsto
    refine squeeze_zero (fun k => q1 _) (fun k => ?_) hsum
    have hsplit : (ψ k z).1 + 1 = ((ψ k z).1 - B k z) + (B k z + 1) := by
      abel
    rw [hsplit]
    exact le_trans (q2 _ _) (add_le_add le_rfl (hV_spec k).2.2.2)
  have hlower : Tendsto (fun k ↦ 2 - q0 ((ψ k z).1 + 1)) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub hψz_plus_one
  have hcontra : (2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hlower hhs_tendsto
      (Eventually.of_forall fun k => q20 (hm k) (ψ k z))
  linarith

end OMA.P_Green100_green_100_variants_operator_norm_R2_H3

theorem OMA.solution : OMA.R_Green100_green_100_variants_operator_norm_R2.H3 :=
  OMA.P_Green100_green_100_variants_operator_norm_R2_H3.main
