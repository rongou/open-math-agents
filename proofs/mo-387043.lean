import OMAStatements.S_mo_387043
import Mathlib

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace OMA.P387043

theorem exp_herm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (s : ℝ) :
    exp (s • A) = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => Real.exp (s * hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hA.eigenvectorUnitary with hUdef
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU
  have hunit : IsUnit U := ⟨⟨U, star U, hU', hU⟩, rfl⟩
  have hs : s • A = U * diagonal (fun i => s * hA.eigenvalues i) * U⁻¹ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hinv, ← hUdef]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply, hij]
  rw [hs, exp_conj _ _ hunit, exp_diagonal, hinv]
  congr 2
  funext i
  rw [Pi.exp_def, Real.exp_eq_exp_ℝ]

theorem entry_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : |X j j| ≤ ‖X‖ := by
  have h := X.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm
    (X *ᵥ (EuclideanSpace.single j (1 : ℝ)))) j
  simp at h h2
  exact h2.trans h

theorem term_le (t : ℝ) (ht : 0 ≤ t) (a b c w1 w2 : ℝ) (h1 : w1 ≠ 0 → a + b ≤ 0)
    (h2 : w2 ≠ 0 → a + c ≤ 0) :
    |Real.exp (t / 2 * b) * w1 * Real.exp (t * a) * w2 * Real.exp (t / 2 * c)| ≤ |w1| * |w2| := by
  by_cases hw1 : w1 = 0
  · simp [hw1]
  by_cases hw2 : w2 = 0
  · simp [hw2]
  have e : Real.exp (t / 2 * b) * w1 * Real.exp (t * a) * w2 * Real.exp (t / 2 * c) =
      Real.exp (t / 2 * ((a + b) + (a + c))) * (w1 * w2) := by
    rw [show t / 2 * ((a + b) + (a + c)) = t / 2 * b + t * a + t / 2 * c by ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [e, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle : Real.exp (t / 2 * ((a + b) + (a + c))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := h1 hw1
    have := h2 hw2
    nlinarith
  nlinarith [abs_nonneg w1, abs_nonneg w2, mul_nonneg (abs_nonneg w1) (abs_nonneg w2)]

theorem norm_le_entries {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X‖ ≤ ∑ j, ∑ k, |X j k| * ‖(single j k (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ)‖ := by
  conv_lhs => rw [matrix_eq_sum_single X]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have : (single j k (X j k) : Matrix (Fin n) (Fin n) ℝ) = X j k • single j k (1 : ℝ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this, norm_smul, Real.norm_eq_abs]

end OMA.P387043

open OMA.P387043 in
theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ, U = ↑hA.eigenvectorUnitary := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin n) (Fin n) ℝ, V = ↑hB.eigenvectorUnitary := ⟨_, rfl⟩
  have hV : star V * V = 1 := by rw [hVdef]; exact Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hV' : V * star V = 1 := by rw [hVdef]; exact Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  rw [← hUdef, ← hVdef]
  obtain ⟨W, hW⟩ : ∃ W, W = star U * V := ⟨_, rfl⟩
  rw [← hW]
  let Nt : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Matrix.of fun j k =>
    ∑ i, Real.exp (t / 2 * hB.eigenvalues j) * W i j * Real.exp (t * hA.eigenvalues i) * W i k * Real.exp (t / 2 * hB.eigenvalues k)
  have hM : ∀ t : ℝ, exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B) = V * Nt t * star V := by
    intro t
    rw [exp_herm B hB, exp_herm A hA, ← hUdef, ← hVdef]
    have hN : Nt t = diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) * star W *
        diagonal (fun i => Real.exp (t * hA.eigenvalues i)) * W * diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) := by
      ext j k
      rw [mul_diagonal, mul_apply]
      simp only [Nt, of_apply, mul_diagonal, diagonal_mul, star_apply, star_trivial,
        Finset.sum_mul]
    rw [hN, hW, star_mul, star_star]
    simp only [Matrix.mul_assoc]
  have hN : ∀ t : ℝ, Nt t = star V * (exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)) * V := by
    intro t
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one]
  constructor
  · rintro ⟨C, hC⟩ i j hij
    by_contra hpos
    push Not at hpos
    set s := hA.eigenvalues i + hB.eigenvalues j
    set w := W i j ^ 2
    have hw : 0 < w := by positivity
    set K := ‖star V‖ * C * ‖V‖
    have hbound : ∀ t : ℝ, 0 ≤ t → Real.exp (t * s) * w ≤ K := by
      intro t ht
      have h1 : Nt t j j ≤ K := by
        refine (le_abs_self _).trans ((entry_le _ j).trans ?_)
        rw [hN t]
        refine (l2_opNorm_mul _ _).trans ?_
        refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _))
          (norm_nonneg _)
      have h2 : Real.exp (t * s) * w ≤ Nt t j j := by
        have e : ∀ i', Real.exp (t / 2 * hB.eigenvalues j) * W i' j * Real.exp (t * hA.eigenvalues i') * W i' j *
            Real.exp (t / 2 * hB.eigenvalues j) = Real.exp (t * (hA.eigenvalues i' + hB.eigenvalues j)) * W i' j ^ 2 := by
          intro i'
          rw [show t * (hA.eigenvalues i' + hB.eigenvalues j) = t / 2 * hB.eigenvalues j + t * hA.eigenvalues i' + t / 2 * hB.eigenvalues j by ring,
            Real.exp_add, Real.exp_add]
          ring
        simp only [Nt, of_apply, e]
        exact Finset.single_le_sum (f := fun i' => Real.exp (t * (hA.eigenvalues i' + hB.eigenvalues j)) * W i' j ^ 2)
          (fun i' _ => by positivity) (Finset.mem_univ i)
      linarith
    have hK : 0 ≤ K := by
      have := hbound 0 le_rfl
      have : 0 < Real.exp (0 * s) * w := by positivity
      linarith
    have ht : 0 ≤ (K / w + 1) / s := by positivity
    have := hbound _ ht
    have h3 := Real.add_one_le_exp ((K / w + 1) / s * s)
    rw [div_mul_cancel₀ _ hpos.ne'] at h3 this
    have h4 : K / w * w = K := div_mul_cancel₀ _ hw.ne'
    nlinarith [mul_le_mul_of_nonneg_right h3 hw.le]
  · intro h
    refine ⟨‖V‖ * (∑ j, ∑ k, (∑ i, |W i j| * |W i k|) *
      ‖(single j k (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ)‖) * ‖star V‖, fun t ht => ?_⟩
    rw [hM]
    refine (l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_le_entries _).trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [Nt, of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact term_le t ht (hA.eigenvalues i) (hB.eigenvalues j) (hB.eigenvalues k) (W i j) (W i k) (h i j) (h i k)
