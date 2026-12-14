import OMAStatements.S_mo_409354
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

open OMA.S_mo_409354

private lemma char_det_eq (k r σ : ℝ) (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) =
      (lam + 1) * (lam ^ 3 + (σ + 1 : ℂ) * lam ^ 2 +
        (σ * (1 + k - r) : ℂ) * lam + (σ * k : ℂ)) := by
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have h0 : (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) 3 0 = 0 := by
    simp [jacobianAtZero]
  have h1 : (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) 3 1 = 0 := by
    simp [jacobianAtZero]
  have h2 : (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) 3 2 = 0 := by
    simp [jacobianAtZero]
  have h3 : (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) 3 3 = lam + 1 := by
    simp [jacobianAtZero, sub_neg_eq_add]
  rw [h0, h1, h2, h3]
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [mul_zero, zero_mul, zero_add, hv3, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    hs0, hs1, hs2, jacobianAtZero]
  simp [Matrix.of_apply]
  ring

private lemma real_cubic_has_root (a b c : ℝ) : ∃ x : ℝ, x ^ 3 + a * x ^ 2 + b * x + c = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + a * x ^ 2 + b * x + c
  let M : ℝ := |a| + |b| + |c| + 1
  have hM1 : 1 ≤ M := by
    have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c
    linarith
  have hMpos : 0 < M := by linarith
  have hf_pos : 0 ≤ f M := by
    have h1 : |a| * M ^ 2 + |b| * M + |c| ≤ (|a| + |b| + |c|) * M ^ 2 := by
      have hM2 : M ≤ M ^ 2 := by nlinarith
      have h12 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
    have h2 : -a * M ^ 2 ≤ |a| * M ^ 2 := by
      nlinarith [neg_le_abs a, sq_nonneg M]
    have h3 : -b * M ≤ |b| * M := by
      nlinarith [neg_le_abs b]
    have h4 : -c ≤ |c| := neg_le_abs c
    have hM3 : (|a| + |b| + |c|) * M ^ 2 < M ^ 3 := by
      have : |a| + |b| + |c| < M := by linarith
      nlinarith [sq_pos_of_pos hMpos]
    dsimp only [f]
    linarith
  have hf_neg : f (-M) ≤ 0 := by
    have h1 : |a| * M ^ 2 + |b| * M + |c| ≤ (|a| + |b| + |c|) * M ^ 2 := by
      have hM2 : M ≤ M ^ 2 := by nlinarith
      have h12 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
    have h2 : a * (-M) ^ 2 ≤ |a| * M ^ 2 := by
      nlinarith [le_abs_self a, sq_nonneg M]
    have h3 : b * (-M) ≤ |b| * M := by
      nlinarith [neg_le_abs b]
    have h4 : c ≤ |c| := le_abs_self c
    have hM3 : (|a| + |b| + |c|) * M ^ 2 < M ^ 3 := by
      have : |a| + |b| + |c| < M := by linarith
      nlinarith [sq_pos_of_pos hMpos]
    dsimp only [f]
    have : (-M) ^ 3 = -(M ^ 3) := by ring
    linarith
  have hcont : ContinuousOn f (Set.Icc (-M) M) := by
    refine Continuous.continuousOn ?_
    unfold f
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) := ⟨hf_neg, hf_pos⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont hmem
  exact ⟨x, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_409354.main := by
  intro k r σ hk hr hσ
  refine ⟨?_, char_det_eq k r σ, ?_⟩
  · intro x X Y Z
    constructor
    · rintro ⟨rfl, hX, hY, hZ⟩
      have hZ0 : Z = 0 := by linarith
      have hY0 : Y = 0 := by linarith
      rw [hY0] at hX
      have hkx : k * x = 0 := by nlinarith
      have hx0 : x = 0 := (mul_eq_zero.1 hkx).resolve_left hk.ne'
      exact ⟨hx0, rfl, hY0, hZ0⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  · intro hr_gt
    let a : ℝ := σ + 1
    let b : ℝ := σ * (1 + k - r)
    let c : ℝ := σ * k
    have hc_pos : 0 < c := mul_pos hσ hk
    have hab_lt_c : a * b < c := by
      have hσ1 : 0 < σ + 1 := by linarith
      have h1 : (1 + k) * (σ + 1) - k < r * (σ + 1) := by
        have := mul_lt_mul_of_pos_right hr_gt hσ1
        have hdiv : k / (σ + 1) * (σ + 1) = k := div_mul_cancel₀ k hσ1.ne'
        linarith
      dsimp only [a, b, c]
      nlinarith
    obtain ⟨r₁, hr₁⟩ := real_cubic_has_root a b c
    by_cases hr1_pos : 0 < r₁
    · refine ⟨(r₁ : ℂ), ?_, by simpa using hr1_pos⟩
      rw [char_det_eq]
      have hc0 : (r₁ : ℂ) ^ 3 + (σ + 1 : ℂ) * (r₁ : ℂ) ^ 2 +
          (σ * (1 + k - r) : ℂ) * (r₁ : ℂ) + (σ * k : ℂ) = 0 := by
        exact_mod_cast hr₁
      rw [hc0, mul_zero]
    · push Not at hr1_pos
      let u : ℝ := a + r₁
      let v : ℝ := b + r₁ * u
      have hcv : c = -r₁ * v := by
        dsimp only [u, v]
        linarith
      have hr1_neg : r₁ < 0 := by
        by_contra h
        have hr1_0 : r₁ = 0 := le_antisymm hr1_pos (not_lt.1 h)
        rw [hr1_0] at hcv
        linarith
      have hv_pos : 0 < v := by nlinarith
      have hu_neg : u < 0 := by
        by_contra hu_ge
        push Not at hu_ge
        have hid : a * b - c = u * (v - r₁ * u + r₁ ^ 2) := by
          have ha : a = u - r₁ := by dsimp only [u]; ring
          have hb : b = v - r₁ * u := by dsimp only [v]; ring
          rw [ha, hb, hcv]
          ring
        have hpos2 : 0 ≤ u * (v - r₁ * u + r₁ ^ 2) := by
          have : 0 ≤ v - r₁ * u + r₁ ^ 2 := by nlinarith [sq_nonneg r₁]
          exact mul_nonneg hu_ge this
        linarith
      have hfac : ∀ lam : ℂ,
          lam ^ 3 + (σ + 1 : ℂ) * lam ^ 2 + (σ * (1 + k - r) : ℂ) * lam + (σ * k : ℂ) =
            (lam - (r₁ : ℂ)) * (lam ^ 2 + (u : ℂ) * lam + (v : ℂ)) := by
        intro lam
        have ha : (σ + 1 : ℂ) = (u : ℂ) - (r₁ : ℂ) := by
          have : σ + 1 = u - r₁ := by dsimp only [u, a]; ring
          exact_mod_cast this
        have hb : (σ * (1 + k - r) : ℂ) = (v : ℂ) - (r₁ : ℂ) * (u : ℂ) := by
          have : σ * (1 + k - r) = v - r₁ * u := by dsimp only [v, b]; ring
          exact_mod_cast this
        have hc : (σ * k : ℂ) = -(r₁ : ℂ) * (v : ℂ) := by
          exact_mod_cast hcv
        rw [ha, hb, hc]
        ring
      by_cases hdisc : 4 * v ≤ u ^ 2
      · let lam : ℝ := (-u + Real.sqrt (u ^ 2 - 4 * v)) / 2
        refine ⟨(lam : ℂ), ?_, ?_⟩
        · rw [char_det_eq, hfac]
          have hq : (lam : ℂ) ^ 2 + (u : ℂ) * (lam : ℂ) + (v : ℂ) = 0 := by
            have hqr : lam ^ 2 + u * lam + v = 0 := by
              have hsq : Real.sqrt (u ^ 2 - 4 * v) ^ 2 = u ^ 2 - 4 * v :=
                Real.sq_sqrt (by linarith)
              dsimp only [lam]
              nlinarith
            exact_mod_cast hqr
          rw [hq, mul_zero, mul_zero]
        · simp only [Complex.ofReal_re]
          have hsq := Real.sqrt_nonneg (u ^ 2 - 4 * v)
          dsimp only [lam]
          linarith
      · push Not at hdisc
        let lam : ℂ := ⟨-u / 2, Real.sqrt (4 * v - u ^ 2) / 2⟩
        refine ⟨lam, ?_, ?_⟩
        · rw [char_det_eq, hfac]
          have hq : lam ^ 2 + (u : ℂ) * lam + (v : ℂ) = 0 := by
            have hsq : Real.sqrt (4 * v - u ^ 2) * Real.sqrt (4 * v - u ^ 2) = 4 * v - u ^ 2 :=
              Real.mul_self_sqrt (by linarith)
            apply Complex.ext
            · rw [pow_two]
              simp only [lam, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.zero_re]
              nlinarith
            · rw [pow_two]
              simp only [lam, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.zero_im]
              ring
          rw [hq, mul_zero, mul_zero]
        · simp only [lam]
          linarith
