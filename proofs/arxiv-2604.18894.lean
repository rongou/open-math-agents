import OMAStatements.S_arxiv_2604_18894

open OMA.S_arxiv_2604_18894
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  have hAinv : ∀ x : ℝ, (A x)⁻¹ = !![1, -x; 0, 1] := by
    intro x
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : ∀ x : ℝ,
      (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] ∧
      (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
    intro x
    rw [hAinv x]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, As1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, As2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hfeas : ∀ x : ℝ, Feasible x ↔ x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
    intro x
    unfold Feasible
    rw [(hconj x).1, (hconj x).2]
    constructor
    · rintro ⟨h1, h2⟩
      have h101 := h1 0 1
      have h211 := h2 1 1
      simp at h101 h211
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hge, hle⟩
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;> simp <;> linarith
      · intro i j
        fin_cases i <;> fin_cases j <;> (dsimp; nlinarith)
  have hf_eq : ∀ x : ℝ, f x = 4 + 2 * x + 2 * x ^ 2 := by
    intro x
    unfold f
    simp [A, G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hgram : ∀ x : ℝ, (A x)ᵀ * G * A x = !![2, 2 * x + 1; 2 * x + 1, 2 * x ^ 2 + 2 * x + 2] := by
    intro x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hconj, hfeas, hf_eq, ?_, ?_, ?_, ?_⟩
  · refine ⟨(hfeas (-1)).mpr ⟨le_rfl, by norm_num⟩, fun x hx => ?_⟩
    rcases (hfeas x).mp hx with ⟨hge, hle⟩
    rw [hf_eq x, hf_eq (-1)]
    constructor
    · nlinarith
    · intro heq
      have hfact : 2 * (x + 1) * (x + 0) = 0 := by linarith
      have h1 : x = -1 ∨ x = 0 := by
        rcases mul_eq_zero.mp hfact with h | h
        · left
          have := (mul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
          linarith
        · right; linarith
      rcases h1 with rfl | rfl
      · rfl
      · linarith
  · refine ⟨(hfeas (-1 / 2)).mpr ⟨by norm_num, le_rfl⟩, fun x hx => ?_⟩
    rw [hf_eq x, hf_eq (-1 / 2)]
    constructor
    · nlinarith [sq_nonneg (x + 1 / 2)]
    · intro heq
      have hsq : (x + 1 / 2) ^ 2 = 0 := by linarith
      have := sq_eq_zero_iff.mp hsq
      linarith
  · constructor
    · rw [(hconj (-1)).1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · rw [(hconj (-1)).2]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro x
    rw [hgram x]
    constructor
    · intro hdiag
      have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide)
      simp at h01
      linarith
    · rintro rfl
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | contradiction | norm_num
