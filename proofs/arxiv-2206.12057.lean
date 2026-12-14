import OMAStatements.S_arxiv_2206_12057
import Mathlib

open OMA.S_arxiv_2206_12057

theorem OMA.L12057.row0 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 0 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row1 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 1 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row2 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 2 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row3 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 3 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row4 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 4 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row5 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 5 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row6 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 6 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row7 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 7 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.row8 (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 j =
      (-((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • adoMatrix t s) 8 j := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  fin_cases j <;>
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> (try simp only [hs, hs3]) <;> (try ring_nf)

theorem OMA.L12057.rad_sq : radical ^ 2 = -3 := by
  rw [radical, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem OMA.L12057.root_eq : root = (1 + radical) / 2 := by
  apply Complex.ext
  · rw [root, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    simp [radical]
  · rw [root, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    simp [radical]

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  show adoMatrix t radical ^ 3 = _
  have hw : root ^ 2 = (radical - 1) / 2 := by
    rw [OMA.L12057.root_eq]
    have := OMA.L12057.rad_sq
    linear_combination (1 / 4 : ℂ) * this
  rw [hw, pow_succ, sq]
  have hr := OMA.L12057.rad_sq
  ext i j
  fin_cases i
  · exact OMA.L12057.row0 t radical ht hr j
  · exact OMA.L12057.row1 t radical ht hr j
  · exact OMA.L12057.row2 t radical ht hr j
  · exact OMA.L12057.row3 t radical ht hr j
  · exact OMA.L12057.row4 t radical ht hr j
  · exact OMA.L12057.row5 t radical ht hr j
  · exact OMA.L12057.row6 t radical ht hr j
  · exact OMA.L12057.row7 t radical ht hr j
  · exact OMA.L12057.row8 t radical ht hr j
