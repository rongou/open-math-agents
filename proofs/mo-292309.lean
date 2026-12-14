import OMAStatements.S_mo_292309
open Matrix

lemma trace_ctm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (M.conjTranspose * M).trace.re := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (M j i).re, mul_self_nonneg (M j i).im]

lemma sq_as_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : M ^ 2 = M * M := pow_two M

lemma trace_young {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    (X * Y).trace.re ≤ (1 / 2) * (X ^ 2).trace.re + (1 / 2) * (Y ^ 2).trace.re := by
  have h := trace_ctm_nonneg (X - Y)
  rw [conjTranspose_sub, hX.eq, hY.eq, sub_mul, mul_sub,
    mul_sub] at h
  simp only [trace_sub, Complex.sub_re] at h
  rw [trace_mul_comm Y X] at h
  rw [sq_as_mul X, sq_as_mul Y]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n A B hA hB
  refine ⟨trace_young A B hA hB, ?_⟩
  have h1 : (B * A * (A * B)).trace = (A * A * (B * B)).trace := by
    rw [mul_assoc B, trace_mul_comm]
    simp only [mul_assoc]
  have h2 : (A * B * (B * A)).trace = (A * A * (B * B)).trace := by
    rw [trace_mul_comm, h1]
  have h3 : (B * A * (B * A)).trace = (A * B * (A * B)).trace := by
    rw [mul_assoc B, trace_mul_comm]
    simp only [mul_assoc]
  have h := trace_ctm_nonneg (A * B - B * A)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq,
    hB.eq, sub_mul, mul_sub, mul_sub] at h
  simp only [trace_sub, Complex.sub_re] at h
  rw [h1, h2, h3] at h
  have h4 := trace_young (A ^ 2) (B ^ 2) (hA.pow 2) (hB.pow 2)
  rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 from rfl, sq_as_mul A, sq_as_mul B] at h4
  rw [sq_as_mul (A * B)]
  linarith
