import OMAStatements.S_mo_363684
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_363684.main := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · have : P = X 1 ^ 2 - (X 2 * X 0) * X 2 := by simp only [P]; ring
        rw [this]
        exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
    · rw [Ideal.span_le]
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · have : (X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) = P + (X 2 * X 0) * X 2 := by simp only [P]; ring
        rw [this]
        exact Ideal.add_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
  · intro h
    let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] DualNumber ℂ := aeval ![0, DualNumber.eps, 0]
    have hle : Ideal.span {(X 1 ^ 2 : MvPolynomial (Fin 3) ℂ), X 2} ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl <;> simp [φ, RingHom.mem_ker, pow_two]
    have := hle h
    simp [φ, RingHom.mem_ker] at this
    have h2 := congrArg TrivSqZeroExt.snd this
    simp at h2
  · refine ⟨fun s => ![1, s, s], ?_, rfl, ?_, ?_, ?_⟩
    · rw [differentiable_pi]
      intro i
      fin_cases i <;> simp [differentiable_const]
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
      · exact hasDerivAt_id' (0 : ℂ)
      · exact hasDerivAt_id' (0 : ℂ)
    · intro s; simp [P]
    · intro s; rfl

