import OMAStatements.S_mo_368264
import Mathlib

open Polynomial OMA.S_mo_368264

theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  refine ⟨3, X ^ 3 + X, ![Complex.I, -Complex.I, 0], by norm_num, ?_, ?_, ?_, MvPolynomial.X 0, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff] <;> norm_num at h
  · simp [Fin.prod_univ_three]
    have : (C Complex.I) * (C Complex.I) = (-1 : ℂ[X]) := by rw [← C_mul]; simp
    linear_combination X * this
  · intro h
    have hmem : Complex.I ∈ IntermediateField.adjoin ℚ (Set.range ![Complex.I, -Complex.I, 0]) :=
      IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨q, hq⟩ := hmem
    have := congrArg Complex.im hq
    simp at this
  · simp only [IsResolvent, MvPolynomial.aeval_X]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      simp only [Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hI : Complex.I ∈ IntermediateField.adjoin ℚ ({(![Complex.I, -Complex.I, 0] : Fin 3 → ℂ) 0} : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ rfl
      fin_cases i
      · exact hI
      · simpa using neg_mem hI
      · simpa using zero_mem _
  · intro h
    have := @h 1 (Equiv.swap 1 2) (by simp [conjValue, Equiv.swap_apply_of_ne_of_ne])
    have := congrArg (· 1) this
    simp at this
