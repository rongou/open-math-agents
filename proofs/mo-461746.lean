-- Upstream: statements/mo-461746.lean (declaration OMA.S_mo_461746.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_461746
import Mathlib

open OMA.S_mo_461746
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_461746.main := by
  intro n
  refine ⟨fun A B => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [lieBracket, conjTranspose_sub, conjTranspose_mul, A.2.1, B.2.1, neg_mul_neg]
    abel
  · rw [lieBracket, trace_sub, trace_mul_comm, sub_self]
  · rintro ⟨⟨A1, hA1⟩, ⟨B1, hB1⟩⟩ ⟨⟨A2, hA2⟩, ⟨B2, hB2⟩⟩ h
    have h1 : A1 + Complex.I • B1 = A2 + Complex.I • B2 := congrArg Subtype.val h
    have h2 : -A1 + Complex.I • B1 = -A2 + Complex.I • B2 := by
      have := congrArg conjTranspose h1
      simpa [conjTranspose_add, conjTranspose_smul, hA1.1, hB1.1, hA2.1, hB2.1] using this
    have hA : A1 = A2 := by
      have e : (2:ℂ) • A1 = (2:ℂ) • A2 := by
        calc (2:ℂ) • A1 = (A1 + Complex.I • B1) - (-A1 + Complex.I • B1) := by module
          _ = (A2 + Complex.I • B2) - (-A2 + Complex.I • B2) := by rw [h1, h2]
          _ = _ := by module
      exact smul_right_injective _ two_ne_zero e
    subst hA
    have hB : B1 = B2 := smul_right_injective _ Complex.I_ne_zero (add_left_cancel h1)
    subst hB
    rfl
  · rintro ⟨M, hM⟩
    have s1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have s2 : star (-(Complex.I / 2)) = Complex.I / 2 := by simp [Complex.star_def]; ring
    have hI : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    refine ⟨⟨⟨(1 / 2 : ℂ) • (M - Mᴴ), ?_, ?_⟩, ⟨(-(Complex.I / 2)) • (M + Mᴴ), ?_, ?_⟩⟩, ?_⟩
    · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, s1]; module
    · rw [trace_smul, trace_sub, trace_conjTranspose, hM, star_zero, sub_zero, smul_zero]
    · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, s2]; module
    · rw [trace_smul, trace_add, trace_conjTranspose, hM, star_zero, add_zero, smul_zero]
    · apply Subtype.ext
      show (1 / 2 : ℂ) • (M - Mᴴ) + Complex.I • ((-(Complex.I / 2)) • (M + Mᴴ)) = M
      rw [smul_smul, hI]; module
  · rintro ⟨⟨A1, _⟩, ⟨B1, _⟩⟩ ⟨⟨A2, _⟩, ⟨B2, _⟩⟩
    simp only [lieBracket, complexify, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring)
