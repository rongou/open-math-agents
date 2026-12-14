import OMAStatements.S_mo_40634
import Mathlib

open OMA.S_mo_40634 in
theorem OMA.solution : type_of% @OMA.S_mo_40634.main := by
  intro p q
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Multiplicativity
    intro z w
    simp [hodgeEmbed, Matrix.fromBlocks_multiply, smul_smul, mul_comm]
  · -- Unit
    simp [hodgeEmbed, Matrix.fromBlocks_one]
  · -- U(1) conjugation preserves U(p, q)
    intro z g hz hg
    unfold inUpq at hg ⊢
    have hct : (hodgeEmbed p q z).conjTranspose = hodgeEmbed p q (star z) := by
      simp [hodgeEmbed, Matrix.fromBlocks_conjTranspose]
    have hct' : (hodgeEmbed p q (star z)).conjTranspose = hodgeEmbed p q z := by
      simp [hodgeEmbed, Matrix.fromBlocks_conjTranspose]
    have hcomm : hodgeEmbed p q z * Jpq p q * hodgeEmbed p q (star z) = Jpq p q := by
      simp only [hodgeEmbed, Jpq, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, smul_smul,
        smul_zero]
      rw [hz, one_smul]
    have hcomm' : hodgeEmbed p q (star z) * Jpq p q * hodgeEmbed p q z = Jpq p q := by
      simp only [hodgeEmbed, Jpq, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, smul_smul,
        smul_zero]
      rw [mul_comm z (star z), hz, one_smul]
    calc (hodgeEmbed p q z * g * hodgeEmbed p q (star z)).conjTranspose * Jpq p q *
          (hodgeEmbed p q z * g * hodgeEmbed p q (star z))
        = (hodgeEmbed p q z * g.conjTranspose * hodgeEmbed p q (star z)) * Jpq p q *
          (hodgeEmbed p q z * g * hodgeEmbed p q (star z)) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, hct, hct']
      _ = hodgeEmbed p q z * g.conjTranspose *
          (hodgeEmbed p q (star z) * Jpq p q * hodgeEmbed p q z) * g * hodgeEmbed p q (star z) := by
            simp [Matrix.mul_assoc]
      _ = hodgeEmbed p q z * (g.conjTranspose * Jpq p q * g) * hodgeEmbed p q (star z) := by
            rw [hcomm']; simp [Matrix.mul_assoc]
      _ = hodgeEmbed p q z * Jpq p q * hodgeEmbed p q (star z) := by rw [hg]
      _ = Jpq p q := hcomm
  · -- Fixed points of Cartan involution θ(g) = φ(-1) g φ(-1) on U(p, q) are U(p) × U(q)
    intro g
    constructor
    · rintro ⟨hg, hfix⟩
      have hblk := hfix
      conv_lhs at hblk => rw [← Matrix.fromBlocks_toBlocks g]
      conv_rhs at hblk => rw [← Matrix.fromBlocks_toBlocks g]
      simp only [hodgeEmbed, Matrix.fromBlocks_multiply, neg_smul, one_smul, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, neg_neg] at hblk
      have h12 : -g.toBlocks₁₂ = g.toBlocks₁₂ := by
        simpa using congrArg Matrix.toBlocks₁₂ hblk
      have h21 : -g.toBlocks₂₁ = g.toBlocks₂₁ := by
        simpa using congrArg Matrix.toBlocks₂₁ hblk
      have hB : g.toBlocks₁₂ = 0 := by
        ext i j
        have h := congrFun (congrFun h12 i) j
        simp only [Matrix.neg_apply] at h
        have h2 : (2 : ℂ) * g.toBlocks₁₂ i j = 0 := by linear_combination -h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hC : g.toBlocks₂₁ = 0 := by
        ext i j
        have h := congrFun (congrFun h21 i) j
        simp only [Matrix.neg_apply] at h
        have h2 : (2 : ℂ) * g.toBlocks₂₁ i j = 0 := by linear_combination -h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hg_eq : g = Matrix.fromBlocks g.toBlocks₁₁ 0 0 g.toBlocks₂₂ := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
        rw [hB, hC]
      unfold inUpq at hg
      rw [hg_eq] at hg
      simp only [Jpq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, Matrix.mul_neg] at hg
      have hA : g.toBlocks₁₁.conjTranspose * g.toBlocks₁₁ = 1 := by
        simpa using congrArg Matrix.toBlocks₁₁ hg
      have hD : g.toBlocks₂₂.conjTranspose * g.toBlocks₂₂ = 1 := by
        have h := congrArg Matrix.toBlocks₂₂ hg
        simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.neg_mul] at h
        exact neg_inj.mp h
      exact ⟨g.toBlocks₁₁, g.toBlocks₂₂, hA, hD, hg_eq⟩
    · rintro ⟨A, D, hA, hD, rfl⟩
      constructor
      · unfold inUpq
        simp [Jpq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hA, hD]
      · simp [hodgeEmbed, Matrix.fromBlocks_multiply]
