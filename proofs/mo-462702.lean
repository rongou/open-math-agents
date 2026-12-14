import OMAStatements.S_mo_462702
import Mathlib

open Matrix MvPolynomial OMA.S_mo_462702 in
theorem OMA.solution : type_of% @OMA.S_mo_462702.main := by
  let dA : MvPolynomial (Four × Four) ℚ :=
    X (Sum.inl 0, Sum.inl 0) * X (Sum.inl 1, Sum.inl 1) - X (Sum.inl 0, Sum.inl 1) * X (Sum.inl 1, Sum.inl 0)
  let dD : MvPolynomial (Four × Four) ℚ :=
    X (Sum.inr 0, Sum.inr 0) * X (Sum.inr 1, Sum.inr 1) - X (Sum.inr 0, Sum.inr 1) * X (Sum.inr 1, Sum.inr 0)
  refine ⟨!![dA, 0; 0, dD], ?_, ?_⟩
  · have h1 : IsHomogeneous dA 2 := by
      apply IsHomogeneous.sub <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
    have h2 : IsHomogeneous dD 2 := by
      apply IsHomogeneous.sub <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, isHomogeneous_zero]
  · intro A B D
    simp only [det_fromBlocks_zero₂₁, det_fin_two]
    simp [dA, dD]

