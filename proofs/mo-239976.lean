import OMAStatements.S_mo_239976
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  classical
  have hint : ∀ i, IsIntegral ℚ (x i) := by
    intro i
    obtain ⟨hirr, -, -, h0, -⟩ := hx i
    exact isAlgebraic_iff_isIntegral.mp ⟨p i, hirr.ne_zero, h0⟩
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x' : Fin n → K := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨(pb.gen : ℝ), pb.dim, Matrix.of (fun i j => pb.basis.repr (x' i) j), ?_, ?_, ?_, ?_⟩
  · exact (Algebra.IsIntegral.isIntegral (R := ℚ) pb.gen).map K.val
  · rw [← pb.natDegree_minpoly]
    congr 1
    exact minpoly.algebraMap_eq (algebraMap K ℝ).injective pb.gen
  · intro i
    calc x i = ((x' i : K) : ℝ) := rfl
      _ = ((∑ j, pb.basis.repr (x' i) j • pb.basis j : K) : ℝ) := by rw [pb.basis.sum_repr]
      _ = _ := by
        simp [PowerBasis.basis_eq_pow, Rat.smul_def]
  · have e1 : LinearIndependent ℚ x ↔ LinearIndependent ℚ x' :=
      K.val.toLinearMap.linearIndependent_iff_of_injOn (v := x') (Subtype.val_injective.injOn)
    have e2 : LinearIndependent ℚ ((fun i j => pb.basis.repr (x' i) j) : Fin n → Fin pb.dim → ℚ)
        ↔ LinearIndependent ℚ x' :=
      pb.basis.equivFun.toLinearMap.linearIndependent_iff_of_injOn (v := x')
        (pb.basis.equivFun.injective.injOn)
    rw [e1, ← e2, linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row,
      Fintype.card_fin, Set.finrank]
    constructor
    · intro h
      exact h.symm
    · intro h
      exact h.symm
