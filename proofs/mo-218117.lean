import OMAStatements.S_mo_218117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218117.main := by
  intro K _ g _ _ n a ha _
  classical
  let A := Matrix.vandermonde a
  have hd : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ha
  refine ⟨hd, ?_⟩
  intro y
  let B := A⁻¹
  have hB : A * B = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  refine ⟨fun k => ∑ j : Fin n, B k j • y j, ?_⟩
  funext i
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hentry (j : Fin n) :
      (∑ k : Fin n, a i ^ (k : ℕ) * B k j) = if i = j then 1 else 0 := by
    have h := congrArg (· i j) hB
    simpa only [A, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] using h
  simp_rw [← Finset.sum_smul, hentry]
  simp
