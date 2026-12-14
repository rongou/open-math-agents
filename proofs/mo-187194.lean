import OMAStatements.S_mo_187194
import Mathlib

/-!
The row action sends the basis vector `single i c` to `c • M i`, and a linear map out of the
finitely supported functions is determined by its values on these vectors. So a matrix is
recovered from its action (rows are the images of the basis vectors), every endomorphism comes
from the matrix of its values on the basis, and the three algebraic identities are checked on
the vectors `single i c`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  have hs : ∀ (M : OMA.S_mo_187194.RowFinite ι R) (i : ι) (c : R),
      OMA.S_mo_187194.rowAction M (Finsupp.single i c) = c • M i := by
    intro M i c
    unfold OMA.S_mo_187194.rowAction
    rw [Finsupp.linearCombination_single]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro M N h
    funext i
    have h1 := hs M i 1
    have h2 := hs N i 1
    rw [h] at h1
    rw [one_smul] at h1 h2
    exact h1.symm.trans h2
  · intro φ
    refine ⟨fun i => φ (Finsupp.single i 1), ?_⟩
    apply Finsupp.lhom_ext
    intro i c
    rw [hs]
    show c • φ (Finsupp.single i 1) = φ (Finsupp.single i c)
    rw [← LinearMap.map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · intro M N
    apply Finsupp.lhom_ext
    intro i c
    rw [LinearMap.add_apply, hs, hs, hs, Pi.add_apply, smul_add]
  · intro M N
    apply Finsupp.lhom_ext
    intro i c
    rw [LinearMap.comp_apply, hs, hs]
    show c • OMA.S_mo_187194.rowAction N (M i) = OMA.S_mo_187194.rowAction N (c • M i)
    rw [LinearMap.map_smul]
  · apply Finsupp.lhom_ext
    intro i c
    rw [hs, LinearMap.id_apply]
    show c • Finsupp.single i (1 : R) = Finsupp.single i c
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
