import OMAStatements.S_mo_446417
import Mathlib
open OMA.S_mo_446417 InnerProductSpace
open scoped RealInnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_446417.main := by
  intro m n k _ _ _ X Y P F A
  have hq (v) : ‖F v‖ ^ 2 = inner ℝ v (F.adjoint (F v)) := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hs : A.toLinearMap.IsSymmetric := fun x y => by
    change inner ℝ (F.adjoint (F x)) y = inner ℝ x (F.adjoint (F y))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hn : Module.finrank ℝ (E n) = n := by simp [E]
  let b := hs.eigenvectorBasis hn
  let L := hs.eigenvalues hn
  refine ⟨b,L, hs.eigenvalues_antitone hn, hs.apply_eigenvectorBasis hn, ?_⟩
  have hsum (v : E n) : ‖F v‖ ^ 2 = ∑ i, L i * (b.repr v i)^2 := by
    rw [hq, ← b.repr.inner_map_map, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    change (b.repr (A v) i) * (b.repr v i) = _
    have h : b.repr (A v) i = L i * b.repr v i := hs.eigenvectorBasis_apply_self_apply hn v i
    rw [h]; ring
  refine ⟨hsum, ?_⟩
  intro i v hv hz
  have hv' : ∑ j, (b.repr v j)^2 = 1 := by simp [← EuclideanSpace.real_norm_sq_eq, hv]
  rw [hsum]
  calc
    _ ≤ ∑ j, L i * (b.repr v j)^2 := by
      apply Finset.sum_le_sum; intro j hj
      by_cases h : j < i
      · simp [hz j h]
      · gcongr; exact hs.eigenvalues_antitone hn (le_of_not_gt h)
    _ = _ := by rw [← Finset.mul_sum, hv', mul_one]

