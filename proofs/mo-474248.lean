import OMAStatements.S_mo_474248
open scoped BigOperators Matrix
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_474248.main := by
  intro V _ _ n hn I hs K E M b hneg
  have hker : ∀ x, M.mulVec x = 0 → x = 0 := by
    intro x hx
    by_contra h
    simpa [hx] using hneg x h
  have hinj : Function.Injective M.mulVec := fun x y h => sub_eq_zero.mp (hker (x-y) (by rw [Matrix.mulVec_sub, h, sub_self]))
  have hM : IsUnit M := (Matrix.mulVec_injective_iff_isUnit).mp hinj
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  let a := M⁻¹.mulVec b
  have ha : M.mulVec a = b := by simp [a, Matrix.mul_nonsing_inv _ hd]
  have calcI (x : Fin n → ℚ) (i : Fin n) : I (E i) (K - ∑ j, x j • E j) = b i - M.mulVec x i := by
    simp [M,b,Matrix.mulVec,dotProduct,mul_comm]
  have ho : ∀ i, I (E i) (K - ∑ j, a j • E j) = 0 := by simp [calcI,ha]
  refine ⟨a, ⟨ho, ?_⟩, ?_⟩
  · let P := K - ∑ j, a j • E j
    have hz : I (∑ j, a j • E j) P = 0 := by simp [P, ho]
    have hp : I P P = I K P := by change I (K - _) P = _; rw [map_sub I K, LinearMap.sub_apply, hz, sub_zero]
    change I P P - I K K = _
    rw [hp]
    simp [P, b, dotProduct, a, hs K, mul_comm]
  · intro y hy
    apply hinj
    rw [ha]
    funext i
    exact (sub_eq_zero.mp ((calcI y i).symm.trans (hy.1 i))).symm

