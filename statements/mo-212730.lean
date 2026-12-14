import Mathlib

namespace OMA.S_mo_212730

/-- The subgroup `O(3) × O(n)` of `O(n + 3)` consisting of orthogonal matrices that are block-diagonal
with respect to the splitting `ℝ^(n+3) = ℝ^3 ⊕ ℝ^n`. -/
def blockSubgroup (n : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin (n + 3)) ℝ) where
  carrier := {A | ∀ (i j : Fin (n + 3)), (i.1 < 3 ↔ ¬ j.1 < 3) → A.1 i j = 0}
  mul_mem' := by
    intro A B hA hB i j hij
    change (A.1 * B.1) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < 3
    · by_cases hi : i.1 < 3
      · have hj : ¬ j.1 < 3 := hij.mp hi
        rw [hB k j (by tauto), mul_zero]
      · rw [hA i k (by tauto), zero_mul]
    · by_cases hi : i.1 < 3
      · rw [hA i k (by tauto), zero_mul]
      · have hj : j.1 < 3 := by tauto
        rw [hB k j (by tauto), mul_zero]
  one_mem' := by
    intro i j hij
    change (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) i j = 0
    have hne : i ≠ j := by
      intro h; subst h; tauto
    simp [hne]
  inv_mem' := by
    intro A hA i j hij
    have hinv : (A⁻¹).1 = A.1.transpose := by
      have h1 : A.1 * (A⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel A)
      have h2 : A.1.transpose * A.1 = 1 := by
        have hA2 := A.2
        rw [Matrix.mem_orthogonalGroup_iff'] at hA2
        exact hA2
      calc (A⁻¹).1 = 1 * (A⁻¹).1 := (Matrix.one_mul _).symm
        _ = (A.1.transpose * A.1) * (A⁻¹).1 := by rw [h2]
        _ = A.1.transpose * (A.1 * (A⁻¹).1) := Matrix.mul_assoc _ _ _
        _ = A.1.transpose * 1 := by rw [h1]
        _ = A.1.transpose := Matrix.mul_one _
    rw [hinv, Matrix.transpose_apply]
    exact hA j i (by tauto)

/-- The real Grassmannian `Gr(3, ℝ^(n+3)) ≅ O(n+3) / (O(3) × O(n))`, forming the `n`-th
finite-dimensional closed manifold approximation to `BO(3)`. -/
abbrev Grassmann3 (n : ℕ) :=
  Matrix.orthogonalGroup (Fin (n + 3)) ℝ ⧸ blockSubgroup n

/-- The canonical block-diagonal inclusion `O(n + 3) → O(n + 4)` sending `A` to `diag(A, 1)`. -/
def orthEmbed (n : ℕ) (A : Matrix.orthogonalGroup (Fin (n + 3)) ℝ) :
    Matrix.orthogonalGroup (Fin (n + 4)) ℝ :=
  ⟨Matrix.of fun i j =>
      if hi : i.1 < n + 3 then
        if hj : j.1 < n + 3 then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if j.1 < n + 3 then 0 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hi : i.1 < n + 3 <;> by_cases hj : j.1 < n + 3
    · have hsum : (∑ k : Fin (n + 4),
          (if hk : k.1 < n + 3 then A.1 ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
          (if hk : k.1 < n + 3 then A.1 ⟨j.1, hj⟩ ⟨k.1, hk⟩ else 0)) =
          ∑ k : Fin (n + 3), A.1 ⟨i.1, hi⟩ k * A.1 ⟨j.1, hj⟩ k := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
          dite_false, mul_zero, add_zero]
      simp only [hi, hj, dite_true, hsum]
      have hA : (A.1 * A.1.transpose) ⟨i.1, hi⟩ ⟨j.1, hj⟩ =
          (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        have hA2 := A.2
        rw [Matrix.mem_orthogonalGroup_iff] at hA2
        rw [hA2]
      rw [Matrix.mul_apply, Matrix.one_apply] at hA
      simp only [Matrix.transpose_apply] at hA
      rw [hA]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : (⟨i.1, hi⟩ : Fin (n + 3)) ≠ ⟨j.1, hj⟩ := by
          intro h; apply hij; exact Fin.ext (congr_arg (Fin.val : Fin (n + 3) → ℕ) h)
        simp [hij, hij']
    · simp only [hi, hj, dite_true, dite_false]
      have hne : i ≠ j := by intro h; subst h; exact hj hi
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 < n + 3 <;> simp [hk]
    · simp only [hi, hj, dite_true, dite_false]
      have hne : i ≠ j := by intro h; subst h; exact hi hj
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 < n + 3 <;> simp [hk]
    · simp only [hi, hj, dite_false]
      have hi_eq : i = Fin.last (n + 3) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      have hj_eq : j = Fin.last (n + 3) := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
      subst hi_eq; subst hj_eq
      simp only [↓reduceIte]
      rw [Fin.sum_univ_castSucc]
      simp⟩

/-- Every `Gr(3, ℝ^(n+3))` is a compact Hausdorff space, and the canonical inclusions
`Gr(3, ℝ^(n+3)) ↪ Gr(3, ℝ^(n+4))` are closed topological embeddings forming a directed
exhaustion of `BO(3)`. -/
theorem main :
    ∀ n : ℕ,
      CompactSpace (Grassmann3 n) ∧
      T2Space (Grassmann3 n) ∧
      ∃ f : Grassmann3 n → Grassmann3 (n + 1),
        Topology.IsClosedEmbedding f ∧
        ∀ A : Matrix.orthogonalGroup (Fin (n + 3)) ℝ,
          f (QuotientGroup.mk A) = QuotientGroup.mk (orthEmbed n A) := by
  sorry

end OMA.S_mo_212730
