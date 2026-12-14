import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1_H3_R2

-- Step TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H3.R2
-- Credit: @luciusacarr
-- H1 := ∀ (W : Type) [Fintype W] [DecidableEq W] (m : W → W → ℕ),     (∀ x y, m x y = m y x) → (∀ x, m x x = 0) → ∀ (c : W → Bool) (v : W),     let score (a : W → Bool) : ℤ := ∑ x, ∑ y, if a x = a y then 0 else (m x y : ℤ)     let side (v : W) : ℤ := ∑ y, if c v = c y then (m v y : ℤ) else 0     score (fun x => if x = v then !(c v) else c x) - score c =       2 * (2 * side v - ∑ y, (m v y : ℤ))

/-! The terms changed by flipping `v` split into its row and its column.
The zero diagonal contributes to neither sum. -/
theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1_H3_R2.H1 := by
  intro W _ _ m hsym hdiag c v
  simp only
  let e (y : W) := 2 * (if c v = c y then (m v y : ℤ) else 0) - m v y
  have key : ∀ x y : W,
      ((if (if x = v then !(c v) else c x) = (if y = v then !(c v) else c y) then 0 else (m x y : ℤ))
        - (if c x = c y then 0 else (m x y : ℤ)))
      = (if x = v then e y else 0) + (if y = v then e x else 0) := by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · grind
    · aesop (add simp [e, two_mul])
    · aesop (add simp [e, two_mul])
    · simp [hx, hy]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp [e, Finset.sum_sub_distrib, ← Finset.mul_sum, -mul_ite]
  ring
