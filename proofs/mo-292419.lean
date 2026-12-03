import OMAStatements.S_mo_292419
import Mathlib
open Matrix OMA.S_mo_292419

theorem OMA.solution : type_of% @OMA.S_mo_292419.main := by
  intro n hn P π hP hrow _ _ _ hp hmass hstat
  dsimp only
  have adj (f g : Fin n → ℝ) : energy π f ((rev P π).mulVec g) = energy π (P.mulVec f) g := by
    unfold energy Matrix.mulVec dotProduct
    simp only [Finset.mul_sum, Finset.sum_mul, rev]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hp j).ne'] <;> ring
  have mean (f : Fin n → ℝ) : (∑ i, π i * (P.mulVec f) i) = ∑ i, π i * f i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← mul_assoc, ← Finset.sum_mul, hstat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (div_nonneg (mul_nonneg (hp k).le (hP k i)) (hp i).le) (hP k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_one, rev, ← Finset.sum_div, hstat, div_self (hp i).ne']
  · intro i j
    simp only [Matrix.mul_apply, Finset.mul_sum, rev]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [(hp i).ne', (hp j).ne'] <;> ring
  · intro r hr _ hbound s i t
    let m := ∑ j ∈ s, π j
    let f := fun j => (if j ∈ s then (1:ℝ) else 0) - m
    have hm : 0 ≤ m := Finset.sum_nonneg fun j _ => (hp j).le
    have hm' : m ≤ 1 := hmass ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => (hp j).le)
    have sums (v : Fin n → ℝ) : (∑ j, v j * f j) = (∑ j ∈ s, v j) - (∑ j, v j) * m := by
      simp [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, ← Finset.sum_filter]
    have hf : (∑ j, π j * f j) = 0 := by rw [sums, hmass, one_mul, sub_self]
    have hz (u : ℕ) : (∑ j, π j * ((P^u).mulVec f) j) = 0 := by
      induction u with
      | zero => simpa using hf
      | succ u ih => rw [pow_succ', ← Matrix.mulVec_mulVec, mean, ih]
    have he : energy π f f ≤ 1 := by
      rw [← hmass]
      apply Finset.sum_le_sum
      intro j _
      have h : f j ^ 2 ≤ 1 := by dsimp [f]; split <;> nlinarith [mul_nonneg hm (sub_nonneg.mpr hm')]
      nlinarith [mul_nonneg (hp j).le (sub_nonneg.mpr h)]
    have decay : energy π ((P^t).mulVec f) ((P^t).mulVec f) ≤ r^t := by
      induction t with
      | zero => simpa using he
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ← adj]
        have h := hbound ((P^t).mulVec f) (hz t)
        rw [← Matrix.mulVec_mulVec] at h
        exact h.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih hr)
    have row (u : ℕ) (a : Fin n) : (∑ j, (P^u) a j) = 1 := by
      induction u generalizing a with
      | zero => simp [Matrix.one_apply]
      | succ u ih => simp only [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, ih, hrow]
    have single := Finset.single_le_sum (s := Finset.univ) (f := fun j => π j * (((P^t).mulVec f) j)^2) (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (Finset.mem_univ i)
    have eqv : ((P^t).mulVec f) i = (∑ j ∈ s, (P^t) i j) - m := by change (∑ j, (P^t) i j * f j) = _; rw [sums, row, one_mul]
    rw [← eqv]
    exact single.trans (by simpa [energy, pow_two, mul_assoc] using decay)
