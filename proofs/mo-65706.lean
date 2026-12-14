import OMAStatements.S_mo_65706
import Mathlib
open OMA.S_mo_65706 ProbabilityTheory Finset
open scoped BigOperators NNReal

private theorem a {n m : ℕ} (f : Fin n → Fin m → ℝ) (g : Fin m → ℝ) (i : Fin n) :
    (∑ z : Fin n → Fin m, (∏ j, f j (z j)) * g (z i)) =
    (∑ a, f i a * g a) * ∏ j ∈ univ.erase i, ∑ a, f j a := by
  classical
  let h (j : Fin n) (a : Fin m) := f j a * (if j = i then g a else 1)
  have b (z : Fin n → Fin m) : (∏ j, h j (z j)) = (∏ j, f j (z j)) * g (z i) := by
    simp only [h, prod_mul_distrib]
    simp
  simp_rw [← b]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ (fun j => ∑ a, h j a) (mem_univ i)]
  congr 1
  · simp [h]
  · apply prod_congr rfl
    intro j hj
    simp [h, (mem_erase.mp hj).1]

theorem OMA.solution : type_of% @OMA.S_mo_65706.main := by
  classical
  intro n m k f d e w p g r t v l x s q o
  let f (i : Fin n) := weight w p v (x i)
  let d (i : Fin n) := ∑ a, f i a
  haveI : NeZero m := ⟨by omega⟩
  have c (i : Fin n) : 0 < d i := by
    apply sum_pos
    · intro a ha
      exact mul_pos (g a) (gaussianPDFReal_pos _ _ _ l)
    · exact univ_nonempty
  change _ = (∑ z : Fin n → Fin m, (∏ i, f i (z i)) * (∑ i ∈ s, p (z i))) / (∑ z : Fin n → Fin m, ∏ i, f i (z i))
  rw [← Fintype.prod_sum]
  apply (eq_div_iff (ne_of_gt (prod_pos fun i _ => c i))).2
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := s)]
  apply sum_congr rfl
  intro i hi
  rw [a, ← mul_prod_erase univ d (mem_univ i)]
  change ((∑ a, f i a * p a) / d i) * (d i * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (c i).ne']
