import OMAStatements.S_mo_96765
import Mathlib
open TensorProduct MvPolynomial OMA.S_mo_96765
private theorem swap {n : ℕ} (s : List (Fin n)) (i : Fin n) :
 ((-1 : ℂ)^s.length) • (wedge s * dx i) = dx i * wedge s := by
 induction s with
 | nil => simp [wedge]
 | cons j s z =>
   have h : -(dx j * dx i) = dx i * dx j := neg_eq_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
   simp only [List.length_cons, pow_succ, wedge, List.map_cons, List.prod_cons] at z ⊢
   rw [mul_neg_one, neg_smul, mul_assoc, ← Algebra.mul_smul_comm, z, ← mul_assoc, ← neg_mul, h, mul_assoc]
theorem OMA.solution : type_of% @OMA.S_mo_96765.main := by
 intro n
 let D := ∑ i : Fin n, TensorProduct.map (pderiv i).toLinearMap (LinearMap.mulLeft ℂ (dx i))
 have a (p) (b) : D (p ⊗ₜ[ℂ] b) = ∑ i, pderiv i p ⊗ₜ[ℂ] (dx i * b) := by simp [D]
 refine ⟨D, ?_, ?_, a, ?_⟩
 · intro i
   simp [a, Pi.single_apply, ite_tmul]
 · intro i
   simp [a]
 · intro p q s b
   simp only [Algebra.TensorProduct.tmul_mul_tmul, a, pderiv_mul, TensorProduct.add_tmul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
   congr 1
   · apply Finset.sum_congr rfl
     intro i _
     simp [mul_assoc]
   · apply Finset.sum_congr rfl
     intro i _
     rw [← TensorProduct.tmul_smul, ← mul_assoc (wedge s), ← Algebra.smul_mul_assoc, swap, mul_assoc]

