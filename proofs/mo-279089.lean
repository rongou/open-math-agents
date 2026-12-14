import OMAStatements.S_mo_279089
import Mathlib
open OMA.S_mo_279089
private def A (n : ℕ) : G := ⟨!![(n:ℤ)+2, (n:ℤ)+1; 1, 1], by simp [Matrix.det_fin_two]⟩
private lemma trA (n : ℕ) : (A n).1.trace = (n:ℤ)+3 := by simp [A, Matrix.trace, Fin.sum_univ_two]; ring
private lemma trConj (h g : G) : (h*g*h⁻¹).1.trace = g.1.trace := by
  change ((h*g).1 * (h⁻¹).1).trace = _
  rw [Matrix.trace_mul_comm]
  change (h⁻¹ * (h*g)).1.trace = _
  simp
 theorem OMA.solution : type_of% @OMA.S_mo_279089.main := by
  refine ⟨A, ?_, ?_⟩
  · intro n
    refine ⟨by rw [trA, abs_of_nonneg (by positivity)]; omega, ?_⟩
    have H : chain 1 (A n) 1 := by
      refine ⟨fun i => if i = 0 then 1 else A n, Or.inl (by simp), Or.inl (by simp), ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      simp [adj, A, Matrix.one_apply]
    have D : dist 1 (A n) ≤ 1 := Nat.sInf_le H
    have B : BddBelow (Set.range fun k : ℕ => (dist 1 (A n^(k+1)) : ℝ) / (k+1)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k,rfl⟩
      positivity
    have L := csInf_le B (Set.mem_range_self 0)
    simp only [Nat.zero_add, pow_one, Nat.cast_zero, zero_add, div_one] at L
    exact lt_of_le_of_lt L (by exact_mod_cast (show dist 1 (A n) < 2 by omega))
  · intro i j hij h
    constructor
    · intro e
      have H := congrArg Matrix.trace e
      rw [trConj,trA,trA] at H
      omega
    · intro e
      have H := congrArg Matrix.trace e
      rw [Matrix.trace_neg,trConj,trA,trA] at H
      omega
