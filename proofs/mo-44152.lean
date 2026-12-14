import OMAStatements.S_mo_44152
import Mathlib.Tactic.Ring

namespace OMA.S_mo_44152.Solution

private lemma term_eq {K : Type} [Field K] [CharZero K] {q q' : K} (hq : q ≠ 0)
    (i : ℕ) (hi : 1 ≤ i) :
    (derivCoeff q i / (i.factorial : K)) * (q' - q) ^ i =
      -((1 - q' * q⁻¹) ^ i / (i : K)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [derivCoeff, Nat.factorial_succ, Nat.cast_mul]
  have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 : 1 - q' * q⁻¹ = -(q' - q) * q⁻¹ := by
    rw [neg_sub, sub_mul, mul_inv_cancel₀ hq]
  rw [mul_right_comm _ (m.factorial : K), mul_div_mul_right _ _ hfac,
    h1, mul_pow, neg_pow (q' - q), inv_pow, pow_succ (-1 : K) m]
  simp only [div_eq_mul_inv]
  ring

end OMA.S_mo_44152.Solution

theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q q' hq
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_mo_44152.derivCoeff]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [OMA.S_mo_44152.derivCoeff, Nat.factorial_succ, Nat.cast_mul, ← inv_pow]
    rw [pow_succ (-1 : K) m, pow_succ q⁻¹ (m + 1)]
    ring
  · intro N
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact OMA.S_mo_44152.Solution.term_eq hq i (Finset.mem_Icc.mp hi).1
