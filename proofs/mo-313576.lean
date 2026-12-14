import OMAStatements.S_mo_313576
import Mathlib

open Polynomial in
theorem OMAH313576.deg_aux (d : ℕ) (hd : 2 ≤ d) (z y : ℂ) (hz : z ≠ 0) :
    (C z * X ^ d + X - C y : ℂ[X]).natDegree = d := by
  have h1 : (C z * X ^ d : ℂ[X]).natDegree = d := natDegree_C_mul_X_pow d z hz
  have h2 : (X - C y : ℂ[X]).natDegree < d := by rw [natDegree_X_sub_C]; omega
  rw [add_sub_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact h2), h1]

open Polynomial OMAH313576 in
theorem OMAH313576.set_aux (d : ℕ) (hd : 2 ≤ d) (z y : ℂ) (hz : z ≠ 0) :
    {x : ℂ | z * x ^ d + x = y} = ↑((C z * X ^ d + X - C y : ℂ[X]).roots.toFinset) := by
  have hp : (C z * X ^ d + X - C y : ℂ[X]) ≠ 0 := by
    intro h; have := deg_aux d hd z y hz; rw [h, natDegree_zero] at this; omega
  ext x
  simp [mem_roots hp, sub_eq_zero]

open Polynomial OMAH313576 in
theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, fun z hz => ⟨fun y => ?_, ?_⟩⟩
  · simp only [zero_mul, zero_add]; exact Function.bijective_id
  · rw [set_aux d hd z y hz, Set.ncard_coe_finset]
    calc _ ≤ Multiset.card (C z * X ^ d + X - C y : ℂ[X]).roots := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ = d := deg_aux d hd z y hz
  · rw [set_aux d hd z 0 hz, Set.ncard_coe_finset]
    set p : ℂ[X] := C z * X ^ d + X - C 0
    have hp : p ≠ 0 := by
      have := deg_aux d hd z 0 hz
      intro h; change p.natDegree = d at this; rw [h, natDegree_zero] at this; omega
    have hnd : p.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro t
      rw [count_roots]
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp hc
      simp [p] at h1 h2
      rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X] at h2
      have hd1 : d = (d - 1) + 1 := by omega
      have e : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ, ← hd1]
      have ht : (((d - 1 : ℕ) : ℂ)) * t = 0 := by
        have hc' : ((d : ℂ)) = ((d - 1 : ℕ) : ℂ) + 1 := by rw [hd1]; push_cast; simp
        rw [hc'] at h2
        linear_combination (-t) * h2 + (((d - 1 : ℕ) : ℂ) + 1) * h1 - (z * (((d - 1 : ℕ) : ℂ) + 1)) * e
      have hd2 : (((d - 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
      have ht0 : t = 0 := by
        rcases mul_eq_zero.mp ht with h | h
        · exact absurd h hd2
        · exact h
      rw [ht0, zero_pow (by omega)] at h2
      simp at h2
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
    exact deg_aux d hd z 0 hz
