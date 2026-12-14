import OMAStatements.S_mo_48705
import Mathlib

namespace MO48705

open Polynomial

theorem three_ne : (3 : ZMod 7) ≠ 0 := by decide

theorem pow1 : (3 : ZMod 7) ^ 1 - 1 ≠ 0 := by decide

theorem pow8 : (3 : ZMod 7) ^ 8 - 1 ≠ 0 := by decide

theorem pow57 : (3 : ZMod 7) ^ 57 - 1 ≠ 0 := by decide

theorem irr : Irreducible (X ^ 6 - C (3 : ZMod 7) : (ZMod 7)[X]) := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hmonic : (X ^ 6 - C (3 : ZMod 7) : (ZMod 7)[X]).Monic := monic_X_pow_sub_C 3 (by norm_num)
  have hdeg : (X ^ 6 - C (3 : ZMod 7) : (ZMod 7)[X]).natDegree = 6 := natDegree_X_pow_sub_C
  rw [hmonic.irreducible_iff_natDegree']
  refine ⟨?_, ?_⟩
  · intro h1
    have h2 := congrArg natDegree h1
    rw [hdeg, natDegree_one] at h2
    omega
  · intro a g ha hg hag hmem
    rw [hdeg] at hmem
    have hg1 : 0 < g.natDegree := (Finset.mem_Ioc.mp hmem).1
    have hg3 : g.natDegree ≤ 3 := (Finset.mem_Ioc.mp hmem).2
    obtain ⟨q, hq, hqg⟩ := exists_irreducible_of_natDegree_pos hg1
    have hqf : q ∣ X ^ 6 - C (3 : ZMod 7) := hqg.trans (Dvd.intro_left a hag)
    have hd1 : 0 < q.natDegree := hq.natDegree_pos
    have hd3 : q.natDegree ≤ 3 := (natDegree_le_of_dvd hqg hg.ne_zero).trans hg3
    have key : ∀ m : ℕ, (3 : ZMod 7) ^ m - 1 ≠ 0 → q ∣ X ^ (6 * m + 1) - X → False := by
      intro m hm hdiv
      have e : (X ^ (6 * m + 1) - X : (ZMod 7)[X]) = X * ((X ^ 6) ^ m - 1) := by ring
      rw [e] at hdiv
      rcases hq.prime.dvd_or_dvd hdiv with h1 | h1
      · have h2 : q ∣ C (3 : ZMod 7) := by
          have h3 : q ∣ (X : (ZMod 7)[X]) ^ 6 := dvd_pow h1 (by norm_num)
          have h4 := dvd_sub h3 hqf
          rwa [sub_sub_cancel] at h4
        exact hq.not_isUnit (isUnit_of_dvd_unit h2 (isUnit_C.mpr (IsUnit.mk0 _ three_ne)))
      · have h2 : q ∣ (X ^ 6) ^ m - (C (3 : ZMod 7)) ^ m := hqf.trans (sub_dvd_pow_sub_pow _ _ m)
        have h4 := dvd_sub h1 h2
        have e2 : ((X ^ 6) ^ m - 1 - ((X ^ 6) ^ m - (C (3 : ZMod 7)) ^ m) : (ZMod 7)[X])
            = C ((3 : ZMod 7) ^ m - 1) := by
          rw [map_sub, map_pow, map_one]
          ring
        rw [e2] at h4
        exact hq.not_isUnit (isUnit_of_dvd_unit h4 (isUnit_C.mpr (IsUnit.mk0 _ hm)))
    have hdvd := (hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := q.natDegree)).mp dvd_rfl
    rw [Nat.card_zmod] at hdvd
    have hcases : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
    rcases hcases with h | h | h
    · rw [h] at hdvd
      have e : (7 : ℕ) ^ 1 = 6 * 1 + 1 := by norm_num
      rw [e] at hdvd
      exact key 1 pow1 hdvd
    · rw [h] at hdvd
      have e : (7 : ℕ) ^ 2 = 6 * 8 + 1 := by norm_num
      rw [e] at hdvd
      exact key 8 pow8 hdvd
    · rw [h] at hdvd
      have e : (7 : ℕ) ^ 3 = 6 * 57 + 1 := by norm_num
      rw [e] at hdvd
      exact key 57 pow57 hdvd

end MO48705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  refine h 0 4 ?_
  have e : (Polynomial.X ^ 6 + Polynomial.C (0 : ZMod 7) * Polynomial.X + Polynomial.C 4 : Polynomial (ZMod 7))
      = Polynomial.X ^ 6 - Polynomial.C 3 := by
    have e4 : (4 : ZMod 7) = -3 := by decide
    rw [map_zero, zero_mul, add_zero, e4, map_neg, sub_eq_add_neg]
  rw [e]
  exact MO48705.irr
