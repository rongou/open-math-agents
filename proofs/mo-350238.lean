import OMAStatements.S_mo_350238
import Mathlib

open Equiv Equiv.Perm

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hrot : sign (Equiv.addRight (1 : ZMod (k + 1))) = (-1) ^ k := by
    have e : Fin (k + 1) ≃+* ZMod (k + 1) := ZMod.finEquiv (k + 1)
    have h : e.toEquiv.permCongr (finRotate (k + 1)) = Equiv.addRight (1 : ZMod (k + 1)) := by
      ext x
      simp only [Equiv.permCongr_apply, Equiv.coe_addRight]
      rw [finRotate_succ_apply]
      simp [map_add, map_one]
    rw [← h, sign_permCongr, sign_finRotate]
    simp
  have hsq : (Equiv.neg (ZMod (k + 1))) ^ 2 = 1 := by
    ext x; simp [pow_two, Perm.mul_apply]
  have hneg := sign_of_pow_two_eq_one hsq
  rw [hrot, hneg]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hfix : Fintype.card (Function.fixedPoints (Equiv.neg (ZMod (m + m + 1)))) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp [Function.IsFixedPt]⟩, fun y => Subtype.ext ?_⟩
      have hy : -(y : ZMod (m + m + 1)) = y := y.2
      rcases (ZMod.neg_eq_self_iff (y : ZMod (m + m + 1))).1 hy with h | h
      · exact h
      · omega
    rw [hfix, ZMod.card, show (m + m + 1 - 1) / 2 = m by omega]
    have h1 : ((-1 : ℤˣ) ^ (m + m)) = 1 := by rw [← two_mul, pow_mul]; simp
    rw [h1]
    simp only [true_and]
    rw [neg_one_pow_eq_one_iff_even (by decide)]
    constructor
    · rintro ⟨j, hj⟩; omega
    · intro h; exact ⟨m / 2, by omega⟩
  · subst hm
    have h1 : ((-1 : ℤˣ) ^ (2 * m + 1)) ≠ 1 := by rw [pow_succ, pow_mul]; simp
    simp only [h1, false_and, false_iff]
    omega
