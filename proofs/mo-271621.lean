import OMAStatements.S_mo_271621
import Mathlib

open IntermediateField Subgroup MulAction

theorem OMA.solution : type_of% @OMA.S_mo_271621.main := by
  intro n l hn ho hl hd K _ _ _ _ g hg e s
  let H := zpowers s
  let F := fixedField H
  refine ⟨F, ?_, ?_⟩
  · have h1 := finrank_fixedField_eq_card H
    have h2 := Module.finrank_mul_finrank ℚ F K
    have h3 : Nat.card H = (l-1) / n := by
      change Nat.card (zpowers s) = _
      rw [Nat.card_zpowers, show orderOf s = orderOf (g^n) from e.symm.orderOf_eq _, orderOf_pow, hg, Nat.gcd_eq_right hd]
    have h4 : Module.finrank ℚ K = l-1 := by
      rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos l)), Nat.totient_prime hl.out]
    rw [show Module.finrank F K = (l-1)/n from h1.trans h3, h4] at h2
    have h5 := Nat.div_mul_cancel hd
    have hp := hl.out.two_le
    have hpos : 0 < (l-1)/n := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hn.pos
    exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans (by simpa [Nat.mul_comm] using h5.symm))
  · ext x
    change x ∈ fixedField H ↔ s x - x = 0
    rw [mem_fixedField_iff, sub_eq_zero]
    change zpowers s ≤ stabilizer _ x ↔ s ∈ stabilizer _ x
    exact zpowers_le

