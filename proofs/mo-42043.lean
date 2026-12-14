import OMAStatements.S_mo_42043
import Mathlib
open OMA.S_mo_42043
theorem OMA.solution : type_of% @OMA.S_mo_42043.main := by
  intro n hn
  have t (q : Pairs n) : Fin n ≃ Model q := by
    have hc : Nat.card (Model q) = n := by simpa [Nat.card_prod, Nat.card_zmod] using q.2.1
    have := Nat.finite_of_card_ne_zero (hc ▸ hn.ne')
    exact (finCongr hc.symm).trans (Finite.equivFin _).symm
  apply Cardinal.mk_le_of_injective (f := fun q => Quotient.mk (isoRel n) (t q).addGroup)
  intro q r h
  obtain ⟨d⟩ := Quotient.exact h
  have E (a : Pairs n) : @AddEquiv (Fin n) (Model a) (t a).addGroup.toAdd Prod.instAdd := (t a).addEquiv
  have w := @AddEquiv.trans _ _ _ _ (t q).addGroup.toAdd (t r).addGroup.toAdd (@AddEquiv.symm _ _ (t q).addGroup.toAdd _ (E q)) d
  have := AddMonoid.exponent_eq_of_addEquiv (@AddEquiv.trans _ _ _ _ (t r).addGroup.toAdd _ w (E r))
  simp only [AddMonoid.exponent_prod, ZMod.exponent, lcm_eq_nat_lcm, Nat.lcm_eq_right q.2.2, Nat.lcm_eq_right r.2.2] at this
  have h := q.2.1.trans r.2.1.symm
  rw [this] at h
  exact Subtype.ext (Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (r.2.1 ▸ hn)) h) this)
