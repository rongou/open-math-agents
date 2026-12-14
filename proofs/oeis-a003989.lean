import OMAStatements.S_oeis_a003989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a003989.main := by
  intro m n hm _
  let a : ZMod m := n
  have e : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.addRight a)) ≃
      ZMod m ⧸ AddSubgroup.zmultiples a := by
    apply Quotient.congrRight
    intro x y
    show (∃ i : ℤ, (Equiv.addRight a ^ i) x = y) ↔ _
    rw [QuotientAddGroup.leftRel_apply]
    show _ ↔ ∃ i : ℤ, i • a = -x + y
    apply exists_congr
    intro i
    let F := (AddAction.toPermHom (ZMod m) (ZMod m)).toMultiplicativeLeft
    have h : F (Multiplicative.ofAdd a) = Equiv.addRight a := by
      ext z
      exact add_comm _ _
    rw [← h, ← F.map_zpow]
    show i • a + x = y ↔ _
    constructor <;> intro e
    · rw [← e]; abel
    · rw [e]; abel
  rw [Nat.card_congr e]
  have b := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples a)
  rw [Nat.card_zmod, Nat.card_zmultiples, ZMod.addOrderOf_coe n (by omega)] at b
  have c := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.gcd_le_left n (by omega)) (Nat.gcd_pos_of_pos_left n (by omega))) (b.symm.trans c.symm)

