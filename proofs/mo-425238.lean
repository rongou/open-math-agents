import OMAStatements.S_mo_425238
import Mathlib

open OMA.S_mo_425238

lemma pe_add {G : Type*} [AddCommGroup G] (Q : G → G → ℚ)
    (hr : ∀ x y z : G, Q x (y + z) = Q x y + Q x z) (x y z : G) :
    pairingExp Q x (y + z) = pairingExp Q x y * pairingExp Q x z := by
  unfold pairingExp
  rw [hr, Rat.cast_add, mul_add, Complex.exp_add]

lemma sum_zero {G : Type*} [AddCommGroup G] [Fintype G] (Q : G → G → ℚ)
    (hr : ∀ x y z : G, Q x (y + z) = Q x y + Q x z) (x y0 : G)
    (hy : pairingExp Q x y0 ≠ 1) : ∑ y : G, pairingExp Q x y = 0 := by
  have h : pairingExp Q x y0 * ∑ y : G, pairingExp Q x y = ∑ y : G, pairingExp Q x y := by
    rw [Finset.mul_sum]
    simp_rw [← pe_add Q hr]
    exact Fintype.sum_equiv (Equiv.addLeft y0) _ _ (fun y => rfl)
  have h2 : (pairingExp Q x y0 - 1) * ∑ y : G, pairingExp Q x y = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hy)

theorem OMA.solution : type_of% @OMA.S_mo_425238.main := by
  intro G _ _ _ Q detQ hl hr hnd hdet h h'
  by_cases hh : h = h'
  · subst hh
    rw [if_pos rfl, sub_self]
    have hQ0 : ∀ z, Q 0 z = 0 := by
      intro z
      have := hl 0 0 z
      rw [add_zero] at this
      linarith
    have : ∀ y : G, pairingExp Q 0 y = 1 := by
      intro y; unfold pairingExp; rw [hQ0, Rat.cast_zero, mul_zero, Complex.exp_zero]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hdet]
    have hpos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    push_cast
    exact inv_mul_cancel₀ hpos
  · rw [if_neg hh]
    obtain ⟨y0, hy0⟩ := hnd (h - h') (sub_ne_zero.mpr hh)
    rw [sum_zero Q hr _ y0 hy0, mul_zero]

