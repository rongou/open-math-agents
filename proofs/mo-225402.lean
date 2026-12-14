import OMAStatements.S_mo_225402

open OMA.S_mo_225402

namespace OMA.P_mo_225402

lemma si_mul {n : ℕ} (s : Bool) (y k : ZMod n) :
    signedIndex s y * k = y * signedIndex s k := by
  cases s <;> simp [signedIndex]

lemma char_id {n : ℕ} [NeZero n] (s : Bool) (x y k : ZMod n) :
    ZMod.stdAddChar (-(y * -(signedIndex s k))) * ZMod.stdAddChar (-((x + signedIndex s y) * k))
      = ZMod.stdAddChar (-(x * k)) := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  have h := si_mul s y k
  linear_combination -h

end OMA.P_mo_225402

theorem OMA.solution : type_of% @OMA.S_mo_225402.main := by
  intro n _ a b s k
  simp only [ZMod.dft_apply, correlation, smul_eq_mul]
  conv_lhs => simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (signedIndex s y)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  have h := OMA.P_mo_225402.char_id s x y k
  simp only [mul_neg, neg_neg] at h ⊢
  linear_combination -(a t y * b (Bool.xor s t) (x + signedIndex s y)) * h
