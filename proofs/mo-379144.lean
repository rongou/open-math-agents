import OMAStatements.S_mo_379144

open OMA.S_mo_379144

namespace OMA.P_mo_379144

lemma sign_neg_mul_self (d : ℤ) : sign (-d * d) = sign d := by
  unfold sign
  simp [Int.even_mul, even_neg]

end OMA.P_mo_379144

theorem OMA.solution : type_of% @OMA.S_mo_379144.main := by
  intro K _ S b w x
  simp only [cap, braid, weighted, cup, OMA.P_mo_379144.sign_neg_mul_self, eq_self_iff_true,
    if_true, ↓reduceIte]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl (fun n _ => by ring)
