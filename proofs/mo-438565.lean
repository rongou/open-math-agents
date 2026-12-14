import OMAStatements.S_mo_438565

open OMA.S_mo_438565

namespace OMA.P_mo_438565

instance uniqMax : Unique {I : Ideal (ZMod 2) // I.IsMaximal} where
  default := ⟨⊥, Ideal.bot_isMaximal⟩
  uniq := fun m => Subtype.ext ((Ideal.eq_bot_or_top m.val).resolve_right m.2.ne_top)

lemma finrank_q : Module.finrank (ZMod 2) (ZMod 2 ⧸ (⊥ : Ideal (ZMod 2))) = 1 := by
  rw [(AlgEquiv.quotientBot (ZMod 2) (ZMod 2)).toLinearEquiv.finrank_eq, Module.finrank_self]

lemma card_q : Nat.card (ZMod 2 ⧸ (⊥ : Ideal (ZMod 2))) = 2 := by
  rw [Nat.card_congr (RingEquiv.quotientBot (ZMod 2)).toEquiv, Nat.card_zmod]

end OMA.P_mo_438565

open OMA.P_mo_438565 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438565.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key := h 2 (ZMod 2) 1
  rw [tprod_fintype, tprod_fintype, Fintype.prod_unique, Fintype.prod_unique] at key
  have e : (default : {I : Ideal (ZMod 2) // I.IsMaximal}).val = ⊥ := rfl
  rw [e, finrank_q, card_q] at key
  norm_num at key
