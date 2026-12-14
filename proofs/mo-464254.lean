import OMAStatements.S_mo_464254
open MulAction
-- Card: index_stabilizer_of_transitive with index_mul_card and Nat.card_zpowers. Range and injectivity:
-- every point is a • v (surjective_smul), so quantify over G via Surjective.exists and Surjective.forall₂.
theorem OMA.solution : type_of% @OMA.S_mo_464254.main := by
  intro l _ G _ _ _ P _ _ _ v s hs F hF
  exact ⟨by rw [← index_stabilizer_of_transitive G v, ← (stabilizer G v).index_mul_card, hs, Nat.card_zpowers, Nat.mul_div_cancel _ (orderOf_pos s)], by ext; simp [isConj_iff, (surjective_smul G v).exists, hF], fun h a ha => hs ▸ h (by simpa [hF, ha.eq] using (hF 1).symm), fun h => (surjective_smul G v).forall₂.2 fun a b e => by simpa [mul_smul, ← hs, inv_smul_eq_iff] using h (b⁻¹ * a) (by rw [hF, hF, mul_inv_eq_iff_eq_mul] at e; simp [Commute, SemiconjBy, mul_assoc, e])⟩
