import OMAStatements.S_mo_74049

open OMA.S_mo_74049

theorem OMA.solution : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hcard
  have hleft : ∀ (h : H) (v : V), h • avgMap H k V v = avgMap H k V v := by
    intro h v
    change h • ((Fintype.card H : k)⁻¹ • ∑ g : H, g • v) =
      (Fintype.card H : k)⁻¹ • ∑ g : H, g • v
    rw [← smul_comm, ← DistribSMul.toAddMonoidHom_apply (M := H) V h, map_sum]
    congr 1
    simp_rw [DistribSMul.toAddMonoidHom_apply, smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  have hright : ∀ (h : H) (v : V), avgMap H k V (h • v) = avgMap H k V v := by
    intro h v
    change (Fintype.card H : k)⁻¹ • ∑ g : H, g • (h • v) =
      (Fintype.card H : k)⁻¹ • ∑ g : H, g • v
    congr 1
    simp_rw [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl
  have hfix : ∀ v : V, (∀ h : H, h • v = v) → avgMap H k V v = v := by
    intro v hv
    change (Fintype.card H : k)⁻¹ • ∑ g : H, g • v = v
    simp_rw [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  refine ⟨fun v => hfix _ (fun h => hleft h v), fun v => ?_, fun h v => ⟨hleft h v, hright h v⟩⟩
  constructor
  · rintro ⟨u, rfl⟩ h
    exact hleft h u
  · intro hv
    exact ⟨v, hfix v hv⟩
