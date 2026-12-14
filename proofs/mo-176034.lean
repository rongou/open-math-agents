import OMAStatements.S_mo_176034
open OMA.S_mo_176034 OrdinalApprox
theorem OMA.solution : type_of% @OMA.S_mo_176034.main := by
  intro G _ _ S T _ _
  have k (t : TopologicalSpace G) : prune t = t ↔ @IsTopologicalGroup G t _ := by
    change t ⊔ _ ⊔ _ = t ↔ _
    rw [sup_assoc, sup_eq_left, sup_le_iff, ← continuous_iff_coinduced_le, ← continuous_iff_coinduced_le]
    exact ⟨fun ⟨h, i⟩ => { continuous_mul := h, continuous_inv := i }, fun h => ⟨h.1.1, h.2.1⟩⟩
  have hfix := lfpApprox_ord_mem_fixedPoint prune (x := S ⊔ T) (le_sup_left.trans le_sup_left)
  have h : S ⊔ T ≤ stage S T (Order.succ (Cardinal.mk (TopologicalSpace G))).ord := le_lfpApprox prune
  refine ⟨_, fun b hb => lfpApprox_eq_of_mem_fixedPoints prune hb hfix, iSup_lfpApprox_eq_of_mem_fixedPoints prune hfix ▸ ⟨⟨(k _).1 hfix, le_sup_left.trans h, le_sup_right.trans h⟩, fun t ⟨ht, hS, hT⟩ => lfpApprox_le_of_mem_fixedPoints prune ((k t).2 ht) (sup_le hS hT) _⟩⟩
