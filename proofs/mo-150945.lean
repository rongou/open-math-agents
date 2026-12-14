import OMAStatements.S_mo_150945

/-!
# Proof of MathOverflow 150945: Extensions of Partial Preorders and Partial Orders to Linear Ones

We prove all four parts of `OMA.S_mo_150945.main`:
1. `OrderExtensionPrinciple → PreorderExtensionPrinciple` via the antisymmetrization quotient.
2. `PreorderExtensionPrinciple → OrderingPrinciple → OrderExtensionPrinciple` via
   lexicographic refinement.
3. Equivalence of `PreorderExtensionPrinciple` with its restriction to partial orders.
4. The localized class-wise refinement theorem.
-/

namespace OMA.S_mo_150945.Proof

open OMA.S_mo_150945

private def antisymSetoid {α : Type} (r : α → α → Prop) (hr : IsPreorderRel r) : Setoid α where
  r x y := r x y ∧ r y x
  iseqv :=
    ⟨fun x => ⟨hr.1 x, hr.1 x⟩,
     fun ⟨hxy, hyx⟩ => ⟨hyx, hxy⟩,
     fun ⟨hxy, hyx⟩ ⟨hyz, hzy⟩ => ⟨hr.2 _ _ _ hxy hyz, hr.2 _ _ _ hzy hyx⟩⟩

private def quotientRel {α : Type} (r : α → α → Prop) (hr : IsPreorderRel r) :
    Quotient (antisymSetoid r hr) → Quotient (antisymSetoid r hr) → Prop :=
  Quotient.lift₂ r (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    propext ⟨fun h => hr.2 _ _ _ h2 (hr.2 _ _ _ h h3),
            fun h => hr.2 _ _ _ h1 (hr.2 _ _ _ h h4)⟩)

private lemma quotientRel_isPartialOrder {α : Type} (r : α → α → Prop) (hr : IsPreorderRel r) :
    IsPartialOrderRel (quotientRel r hr) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    exact hr.1 x
  · intro q₁ q₂ q₃ h₁₂ h₂₃
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    rcases Quotient.exists_rep q₃ with ⟨z, rfl⟩
    exact hr.2 x y z h₁₂ h₂₃
  · intro q₁ q₂ h₁₂ h₂₁
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ⟨h₁₂, h₂₁⟩

private lemma preorderExt_of_partialOrderExt (hPO : PreorderExtensionOnPartialOrders) :
    PreorderExtensionPrinciple := by
  intro α r hr
  rcases hPO (Quotient (antisymSetoid r hr)) (quotientRel r hr) (quotientRel_isPartialOrder r hr)
    with ⟨L, hL_tot, hL_ext⟩
  let s : α → α → Prop := fun x y => L (Quotient.mk _ x) (Quotient.mk _ y)
  refine ⟨s, ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x; exact hL_tot.1.1 (Quotient.mk _ x)
  · intro x y z hxy hyz; exact hL_tot.1.2 (Quotient.mk _ x) (Quotient.mk _ y) (Quotient.mk _ z) hxy hyz
  · intro x y; exact hL_tot.2 (Quotient.mk _ x) (Quotient.mk _ y)
  · intro x y hxy; exact hL_ext.1 (Quotient.mk _ x) (Quotient.mk _ y) hxy
  · intro x y ⟨hxy, hyx⟩
    exact hL_ext.2 (Quotient.mk _ x) (Quotient.mk _ y) ⟨hxy, hyx⟩

private lemma part1_oep_implies_preorderExt :
    OrderExtensionPrinciple → PreorderExtensionPrinciple := by
  intro hOEP
  apply preorderExt_of_partialOrderExt
  intro α r hr
  rcases hOEP α r hr with ⟨L, hL_lin, hL_ext⟩
  refine ⟨L, ⟨hL_lin.1.1, hL_lin.2⟩, ⟨hL_ext, ?_⟩⟩
  intro x y ⟨hxy, hyx⟩
  refine ⟨hL_ext x y hxy, ?_⟩
  intro hLyx
  have heq : x = y := hL_lin.1.2 x y (hL_ext x y hxy) hLyx
  subst heq
  exact hyx hxy

private lemma part4_local_refinement
    (α : Type) (r s t : α → α → Prop)
    (hr : IsPartialOrderRel r)
    (hs : IsTotalPreorderRel s)
    (hext : ExtendsStrict r s)
    (ht_refl : ∀ x, t x x)
    (ht_trans : ∀ x y z, s x y → s y z → s z x → t x y → t y z → t x z)
    (ht_anti : ∀ x y, s x y → s y x → t x y → t y x → x = y)
    (ht_total : ∀ x y, s x y → s y x → t x y ∨ t y x) :
    ∃ L : α → α → Prop, IsLinearOrderRel L ∧ ∀ x y, r x y → L x y := by
  let L : α → α → Prop := fun x y => s x y ∧ (s y x → t x y)
  refine ⟨L, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x
    exact ⟨hs.1.1 x, fun _ => ht_refl x⟩
  · intro x y z ⟨hxy, htxy⟩ ⟨hyz, htyz⟩
    refine ⟨hs.1.2 x y z hxy hyz, fun hzx => ?_⟩
    have hyx : s y x := hs.1.2 y z x hyz hzx
    have hzy : s z y := hs.1.2 z x y hzx hxy
    exact ht_trans x y z hxy hyz hzx (htxy hyx) (htyz hzy)
  · intro x y ⟨hxy, htxy⟩ ⟨hyx, htyx⟩
    exact ht_anti x y hxy hyx (htxy hyx) (htyx hxy)
  · intro x y
    rcases hs.2 x y with hxy | hyx
    · by_cases hyx : s y x
      · rcases ht_total x y hxy hyx with htxy | htyx
        · exact Or.inl ⟨hxy, fun _ => htxy⟩
        · exact Or.inr ⟨hyx, fun _ => htyx⟩
      · exact Or.inl ⟨hxy, fun h => absurd h hyx⟩
    · by_cases hxy : s x y
      · rcases ht_total x y hxy hyx with htxy | htyx
        · exact Or.inl ⟨hxy, fun _ => htxy⟩
        · exact Or.inr ⟨hyx, fun _ => htyx⟩
      · exact Or.inr ⟨hyx, fun h => absurd h hxy⟩
  · intro x y hrxy
    refine ⟨hext.1 x y hrxy, fun hsyx => ?_⟩
    by_cases hryx : r y x
    · have heq : x = y := hr.2 x y hrxy hryx
      subst heq
      exact ht_refl x
    · exact absurd hsyx (hext.2 x y ⟨hrxy, hryx⟩).2

private lemma part2_preorderExt_and_op_implies_oep :
    PreorderExtensionPrinciple → OrderingPrinciple → OrderExtensionPrinciple := by
  intro hPE hOP α r hr
  rcases hPE α r hr.1 with ⟨s, hs, hext⟩
  rcases hOP α with ⟨t, ht⟩
  exact part4_local_refinement α r s t hr hs hext
    ht.1.1.1
    (fun x y z _ _ _ => ht.1.1.2 x y z)
    (fun x y _ _ => ht.1.2 x y)
    (fun x y _ _ => ht.2 x y)

private lemma part3_iff_partialOrders :
    PreorderExtensionPrinciple ↔ PreorderExtensionOnPartialOrders :=
  ⟨fun hPE α r hr => hPE α r hr.1, preorderExt_of_partialOrderExt⟩

end OMA.S_mo_150945.Proof

theorem OMA.solution : type_of% @OMA.S_mo_150945.main :=
  ⟨OMA.S_mo_150945.Proof.part1_oep_implies_preorderExt,
   OMA.S_mo_150945.Proof.part2_preorderExt_and_op_implies_oep,
   OMA.S_mo_150945.Proof.part3_iff_partialOrders,
   OMA.S_mo_150945.Proof.part4_local_refinement⟩
