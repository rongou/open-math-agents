import OMAStatements.S_mo_277743
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

private lemma card_le_of_indep_spanning {X : Type} [DecidableEq X] (cl : Set X → Set X)
    (hext : ∀ A : Set X, A ⊆ cl A)
    (hmono : ∀ A B : Set X, A ⊆ B → cl A ⊆ cl B)
    (hidem : ∀ A : Set X, cl (cl A) ⊆ cl A)
    (hexch : ∀ (A : Set X) (a b : X), b ∈ cl (insert a A) → b ∉ cl A → a ∈ cl (insert b A)) :
    ∀ (k : ℕ) (I S : Finset X),
      (I \ S).card = k →
      (∀ x ∈ I, x ∉ cl ((I : Set X) \ {x})) →
      (∀ x : X, x ∈ cl (S : Set X)) →
      I.card ≤ S.card := by
  intro k
  classical
  induction k with
  | zero =>
    intro I S hk _ _
    have hsub : I ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    exact Finset.card_le_card hsub
  | succ k ih =>
    intro I S hk hind hspan
    have hne : (I \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have haI : a ∈ I := (Finset.mem_sdiff.mp ha).1
    have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
    let I0 : Finset X := I ∩ S
    have haI0 : a ∉ cl (I0 : Set X) := by
      intro hmem
      have hsub : (I0 : Set X) ⊆ (I : Set X) \ {a} := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_inter] at hx
        refine ⟨hx.1, ?_⟩
        intro hxa
        rw [Set.mem_singleton_iff] at hxa
        subst hxa
        exact haS hx.2
      exact hind a haI (hmono _ _ hsub hmem)
    let P : Finset (Finset X) :=
      (S \ I).powerset.filter (fun T => a ∈ cl ((I0 : Set X) ∪ (T : Set X)))
    have hPne : P.Nonempty := by
      refine ⟨S \ I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
      have hsub : (S : Set X) ⊆ (I0 : Set X) ∪ ((S \ I : Finset X) : Set X) := by
        intro x hx
        by_cases hxI : x ∈ I
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hxI, hx⟩))
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hx, hxI⟩))
      exact hmono _ _ hsub (hspan a)
    obtain ⟨T, hTP, hTmin⟩ := Finset.exists_min_image P Finset.card hPne
    have hTsub : T ⊆ S \ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hTP).1
    have haT : a ∈ cl ((I0 : Set X) ∪ (T : Set X)) := (Finset.mem_filter.mp hTP).2
    have hTne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      subst hTe
      simp only [Finset.coe_empty, Set.union_empty] at haT
      exact haI0 haT
    obtain ⟨b, hbT⟩ := hTne
    have hbS : b ∈ S := (Finset.mem_sdiff.mp (hTsub hbT)).1
    have hbI : b ∉ I := (Finset.mem_sdiff.mp (hTsub hbT)).2
    have ha_not_erase : a ∉ cl ((I0 : Set X) ∪ ((T.erase b : Finset X) : Set X)) := by
      intro hmem
      have her_mem : T.erase b ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset b T).trans hTsub), hmem⟩
      have hle := hTmin (T.erase b) her_mem
      have hlt : (T.erase b).card < T.card := Finset.card_erase_lt_of_mem hbT
      omega
    have hins_eq : insert b ((I0 : Set X) ∪ ((T.erase b : Finset X) : Set X)) =
        (I0 : Set X) ∪ (T : Set X) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Finset.mem_erase]
      by_cases hxb : x = b
      · subst hxb; simp [hbT]
      · simp [hxb]
    have hb_cl : b ∈ cl (insert a ((I0 : Set X) ∪ ((T.erase b : Finset X) : Set X))) :=
      hexch _ b a (by rw [hins_eq]; exact haT) ha_not_erase
    let S' : Finset X := insert a (S.erase b)
    have hS'_sub : insert a ((I0 : Set X) ∪ ((T.erase b : Finset X) : Set X)) ⊆ (S' : Set X) := by
      intro x hx
      rcases hx with rfl | hx1 | hx2
      · exact Finset.mem_coe.mpr (Finset.mem_insert_self x _)
      · rw [Finset.mem_coe, Finset.mem_inter] at hx1
        have hxb : x ≠ b := fun h => hbI (h ▸ hx1.1)
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, hx1.2⟩))
      · rw [Finset.mem_coe, Finset.mem_erase] at hx2
        have hxS : x ∈ S := (Finset.mem_sdiff.mp (hTsub hx2.2)).1
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx2.1, hxS⟩))
    have hb_S' : b ∈ cl (S' : Set X) := hmono _ _ hS'_sub hb_cl
    have hS_sub_cl : (S : Set X) ⊆ cl (S' : Set X) := by
      intro x hx
      by_cases hxb : x = b
      · subst hxb; exact hb_S'
      · exact hext _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, hx⟩)))
    have hspan' : ∀ x : X, x ∈ cl (S' : Set X) := fun x =>
      hidem _ (hmono _ _ hS_sub_cl (hspan x))
    have hcard_S' : S'.card = S.card := by
      have ha_not_er : a ∉ S.erase b := fun h => haS (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem ha_not_er, Finset.card_erase_add_one hbS]
    have hsdiff_eq : I \ S' = (I \ S).erase a := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, S', Finset.mem_insert]
      constructor
      · rintro ⟨hxI, hxS'⟩
        have hxa : x ≠ a := fun h => hxS' (Or.inl h)
        have hxS : x ∉ S := by
          intro hS
          have hxb : x ≠ b := fun h => hbI (h ▸ hxI)
          exact hxS' (Or.inr ⟨hxb, hS⟩)
        exact ⟨hxa, hxI, hxS⟩
      · rintro ⟨hxa, hxI, hxS⟩
        refine ⟨hxI, ?_⟩
        rintro (rfl | ⟨_, hS⟩)
        · exact hxa rfl
        · exact hxS hS
    have hk' : (I \ S').card = k := by
      rw [hsdiff_eq, Finset.card_erase_of_mem ha]
      omega
    rw [← hcard_S']
    exact ih I S' hk' hind hspan'

theorem OMA.solution : type_of% @OMA.S_mo_277743.main := by
  intro X cl hext hmono hidem hexch B₁ B₂ h1i h1s h2i h2s
  classical
  have hle1 : B₁.card ≤ B₂.card :=
    card_le_of_indep_spanning cl hext hmono hidem hexch (B₁ \ B₂).card B₁ B₂ rfl h1i h2s
  have hle2 : B₂.card ≤ B₁.card :=
    card_le_of_indep_spanning cl hext hmono hidem hexch (B₂ \ B₁).card B₂ B₁ rfl h2i h1s
  exact le_antisymm hle1 hle2
