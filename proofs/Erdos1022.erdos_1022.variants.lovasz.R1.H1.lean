import OMAReductions.R_Erdos1022_erdos_1022_variants_lovasz_R1

-- Credit: @mrcoven94
/-! Lovász, On covering of graphs (1968). -/

open Finset

theorem OMA.solution : OMA.R_Erdos1022_erdos_1022_variants_lovasz_R1.H1 := by
  intro F h₂ hsp
  simp only [one_mul, Nat.cast_lt, hypergraphInduce] at hsp
  induction F using (measure fun G : Finset (Finset ℕ) => ∑ A ∈ G, A.card).wf.induction with
  | h F ih =>
    obtain rfl | hF := F.eq_empty_or_nonempty
    · exact ⟨fun _ => 0, by simp⟩
    by_cases hp : ∀ A ∈ F, A.card = 2
    · -- Double count incidences to find a vertex of degree one.
      let V := F.biUnion id
      have sub : ∀ A ∈ F, A ⊆ V := fun A hA _ ha => mem_biUnion.mpr ⟨A, hA, ha⟩
      obtain ⟨B, hB⟩ := hF
      have hV := hsp V (biUnion_nonempty.mpr ⟨B, hB, card_pos.mp (by simp [hp B hB])⟩)
      rw [filter_eq_self.mpr sub] at hV
      have low : ∃ v ∈ V, (F.filter (fun A => v ∈ A)).card ≤ 1 := by
        by_contra! high
        have bound : V.card * 2 ≤ F.card * 2 :=
          card_mul_le_card_mul (fun (v : ℕ) (A : Finset ℕ) => v ∈ A) high fun A hA => by
            rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.mpr (sub A hA), hp A hA]
        omega
      obtain ⟨v, hv, hdeg⟩ := low
      obtain ⟨E, hE, hvE⟩ := mem_biUnion.mp hv
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne (h₂ E hE) v
      let G := F.filter (fun A => v ∉ A)
      have hG : G ⊆ F := filter_subset _ _
      have drop : ∑ A ∈ G, A.card < ∑ A ∈ F, A.card :=
        sum_lt_sum_of_subset hG hE (fun h => (mem_filter.mp h).2 hvE)
          (by rw [hp E hE]; decide) (fun _ _ _ => Nat.zero_le _)
      obtain ⟨f, hf⟩ := ih G drop (fun A hA => h₂ A (hG hA)) fun X hX =>
        (card_le_card (filter_subset_filter _ hG)).trans_lt (hsp X hX)
      refine ⟨Function.update f v (if f w = 0 then 1 else 0), fun A hA => ?_⟩
      by_cases hvA : v ∈ A
      · obtain rfl := card_le_one_iff.mp hdeg (mem_filter.mpr ⟨hA, hvA⟩)
          (mem_filter.mpr ⟨hE, hvE⟩)
        refine ⟨v, hvE, w, hw, ?_⟩
        simp only [Function.update_self, Function.update_of_ne hwv]
        split <;> grind
      · obtain ⟨a, ha, b, hb, hab⟩ := hf A (mem_filter.mpr ⟨hA, hvA⟩)
        refine ⟨a, ha, b, hb, ?_⟩
        rwa [Function.update_of_ne (show a ≠ v by grind),
          Function.update_of_ne (show b ≠ v by grind)]
    -- Shrinking a larger edge must violate sparsity if F has no coloring.
    push Not at hp
    obtain ⟨A, hA, hne⟩ := hp
    have hlarge := lt_of_le_of_ne (h₂ A hA) hne.symm
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp hlarge
    by_contra bad
    let D (X : Finset ℕ) := F.filter (· ⊆ X)
    change ∀ X : Finset ℕ, X.Nonempty → (D X).card < X.card at hsp
    have tight (u : ℕ) (hu : u ∈ A) :
        ∃ X : Finset ℕ, A.erase u ⊆ X ∧ A ∉ D X ∧ (D X).card + 1 = X.card := by
      let G := insert (A.erase u) (F.erase A)
      have hcard := card_erase_add_one hu
      have drop : ∑ B ∈ G, B.card < ∑ B ∈ F, B.card := by
        rw [← add_sum_erase F card hA]
        unfold G
        by_cases h : A.erase u ∈ F.erase A
        · rw [insert_eq_of_mem h]; omega
        · rw [sum_insert h]; omega
      have sizes : ∀ B ∈ G, 2 ≤ B.card := by
        simp only [G, forall_mem_insert]
        exact ⟨by omega, fun B h => h₂ B (mem_erase.mp h).2⟩
      have fail : ¬∀ X : Finset ℕ, X.Nonempty → (G.filter (· ⊆ X)).card < X.card := by
        intro hs
        obtain ⟨f, hf⟩ := ih G drop sizes hs
        refine bad ⟨f, fun B hB => ?_⟩
        by_cases he : B = A
        · subst B
          obtain ⟨a, ha, b, hb, hab⟩ := hf _ (mem_insert_self _ _)
          exact ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, hab⟩
        · exact hf B (mem_insert_of_mem (mem_erase.mpr ⟨he, hB⟩))
      push Not at fail
      obtain ⟨X, hX, hbad⟩ := fail
      have hs := hsp X hX
      simp only [G, filter_insert, filter_erase] at hbad
      have le := card_le_card (erase_subset A (D X))
      split at hbad
      · rename_i hsub
        have bound : X.card ≤ ((D X).erase A).card + 1 := hbad.trans (card_insert_le _ _)
        refine ⟨X, hsub, fun h => ?_, by omega⟩
        have := card_erase_add_one h
        omega
      · exact (hs.not_ge (hbad.trans le)).elim
    -- The union contains A as an extra edge, while the intersection contains z.
    obtain ⟨X, hX, hAX, eX⟩ := tight x hx
    obtain ⟨Y, hY, hAY, eY⟩ := tight y hy
    have hzX := hX (mem_erase.mpr ⟨hxz.symm, hz⟩)
    have hzY := hY (mem_erase.mpr ⟨hyz.symm, hz⟩)
    have hi := hsp (X ∩ Y) ⟨z, mem_inter.mpr ⟨hzX, hzY⟩⟩
    have hu := hsp (X ∪ Y) ⟨z, mem_union_left _ hzX⟩
    have hAU : A ⊆ X ∪ Y := by grind
    have mono {S T : Finset ℕ} (h : S ⊆ T) : D S ⊆ D T :=
      monotone_filter_right F fun _ _ hB => hB.trans h
    have extra : insert A (D X ∪ D Y) ⊆ D (X ∪ Y) :=
      insert_subset (mem_filter.mpr ⟨hA, hAU⟩)
        (union_subset (mono subset_union_left) (mono subset_union_right))
    have count := card_le_card extra
    rw [card_insert_of_notMem (by simp [hAX, hAY])] at count
    have edges := card_union_add_card_inter (D X) (D Y)
    have inter : D X ∩ D Y = D (X ∩ Y) := by simp [D, subset_inter_iff, filter_and]
    rw [inter] at edges
    have := card_union_add_card_inter X Y
    omega
