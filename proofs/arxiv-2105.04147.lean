import OMAStatements.S_arxiv_2105_04147

open OMA.S_arxiv_2105_04147

private lemma disjoint_addBit_false_true (s t : Set (List Bool)) :
    Disjoint (addBit false s) (addBit true t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
  exact Bool.noConfusion (List.cons.inj h).1

private lemma addBit_mono (b : Bool) {s t : Set (List Bool)} (h : s ⊆ t) :
    addBit b s ⊆ addBit b t :=
  Set.image_mono h

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F hF i _
  induction i with
  | zero =>
    dsimp only [partialWeights]
    have hO : (F 0).1 = .O ∨ (F 0).2 = .O := hF.2.1
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> simp [Set.disjoint_singleton]
    · split_ifs <;> simp [Set.disjoint_singleton]
    · rcases hO with h1 | h2
      · left; simp [h1]
      · right; simp [h2]
  | succ j ih =>
    rcases ih (by omega) with ⟨_, _, hnest⟩
    dsimp only [partialWeights] at hnest ⊢
    rcases hpw : partialWeights ℓ F j with ⟨bb, ab, ba⟩
    dsimp only [partialWeights] at hpw
    rw [hpw] at hnest ⊢
    refine ⟨disjoint_addBit_false_true _ _, disjoint_addBit_false_true _ _, ?_⟩
    split_ifs
    · rcases hnest with h | h
      · exact Or.inl (addBit_mono false h)
      · exact Or.inr (addBit_mono false h)
    · exact Or.inl (addBit_mono false Set.subset_union_left)
    · exact Or.inr (addBit_mono false Set.subset_union_left)
    · rcases hnest with h | h
      · exact Or.inr (addBit_mono false (Set.union_subset_union_left bb h))
      · exact Or.inl (addBit_mono false (Set.union_subset_union_left bb h))
