import OMAStatements.S_arxiv_2601_00674
import Mathlib

open OMA.S_arxiv_2601_00674

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f hL hae hec hbf hfd
  obtain ⟨h1, h2, h3⟩ := hL
  have st : ∀ (a b c d : ℤ) (rest n m : Multisegment), LinkedBefore a b c d →
      n = seg a b + seg c d + rest → m = merged a b c d + rest → Step n m := by
    intro a b c d rest n m hl hn hm; subst hn hm; exact Step.merge a b c d rest hl
  have rfl' : ∀ X Y : Multisegment, X = Y → Relation.ReflTransGen Step X Y := by
    intro X Y h; rw [h]
  refine ⟨fun hL2 => ⟨?_, ?_⟩, fun hL2 => ⟨?_, ?_⟩⟩
  · obtain ⟨g1, g2, g3⟩ := hL2
    unfold Below
    rcases lt_or_eq_of_le hfd with hfd' | hfd'
    · have s1 : Step (merged a b e f + seg c d) (seg a d + seg c f + seg e b) :=
        st a f c d (seg e b) _ _ ⟨h1, by omega, hfd'⟩ (by simp only [merged] <;> abel)
          (by simp only [merged] <;> abel)
      rcases lt_or_eq_of_le hec with hec' | hec'
      · have s2 : Step (seg a d + seg c f + seg e b) (merged a b c d + seg e f) :=
          st e b c f (seg a d) _ _ ⟨hec', h2, g3⟩ (by abel) (by simp only [merged] <;> abel)
        exact (Relation.ReflTransGen.single s1).tail s2
      · subst hec'
        refine (Relation.ReflTransGen.single s1).trans (rfl' _ _ ?_)
        simp only [merged]; abel
    · subst hfd'
      rcases lt_or_eq_of_le hec with hec' | hec'
      · exact Relation.ReflTransGen.single
          (st e b c f (seg a f) _ _ ⟨hec', h2, g3⟩ (by simp only [merged] <;> abel)
            (by simp only [merged] <;> abel))
      · subst hec'
        apply rfl'; simp only [merged] <;> abel
  · unfold Below
    exact Relation.ReflTransGen.single
      (st a b e f (seg c d) _ _ hL2 (by abel) (by simp only [merged]))
  · obtain ⟨g1, g2, g3⟩ := hL2
    unfold Below
    rcases lt_or_eq_of_le hae with hae' | hae'
    · have s1 : Step (merged e f c d + seg a b) (seg a d + seg e b + seg c f) :=
        st a b e d (seg c f) _ _ ⟨hae', by omega, h3⟩ (by simp only [merged] <;> abel)
          (by simp only [merged] <;> abel)
      rcases lt_or_eq_of_le hbf with hbf' | hbf'
      · have s2 : Step (seg a d + seg e b + seg c f) (merged a b c d + seg e f) :=
          st e b c f (seg a d) _ _ ⟨g1, h2, hbf'⟩ (by abel) (by simp only [merged] <;> abel)
        exact (Relation.ReflTransGen.single s1).tail s2
      · subst hbf'
        refine (Relation.ReflTransGen.single s1).trans (rfl' _ _ ?_)
        simp only [merged]; abel
    · subst hae'
      rcases lt_or_eq_of_le hbf with hbf' | hbf'
      · exact Relation.ReflTransGen.single
          (st a b c f (seg a d) _ _ ⟨h1, h2, hbf'⟩ (by simp only [merged] <;> abel)
            (by simp only [merged] <;> abel))
      · subst hbf'
        apply rfl'; simp only [merged] <;> abel
  · unfold Below
    exact Relation.ReflTransGen.single
      (st e f c d (seg a b) _ _ hL2 (by abel) (by simp only [merged]))
