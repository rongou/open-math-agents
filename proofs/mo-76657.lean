import OMAStatements.S_mo_76657

open OMA.S_mo_76657

theorem OMA.solution : type_of% @OMA.S_mo_76657.main := by
  intro n rank f
  constructor
  · rintro ⟨B, h1, h2, h3, h4, h5⟩
    have uniq : ∀ t s r, B t s = true → B t r = true → s = r := by
      intro t s r hs hr
      by_contra hne
      rcases h2 t s r hne with h | h <;> simp_all
    obtain ⟨g, hg⟩ : ∃ g : Triple n → Sign, ∀ t, B t (g t) = true :=
      ⟨fun t => Classical.choose (h1 t), fun t => Classical.choose_spec (h1 t)⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t s hs
      exact uniq t _ _ (hg t) (h3 t s hs)
    · intro k a b c d ha hb hc hd
      by_contra hng
      obtain ⟨i, hi⟩ := h4 k a b c d ha hb hc hd _ hng
      simp [hg] at hi
    · intro hr
      obtain ⟨r1, r2, r3, r4⟩ := h5 hr
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro a b c hab
        by_contra hne
        have h := r1 a b c _ hab hne
        simp [hg] at h
      · intro a b c
        by_contra hne
        rcases r2 a b c (g (a,b,c)) (g (b,a,c)) hne with h | h <;> simp [hg] at h
      · intro a b c
        by_contra hne
        rcases r3 a b c (g (a,b,c)) (g (a,c,b)) hne with h | h <;> simp [hg] at h
      · obtain ⟨t, s, hs, hB⟩ := r4
        exact ⟨t, by rw [uniq t _ _ (hg t) hB]; exact hs⟩
  · rintro ⟨g, e1, e2, e3⟩
    refine ⟨fun t s => decide (g t = s), ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact ⟨g t, by simp⟩
    · intro t s r hsr
      by_cases h : g t = s
      · right
        subst h
        simpa using hsr
      · left
        simpa using h
    · intro t s hs
      simpa using e1 t s hs
    · intro k a b c d ha hb hc hd p hp
      by_contra hall
      push_neg at hall
      apply hp
      have hpe : p = fun i => g (slots k a b c d i) := by
        funext i
        have hi := hall i
        simp at hi
        exact hi.symm
      rw [hpe]
      exact e2 k a b c d ha hb hc hd
    · intro hr
      obtain ⟨⟨a1, a2, a3⟩, t, ht⟩ := e3 hr
      refine ⟨?_, ?_, ?_, ⟨t, g t, ht, by simp⟩⟩
      · intro a b c s hab hs
        simp only [decide_eq_false_iff_not]
        rintro rfl
        exact hs (a1 a b c hab)
      · intro a b c s r hsr
        by_cases h : g (a,b,c) = s
        · right
          simp only [decide_eq_false_iff_not]
          rintro rfl
          subst h
          exact hsr (a2 a b c)
        · left
          simpa using h
      · intro a b c s r hsr
        by_cases h : g (a,b,c) = s
        · right
          simp only [decide_eq_false_iff_not]
          rintro rfl
          subst h
          exact hsr (a3 a b c)
        · left
          simpa using h
