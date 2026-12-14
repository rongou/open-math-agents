import OMAStatements.S_mo_499150

open OMA.S_mo_499150

theorem OMA.solution : type_of% @OMA.S_mo_499150.main := by
  refine ⟨?_, ?_⟩
  · intro P _ _ _ _
    classical
    exact ⟨Finset.univ.filter (fun m => orderedTable m),
      Finset.univ.filter (fun m => orderedTable m ∧ hasIdentity m),
      fun m => by simp, fun m => by simp⟩
  · intro P _ m
    constructor
    · rintro ⟨⟨hassoc, hinv, hcomm⟩, hnat⟩
      have idem : ∀ a, m a a = a := by
        intro a
        obtain ⟨b, hab, -⟩ := hinv a
        have he : m (m a b) (m a b) = m a b := by rw [← hassoc, hab]
        rcases le_total a (m a b) with h | h
        · obtain ⟨g, hg, hga⟩ := (hnat a (m a b)).2 h
          have hcge : m (m a b) g = m g (m a b) := hcomm _ _ he hg
          rw [← hga]
          calc m (m g (m a b)) (m g (m a b))
              = m g (m (m (m a b) g) (m a b)) := by simp only [hassoc]
            _ = m g (m (m g (m a b)) (m a b)) := by rw [hcge]
            _ = m g (m a b) := by rw [hassoc g, he, ← hassoc, hg]
        · obtain ⟨g, hg, hga⟩ := (hnat (m a b) a).2 h
          have hge : m g (m a b) = m a b := by rw [← hga, ← hassoc, hg]
          have hcge : m (m a b) g = m g (m a b) := hcomm _ _ he hg
          have ha : a = m a b := by
            calc a = m (m a b) a := hab.symm
              _ = m (m (m a b) g) a := by rw [hcge, hge]
              _ = m (m a b) (m a b) := by rw [hassoc, hga]
              _ = m a b := he
          rw [← ha] at he
          exact he
      have comm : ∀ a b, m a b = m b a := fun a b => hcomm a b (idem a) (idem b)
      intro a b
      rcases le_total a b with h | h
      · obtain ⟨g, -, hgb⟩ := (hnat a b).2 h
        rw [min_eq_left h, ← hgb, hassoc, idem b]
      · obtain ⟨g, -, hga⟩ := (hnat b a).2 h
        rw [min_eq_right h, comm a b, ← hga, hassoc, idem a]
    · intro h
      refine ⟨⟨fun a b c => by simp only [h, min_assoc], fun a => ⟨a, by simp [h]⟩,
        fun a b _ _ => by simp only [h, min_comm]⟩, fun a b => ?_⟩
      constructor
      · rintro ⟨e, -, he⟩
        rw [← he, h]
        exact min_le_right e b
      · intro hab
        exact ⟨a, by rw [h, min_self], by rw [h, min_eq_left hab]⟩
