import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H3: a shorter proof.
-- Credit: @hamehrabi
-- Induction on D. The points of P outside T inject, by a chosen R-successor, into the points of rank
-- at most D (two points with a common successor are equal); the points inside T number at most T.card.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2.H3 := by
  intro P T R rank D
  induction D generalizing P with
  | zero =>
    intro h1 h2 h3 _
    have hs : P ⊆ T := fun p hp => by
      by_contra h
      obtain ⟨r, hr, hR⟩ := h2 p hp h
      have := h3 p hp r hr hR
      have := h1 p hp
      omega
    simpa using card_le_card hs
  | succ D ih =>
    intro h1 h2 h3 h4
    have hl := ih (P.filter (rank · ≤ D)) (fun p hp => (mem_filter.1 hp).2)
      (fun p hp hT => by
        obtain ⟨r, hr, hR⟩ := h2 p (mem_filter.1 hp).1 hT
        have := h3 p (mem_filter.1 hp).1 r hr hR
        have := (mem_filter.1 hp).2
        exact ⟨r, mem_filter.2 ⟨hr, by omega⟩, hR⟩)
      (fun p hp r hr => h3 p (mem_filter.1 hp).1 r (mem_filter.1 hr).1)
      (fun p hp s hs r hr => h4 p (mem_filter.1 hp).1 s (mem_filter.1 hs).1 r
        (mem_filter.1 hr).1)
    choose! f hf using h2
    have ho : ((P.filter (· ∉ T)).image f).card ≤ (P.filter (rank · ≤ D)).card :=
      card_le_card fun r hr => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
        obtain ⟨hP, hT⟩ := mem_filter.1 hp
        have := h3 p hP _ (hf p hP hT).1 (hf p hP hT).2
        have := h1 p hP
        exact mem_filter.2 ⟨(hf p hP hT).1, by omega⟩
    rw [card_image_of_injOn fun p hp s hs e => by
      obtain ⟨hP, hT⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hS, hU⟩ := mem_filter.1 (mem_coe.1 hs)
      exact h4 p hP s hS _ (hf p hP hT).1 (hf p hP hT).2 (e ▸ (hf s hS hU).2)] at ho
    have hi : (P.filter (· ∈ T)).card ≤ T.card :=
      card_le_card fun p hp => (mem_filter.1 hp).2
    have hu : P.card ≤ (P.filter (· ∈ T)).card + (P.filter (· ∉ T)).card :=
      (card_le_card fun p hp => by by_cases h : p ∈ T <;> simp [hp, h]).trans
        (card_union_le _ _)
    have : (D + 1 + 1) * T.card = (D + 1) * T.card + T.card := by ring
    omega
