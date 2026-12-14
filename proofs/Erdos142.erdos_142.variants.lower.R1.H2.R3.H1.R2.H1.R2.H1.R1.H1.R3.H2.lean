import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.aux_main : ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    ∀ s : ℕ, (Finset.univ.filter (fun x : ZMod p => g x = s)).card < p := by
  intro p q _ g h s
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hle := Finset.card_filter_le (Finset.univ : Finset (ZMod p)) (fun x => g x = s)
  rw [Finset.card_univ, hcard] at hle
  rcases Nat.lt_or_eq_of_le hle with h1 | h1
  · exact h1
  · exfalso
    apply h
    have huniv : Finset.univ.filter (fun x : ZMod p => g x = s) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h1, hcard])
    have hall : ∀ x : ZMod p, g x = s := by
      intro x
      have hx : x ∈ Finset.univ.filter (fun x : ZMod p => g x = s) := by
        rw [huniv]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    exact ⟨0, 1, one_ne_zero, fun i _ => by rw [hall, hall]⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H2 := OMA.aux_main
