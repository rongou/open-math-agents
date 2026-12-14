import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2

/-! Peeling low-degree vertices preserves a strict incidence bound. -/

private lemma peel {P E : Type} [DecidableEq P] [DecidableEq E]
    (row : E → Finset P) (s n : ℕ) (V : Finset P) (F : Finset E)
    (rows : ∀ e ∈ F, (row e).Nonempty ∧ row e ⊆ V)
    (dense : n * V.card < 8 * s * F.card) :
    ∃ U ⊆ V, ∃ G ⊆ F, U.Nonempty ∧ (∀ e ∈ G, row e ⊆ U) ∧
      ∀ p ∈ U, n < 8 * s * (G.filter (fun e => p ∈ row e)).card := by
  by_cases good : ∀ p ∈ V, n < 8 * s * (F.filter (fun e => p ∈ row e)).card
  · have hF : F.Nonempty := Finset.card_pos.mp (by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at dense)
    obtain ⟨e, he⟩ := hF
    exact ⟨V, Finset.Subset.rfl, F, Finset.Subset.rfl,
      (rows e he).1.mono (rows e he).2, fun e he => (rows e he).2, good⟩
  push Not at good
  obtain ⟨p, hp, low⟩ := good
  let kept := F.filter (fun e => p ∉ row e)
  have partition := Finset.card_filter_add_card_filter_not (s := F) (fun e => p ∈ row e)
  change (F.filter (fun e => p ∈ row e)).card + kept.card = F.card at partition
  have count : (V.erase p).card + 1 = V.card := Finset.card_erase_add_one hp
  rw [← partition, Nat.mul_add, ← count, Nat.mul_add, Nat.mul_one] at dense
  obtain ⟨U, hU, G, hG, core⟩ := peel row s n (V.erase p) kept (by
    intro e he
    obtain ⟨heF, hpe⟩ := Finset.mem_filter.mp he
    refine ⟨(rows e heF).1, ?_⟩
    intro q hq
    exact Finset.mem_erase.mpr ⟨fun eq => hpe (eq ▸ hq), (rows e heF).2 hq⟩) (by omega)
  exact ⟨U, hU.trans (Finset.erase_subset _ _), G, hG.trans (Finset.filter_subset _ _), core⟩
termination_by V.card
decreasing_by exact Finset.card_erase_lt_of_mem hp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2.H1 := by
  intro P E _ _ V F row s n hn hV rows dense
  apply peel row s n V F rows
  have bound := Nat.mul_le_mul_left n hV
  nlinarith
