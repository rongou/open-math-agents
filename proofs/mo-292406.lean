import OMAStatements.S_mo_292406

open OMA.S_mo_292406

namespace OMA.P_mo_292406

theorem key (a b c x : ℝ × ℝ) (hxa : x ≠ a) (h1 : collinear a b x) (h2 : collinear a c x) :
    collinear a b c := by
  unfold collinear at *
  by_cases hv : x.1 - a.1 = 0
  · have hv2 : x.2 - a.2 ≠ 0 := by
      intro h
      apply hxa
      exact Prod.ext (by linarith) (by linarith)
    have : (x.2 - a.2) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
      linear_combination (c.2 - a.2) * h1 - (b.2 - a.2) * h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv2
    · linarith
  · have : (x.1 - a.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
      linear_combination (-(b.1 - a.1)) * h2 + (c.1 - a.1) * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv
    · linarith

theorem termwise (S : Finset (ℝ × ℝ))
    (H : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬collinear a b c)
    (x : ℝ × ℝ) :
    (pairsThrough S x).card ≤ if x ∈ S then 2 * (S.card - 1) else S.card := by
  classical
  split_ifs with hx
  · have hsub : pairsThrough S x ⊆
        (({x} : Finset (ℝ × ℝ)) ×ˢ S.erase x) ∪ (S.erase x ×ˢ ({x} : Finset (ℝ × ℝ))) := by
      intro p hp
      unfold pairsThrough at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne, hc⟩ := hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
      by_cases e1 : p.1 = x
      · left
        refine ⟨e1, ?_, h2⟩
        intro e2
        exact hne (e1.trans e2.symm)
      · by_cases e2 : p.2 = x
        · right
          exact ⟨⟨e1, h1⟩, e2⟩
        · exact absurd hc (H p.1 h1 p.2 h2 x hx hne e1 e2)
    calc (pairsThrough S x).card
        ≤ ((({x} : Finset (ℝ × ℝ)) ×ˢ S.erase x) ∪ (S.erase x ×ˢ ({x} : Finset (ℝ × ℝ)))).card :=
          Finset.card_le_card hsub
      _ ≤ (({x} : Finset (ℝ × ℝ)) ×ˢ S.erase x).card + (S.erase x ×ˢ ({x} : Finset (ℝ × ℝ))).card :=
          Finset.card_union_le _ _
      _ = 2 * (S.card - 1) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
            Finset.card_erase_of_mem hx]
          ring
  · apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' : p ∈ pairsThrough S x := hp
      unfold pairsThrough at hp'
      simp only [Finset.mem_filter, Finset.mem_product] at hp'
      exact hp'.1.1
    · intro p hp q hq hpq
      have hp' : p ∈ pairsThrough S x := hp
      have hq' : q ∈ pairsThrough S x := hq
      unfold pairsThrough at hp' hq'
      simp only [Finset.mem_filter, Finset.mem_product] at hp' hq'
      obtain ⟨⟨hp1, hp2⟩, hpne, hpc⟩ := hp'
      obtain ⟨⟨hq1, hq2⟩, hqne, hqc⟩ := hq'
      replace hpq : p.1 = q.1 := hpq
      have hxa : x ≠ p.1 := fun e => hx (e ▸ hp1)
      rw [← hpq] at hqc hqne
      by_contra hneq
      have h22 : p.2 ≠ q.2 := by
        intro e
        exact hneq (Prod.ext hpq e)
      exact H p.1 hp1 p.2 hp2 q.2 hq2 hpne hqne h22 (key p.1 p.2 q.2 x hxa hpc hqc)

end OMA.P_mo_292406

theorem OMA.solution : type_of% @OMA.S_mo_292406.main := by
  intro S N H
  exact Finset.sum_le_sum fun x _ => OMA.P_mo_292406.termwise S H x
