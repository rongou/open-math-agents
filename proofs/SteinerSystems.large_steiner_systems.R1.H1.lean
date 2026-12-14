import OMAReductions.R_SteinerSystems_large_steiner_systems_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_SteinerSystems_large_steiner_systems_R1.H1 := by
  intro t k n blocks _htk _hkn hcard hpack heq
  let T : Finset (Finset (Fin n)) :=
    Finset.powersetCard t (Finset.univ : Finset (Fin n))
  have hTcard : T.card = n.choose t := by
    simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdouble :
      ∑ R ∈ T, (blocks.filter (R ⊆ ·)).card =
        ∑ B ∈ blocks, (T.filter (· ⊆ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hrhs : ∑ B ∈ blocks, (T.filter (· ⊆ B)).card = blocks.card * k.choose t := by
    apply Finset.sum_const_nat
    intro B hB
    have hsub : T.filter (· ⊆ B) = B.powersetCard t := by
      ext R
      simp only [T, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨hc, hs⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨hc, hs⟩⟩
    rw [hsub, Finset.card_powersetCard, hcard B hB]
  have hsum : ∑ R ∈ T, (blocks.filter (R ⊆ ·)).card = T.card := by
    rw [hdouble, hrhs, heq, hTcard]
  refine ⟨⟨blocks, hcard, ?_⟩⟩
  intro R hR
  have hRT : R ∈ T := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩
  have hsplit := Finset.add_sum_erase T (fun S => (blocks.filter (S ⊆ ·)).card) hRT
  rw [hsum] at hsplit
  have hrest_le : ∑ S ∈ T.erase R, (blocks.filter (S ⊆ ·)).card ≤ (T.erase R).card := by
    calc
      ∑ S ∈ T.erase R, (blocks.filter (S ⊆ ·)).card
          ≤ ∑ _S ∈ T.erase R, 1 := by
            apply Finset.sum_le_sum
            intro S hS
            have hST : S ∈ T := Finset.mem_of_mem_erase hS
            exact hpack S (Finset.mem_powersetCard.mp hST).2
      _ = (T.erase R).card * 1 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = (T.erase R).card := Nat.mul_one _
  have herase : (T.erase R).card = T.card - 1 := Finset.card_erase_of_mem hRT
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨R, hRT⟩
  have hle : (blocks.filter (R ⊆ ·)).card ≤ 1 := hpack R hR
  omega
