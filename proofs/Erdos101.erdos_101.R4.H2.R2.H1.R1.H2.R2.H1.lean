import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2

/-! Counting lines by their marked points gives the exterior popularity bound. -/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2.H1 := by
  classical
  intro δ hδ
  let a := δ / 3
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, ha, ?_⟩
  intro V S B hB hlines m hm
  let n : ℝ := V.card
  let freq (p : ℝ²) : ℝ := (B.filter (fun L => m L = p)).card
  have cap (p : ℝ²) : freq p ≤ n := by
    let C := B.filter (fun L => m L = p)
    have witness (L : AffineSubspace ℝ ℝ²) :
        ∃ q, L ∈ C → q ∈ V ∧ affineSpan ℝ {p, q} = L := by
      by_cases h : L ∈ C
      · obtain ⟨hL, he⟩ := Finset.mem_filter.mp h
        have hp : p ∈ L := he ▸ (hm L hL).2
        obtain ⟨x, hx, y, hy, hxy, rfl⟩ := (hlines L hL).1
        by_cases hpx : p = x
        · exact ⟨y, fun _ => ⟨hy, by rw [hpx]⟩⟩
        · exact ⟨x, fun _ => ⟨hx, affineSpan_pair_eq_of_mem_of_mem_of_ne hp
            (left_mem_affineSpan_pair _ _ _) hpx⟩⟩
      · exact ⟨p, fun hL => (h hL).elim⟩
    choose q hq using witness
    have hc : C.card ≤ V.card := by
      apply Finset.card_le_card_of_injOn q (fun L hL => (hq L hL).1)
      intro L hL K hK he
      rw [← (hq L hL).2, ← (hq K hK).2, he]
    exact Nat.cast_le.mpr hc
  let D := V \ S
  let T := D.filter (fun p => a * n ≤ freq p)
  by_cases hs : a * n ^ 2 ≤ (B.filter (fun L => m L ∈ S)).card
  · exact Or.inl hs
  right
  refine ⟨T, fun p hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1,
    Finset.disjoint_left.mpr (fun p hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2),
    ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  have extMass : ∑ p ∈ D, freq p = ((B.filter (fun L => m L ∈ D)).card : ℝ) := by
    dsimp [freq]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter B D m
  have split : (B.filter (fun L => m L ∈ D)) = B.filter (fun L => m L ∉ S) := by
    ext L
    simp only [D, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hm L h.1).1, h.2⟩⟩
  rw [split] at extMass
  have count := Finset.card_filter_add_card_filter_not (s := B) (fun L => m L ∈ S)
  have total : ((B.filter (fun L => m L ∈ S)).card : ℝ) + ∑ p ∈ D, freq p = B.card := by
    rw [extMass]
    exact_mod_cast count
  have bound : ∑ p ∈ D, freq p ≤ D.card * (a * n) + T.card * n := by
    calc
      _ ≤ ∑ p ∈ D, (a * n + if a * n ≤ freq p then n else 0) := by
        apply Finset.sum_le_sum
        intro p _
        split_ifs with h
        · exact (cap p).trans (le_add_of_nonneg_left (by positivity))
        · simpa using le_of_not_ge h
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.sum_filter, T]
  have hd : (D.card : ℝ) ≤ n := by
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset (s := V) (t := S)))
  have hb := mul_le_mul_of_nonneg_right hd (show 0 ≤ a * n by positivity)
  change δ * n ^ 2 ≤ _ at hB
  change a * n ≤ (T.card : ℝ)
  by_contra! h
  have hn : 0 < n := by
    by_contra! hz
    have : n = 0 := le_antisymm hz (by positivity)
    rw [this, mul_zero] at h
    exact (not_lt_of_ge (Nat.cast_nonneg T.card)) h
  have small := mul_lt_mul_of_pos_right h hn
  dsimp [a] at *
  replace hs := lt_of_not_ge hs
  nlinarith
