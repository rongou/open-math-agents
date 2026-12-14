import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R22.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R22.H2.R3.H2.R1.H2.R1
-- Credit: @MatEE404
-- H1 := the four-point lines meeting all four strips of f are at most as many as the pairs
-- (e1, e2) of points of T with f e1 < a, c <= f e2 whose line meets both middle strips.
-- Proof: send a line L to (a point of L in the first strip, a point of L in the last strip).
-- The two points differ (their f-values do), so they span L; hence the pair lies in E and the
-- map is injective on the set of lines.

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R1.H1 := by
  intro T f a b c hab hbc E
  let p1 : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ p ∈ T, p ∈ L ∧ f p < a then Classical.choose h else 0
  let p4 : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ p ∈ T, p ∈ L ∧ c ≤ f p then Classical.choose h else 0
  have hp1 : ∀ L, (∃ p ∈ T, p ∈ L ∧ f p < a) → p1 L ∈ T ∧ p1 L ∈ L ∧ f (p1 L) < a := by
    intro L h
    simp only [p1, dif_pos h]
    exact Classical.choose_spec h
  have hp4 : ∀ L, (∃ p ∈ T, p ∈ L ∧ c ≤ f p) → p4 L ∈ T ∧ p4 L ∈ L ∧ c ≤ f (p4 L) := by
    intro L h
    simp only [p4, dif_pos h]
    exact Classical.choose_spec h
  let G : Set (AffineSubspace ℝ ℝ²) := {L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
      (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
      (∃ p ∈ T, p ∈ L ∧ c ≤ f p)}
  have hline : ∀ L ∈ G, line[ℝ, p1 L, p4 L] = L := by
    intro L hL
    obtain ⟨hL4, h1, -, -, h4⟩ := hL
    obtain ⟨-, hm1, hf1⟩ := hp1 L h1
    obtain ⟨-, hm4, hf4⟩ := hp4 L h4
    have hne : p1 L ≠ p4 L := by
      intro h
      rw [h] at hf1
      linarith
    rcases hL4.1 with ⟨p, -, q, -, -, rfl⟩
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hm1 hm4 hne
  have hle : G.ncard ≤ E.card := by
    rw [← Set.ncard_coe_finset E]
    apply Set.ncard_le_ncard_of_injOn (fun L => (p1 L, p4 L))
    · intro L hL
      have hl := hline L hL
      obtain ⟨-, h1, h2, h3, h4⟩ := hL
      obtain ⟨hT1, -, hf1⟩ := hp1 L h1
      obtain ⟨hT4, -, hf4⟩ := hp4 L h4
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT1, hT4⟩, hf1, hf4, ?_, ?_⟩
      · simp only
        rw [hl]
        exact h2
      · simp only
        rw [hl]
        exact h3
    · intro L hL L' hL' h
      have e1 : p1 L = p1 L' := congrArg Prod.fst h
      have e2 : p4 L = p4 L' := congrArg Prod.snd h
      rw [← hline L hL, ← hline L' hL', e1, e2]
  exact_mod_cast hle
