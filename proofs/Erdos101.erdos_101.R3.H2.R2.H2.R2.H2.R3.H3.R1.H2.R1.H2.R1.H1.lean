import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1

/-! Erasing a low-degree point preserves the strict bound on four-point lines. -/

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1.H2.R1
-- Credit: @asieke
-- H1 := ∀ (U : Finset ℝ²) (d : ℕ), d * U.card < (linesWithPointsFor 4 (U : Set ℝ²)).ncard →     ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,       d ≤ ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).ncard

open EuclideanGeometry
open scoped Classical

private lemma fourLines_finite (U : Finset ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  refine (U.finite_toSet.image2 (fun p q => line[ℝ, p, q]) U.finite_toSet).subset ?_
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma fourLine_mem_erase {U : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 (↑(U.erase p) : Set ℝ²) := by
  have keep {x : ℝ²} (hx : x ∈ U) (hxL : x ∈ L) : x ∈ U.erase p :=
    Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hxL), hx⟩
  have hpoints : (L : Set ℝ²) ∩ ↑(U.erase p) = (L : Set ℝ²) ∩ ↑U := by
    ext x
    change (x ∈ L ∧ x ∈ U.erase p) ↔ (x ∈ L ∧ x ∈ U)
    exact ⟨fun hx => ⟨hx.1, Finset.mem_of_mem_erase hx.2⟩,
      fun hx => ⟨hx.1, keep hx.2 hx.1⟩⟩
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  exact ⟨⟨a, keep ha (left_mem_affineSpan_pair ℝ a b),
    b, keep hb (right_mem_affineSpan_pair ℝ a b), hab, rfl⟩, hpoints.symm ▸ hcard⟩

private lemma fourLines_count_le_erase_add_degree (U : Finset ℝ²) (p : ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (↑(U.erase p) : Set ℝ²)).ncard +
        ({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard := by
  let remaining := linesWithPointsFor 4 (↑(U.erase p) : Set ℝ²)
  let incident := {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}
  have hcover : linesWithPointsFor 4 (U : Set ℝ²) ⊆ remaining ∪ incident := by
    intro L hL
    by_cases hp : p ∈ L
    · exact Or.inr ⟨hL, hp⟩
    · exact Or.inl (fourLine_mem_erase hL hp)
  have hfinite : incident.Finite := (fourLines_finite U).subset (fun _ hL => hL.1)
  exact (Set.ncard_le_ncard hcover ((fourLines_finite (U.erase p)).union hfinite)).trans
    (Set.ncard_union_le remaining incident)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro U d
  refine Finset.strongInductionOn U ?_
  intro U ih hd
  by_cases hmin : ∀ p ∈ U, d ≤ ({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard
  · obtain ⟨L, hL⟩ := (Set.ncard_pos (fourLines_finite U)).mp ((Nat.zero_le _).trans_lt hd)
    obtain ⟨p, hp, _, _, _, _⟩ := hL.1
    exact ⟨U, Finset.Subset.refl U, ⟨p, hp⟩, hmin⟩
  · push Not at hmin
    obtain ⟨p, hp, hdeg⟩ := hmin
    have hcard := Finset.card_erase_add_one hp
    have hdErase : d * (U.erase p).card < (linesWithPointsFor 4 (↑(U.erase p) : Set ℝ²)).ncard := by
      rw [← hcard, Nat.mul_add, mul_one] at hd
      have hle := fourLines_count_le_erase_add_degree U p
      omega
    obtain ⟨V, hV, hne, hVmin⟩ := ih _ (Finset.erase_ssubset hp) hdErase
    exact ⟨V, hV.trans (Finset.erase_subset _ _), hne, hVmin⟩

