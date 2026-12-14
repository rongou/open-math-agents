import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3

open EuclideanGeometry

private lemma pair_cover (T : Finset ℝ²) :
    linesWithPointsFor 4 (T : Set ℝ²) ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) ''
        ((T : Set ℝ²) ×ˢ (T : Set ℝ²)) := by
  rintro L ⟨⟨a, ha, b, hb, -, rfl⟩, -⟩
  exact ⟨(a,b), ⟨ha,hb⟩, rfl⟩

private lemma lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite :=
  ((T.finite_toSet.prod T.finite_toSet).image _).subset (pair_cover T)

private lemma count_bound (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card ^ 2 := by
  have hf := T.finite_toSet.prod T.finite_toSet
  exact (Set.ncard_le_ncard (pair_cover T) (hf.image _)).trans
    ((Set.ncard_image_le hf).trans (by simp [Set.ncard_prod, sq]))

private lemma erase_bound (T : Finset ℝ²) (p : ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((T.erase p : Finset ℝ²) : Set ℝ²)).ncard +
      ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard := by
  classical
  apply le_trans _ (Set.ncard_union_le _ _)
  apply Set.ncard_le_ncard _ ((lines_finite _).union ((lines_finite T).subset (Set.sep_subset _ _)))
  intro L hL
  by_cases hp : p ∈ L
  · exact Or.inr ⟨hL, hp⟩
  left
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hk⟩ := hL
  have haL : a ∈ affineSpan ℝ ({a,b} : Set ℝ²) := subset_affineSpan _ _ (by simp)
  have hbL : b ∈ affineSpan ℝ ({a,b} : Set ℝ²) := subset_affineSpan _ _ (by simp)
  refine ⟨⟨a, Finset.mem_erase.mpr ⟨fun h => hp (h ▸ haL), ha⟩,
    b, Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hbL), hb⟩, hab, rfl⟩, ?_⟩
  convert hk using 2
  ext x
  change (_ ∧ x ∈ T.erase p) ↔ (_ ∧ x ∈ T)
  rw [Finset.mem_erase]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hp (e ▸ h.1), h.2⟩⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3.H1 := by
  classical
  intro S ε he hn _ hd
  let d := ε / 2 * S.card
  have hpos : 0 < d := by dsimp [d]; positivity
  suffices prune : ∀ T : Finset ℝ², T ⊆ S →
      d * (S.card + (T.card : ℝ)) ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
      ∃ U : Finset ℝ², U ⊆ S ∧ ε * S.card ≤ (U.card : ℝ) ∧
        ∀ p ∈ U, d ≤ (({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard : ℝ) by
    apply prune S (by rfl)
    dsimp [d]
    nlinarith
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hsub hcount
    by_cases good : ∀ p ∈ T, d ≤ (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ)
    · refine ⟨T, hsub, ?_, good⟩
      have hs : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hsub
      have hb : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤ (T.card : ℝ)^2 := by
        exact_mod_cast count_bound T
      have ht : 0 < (T.card : ℝ) := by
        by_contra! h
        have hz : (T.card : ℝ) = 0 := le_antisymm h (by positivity)
        rw [hz] at hcount hb
        have : 0 < d * (S.card : ℝ) := by positivity
        linarith
      have hh := mul_le_mul_of_nonneg_left hs hpos.le
      have hprod : (2*d) * T.card ≤ (T.card : ℝ) * T.card := by nlinarith
      have := le_of_mul_le_mul_right hprod ht
      dsimp [d] at this
      linarith
    · push_neg at good
      obtain ⟨p, hp, hbad⟩ := good
      apply ih (T.erase p) (Finset.erase_ssubset hp) ((Finset.erase_subset _ _).trans hsub)
      have hc : ((T.erase p).card : ℝ) + 1 = T.card := by
        exact_mod_cast Finset.card_erase_add_one hp
      have hl := erase_bound T p
      have hlr : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
          (linesWithPointsFor 4 ((T.erase p : Finset ℝ²) : Set ℝ²)).ncard +
          (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ) := by exact_mod_cast hl
      nlinarith [congrArg (fun x : ℝ => d*x) hc]
