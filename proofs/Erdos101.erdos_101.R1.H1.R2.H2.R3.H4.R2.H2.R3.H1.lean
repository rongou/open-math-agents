import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3
-- Credit: @Oceanswave

/-!
Any two lines of the same fixed slope `m` are either disjoint or equal, since a line through
distinct points `p, q` with `p 1 - m * p 0 = q 1 - m * q 0` is uniquely characterized by
`z 1 - m * z 0 = p 1 - m * p 0`. Thus the four-point sets in `S` along slope-`m` lines in `A`
are pairwise disjoint, yielding `4 * |B| ≤ |S|` for `m = 2` and `m = -2`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H1 := by
  classical
  intro S A hA
  have hfour : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have he : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact (hA L hL).2
  have hline : ∀ L ∈ A, ∀ {p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hne
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne
  have hslope : ∀ m : ℝ,
      4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
        p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
    intro m
    let B := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)
    have hchar : ∀ L ∈ A, ∀ {p q : EuclideanSpace ℝ (Fin 2)},
        p ∈ L → q ∈ L → p ≠ q → p 1 - m * p 0 = q 1 - m * q 0 →
        ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ L ↔ z 1 - m * z 0 = p 1 - m * p 0 := by
      intro L hL p q hpL hqL hpq hmq z
      have hpq0 : p 0 ≠ q 0 := by
        intro h0
        apply hpq
        apply PiLp.ext
        intro i
        fin_cases i
        · exact h0
        · change p 1 = q 1
          rw [h0] at hmq
          linarith
      rw [← hline L hL hpL hqL hpq, mem_affineSpan_pair_iff_exists_lineMap_eq]
      constructor
      · rintro ⟨t, ht⟩
        have hz0 : z 0 = (1 - t) * p 0 + t * q 0 := by
          rw [← ht, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
            PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        have hz1 : z 1 = (1 - t) * p 1 + t * q 1 := by
          rw [← ht, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
            PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        rw [hz0, hz1]
        linear_combination -t * hmq
      · intro hz
        have hne0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq0.symm
        let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
        have htq : t * (q 0 - p 0) = z 0 - p 0 := div_mul_cancel₀ (z 0 - p 0) hne0
        refine ⟨t, ?_⟩
        apply PiLp.ext
        intro i
        fin_cases i
        · change (AffineMap.lineMap p q t) 0 = z 0
          rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul]
          linear_combination htq
        · change (AffineMap.lineMap p q t) 1 = z 1
          rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul]
          linear_combination m * htq - t * hmq - hz
    let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun L => S.filter (fun r => r ∈ L)
    have hdisj : (B : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint f := by
      intro L hL M hM hne
      obtain ⟨hLA, p, _, q, _, hpL, hqL, hpq, hmq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      obtain ⟨hMA, p', _, q', _, hp'M, hq'M, hp'q', hmq'⟩ :=
        Finset.mem_filter.mp (Finset.mem_coe.mp hM)
      refine Finset.disjoint_left.mpr fun r hrL hrM => hne ?_
      have hcL := hchar L hLA hpL hqL hpq hmq
      have hcM := hchar M hMA hp'M hq'M hp'q' hmq'
      have hrc : p 1 - m * p 0 = p' 1 - m * p' 0 :=
        ((hcL r).mp (Finset.mem_filter.mp hrL).2).symm.trans
          ((hcM r).mp (Finset.mem_filter.mp hrM).2)
      exact SetLike.ext fun z => (hcL z).trans (by rw [hrc]; exact (hcM z).symm)
    calc 4 * B.card
        = ∑ _L ∈ B, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ L ∈ B, (f L).card :=
            Finset.sum_congr rfl fun L hL => (hfour L (Finset.mem_filter.mp hL).1).symm
      _ = (B.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ S)
  exact ⟨hslope 2, hslope (-2)⟩
