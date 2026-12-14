import FormalConjectures.ErdosProblems.«669»

-- Original proof by @Genbox (PR #18).
open Finset Erdos669
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.upper_bound := by
  classical
  intro k n hk
  have pos := Nat.choose_pos hk
  rw [le_div_iff₀ (by exact_mod_cast pos : (0 : ℝ) < k.choose 2)]
  exact_mod_cast (Nat.le_div_iff_mul_le pos).1 (show maxLinesAtLeast k n ≤ _ from by
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    apply (Nat.le_div_iff_mul_le pos).2
    let T := linesWithAtLeastPointsFor k (S : Set ℝ²)
    let B := S.powersetCard 2
    let span := fun U : Finset ℝ² => affineSpan ℝ (U : Set ℝ²)
    have fin : T.Finite := (B.image span).finite_toSet.subset (by
      rintro _ ⟨⟨p, hp, q, hq, ne, rfl⟩, _⟩
      exact mem_image.mpr ⟨{p,q}, mem_powersetCard.mpr ⟨by simpa [insert_subset_iff] using And.intro hp hq,
        card_pair ne⟩, by simp [span]⟩)
    rw [Set.ncard_eq_toFinset_card T fin, ← card_powersetCard]
    let fiber L := #(B.filter fun U => span U = L)
    have hsum : #fin.toFinset * k.choose 2 ≤ ∑ L ∈ fin.toFinset, fiber L :=
      card_nsmul_le_sum _ _ _ (fun L hL => by
          obtain ⟨⟨p, _, q, _, _, rfl⟩, h⟩ := fin.mem_toFinset.mp hL
          let K := S.filter fun x => x ∈ affineSpan ℝ ({p,q} : Set ℝ²)
          have ke : (K : Set ℝ²) = (affineSpan ℝ {p,q} : Set ℝ²) ∩ (S : Set ℝ²) := by ext; simp [K, and_comm]
          rw [← ke, Set.ncard_coe_finset] at h
          refine (Nat.choose_le_choose 2 h).trans (card_powersetCard 2 K ▸ card_le_card ?_)
          intro U hU
          obtain ⟨sub, hu⟩ := mem_powersetCard.mp hU
          obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hu
          exact mem_filter.mpr ⟨(powersetCard_mono (filter_subset _ _)) hU, by
            simpa [span] using affineSpan_pair_eq_of_mem_of_mem_of_ne
              (mem_filter.mp (sub (by simp))).2 (mem_filter.mp (sub (by simp))).2 ne⟩)
    refine hsum.trans ?_
    dsimp only [fiber]
    rw [sum_card_fiberwise_eq_card_filter B fin.toFinset span]
    exact card_filter_le _ _)
