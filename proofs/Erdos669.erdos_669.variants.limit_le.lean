import FormalConjectures.ErdosProblems.«669»

/-! Count pairs by the affine lines they span, then pass the uniform estimate to the limit. -/

-- Original proof: @Genbox. Shortening: @mnewlin.
open Erdos669 Finset Filter Topology
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.limit_le := by
  classical
  intro k hk L hL
  have c2 (m : ℕ) (hm : 1 ≤ m) : (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
    have h : m.choose 2 * 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one] using congrArg (fun x : ℕ => (x : ℝ)) h
  have hkposN : 0 < k.choose 2 := Nat.choose_pos hk
  have hkpos : (0 : ℝ) < k.choose 2 := by exact_mod_cast hkposN
  refine le_of_tendsto hL ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hbound : maxLinesAtLeast k n ≤ n.choose 2 / k.choose 2 := by
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    apply (Nat.le_div_iff_mul_le hkposN).2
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
    exact card_filter_le _ _
  have hle : (maxLinesAtLeast k n : ℝ) * k.choose 2 ≤ n.choose 2 := by
    exact_mod_cast (Nat.le_div_iff_mul_le hkposN).1 hbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hchoose : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by nlinarith [c2 n hn]
  rw [← c2 k (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
