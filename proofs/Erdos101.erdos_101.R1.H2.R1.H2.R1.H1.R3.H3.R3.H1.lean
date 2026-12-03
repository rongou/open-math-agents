import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
-- Credit: @Oceanswave

/-!
Since the line map `t ↦ line[ℝ, t.1, t.2.1]` is injective on `T` and each triple in `T` consists
of three distinct collinear points, both `(t.1, t.2.1) ∈ V1 × V2` and `(t.1, t.2.2) ∈ V1 × V3`
uniquely determine the line and hence `t`. Thus `|T| ≤ |V1| * |V2|` and `|T| ≤ |V1| * |V3|`,
so dividing `ρ * n² ≤ |T| ≤ |V_i| * n` by `n` yields `ρ * n ≤ |V_i|` for `i = 1, 2, 3`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H1 := by
  classical
  intro ρ _hρ n S V1 V2 V3 hSn hV1 hV2 _hV3 T hT hinj hcol
  have h12 : T.card ≤ V1.card * V2.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun t : S × S × S => ((t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.1 : EuclideanSpace ℝ (Fin 2))))
      (fun t ht => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(hcol t (Finset.mem_coe.mp ht)).1, (hcol t (Finset.mem_coe.mp ht)).2.1⟩))
      (fun a ha b hb hab => ?_)
    have h1 : (a.1 : EuclideanSpace ℝ (Fin 2)) = (b.1 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Prod.fst hab
    have h2 : (a.2.1 : EuclideanSpace ℝ (Fin 2)) = (b.2.1 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Prod.snd hab
    exact hinj ha hb (by dsimp only; rw [h1, h2])
  have hline : ∀ t ∈ T,
      line[ℝ, (t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.2 : EuclideanSpace ℝ (Fin 2))] =
        line[ℝ, (t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.1 : EuclideanSpace ℝ (Fin 2))] := by
    intro t ht
    obtain ⟨_, _, _, hne12, hne13, _, hc⟩ := hcol t ht
    have hmem : (t.2.2 : EuclideanSpace ℝ (Fin 2)) ∈
        line[ℝ, (t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.1 : EuclideanSpace ℝ (Fin 2))] :=
      hc.mem_affineSpan_of_mem_of_ne
        (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        hne12
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hmem hne13
  have h13 : T.card ≤ V1.card * V3.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun t : S × S × S => ((t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.2 : EuclideanSpace ℝ (Fin 2))))
      (fun t ht => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(hcol t (Finset.mem_coe.mp ht)).1, (hcol t (Finset.mem_coe.mp ht)).2.2.1⟩))
      (fun a ha b hb hab => ?_)
    have h1 : (a.1 : EuclideanSpace ℝ (Fin 2)) = (b.1 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Prod.fst hab
    have h3 : (a.2.2 : EuclideanSpace ℝ (Fin 2)) = (b.2.2 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Prod.snd hab
    refine hinj ha hb ?_
    dsimp only
    rw [← hline a (Finset.mem_coe.mp ha), ← hline b (Finset.mem_coe.mp hb), h1, h3]
  have hV1n : V1.card ≤ n := le_trans (Finset.card_le_card hV1) hSn
  have hV2n : V2.card ≤ n := le_trans (Finset.card_le_card hV2) hSn
  have hbound : ∀ m : ℕ, T.card ≤ m * n → ρ * (n : ℝ) ≤ (m : ℝ) := by
    intro m hm
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp only [Nat.cast_zero, mul_zero]
      positivity
    · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hmR : (T.card : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hm
      nlinarith
  exact ⟨hbound V1.card (le_trans h12 (Nat.mul_le_mul_left V1.card hV2n)),
    hbound V2.card (le_trans h12 (by rw [Nat.mul_comm V1.card V2.card]; exact Nat.mul_le_mul_left V2.card hV1n)),
    hbound V3.card (le_trans h13 (by rw [Nat.mul_comm V1.card V3.card]; exact Nat.mul_le_mul_left V3.card hV1n))⟩
