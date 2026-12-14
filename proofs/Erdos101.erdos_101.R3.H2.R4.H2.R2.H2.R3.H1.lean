import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3.H1 := by
  classical
  intro K ε he
  obtain ⟨D : ℕ, hD⟩ := exists_nat_gt (4 * (K : ℝ) / ε)
  refine ⟨K * D ^ 2, ?_⟩
  intro W B hN _ _ hB f g cert
  let cell (b c : ℝ²) := W.filter (fun p => p ∈ line[ℝ, b, c])
  let small (b c : ℝ²) := if (cell b c).card ≤ 2 then cell b c else ∅
  let pool (b : ℝ²) := B.biUnion (small b)
  have size (b) : (pool b).card ≤ B.card * 2 := calc
    _ ≤ ∑ c ∈ B, (small b c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ B, 2 := sum_le_sum fun c _ => by dsimp [small]; split <;> simp_all only [card_empty, Nat.zero_le]
    _ = _ := by simp
  have member (p b : ℝ²) (hp : p ∈ W) (h : b ∈ f p ∨ b ∈ g p) : p ∈ pool b := by
    obtain ⟨M, hm, hb⟩ : ∃ M ∈ ({f p, g p} : Finset _), b ∈ M := by
      rcases h with h | h
      · exact ⟨f p, by simp, h⟩
      · exact ⟨g p, by simp, h⟩
    obtain ⟨hpm, ⟨a, ha, c, hc, hac, rfl⟩, hcap⟩ := cert p hp M hm
    have usePoint (z : ℝ²) (hz : z ∈ B) (hzl : z ∈ line[ℝ, a, c]) (hne : b ≠ z) :
        p ∈ pool b := by
      have eqn := affineSpan_pair_eq_of_mem_of_mem_of_ne hb hzl hne
      apply mem_biUnion.mpr
      refine ⟨z, hz, ?_⟩
      simp [small, cell, eqn, hcap, hp, hpm]
    by_cases e : b = a
    · exact usePoint c hc (right_mem_affineSpan_pair _ _ _) (e ▸ hac)
    · exact usePoint a ha (left_mem_affineSpan_pair _ _ _) e
  let pairs (b : ℝ²) := ((pool b) ×ˢ (pool b)).image (fun z => line[ℝ, z.1, z.2])
  let bad := B.biUnion pairs
  have bound : bad.card ≤ 4 * B.card ^ 3 := calc
    _ ≤ ∑ b ∈ B, (pairs b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ B, (B.card * 2) * (B.card * 2) := sum_le_sum fun b _ => by
      apply card_image_le.trans
      rw [card_product]
      exact Nat.mul_le_mul (size b) (size b)
    _ = _ := by simp; ring
  let S := linesWithPointsFor 4 (W : Set ℝ²)
  let good := {L ∈ S | ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
      (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q}
  have cover : S ⊆ good ∪ (bad : Set _) := by
    intro L hL
    by_cases hg : L ∈ good
    · exact Or.inl hg
    right
    change ¬ (_ ∧ _) at hg
    have fail := (not_and.mp hg) hL
    push_neg at fail
    obtain ⟨p, hp, hpL, q, hq, hqL, hne, b, hb, hpb, hqb⟩ := fail
    obtain ⟨a, _, c, _, _, rfl⟩ := hL.1
    apply mem_biUnion.mpr
    refine ⟨b, hb, mem_image.mpr ⟨(p,q), mem_product.mpr ⟨member p b hp hpb, member q b hq ?_⟩, ?_⟩⟩
    · tauto
    · exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
  have fin : S.Finite := by
    apply Set.Finite.subset (((W ×ˢ W).image (fun z => line[ℝ, z.1, z.2])).finite_toSet)
    intro L hL
    obtain ⟨a, ha, c, hc, _, rfl⟩ := hL.1
    exact mem_image.mpr ⟨(a,c), mem_product.mpr ⟨ha,hc⟩, rfl⟩
  have gf : good.Finite := fin.subset fun _ h => h.1
  have n := (Set.ncard_le_ncard cover (gf.union bad.finite_toSet)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at n
  have count : (S.ncard : ℝ) ≤ good.ncard + (4 : ℝ) * B.card ^ 3 := by
    exact_mod_cast n.trans (Nat.add_le_add_left bound _)
  have hc : (B.card : ℝ) ^ 2 ≤ K * (W.card : ℝ) := by exact_mod_cast hB
  have hn : (K : ℝ) * (D : ℝ) ^ 2 ≤ W.card := by exact_mod_cast hN
  have hd := (div_lt_iff₀ he).mp hD
  have sq : ((D : ℝ) * B.card) ^ 2 ≤ (W.card : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (D : ℝ)),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]
  have db : (D : ℝ) * B.card ≤ W.card := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card) h]
  calc
    _ ≤ _ := count
    _ ≤ _ := by
      have a := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg B.card : (0:ℝ) ≤ B.card)
      have b := mul_le_mul_of_nonneg_right hd.le (mul_nonneg (Nat.cast_nonneg W.card) (Nat.cast_nonneg B.card) : (0:ℝ) ≤ _)
      have c := mul_le_mul_of_nonneg_left db (mul_nonneg he.le (Nat.cast_nonneg W.card))
      change (good.ncard : ℝ) + _ ≤ good.ncard + _
      linarith only [show (4 : ℝ) * B.card ^ 3 ≤ ε * W.card ^ 2 by nlinarith only [a,b,c]]
