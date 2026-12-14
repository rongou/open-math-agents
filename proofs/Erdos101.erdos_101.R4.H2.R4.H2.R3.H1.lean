import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3

/-! A fixed sample of anchors has finitely many neighborhood patterns. -/
open EuclideanGeometry Finset
open scoped Classical

private lemma triangle {V S : Finset ℝ²} (h : NonCollinearFor 5 (V : Set ℝ²))
    (hSV : S ⊆ V) (hs : 5 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ r ∈ S, ¬ Collinear ℝ ({u,v,r} : Set ℝ²) := by
  classical
  obtain ⟨P, hP, hc⟩ := exists_subset_card_eq hs
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < P.card by omega)
  by_contra! hall
  apply h (P : Set ℝ²) (coe_subset.mpr (hP.trans hSV)) P.finite_toSet (by simpa using hc)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v - u, fun r hr => ?_⟩
  have col := hall u (hP hu) v (hP hv) r (hP hr)
  have hl : r ∈ line[ℝ, u, v] := col.mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) huv
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3.H1 := by
  classical
  intro d hd
  obtain ⟨m, hm⟩ := exists_nat_gt (5 / d)
  have hm5 := (div_lt_iff₀ hd).mp hm
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity : 0 < 5 / d) hm
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / d)
  let b : ℝ := 1 / ((2 : ℝ)^m * m)
  refine ⟨b, by dsimp [b]; positivity, N, ?_⟩
  intro V B Y R hn h5 hBV hYV hB hdeg
  have hmn := (div_lt_iff₀ hd).mp hN
  have hn' : (N : ℝ) ≤ V.card := by exact_mod_cast hn
  have hmB : m ≤ B.card := by
    exact_mod_cast (show (m : ℝ) ≤ B.card by nlinarith [mul_le_mul_of_nonneg_right hn' hd.le])
  obtain ⟨A, hAB, hA⟩ := exists_subset_card_eq hmB
  let f := fun y : ℝ² => A.filter (fun p => R p y)
  let G := Y.filter (fun y => 5 ≤ (f y).card)
  have swap : ∑ p ∈ A, (Y.filter (R p)).card = ∑ y ∈ Y, (f y).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have lower : (m : ℝ) * (d * V.card) ≤ ↑(∑ y ∈ Y, (f y).card) := by
    rw [← swap, Nat.cast_sum]
    calc
      _ = ∑ _p ∈ A, d * V.card := by simp [hA]
      _ ≤ _ := sum_le_sum fun p hp => hdeg p (hAB hp)
  have upper : ∑ y ∈ Y, (f y).card ≤ 4 * Y.card + G.card * m := by
    calc
      _ ≤ ∑ y ∈ Y, (4 + if 5 ≤ (f y).card then m else 0) := by
        apply sum_le_sum
        intro y hy
        have hh : (f y).card ≤ m := hA ▸ card_le_card (filter_subset ..)
        split <;> omega
      _ = _ := by simp [sum_add_distrib, ← sum_filter, G, mul_comm]
  have upper' : (↑(∑ y ∈ Y, (f y).card) : ℝ) ≤ 4 * Y.card + G.card * m := by exact_mod_cast upper
  have hy : (Y.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hYV
  have hg : (V.card : ℝ) ≤ G.card * m := by
    nlinarith [mul_le_mul_of_nonneg_right hm5.le (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)]
  have hbnd : A.powerset.card • (b * (V.card : ℝ)) ≤ ∑ _y ∈ G, (1 : ℝ) := by
    simp [nsmul_eq_mul, hA, b]
    field_simp <;> nlinarith
  obtain ⟨S, hS, hW⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := f) (fun y (_ : y ∈ G) => mem_powerset.mpr (filter_subset ..))
    (show A.powerset.Nonempty from ⟨A, mem_powerset.mpr (Subset.rfl)⟩) hbnd
  let W := G.filter (fun y => f y = S)
  have hw : b * (V.card : ℝ) ≤ W.card := by simpa [W] using hW
  have hn0 : 0 < (V.card : ℝ) := lt_of_lt_of_le (lt_trans (by positivity) hN) hn'
  have hw0 : 0 < W.card := by
    exact_mod_cast (lt_of_lt_of_le (mul_pos (show 0 < b by dsimp [b]; positivity) hn0) hw)
  obtain ⟨y, hyw⟩ := card_pos.mp hw0
  obtain ⟨hyg, he⟩ := mem_filter.mp hyw
  have hlarge : 5 ≤ S.card := he ▸ (mem_filter.mp hyg).2
  have hSB := (mem_powerset.mp hS).trans hAB
  obtain ⟨u, hu, v, hv, r, hr, ht⟩ := triangle h5 (hSB.trans hBV) hlarge
  refine ⟨u, hSB hu, v, hSB hv, r, hSB hr, ht, W,
    (filter_subset ..).trans (filter_subset ..), hw, ?_⟩
  intro w h
  have eqn : f w = S := (mem_filter.mp h).2
  rw [← eqn] at hu hv hr
  exact ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, (mem_filter.mp hr).2⟩
