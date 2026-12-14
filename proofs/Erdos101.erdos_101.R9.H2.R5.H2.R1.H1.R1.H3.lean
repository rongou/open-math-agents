import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H3 := by
  intro δ hδ
  set K : ℕ := ⌈4 / δ⌉₊ + 4 with hK
  have hK4 : 4 ≤ K := by omega
  have hKpos : (0:ℝ) < K := by positivity
  have hKδ : 4 / δ ≤ (K:ℝ) := by
    have h1 := Nat.le_ceil (4/δ)
    have h2 : ((⌈4 / δ⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈4/δ⌉₊ ≤ K)
    linarith
  refine ⟨δ / (2 * (K:ℝ)^4), by positivity, K, ?_⟩
  intro α β V W x I hN hinj hfour hlin hdense
  classical
  set n := V.card with hn
  have hnK : (K:ℝ) ≤ n := by exact_mod_cast hN
  have hnpos : 0 < n := by omega
  set rk : α → ℕ := fun v => (V.filter (fun u => x u < x v)).card with hrk
  have rk_mono : ∀ u v, x u ≤ x v → rk u ≤ rk v := by
    intro u v h
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, lt_of_lt_of_le ha.2 h⟩
  have rk_lt : ∀ v ∈ V, rk v < n := by
    intro v hv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨v, hv, by simp⟩
  have rk_inj : ∀ u ∈ V, ∀ v ∈ V, rk u = rk v → u = v := by
    intro u hu v hv h
    by_contra hne
    have hx : x u ≠ x v := fun h' => hne (hinj hu hv h')
    have key : ∀ a ∈ V, ∀ b ∈ V, x a < x b → rk a < rk b := by
      intro a ha b hb hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, by simp [ha, hab], by simp⟩
      · intro c hc
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, hc.2.trans hab⟩
    rcases lt_or_gt_of_ne hx with h' | h'
    · have := key u hu v hv h'; omega
    · have := key v hv u hu h'; omega
  set s : ℕ := n / K + 1 with hs
  have hspos : 0 < s := Nat.succ_pos _
  set L : α → ℕ := fun v => rk v / s with hL
  have L_mono : ∀ u v, x u ≤ x v → L u ≤ L v :=
    fun u v h => Nat.div_le_div_right (rk_mono u v h)
  have L_lt : ∀ v ∈ V, L v < K := by
    intro v hv
    have h1 := rk_lt v hv
    have h2 : n < K * s := by
      have := Nat.lt_div_mul_add (a := n) (show 0 < K by omega)
      calc n < n / K * K + K := this
        _ = K * s := by rw [hs]; ring
    exact (Nat.div_lt_iff_lt_mul hspos).2 (lt_trans h1 h2)
  have sep : ∀ ℓ : ℕ, ∃ c : ℝ, (∀ v ∈ V, L v < ℓ → x v < c) ∧
      (∀ v ∈ V, ℓ ≤ L v → c < x v) := by
    intro ℓ
    set A := (V.filter (fun v => L v < ℓ)).image x with hA
    set B := (V.filter (fun v => ℓ ≤ L v)).image x with hB
    have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := by
      intro a ha b hb
      simp only [A, B, Finset.mem_image, Finset.mem_filter] at ha hb
      obtain ⟨u, ⟨hu, hlu⟩, rfl⟩ := ha
      obtain ⟨v, ⟨hv, hlv⟩, rfl⟩ := hb
      by_contra h
      push Not at h
      have := L_mono v u h
      omega
    have : ∃ c : ℝ, (∀ a ∈ A, a < c) ∧ (∀ b ∈ B, c < b) := by
      by_cases hA : A.Nonempty
      · by_cases hB : B.Nonempty
        · refine ⟨(A.max' hA + B.min' hB)/2, ?_, ?_⟩
          · intro a ha
            have h1 := A.le_max' a ha
            have h2 := hAB _ (A.max'_mem hA) _ (B.min'_mem hB)
            linarith
          · intro b hb
            have h1 := B.min'_le b hb
            have h2 := hAB _ (A.max'_mem hA) _ (B.min'_mem hB)
            linarith
        · refine ⟨A.max' hA + 1, ?_, ?_⟩
          · intro a ha; have := A.le_max' a ha; linarith
          · intro b hb; exact absurd ⟨b, hb⟩ hB
      · by_cases hB : B.Nonempty
        · refine ⟨B.min' hB - 1, ?_, ?_⟩
          · intro a ha; exact absurd ⟨a, ha⟩ hA
          · intro b hb; have := B.min'_le b hb; linarith
        · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ hA, fun b hb => absurd ⟨b, hb⟩ hB⟩
    obtain ⟨c, hc1, hc2⟩ := this
    exact ⟨c, fun v hv h => hc1 _ (Finset.mem_image_of_mem _ (by simp [hv, h])),
      fun v hv h => hc2 _ (Finset.mem_image_of_mem _ (by simp [hv, h]))⟩
  choose cut hcut1 hcut2 using sep
  set P : β → Finset α := fun w => V.filter (I w) with hP
  set good := W.filter (fun w => 4 ≤ ((P w).image L).card) with hgood
  set bad := W.filter (fun w => ¬ 4 ≤ ((P w).image L).card) with hbad'
  have hsplit : good.card + bad.card = W.card := Finset.card_filter_add_card_filter_not _
  set pairs := (V ×ˢ V).filter (fun p : α × α => p.1 ≠ p.2 ∧ L p.1 = L p.2) with hpairsdef
  have hbad : bad.card ≤ pairs.card := by
    have hex : ∀ w ∈ bad, ∃ p ∈ pairs, p.1 ∈ P w ∧ p.2 ∈ P w := by
      intro w hw
      simp only [bad, Finset.mem_filter] at hw
      have hni : ¬ Set.InjOn L (P w : Set α) := by
        intro hi
        rw [Finset.card_image_of_injOn hi] at hw
        exact hw.2 (hfour w hw.1)
      simp only [Set.InjOn, not_forall] at hni
      obtain ⟨u, hu, v, hv, huv, hne⟩ := hni
      have hu' : u ∈ P w := hu
      have hv' : v ∈ P w := hv
      refine ⟨(u, v), ?_, hu', hv'⟩
      simp only [P, Finset.mem_filter] at hu' hv'
      simp [pairs, hu'.1, hv'.1, hne, huv]
    obtain ⟨v0, _⟩ := Finset.card_pos.1 hnpos
    haveI : Nonempty α := ⟨v0⟩
    choose! g hg hgP using hex
    apply Finset.card_le_card_of_injOn g (fun w hw => hg w hw)
    intro a ha b hb hab
    by_contra hne
    have hga := hg a ha
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hga
    have ha' : a ∈ W := (Finset.mem_filter.1 ha).1
    have hb' : b ∈ W := (Finset.mem_filter.1 hb).1
    have h1 := (hgP a ha).1
    have h2 := (hgP a ha).2
    have h3 := (hgP b hb).1
    have h4 := (hgP b hb).2
    rw [← hab] at h3 h4
    simp only [P, Finset.mem_filter] at h1 h2 h3 h4
    exact hlin _ hga.1.1 _ hga.1.2 hga.2.1 a ha' b hb' hne ⟨h1.2, h2.2, h3.2, h4.2⟩
  have hpairs : pairs.card ≤ s * n := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := V)
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro u hu
      refine le_trans (Finset.card_le_card_of_injOn (fun p => rk p.2)
        (t := Finset.Ico (L u * s) (L u * s + s)) ?_ ?_) (by simp)
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.coe_filter,
          Set.mem_setOf_eq] at hp
        obtain ⟨⟨⟨_, _⟩, _, hl⟩, rfl⟩ := hp
        simp only [Finset.coe_Ico, Set.mem_Ico]
        rw [hl]
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hspos⟩
      · intro p hp q hq hpq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.coe_filter,
          Set.mem_setOf_eq] at hp hq
        have := rk_inj _ hp.1.1.2 _ hq.1.1.2 hpq
        exact Prod.ext (hp.2.trans hq.2.symm) this
  have hpairsR : (pairs.card : ℝ) ≤ δ / 2 * (n:ℝ)^2 := by
    have h1 : (pairs.card : ℝ) ≤ (s:ℝ) * n := by exact_mod_cast hpairs
    have h2 : (s:ℝ) ≤ n / K + 1 := by
      rw [hs]; push_cast
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := K)
      linarith
    have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
    have h3 : (s:ℝ) * n ≤ (n / K + 1) * n := by nlinarith
    have h4 : (n:ℝ) / K ≤ δ / 4 * n := by
      rw [div_le_iff₀ hKpos]
      have : 4 ≤ δ * K := by rwa [div_le_iff₀ hδ, mul_comm] at hKδ
      nlinarith
    have h5 : (1:ℝ) ≤ δ / 4 * n := by
      have : 4 ≤ δ * K := by rwa [div_le_iff₀ hδ, mul_comm] at hKδ
      nlinarith
    nlinarith
  have hgoodR : δ / 2 * (n:ℝ)^2 ≤ good.card := by
    have h1 : (good.card : ℝ) + bad.card = W.card := by exact_mod_cast hsplit
    have h2 : (bad.card : ℝ) ≤ pairs.card := by exact_mod_cast hbad
    linarith
  have hsub : ∀ w ∈ good, ∃ T ⊆ (P w).image L, T.card = 4 := fun w hw =>
    Finset.exists_subset_card_eq (Finset.mem_filter.1 hw).2
  choose! F hF1 hF2 using hsub
  set Tset := Finset.powersetCard 4 (Finset.range K) with hTset
  have hmaps : ∀ w ∈ good, F w ∈ Tset := by
    intro w hw
    rw [Finset.mem_powersetCard]
    refine ⟨fun j hj => ?_, hF2 w hw⟩
    have := hF1 w hw hj
    simp only [Finset.mem_image, P, Finset.mem_filter] at this
    obtain ⟨v, ⟨hv, _⟩, rfl⟩ := this
    exact Finset.mem_range.2 (L_lt v hv)
  have hTne : Tset.Nonempty := Finset.powersetCard_nonempty.2 (by simpa using hK4)
  have hTcard : (Tset.card : ℝ) ≤ (K:ℝ)^4 := by
    rw [Finset.card_powersetCard, Finset.card_range]
    exact_mod_cast Nat.choose_le_pow K 4
  obtain ⟨T, hT, hTfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := δ / (2 * (K:ℝ)^4) * (n:ℝ)^2) (by
      rw [nsmul_eq_mul]
      have hK4pos : (0:ℝ) < (K:ℝ)^4 := by positivity
      calc (Tset.card : ℝ) * (δ / (2 * (K:ℝ)^4) * (n:ℝ)^2)
          ≤ (K:ℝ)^4 * (δ / (2 * (K:ℝ)^4) * (n:ℝ)^2) := by
            apply mul_le_mul_of_nonneg_right hTcard; positivity
        _ = δ / 2 * (n:ℝ)^2 := by field_simp
        _ ≤ good.card := hgoodR)
  set S := good.filter (fun w => F w = T) with hSdef
  have hT4 : T.card = 4 := (Finset.mem_powersetCard.1 hT).2
  set e := T.orderEmbOfFin hT4 with he
  set j : Fin 5 → ℕ := fun i => if h : i.val < 4 then e ⟨i.val, h⟩ else e 3 + 1 with hj
  have hjc : ∀ i : Fin 4, j i.castSucc = e i := by
    intro i; simp [j, i.isLt]
  have hjs : ∀ i : Fin 4, e i < j i.succ := by
    intro i
    fin_cases i <;> simp [j] <;> (apply e.strictMono; decide)
  have hpt : ∀ w ∈ S, ∀ i : Fin 4, ∃ v ∈ V, I w v ∧ L v = e i := by
    intro w hw i
    have hw' := Finset.mem_filter.1 hw
    have hmem : e i ∈ F w := by rw [hw'.2]; exact Finset.orderEmbOfFin_mem T hT4 i
    have := hF1 w hw'.1 hmem
    simp only [Finset.mem_image, P, Finset.mem_filter] at this
    obtain ⟨v, ⟨hv, hI⟩, hl⟩ := this
    exact ⟨v, hv, hI, hl⟩
  have hbetween : ∀ w ∈ S, ∀ i : Fin 4, ∃ v ∈ V, I w v ∧
      cut (j i.castSucc) < x v ∧ x v < cut (j i.succ) := by
    intro w hw i
    obtain ⟨v, hv, hI, hl⟩ := hpt w hw i
    refine ⟨v, hv, hI, ?_, ?_⟩
    · apply hcut2 _ v hv; rw [hjc, hl]
    · apply hcut1 _ v hv; rw [hl]; exact hjs i
  have hSpos : (0:ℝ) < S.card := by
    have : (0:ℝ) < δ / (2 * (K:ℝ)^4) * (n:ℝ)^2 := by
      have : (0:ℝ) < n := by exact_mod_cast hnpos
      positivity
    exact lt_of_lt_of_le this hTfib
  obtain ⟨w0, hw0⟩ : S.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hSpos
  refine ⟨S, fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1,
    fun i => cut (j i), ?_, hTfib, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨v, _, _, h1, h2⟩ := hbetween w0 hw0 i
    exact h1.trans h2
  · intro w hw i
    exact hbetween w hw i
