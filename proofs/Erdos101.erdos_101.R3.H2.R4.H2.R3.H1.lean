import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3.H1 := by
  classical
  intro α β ι _ _ _ W A E f g hcap hedge
  let clean (S : Finset α) := S.filter fun p =>
    ∀ q ∈ S, f q = f p ∨ g q = g p → q = p
  let survives := fun i S => E i ⊆ clean S
  let score := fun S => (A.filter (fun i => survives i S)).card
  obtain ⟨S, hS, hmax⟩ := W.powerset.exists_max_image score
    ⟨W, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  refine ⟨clean S, (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hS), ?_, ?_, ?_⟩
  · intro x hx y hy he
    exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 (Or.inl he)
  · intro x hx y hy he
    exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 (Or.inr he)
  let m := 2 ^ (W.card - 12)
  have lower (i) (hi : i ∈ A) : m ≤ (W.powerset.bipartiteAbove survives i).card := by
    obtain ⟨hW, hfour, hf, hg⟩ := hedge i hi
    let fiber (k : α → β) (p : α) := W.filter fun q => k q = k p
    let block := fun p => fiber f p ∪ fiber g p
    let B := (E i).biUnion block
    have bound : B.card ≤ 12 := by
      apply le_trans (Finset.card_biUnion_le_card_mul (E i) block 3 ?_)
      · rw [hfour]
      · intro p hp
        obtain ⟨ha, hb⟩ := hcap p (hW hp)
        have hc := Finset.card_union_add_card_inter (fiber f p) (fiber g p)
        have hd : 0 < ((fiber f p) ∩ (fiber g p)).card :=
          Finset.card_pos.mpr ⟨p, by simp [fiber, hW hp]⟩
        change (fiber f p).card ≤ 2 at ha
        change (fiber g p).card ≤ 2 at hb
        dsimp [block]
        omega
    have hEB : E i ⊆ B := by
      intro p hp
      exact Finset.mem_biUnion.mpr ⟨p, hp, by simp [block, fiber, hW hp]⟩
    have hfree : W.card - 12 ≤ (W \ B).card := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := W))
      rw [Finset.card_sdiff]
      omega
    apply le_trans (show m ≤ (W \ B).powerset.card by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hfree)
    apply Finset.card_le_card_of_injOn (fun T => T ∪ E i)
    · intro T hT
      have ht := Finset.mem_powerset.mp hT
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.union_subset (ht.trans Finset.sdiff_subset) hW), ?_⟩
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
      intro q hq he
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨hqW, hqB⟩ := Finset.mem_sdiff.mp (ht hq)
        exact (hqB (Finset.mem_biUnion.mpr ⟨p, hp, by simpa [block, fiber, hqW] using he⟩)).elim
      · exact he.elim (hf hq hp) (hg hq hp)
    · intro T hT U hU he
      have recover (V : Finset α) (hv : V ∈ (W \ B).powerset) : (V ∪ E i) \ E i = V := by
        ext x
        have avoid (hx : x ∈ V) : x ∉ E i :=
          fun hxE => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hv hx)).2 (hEB hxE)
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      exact (recover T hT).symm.trans ((congrArg (· \ E i) he).trans (recover U hU))
  have hc := Finset.card_mul_le_card_mul survives lower hmax
  rw [Finset.card_powerset] at hc
  have hp : 2 ^ W.card ≤ 4096 * m := by
    calc
      _ ≤ 2 ^ (12 + (W.card - 12)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have hm : 0 < m := Nat.pow_pos (by decide)
  change A.card ≤ 4096 * score S
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ ≤ _ := hc
    _ ≤ (4096 * m) * score S := Nat.mul_le_mul_right _ hp
    _ = _ := by ac_rfl
