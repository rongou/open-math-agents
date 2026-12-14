import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2.H2 := by
  classical
  intro M T w s hw hs
  dsimp only
  let m := insert 0 (insert (M * T) s)
  let g := (m ×ˢ m).filter fun ab =>
    ab.1 < ab.2 ∧ ∀ c ∈ m, ab.1 < c → ab.2 ≤ c
  let F := fun ab : ℕ × ℕ => Ioc ((ab.1 + w) / M) (ab.2 / M)
  have hM : 0 < M := by omega
  have fiber (a b t : ℕ) : t ∈ F (a,b) ↔ a + w < M*t ∧ M*t ≤ b := by
    simp only [F, mem_Ioc, Nat.div_lt_iff_lt_mul hM, Nat.le_div_iff_mul_le hM,
      Nat.mul_comm t M]
  have gap (a b : ℕ) : (a,b) ∈ g ↔
      (a ∈ m ∧ b ∈ m) ∧ a < b ∧ ∀ c ∈ m, a < c → b ≤ c := by
    simp [g]
  have bound (b : ℕ) (hb : b ∈ m) : b ≤ M*T := by
    rcases mem_insert.mp hb with rfl | hb
    · omega
    rcases mem_insert.mp hb with rfl | hb
    · rfl
    exact (mem_Icc.mp (hs hb)).2
  have partition : ((Icc 1 T).filter fun t =>
      ∀ u ∈ Ico (M*t-w) (M*t), u ∉ s) = g.biUnion F := by
    ext t
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨ht, clean⟩
      obtain ⟨ht₀, htT⟩ := mem_Icc.mp ht
      have hlow : M ≤ M*t := by simpa using Nat.mul_le_mul_left M ht₀
      have htop := Nat.mul_le_mul_left M htT
      let L := m.filter fun c => c < M*t
      let R := m.filter fun c => M*t ≤ c
      have hL : L.Nonempty := ⟨0, mem_filter.mpr ⟨by simp [m], by omega⟩⟩
      have hR : R.Nonempty := ⟨M*T, mem_filter.mpr ⟨by simp [m], htop⟩⟩
      let a := L.max' hL
      let b := R.min' hR
      obtain ⟨ham, halt⟩ := mem_filter.mp (show a ∈ L from max'_mem _ _)
      obtain ⟨hbm, hble⟩ := mem_filter.mp (show b ∈ R from min'_mem _ _)
      refine ⟨(a,b), (gap a b).2 ⟨⟨ham,hbm⟩, by omega, ?_⟩,
        (fiber a b t).2 ⟨?_, hble⟩⟩
      · intro c hc hac
        by_cases h : c < M*t
        · have hh : c ≤ a := le_max' L c (mem_filter.mpr ⟨hc,h⟩)
          omega
        exact min'_le R c (mem_filter.mpr ⟨hc, by omega⟩)
      · by_contra! h
        have has : a ∈ s := by
          rcases mem_insert.mp ham with ha | ha
          · omega
          rcases mem_insert.mp ha with ha | ha
          · omega
          exact ha
        exact clean a (mem_Ico.mpr ⟨by omega, halt⟩) has
    · rintro ⟨⟨a,b⟩, hg, hf⟩
      obtain ⟨⟨_,hb⟩, _, hn⟩ := (gap a b).1 hg
      obtain ⟨ha, htb⟩ := (fiber a b t).1 hf
      refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra! h
        have : t = 0 := by omega
        simp [this] at ha
      · exact (Nat.le_of_mul_le_mul_left (htb.trans (bound b hb)) hM)
      · intro u hu hus
        obtain ⟨hu₁, hu₂⟩ := mem_Ico.mp hu
        have := hn u (by simp [m, hus]) (by omega)
        omega
  rw [partition, card_biUnion]
  · apply sum_congr rfl
    intro ab _
    simp [F]
  · rintro ⟨a,b⟩ hg ⟨c,d⟩ hk hne
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨ha,hb⟩ := (fiber a b t).1 ht
    obtain ⟨hc,hd⟩ := (fiber c d t).1 ht'
    obtain ⟨⟨ham,hbm⟩, hab, hn⟩ := (gap a b).1 hg
    obtain ⟨⟨hcm,hdm⟩, hcd, hn'⟩ := (gap c d).1 hk
    rcases lt_trichotomy a c with h | rfl | h
    · have := hn c hcm h
      omega
    · have := hn d hdm hcd
      have := hn' b hbm hab
      exact hne (by congr 1 <;> omega)
    · have := hn' a ham h
      omega
