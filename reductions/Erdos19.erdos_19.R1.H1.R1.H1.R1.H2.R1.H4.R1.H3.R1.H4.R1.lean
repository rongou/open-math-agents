import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

/-!
Reduction for `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4`:
Proves that for every linear space `L` in `H4` with `9 ≤ |L_{≥3}| ≤ 13`, `L_{≥3}` admits a proper
`Fin 8`-coloring whose color classes each contain at most `2` blocks (via `SimpleGraph.tutte`,
`K_8`-freeness, and Tutte-Berge violator elimination), and reduces `H4` to:
- `H1`: `|L_{≥3}| ≤ 8`
- `H2`: `9 ≤ |L_{≥3}| ≤ 13` together with a proper `Fin 8`-coloring of `L_{≥3}` of class size `≤ 2`.
-/

namespace E19H3R1H4Red

open Finset
private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private abbrev L3 (L : Space) : Space := L.filter fun b => 3 ≤ b.card

open scoped Classical

private structure Frame (L : Space) : Prop where
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hmax5 : ∀ b ∈ L, b.card ≤ 5
  hhas4 : ∃ b ∈ L, 4 ≤ b.card
  hn5 : (L.filter fun b => b.card = 5).card ≤ 2
  hcard36 : 36 ≤ L.card
  hL3_lo : 6 ≤ (L3 L).card
  hL3_hi : (L3 L).card ≤ 13
  hfull : ((L3 L).biUnion id).card = 12
  hnot5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

private lemma sum_choose2_L_le_66 {L : Space} (hL : Frame L) :
    ∑ b ∈ L, b.card.choose 2 ≤ 66 := by
  let S := L.sigma (fun b => b.powersetCard 2)
  have hS_card : S.card = ∑ b ∈ L, b.card.choose 2 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun b _ => Finset.card_powersetCard 2 b
  have hinj : Set.InjOn (fun x : Σ b : Block, Block => x.2) (S : Set (Σ b : Block, Block)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have hx2 : x.2 ⊆ x.1 ∧ x.2.card = 2 := Finset.mem_powersetCard.mp hx.2
    have hy2 : y.2 ⊆ y.1 ∧ y.2.card = 2 := Finset.mem_powersetCard.mp hy.2
    have hfst : x.1 = y.1 := by
      by_contra hne
      have hxy : x.2 ⊆ y.1 := by have heq' : x.2 = y.2 := heq; rw [heq']; exact hy2.1
      have hsub : x.2 ⊆ x.1 ∩ y.1 := Finset.subset_inter hx2.1 hxy
      have h2 := Finset.card_le_card hsub
      have h1 := hL.hlin x.1 hx.1 y.1 hy.1 hne
      omega
    cases x; cases y; simp only at hfst heq; subst hfst; subst heq; rfl
  have himg : S.image (fun x => x.2) ⊆ (Finset.univ : Finset (Fin 12)).powersetCard 2 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_sigma] at hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hx.2).2⟩
  have h66 : ((Finset.univ : Finset (Fin 12)).powersetCard 2).card = 66 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  rw [← hS_card, ← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card himg).trans h66.le

private lemma sum_excess_L3_le_30 {L : Space} (hL : Frame L) :
    ∑ b ∈ L3 L, (b.card.choose 2 - 1) ≤ 30 := by
  let L2 := L.filter fun b => b.card = 2
  have hdisj : Disjoint L2 (L3 L) := by
    rw [Finset.disjoint_left]; intro b hb2 hb3
    have := (Finset.mem_filter.mp hb2).2
    have := (Finset.mem_filter.mp hb3).2
    omega
  have hunion : L2 ∪ L3 L = L := by
    ext b; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · intro hb
      have := hL.hsize b hb
      by_cases h2 : b.card = 2
      · exact Or.inl ⟨hb, h2⟩
      · exact Or.inr ⟨hb, by omega⟩
  have hcard_split : L2.card + (L3 L).card = L.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_split : ∑ b ∈ L2, b.card.choose 2 + ∑ b ∈ L3 L, b.card.choose 2 =
      ∑ b ∈ L, b.card.choose 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hL2_sum : ∑ b ∈ L2, b.card.choose 2 = L2.card := by
    calc ∑ b ∈ L2, b.card.choose 2 = ∑ _b ∈ L2, 1 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [(Finset.mem_filter.mp hb).2]; decide
      _ = L2.card := by simp
  have hL3_sum : ∑ b ∈ L3 L, (b.card.choose 2 - 1) + (L3 L).card = ∑ b ∈ L3 L, b.card.choose 2 := by
    calc ∑ b ∈ L3 L, (b.card.choose 2 - 1) + (L3 L).card
        = ∑ b ∈ L3 L, (b.card.choose 2 - 1) + ∑ _b ∈ L3 L, 1 := by simp
      _ = ∑ b ∈ L3 L, ((b.card.choose 2 - 1) + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ b ∈ L3 L, b.card.choose 2 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
          have hch : 1 ≤ b.card.choose 2 := by
            calc 1 ≤ 3 := by omega
              _ = Nat.choose 3 2 := by decide
              _ ≤ b.card.choose 2 := Nat.choose_le_choose 2 hb3
          omega
  have h66 := sum_choose2_L_le_66 hL
  have h36 := hL.hcard36
  omega

private lemma sum_excess_bound {L : Space} (hL : Frame L) (H : Space) (hH : H ⊆ L3 L) :
    2 * H.card + 3 * (H.filter fun b => b.card = 4).card +
      7 * (H.filter fun b => b.card = 5).card ≤ 30 := by
  have hsub_sum : ∑ b ∈ H, (b.card.choose 2 - 1) ≤ ∑ b ∈ L3 L, (b.card.choose 2 - 1) :=
    Finset.sum_le_sum_of_subset hH
  have hle30 : ∑ b ∈ H, (b.card.choose 2 - 1) ≤ 30 := hsub_sum.trans (sum_excess_L3_le_30 hL)
  have hterm : ∀ b ∈ H,
      2 + (if b.card = 4 then 3 else 0) + (if b.card = 5 then 7 else 0) =
        b.card.choose 2 - 1 := by
    intro b hb
    have hbL3 := hH hb
    have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hbL3).2
    have hb5 : b.card ≤ 5 := hL.hmax5 b (Finset.mem_filter.mp hbL3).1
    interval_cases hbc : b.card <;> decide
  have hsum_eq : ∑ b ∈ H, (2 + (if b.card = 4 then 3 else 0) + (if b.card = 5 then 7 else 0)) =
      2 * H.card + 3 * (H.filter fun b => b.card = 4).card +
        7 * (H.filter fun b => b.card = 5).card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, smul_eq_mul, Finset.sum_ite, mul_zero, add_zero]
    rw [mul_comm H.card 2, mul_comm _ 3, mul_comm _ 7]
  rw [← hsum_eq, Finset.sum_congr rfl hterm]
  exact hle30

private lemma card_ge4_le {L : Space} (hL : Frame L) (H : Space) (hH : H ⊆ L3 L) :
    3 * (H.filter fun b => 4 ≤ b.card).card ≤ 30 - 2 * H.card := by
  have hsum := sum_excess_bound hL H hH
  have hsub : H.filter (fun b => 4 ≤ b.card) ⊆
      (H.filter fun b => b.card = 4) ∪ (H.filter fun b => b.card = 5) := by
    intro b hb
    obtain ⟨hbH, hb4⟩ := Finset.mem_filter.mp hb
    have hb5 : b.card ≤ 5 := hL.hmax5 b (Finset.mem_filter.mp (hH hbH)).1
    have h45 : b.card = 4 ∨ b.card = 5 := by omega
    rcases h45 with h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbH, h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbH, h5⟩)
  have hsplit := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma erase_pairwiseDisjoint {L : Space} (hL : Frame L) (H : Space) (hH : H ⊆ L3 L)
    (v : Fin 12) :
    Set.PairwiseDisjoint (H.filter fun b => v ∈ b : Set Block) (fun b => b.erase v) := by
  intro a ha b hb hab
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hax := Finset.mem_erase.mp hxa
  have hbx := Finset.mem_erase.mp hxb
  have haL := (Finset.mem_filter.mp (hH (Finset.mem_filter.mp ha).1)).1
  have hbL := (Finset.mem_filter.mp (hH (Finset.mem_filter.mp hb).1)).1
  have hva := (Finset.mem_filter.mp ha).2
  have hvb := (Finset.mem_filter.mp hb).2
  have hsub : ({v, x} : Block) ⊆ a ∩ b := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
    · exact Finset.mem_inter.mpr ⟨hax.2, hbx.2⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hax.1.symm] at this
    exact this
  have h1 := hL.hlin a haL b hbL hab
  omega

private lemma vdeg_le_5 {L : Space} (hL : Frame L) (H : Space) (hH : H ⊆ L3 L) (v : Fin 12) :
    (H.filter fun b => v ∈ b).card ≤ 5 := by
  set Hv := H.filter fun b => v ∈ b
  have hdisj := erase_pairwiseDisjoint hL H hH v
  have hsub : Hv.biUnion (fun b => b.erase v) ⊆ Finset.univ.erase v := by
    intro x hx
    obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxb).1, Finset.mem_univ _⟩
  have hcard_sum : ∑ b ∈ Hv, (b.erase v).card ≤ 11 := by
    rw [← Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have h2 : ∑ b ∈ Hv, 2 ≤ ∑ b ∈ Hv, (b.erase v).card := by
    refine Finset.sum_le_sum ?_
    intro b hb
    have hbH := (Finset.mem_filter.mp hb).1
    have hvb := (Finset.mem_filter.mp hb).2
    have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (hH hbH)).2
    rw [Finset.card_erase_of_mem hvb]
    omega
  have hmul : 2 * Hv.card ≤ 11 := by
    have := h2.trans hcard_sum
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  omega

private lemma card_ge_hits_erase_v {L : Space} (hL : Frame L) (H : Space) (hH : H ⊆ L3 L)
    (v : Fin 12) {K : Space} (hK : K ⊆ H.filter fun b => v ∈ b)
    {B : Block} (hvB : v ∉ B) (hmeet : ∀ a ∈ K, (B ∩ a).Nonempty) :
    K.card ≤ B.card := by
  choose f hf using fun a (ha : a ∈ K) => hmeet a ha
  have hinj : Set.InjOn (fun a => if ha : a ∈ K then f a ha else v) (K : Set Block) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dif_pos] at heq
    by_contra hne
    have hdisj := erase_pairwiseDisjoint hL H hH v (hK ha) (hK hb) hne
    have hfa : f a ha ∈ a.erase v := Finset.mem_erase.mpr
      ⟨fun h => hvB (h ▸ (Finset.mem_inter.mp (hf a ha)).1), (Finset.mem_inter.mp (hf a ha)).2⟩
    have hfb : f b hb ∈ b.erase v := Finset.mem_erase.mpr
      ⟨fun h => hvB (h ▸ (Finset.mem_inter.mp (hf b hb)).1), (Finset.mem_inter.mp (hf b hb)).2⟩
    exact Finset.disjoint_left.mp hdisj hfa (heq ▸ hfb)
  have himg : Finset.image (fun a => if ha : a ∈ K then f a ha else v) K ⊆ B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    simp only [ha, dif_pos]
    exact (Finset.mem_inter.mp (hf a ha)).1
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card himg

private lemma no_K8 {L : Space} (hL : Frame L) (K : Space) (hK : K ⊆ L3 L)
    (hKcard : K.card = 8) (hpw : ∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) : False := by
  have hge4 : (K.filter fun b => 4 ≤ b.card).card ≤ 4 := by
    have := card_ge4_le hL K hK
    omega
  have h3pos : 0 < (K.filter fun b => b.card = 3).card := by
    have hpart : K.card = (K.filter fun b => b.card = 3).card +
        (K.filter fun b => 4 ≤ b.card).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hb
          have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (hK hb)).2
          by_cases h4 : 4 ≤ b.card
          · exact Or.inr ⟨hb, h4⟩
          · exact Or.inl ⟨hb, by omega⟩
        · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · rw [Finset.disjoint_left]; intro b hb1 hb2
        have := (Finset.mem_filter.mp hb1).2
        have := (Finset.mem_filter.mp hb2).2
        omega
    omega
  obtain ⟨b0, hb0_mem⟩ := Finset.card_pos.mp h3pos
  obtain ⟨hb0K, hb03⟩ := Finset.mem_filter.mp hb0_mem
  have hsum7 : 7 ≤ ∑ v ∈ b0, ((K.erase b0).filter fun a => v ∈ a).card := by
    have hcov_b0 : K.erase b0 ⊆ b0.biUnion (fun v => (K.erase b0).filter fun a => v ∈ a) := by
      intro a ha
      obtain ⟨v, hv⟩ := hpw a (Finset.mem_erase.mp ha).2 b0 hb0K
      exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).2,
        Finset.mem_filter.mpr ⟨ha, (Finset.mem_inter.mp hv).1⟩⟩
    have h7 : 7 ≤ (b0.biUnion (fun v => (K.erase b0).filter fun a => v ∈ a)).card := by
      have := Finset.card_le_card hcov_b0
      rw [Finset.card_erase_of_mem hb0K, hKcard] at this
      exact this
    exact h7.trans Finset.card_biUnion_le
  have hex_v0 : ∃ v0 ∈ b0, 3 ≤ ((K.erase b0).filter fun a => v0 ∈ a).card := by
    by_contra hno; push Not at hno
    have hle6 : ∑ v ∈ b0, ((K.erase b0).filter fun a => v ∈ a).card ≤ 6 := by
      have : ∑ v ∈ b0, ((K.erase b0).filter fun a => v ∈ a).card ≤ ∑ _v ∈ b0, 2 :=
        Finset.sum_le_sum fun v hv => Nat.lt_succ_iff.mp (hno v hv)
      simpa [Finset.sum_const, smul_eq_mul, hb03] using this
    omega
  obtain ⟨v0, hv0b0, hv03⟩ := hex_v0
  let K1 := K.filter fun a => v0 ∈ a
  let K2 := K.filter fun a => v0 ∉ a
  have hK1_ge4 : 4 ≤ K1.card := by
    have hsub : insert b0 ((K.erase b0).filter fun a => v0 ∈ a) ⊆ K1 := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_filter.mpr ⟨hb0K, hv0b0⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
          (Finset.mem_filter.mp ha).2⟩
    have hb0_not : b0 ∉ (K.erase b0).filter fun a => v0 ∈ a := fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb0_not] at this
    omega
  have hK1_le5 : K1.card ≤ 5 := vdeg_le_5 hL K hK v0
  have hK12 : K1.card + K2.card = 8 := by
    rw [← Finset.card_union_of_disjoint, ← hKcard]
    · congr 1; ext a; simp only [K1, K2, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hK1_ne5 : K1.card ≠ 5 := by
    intro h5
    have hK2_3 : K2.card = 3 := by omega
    have hK2_sub5 : K2 ⊆ L.filter fun b => b.card = 5 := by
      intro B hB
      obtain ⟨hBK, hv0B⟩ := Finset.mem_filter.mp hB
      have hB5 : 5 ≤ B.card := by
        have := card_ge_hits_erase_v hL K hK v0 (Finset.Subset.refl K1) hv0B
          (fun a ha => hpw B hBK a (Finset.mem_filter.mp ha).1)
        omega
      have hB_le5 := hL.hmax5 B (Finset.mem_filter.mp (hK hBK)).1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hK hBK)).1, by omega⟩
    have := Finset.card_le_card hK2_sub5
    have := hL.hn5
    omega
  have hK1_4 : K1.card = 4 := by omega
  have hK2_4 : K2.card = 4 := by omega
  have hK2_ge4 : ∀ C ∈ K2, 4 ≤ C.card := fun C hC => by
    have := card_ge_hits_erase_v hL K hK v0 (Finset.Subset.refl K1)
      (Finset.mem_filter.mp hC).2 (fun a ha => hpw C (Finset.mem_filter.mp hC).1 a (Finset.mem_filter.mp ha).1)
    omega
  have hsumK := sum_excess_bound hL K hK
  have hK2_sub_ge4 : K2 ⊆ K.filter fun b => 4 ≤ b.card := fun C hC =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC).1, hK2_ge4 C hC⟩
  have hge4_eq : K.filter (fun b => 4 ≤ b.card) = K2 :=
    (Finset.eq_of_subset_of_card_le hK2_sub_ge4 (by omega)).symm
  have hn5_zero : (K.filter fun b => b.card = 5).card = 0 := by
    by_contra hne
    have hpos : 0 < (K.filter fun b => b.card = 5).card := Nat.pos_of_ne_zero hne
    have h4_eq : (K.filter fun b => b.card = 4).card + (K.filter fun b => b.card = 5).card =
        (K.filter fun b => 4 ≤ b.card).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hb, h4⟩ | ⟨hb, h5⟩) <;> exact ⟨hb, by omega⟩
        · intro ⟨hb, h4⟩
          have hb5 := hL.hmax5 b (Finset.mem_filter.mp (hK hb)).1
          by_cases h5 : b.card = 5
          · exact Or.inr ⟨hb, h5⟩
          · exact Or.inl ⟨hb, by omega⟩
      · rw [Finset.disjoint_left]; intro b h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    rw [hge4_eq, hK2_4] at h4_eq
    omega
  have hK1_card3 : ∀ b ∈ K1, b.card = 3 := fun b hb => by
    have hbK := (Finset.mem_filter.mp hb).1
    have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (hK hbK)).2
    by_contra hne
    have hb4 : b ∈ K.filter fun x => 4 ≤ x.card := Finset.mem_filter.mpr ⟨hbK, by omega⟩
    rw [hge4_eq] at hb4
    exact (Finset.mem_filter.mp hb4).2 (Finset.mem_filter.mp hb).2
  have hwit : ∀ C ∈ K2, ∀ b ∈ K1, ∃! x, x ∈ C ∩ b := by
    intro C hC b hb
    obtain ⟨x, hx⟩ := hpw C (Finset.mem_filter.mp hC).1 b (Finset.mem_filter.mp hb).1
    refine ⟨x, hx, fun y hy => ?_⟩
    by_contra hyx
    have hsub : ({x, y} : Block) ⊆ C ∩ b := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]; exact hy
    have h2 : 2 ≤ (C ∩ b).card := by
      have := Finset.card_le_card hsub; rwa [Finset.card_pair (Ne.symm hyx)] at this
    have hne : C ≠ b := fun h => (Finset.mem_filter.mp hC).2 (h ▸ (Finset.mem_filter.mp hb).2)
    have h1 := hL.hlin C (Finset.mem_filter.mp (hK (Finset.mem_filter.mp hC).1)).1
      b (Finset.mem_filter.mp (hK (Finset.mem_filter.mp hb).1)).1 hne
    omega
  obtain ⟨C0, hC0⟩ := Finset.card_pos.mp (by omega : 0 < K2.card)
  have hagree : ∀ C ∈ K2.erase C0, (K1.filter fun b => C ∩ b = C0 ∩ b).card ≤ 1 := by
    intro C hC
    rw [Finset.card_le_one]
    intro b1 hb1 b2 hb2
    obtain ⟨hb1K1, heq1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨hb2K1, heq2⟩ := Finset.mem_filter.mp hb2
    have hC2 := (Finset.mem_erase.mp hC).2
    have hCC0 := (Finset.mem_erase.mp hC).1
    obtain ⟨x1, hx1, _⟩ := hwit C hC2 b1 hb1K1
    obtain ⟨x2, hx2, _⟩ := hwit C hC2 b2 hb2K1
    have hx1' : x1 ∈ C ∩ C0 := by
      have : x1 ∈ C0 ∩ b1 := heq1 ▸ hx1
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp this).1⟩
    have hx2' : x2 ∈ C ∩ C0 := by
      have : x2 ∈ C0 ∩ b2 := heq2 ▸ hx2
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).1, (Finset.mem_inter.mp this).1⟩
    have h1lin := hL.hlin C (Finset.mem_filter.mp (hK (Finset.mem_filter.mp hC2).1)).1
      C0 (Finset.mem_filter.mp (hK (Finset.mem_filter.mp hC0).1)).1 hCC0
    have hx12 : x1 = x2 := by
      by_contra hne
      have hsub : ({x1, x2} : Block) ⊆ C ∩ C0 := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx1'
        · rw [Finset.mem_singleton.mp hz]; exact hx2'
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at h2; omega
    by_contra hbne
    have hdisj := erase_pairwiseDisjoint hL K hK v0 hb1K1 hb2K1 hbne
    have hx1_e1 : x1 ∈ b1.erase v0 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_filter.mp hC2).2 (h ▸ (Finset.mem_inter.mp hx1).1), (Finset.mem_inter.mp hx1).2⟩
    have hx1_e2 : x1 ∈ b2.erase v0 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_filter.mp hC2).2 (h ▸ (Finset.mem_inter.mp hx1).1), hx12 ▸ (Finset.mem_inter.mp hx2).2⟩
    exact Finset.disjoint_left.mp hdisj hx1_e1 hx1_e2
  let diff (C : Block) : Space := K1.filter fun b => C ∩ b ≠ C0 ∩ b
  have hdiff_ge3 : ∀ C ∈ K2.erase C0, 3 ≤ (diff C).card := by
    intro C hC
    have hsum : (K1.filter fun b => C ∩ b = C0 ∩ b).card + (diff C).card = K1.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b; simp only [diff, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro b h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have := hagree C hC
    omega
  have hK2e_card : (K2.erase C0).card = 3 := by
    rw [Finset.card_erase_of_mem hC0, hK2_4]
  obtain ⟨C1, hC1, C2, hC2, hC12⟩ : ∃ C1 ∈ K2.erase C0, ∃ C2 ∈ K2.erase C0, C1 ≠ C2 := by
    have : 1 < (K2.erase C0).card := by omega
    exact Finset.one_lt_card.mp this
  have hinter_ge2 : 2 ≤ (diff C1 ∩ diff C2).card := by
    have hu := Finset.card_union_add_card_inter (diff C1) (diff C2)
    have hule : (diff C1 ∪ diff C2).card ≤ K1.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hd1 := hdiff_ge3 C1 hC1
    have hd2 := hdiff_ge3 C2 hC2
    omega
  have hC1_2 := (Finset.mem_erase.mp hC1).2
  have hC2_2 := (Finset.mem_erase.mp hC2).2
  have hinC12 : ∀ b ∈ diff C1 ∩ diff C2, ∃ x ∈ C1 ∩ C2, x ∈ b.erase v0 := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_inter.mp hb
    have hbK1 := (Finset.mem_filter.mp hb1).1
    have hne1 := (Finset.mem_filter.mp hb1).2
    have hne2 := (Finset.mem_filter.mp hb2).2
    obtain ⟨x0, hx0, hux0⟩ := hwit C0 hC0 b hbK1
    obtain ⟨x1, hx1, hux1⟩ := hwit C1 hC1_2 b hbK1
    obtain ⟨x2, hx2, hux2⟩ := hwit C2 hC2_2 b hbK1
    have hbe2 : (b.erase v0).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hbK1).2, hK1_card3 b hbK1]
    have hx0_ne : x0 ≠ x1 := by
      intro heq; apply hne1; ext z
      exact ⟨fun hz => (hux1 z hz) ▸ heq ▸ hx0, fun hz => (hux0 z hz) ▸ heq.symm ▸ hx1⟩
    have hx0_ne2 : x0 ≠ x2 := by
      intro heq; apply hne2; ext z
      exact ⟨fun hz => (hux2 z hz) ▸ heq ▸ hx0, fun hz => (hux0 z hz) ▸ heq.symm ▸ hx2⟩
    have hx0_er : x0 ∈ b.erase v0 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_filter.mp hC0).2 (h ▸ (Finset.mem_inter.mp hx0).1), (Finset.mem_inter.mp hx0).2⟩
    have hx1_er : x1 ∈ b.erase v0 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_filter.mp hC1_2).2 (h ▸ (Finset.mem_inter.mp hx1).1), (Finset.mem_inter.mp hx1).2⟩
    have hx2_er : x2 ∈ b.erase v0 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_filter.mp hC2_2).2 (h ▸ (Finset.mem_inter.mp hx2).1), (Finset.mem_inter.mp hx2).2⟩
    have hcard1 : ((b.erase v0).erase x0).card = 1 := by
      rw [Finset.card_erase_of_mem hx0_er, hbe2]
    have hx12 : x1 = x2 := by
      have h1m : x1 ∈ (b.erase v0).erase x0 := Finset.mem_erase.mpr ⟨hx0_ne.symm, hx1_er⟩
      have h2m : x2 ∈ (b.erase v0).erase x0 := Finset.mem_erase.mpr ⟨hx0_ne2.symm, hx2_er⟩
      exact Finset.card_le_one.mp hcard1.le x1 h1m x2 h2m
    exact ⟨x1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, hx12 ▸ (Finset.mem_inter.mp hx2).1⟩, hx1_er⟩
  choose g hg1 hg2 using fun b (hb : b ∈ diff C1 ∩ diff C2) => hinC12 b hb
  have hinj : Set.InjOn (fun b => if hb : b ∈ diff C1 ∩ diff C2 then g b hb else v0)
      ((diff C1 ∩ diff C2 : Space) : Set Block) := by
    intro b1 hb1 b2 hb2 heq
    simp only [Finset.mem_coe] at hb1 hb2; simp only [hb1, hb2, dif_pos] at heq
    by_contra hbne
    have hb1K1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).1
    have hb2K1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).1).1
    have hdisj := erase_pairwiseDisjoint hL K hK v0 hb1K1 hb2K1 hbne
    exact Finset.disjoint_left.mp hdisj (hg2 b1 hb1) (heq ▸ hg2 b2 hb2)
  have himg : (diff C1 ∩ diff C2).image (fun b => if hb : b ∈ diff C1 ∩ diff C2 then g b hb else v0) ⊆ C1 ∩ C2 := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    simp only [hb, dif_pos]; exact hg1 b hb
  have hle2 : 2 ≤ (C1 ∩ C2).card := by
    have := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj] at this
    exact hinter_ge2.trans this
  have hlin12 := hL.hlin C1 (Finset.mem_filter.mp (hK (Finset.mem_filter.mp hC1_2).1)).1
    C2 (Finset.mem_filter.mp (hK (Finset.mem_filter.mp hC2_2).1)).1 hC12
  omega

private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

private lemma no_tutte_violator_H4 {L : Space} (hL : Frame L) (H : Space) (hH : H ⊆ L3 L) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 16 := by
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card =
          Fintype.card C.supp := by
      intro C
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact Subtype.mk.inj h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_coe] at hfib
    calc ∑ C : Comp, Fintype.card C.supp
        = ∑ C : Comp, (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          Finset.sum_congr rfl fun C _ => (hsum_eq C).symm
      _ = H.card := hfib.symm
  have hodd_split : G.oddComponents.ncard =
      ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C
      simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hnc : C.supp.ncard = Fintype.card C.supp := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hnc]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH8 : H.card ≤ 8
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]
    omega
  have hH_ge9 : 9 ≤ H.card := by omega
  have hH_le13 : H.card ≤ 13 := (Finset.card_le_card hH).trans hL.hL3_hi
  by_contra hgt
  have heven : Even (H.card + G.oddComponents.ncard) := by
    rw [← hcard_split, hodd_split, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩ : Even 0) ?_
    intro C _
    rcases Nat.even_or_odd (Fintype.card C.supp) with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hod]; exact hod.add_odd odd_one
  have h18 : 18 ≤ H.card + G.oddComponents.ncard := by
    have h17 : 17 ≤ H.card + G.oddComponents.ncard := by rw [hG_eq]; omega
    rcases heven with ⟨k, hk⟩
    omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2
    have hyC2 := (Finset.mem_filter.mp hy).2
    have hxy_ne : x ≠ y := fun h => hne (hxC1 ▸ hyC2 ▸ h ▸ rfl)
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hadj : G.Adj x y := (disjGraph_adj x y).mpr ⟨hxy_ne, hdisj⟩
    exact hne (hxC1.symm.trans ((SimpleGraph.ConnectedComponent.sound
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans hyC2))
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    rw [hodd_split, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => by rw [hcFin_card]
  have hd_le4 : ∀ v : Fin 12, (H.filter fun b => v ∈ b).card ≤ 4 := by
    intro v
    have h5 := vdeg_le_5 hL H hH v
    by_contra hgt4
    have h5eq : (H.filter fun b => v ∈ b).card = 5 := by omega
    let Hv := H.filter fun b => v ∈ b
    have hHv_card5 : Hv.card = 5 := h5eq
    let hitComps := oddComps.filter fun C => (Hv ∩ cFin C).Nonempty
    have hhit_le5 : hitComps.card ≤ 5 := by
      have himg : hitComps.card ≤ Hv.card := by
        choose f hf using fun C (hC : C ∈ hitComps) => (Finset.mem_filter.mp hC).2
        have hinj : Set.InjOn (fun C => if hC : C ∈ hitComps then f C hC else ∅) (hitComps : Set Comp) := by
          intro C1 h1 C2 h2 heq
          simp only [Finset.mem_coe] at h1 h2; simp only [h1, h2, dif_pos] at heq
          by_contra hC12
          have h1m := Finset.mem_inter.mp (hf C1 h1)
          have h2m := Finset.mem_inter.mp (hf C2 h2)
          exact Finset.disjoint_left.mp (hcFin_disj C1 C2 hC12) h1m.2 (heq ▸ h2m.2)
        have hsub : hitComps.image (fun C => if hC : C ∈ hitComps then f C hC else ∅) ⊆ Hv := by
          intro b hb; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
          simp only [hC, dif_pos]; exact (Finset.mem_inter.mp (hf C hC)).1
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      omega
    by_cases h13 : H.card ≤ 12
    · have hmiss_cnt : 18 - H.card - 5 ≤ (oddComps \ hitComps).card := by
        have hsub : hitComps ⊆ oddComps := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub]
        omega
      have hall5 : ∀ C ∈ oddComps \ hitComps, ∀ B ∈ cFin C, B.card = 5 := by
        intro C hC B hB
        have hCodd := (Finset.mem_sdiff.mp hC).1
        have hCnot := (Finset.mem_sdiff.mp hC).2
        have hvB : v ∉ B := fun hv => hCnot (Finset.mem_filter.mpr
          ⟨hCodd, ⟨B, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hcFin_sub C hB, hv⟩, hB⟩⟩⟩)
        have hB_meet : ∀ a ∈ Hv, (B ∩ a).Nonempty := fun a ha => by
          have haH := (Finset.mem_filter.mp ha).1
          let Ca := G.connectedComponentMk ⟨a, haH⟩
          have ha_mem : a ∈ cFin Ca := Finset.mem_image.mpr
            ⟨⟨a, haH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hne : C ≠ Ca := fun he => hCnot (Finset.mem_filter.mpr
            ⟨hCodd, ⟨a, Finset.mem_inter.mpr ⟨ha, he ▸ ha_mem⟩⟩⟩)
          exact hcFin_meet C Ca hne B hB a ha_mem
        have h5le := card_ge_hits_erase_v hL H hH v (Finset.Subset.refl Hv) hvB hB_meet
        have hle5 := hL.hmax5 B (Finset.mem_filter.mp (hH (hcFin_sub C hB))).1
        omega
      have hn5_ge : (oddComps \ hitComps).card ≤ (H.filter fun b => b.card = 5).card := by
        have hneC : ∀ C ∈ oddComps \ hitComps, (cFin C).Nonempty := fun C hC =>
          Finset.card_pos.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).2.pos
        choose f hf using fun C (hC : C ∈ oddComps \ hitComps) => hneC C hC
        have hinj : Set.InjOn (fun C => if hC : C ∈ oddComps \ hitComps then f C hC else ∅)
            ((oddComps \ hitComps : Finset Comp) : Set Comp) := by
          intro C1 h1 C2 h2 heq
          simp only [Finset.mem_coe] at h1 h2; simp only [h1, h2, dif_pos] at heq
          by_contra hC12
          exact Finset.disjoint_left.mp (hcFin_disj C1 C2 hC12) (hf C1 h1) (heq ▸ hf C2 h2)
        have hsub : (oddComps \ hitComps).image (fun C => if hC : C ∈ oddComps \ hitComps then f C hC else ∅) ⊆
            H.filter fun b => b.card = 5 := by
          intro b hb; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
          simp only [hC, dif_pos]
          exact Finset.mem_filter.mpr ⟨hcFin_sub C (hf C hC), hall5 C hC _ (hf C hC)⟩
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      have hsum := sum_excess_bound hL H hH
      have hn5_L := hL.hn5
      have hsub5 : H.filter (fun b => b.card = 5) ⊆ L.filter (fun b => b.card = 5) :=
        Finset.filter_subset_filter _ (fun b hb => (Finset.mem_filter.mp (hH hb)).1)
      have := Finset.card_le_card hsub5
      omega
    · have hH13 : H.card = 13 := by omega
      have hsum := sum_excess_bound hL H hH
      have hn5_0 : (H.filter fun b => b.card = 5).card = 0 := by omega
      have hmiss_0 : (oddComps \ hitComps).card = 0 := by
        by_contra hne
        obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hCodd := (Finset.mem_sdiff.mp hC).1
        have hCnot := (Finset.mem_sdiff.mp hC).2
        obtain ⟨B, hB⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hCodd).2.pos
        have hvB : v ∉ B := fun hv => hCnot (Finset.mem_filter.mpr
          ⟨hCodd, ⟨B, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hcFin_sub C hB, hv⟩, hB⟩⟩⟩)
        have hB_meet : ∀ a ∈ Hv, (B ∩ a).Nonempty := fun a ha => by
          let Ca := G.connectedComponentMk ⟨a, (Finset.mem_filter.mp ha).1⟩
          have ha_mem : a ∈ cFin Ca := Finset.mem_image.mpr
            ⟨⟨a, (Finset.mem_filter.mp ha).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hne2 : C ≠ Ca := fun he => hCnot (Finset.mem_filter.mpr
            ⟨hCodd, ⟨a, Finset.mem_inter.mpr ⟨ha, he ▸ ha_mem⟩⟩⟩)
          exact hcFin_meet C Ca hne2 B hB a ha_mem
        have h5le := card_ge_hits_erase_v hL H hH v (Finset.Subset.refl Hv) hvB hB_meet
        have hle5 := hL.hmax5 B (Finset.mem_filter.mp (hH (hcFin_sub C hB))).1
        have : B ∈ H.filter fun b => b.card = 5 := Finset.mem_filter.mpr ⟨hcFin_sub C hB, by omega⟩
        have := Finset.card_pos.mpr ⟨B, this⟩
        omega
      have hodd5 : oddComps.card = 5 := by
        have : oddComps ⊆ hitComps := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hmiss_0)
        have := Finset.card_le_card this
        omega
      have hhit5 : hitComps.card = 5 := by
        have : oddComps ⊆ hitComps := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hmiss_0)
        have := Finset.card_le_card this
        omega
      have hHv_sum : ∑ C : Comp, (Hv ∩ cFin C).card = Hv.card := by
        have hunion_Hv : (Finset.univ : Finset Comp).biUnion (fun C => Hv ∩ cFin C) = Hv := by
          ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          constructor
          · rintro ⟨C, ha, _⟩; exact ha
          · intro ha
            refine ⟨G.connectedComponentMk ⟨a, (Finset.mem_filter.mp ha).1⟩, ha, ?_⟩
            exact Finset.mem_image.mpr ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        rw [← Finset.card_biUnion (fun C1 _ C2 _ hne =>
          ((hcFin_disj C1 C2 hne).mono Finset.inter_subset_right Finset.inter_subset_right)), hunion_Hv]
      have hrem8 : 8 ≤ (H \ Hv).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        omega
      have hall4 : H \ Hv ⊆ H.filter fun b => 4 ≤ b.card := by
        intro B hB
        obtain ⟨hBH, hnot⟩ := Finset.mem_sdiff.mp hB
        have hvB : v ∉ B := fun hv => hnot (Finset.mem_filter.mpr ⟨hBH, hv⟩)
        let CB := G.connectedComponentMk ⟨B, hBH⟩
        have hCB_le1 : (Hv ∩ cFin CB).card ≤ 1 := by
          have hsub_u : insert CB (hitComps.erase CB) ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => (Hv ∩ cFin C).card)
            hsub_u (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_insert (Finset.notMem_erase CB hitComps), hHv_sum, hHv_card5] at hsum_le
          have hge1 : (hitComps.erase CB).card ≤ ∑ C ∈ hitComps.erase CB, (Hv ∩ cFin C).card := by
            have := Finset.sum_le_sum fun C (hC : C ∈ hitComps.erase CB) =>
              Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hC).2).2)
            simpa [Finset.sum_const, smul_eq_mul] using this
          have h5sum : (Hv ∩ cFin CB).card + (hitComps.erase CB).card ≤ 5 :=
            (Nat.add_le_add_left hge1 _).trans hsum_le
          by_cases hCBh : CB ∈ hitComps
          · rw [Finset.card_erase_of_mem hCBh, hhit5] at h5sum; omega
          · rw [Finset.erase_eq_of_notMem hCBh, hhit5] at h5sum; omega
        have hdiff_ge4 : 4 ≤ (Hv \ cFin CB).card := by
          have := Finset.card_sdiff_add_card_inter Hv (cFin CB)
          omega
        have hB_meet : ∀ a ∈ Hv \ cFin CB, (B ∩ a).Nonempty := fun a ha => by
          obtain ⟨haHv, haNot⟩ := Finset.mem_sdiff.mp ha
          have haH := (Finset.mem_filter.mp haHv).1
          let Ca := G.connectedComponentMk ⟨a, haH⟩
          have ha_mem : a ∈ cFin Ca := Finset.mem_image.mpr
            ⟨⟨a, haH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hne : CB ≠ Ca := fun he => haNot (he ▸ ha_mem)
          have hB_mem : B ∈ cFin CB := Finset.mem_image.mpr
            ⟨⟨B, hBH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet CB Ca hne B hB_mem a ha_mem
        have hB4 : (Hv \ cFin CB).card ≤ B.card :=
          card_ge_hits_erase_v hL H hH v Finset.sdiff_subset hvB hB_meet
        exact Finset.mem_filter.mpr ⟨hBH, by omega⟩
      have hge4_le := card_ge4_le hL H hH
      have := Finset.card_le_card hall4
      omega
  -- Now use hd_le4 and singles!
  let singles := oddComps.filter fun C => (cFin C).card = 1
  let singBlocks := singles.biUnion cFin
  have hsingBlocks_sub : singBlocks ⊆ H := Finset.biUnion_subset.mpr fun C _ => hcFin_sub C
  have hsingBlocks_card : singBlocks.card = singles.card := by
    rw [Finset.card_biUnion (fun C1 _ C2 _ hne => hcFin_disj C1 C2 hne)]
    calc ∑ C ∈ singles, (cFin C).card = ∑ _C ∈ singles, 1 :=
          Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2
      _ = singles.card := by simp
  have hodd_bound : singles.card + 3 * (oddComps.card - singles.card) ≤ H.card := by
    have hsum_part : ∑ C ∈ oddComps, (cFin C).card ≤ H.card := by
      rw [← hcard_split]
      have : oddComps ⊆ Finset.univ := Finset.subset_univ _
      calc ∑ C ∈ oddComps, (cFin C).card
          = ∑ C ∈ oddComps, Fintype.card C.supp := Finset.sum_congr rfl fun C _ => hcFin_card C
        _ ≤ ∑ C : Comp, Fintype.card C.supp :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => Nat.zero_le _)
    have hsub_s : singles ⊆ oddComps := Finset.filter_subset _ _
    have hsplit_s : ∑ C ∈ oddComps, (cFin C).card =
        ∑ C ∈ singles, (cFin C).card + ∑ C ∈ oddComps \ singles, (cFin C).card := by
      rw [← Finset.sum_sdiff hsub_s, add_comm]
    have hs1 : ∑ C ∈ singles, (cFin C).card = singles.card := by
      calc ∑ C ∈ singles, (cFin C).card = ∑ _C ∈ singles, 1 :=
            Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2
        _ = singles.card := by simp
    have hs3 : 3 * (oddComps.card - singles.card) ≤ ∑ C ∈ oddComps \ singles, (cFin C).card := by
      rw [← Finset.card_sdiff_of_subset hsub_s, mul_comm 3, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun C hC => ?_
      have hoddC : Odd (cFin C).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).2
      have hne1 : (cFin C).card ≠ 1 := fun h1 =>
        (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, h1⟩)
      rcases hoddC with ⟨t, ht⟩
      omega
    omega
  have hsing_lb : 54 - 4 * H.card ≤ 2 * singles.card := by
    have hsub_s : singles ⊆ oddComps := Finset.filter_subset _ _
    have := Finset.card_le_card hsub_s
    omega
  have hsing_pw : ∀ a ∈ singBlocks, ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty := by
    intro a ha b hb hne
    obtain ⟨Ca, hCa, haC⟩ := Finset.mem_biUnion.mp ha
    have ha_card1 : (cFin Ca).card = 1 := (Finset.mem_filter.mp hCa).2
    let Cb := G.connectedComponentMk ⟨b, hb⟩
    have hbC : b ∈ cFin Cb := Finset.mem_image.mpr
      ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hCne : Ca ≠ Cb := fun he => by
      have hbCa : b ∈ cFin Ca := he ▸ hbC
      exact hne (Finset.card_le_one.mp ha_card1.le a haC b hbCa)
    exact hcFin_meet Ca Cb hCne a haC b hbC
  have hsing_lb_sz : ∀ b ∈ singBlocks, H.card - 1 ≤ 3 * b.card := by
    intro b hb
    have hbH := hsingBlocks_sub hb
    have hcov_b : H.erase b ⊆ b.biUnion (fun v => (H.erase b).filter fun a => v ∈ a) := by
      intro a ha
      obtain ⟨v, hv⟩ := hsing_pw b hb a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1.symm
      exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
        Finset.mem_filter.mpr ⟨ha, (Finset.mem_inter.mp hv).2⟩⟩
    have h1 : H.card - 1 ≤ ∑ v ∈ b, ((H.erase b).filter fun a => v ∈ a).card := by
      have hle := Finset.card_le_card hcov_b
      rw [Finset.card_erase_of_mem hbH] at hle
      exact hle.trans Finset.card_biUnion_le
    have h2 : ∑ v ∈ b, ((H.erase b).filter fun a => v ∈ a).card ≤ ∑ _v ∈ b, 3 := by
      refine Finset.sum_le_sum fun v hv => ?_
      have h4 := hd_le4 v
      have hsub : insert b ((H.erase b).filter fun a => v ∈ a) ⊆ H.filter fun a => v ∈ a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_filter.mpr ⟨hbH, hv⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
            (Finset.mem_filter.mp ha).2⟩
      have hbnot : b ∉ (H.erase b).filter fun a => v ∈ a := fun h =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hbnot] at this
      omega
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1.trans h2
  -- Case split H.card ∈ {9, 10, 11, 12, 13}
  have hge4_le := card_ge4_le hL H hH
  have hno_sing_ge8 : ¬ 8 ≤ singBlocks.card := by
    intro h8
    obtain ⟨K8, hK8_sub, hK8_card⟩ := Finset.exists_subset_card_eq h8
    exact no_K8 hL K8 (hK8_sub.trans (hsingBlocks_sub.trans hH)) hK8_card
      (fun a ha b hb => by
        by_cases heq : a = b
        · subst heq
          have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp (hH (hsingBlocks_sub (hK8_sub ha)))).2
          exact (Finset.inter_self a).symm ▸ Finset.card_pos.mp (by omega)
        · exact hsing_pw a (hK8_sub ha) b (hsingBlocks_sub (hK8_sub hb)) heq)
  by_cases hH9 : H.card = 9
  · have : 9 ≤ singles.card := by omega
    exact hno_sing_ge8 (by omega)
  by_cases hH10 : H.card = 10
  · have hsing7 : singBlocks.card = 7 := by omega
    have hge4_3 : (H.filter fun b => 4 ≤ b.card).card ≤ 3 := by omega
    have hex_b0 : ∃ b0 ∈ singBlocks, b0.card = 3 := by
      by_contra hno; push Not at hno
      have hsub4 : singBlocks ⊆ H.filter fun b => 4 ≤ b.card := fun b hb => by
        have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (hH (hsingBlocks_sub hb))).2
        exact Finset.mem_filter.mpr ⟨hsingBlocks_sub hb, by have := hno b hb; omega⟩
      have := Finset.card_le_card hsub4
      omega
    obtain ⟨b0, hb0_sing, hb03⟩ := hex_b0
    have hb0H := hsingBlocks_sub hb0_sing
    let S4 := (singBlocks.erase b0).filter fun b => 4 ≤ b.card
    have hS4_le3 : S4.card ≤ 3 := by
      have hsub : S4 ⊆ H.filter fun b => 4 ≤ b.card := fun b hb =>
        Finset.mem_filter.mpr ⟨hsingBlocks_sub (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2,
          (Finset.mem_filter.mp hb).2⟩
      exact (Finset.card_le_card hsub).trans hge4_3
    have hS4_miss_ge3 : ∀ v ∈ b0, 3 ≤ (S4.filter fun b => v ∉ b).card := by
      intro v hv
      have hmiss_ge3 : 3 ≤ ((singBlocks.erase b0).filter fun b => v ∉ b).card := by
        have h1 : ((singBlocks.erase b0).filter fun b => v ∈ b).card ≤ 3 := by
          have hsub : insert b0 ((singBlocks.erase b0).filter fun b => v ∈ b) ⊆
              H.filter fun b => v ∈ b := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact Finset.mem_filter.mpr ⟨hb0H, hv⟩
            · exact Finset.mem_filter.mpr ⟨hsingBlocks_sub (Finset.mem_erase.mp
                (Finset.mem_filter.mp ha).1).2, (Finset.mem_filter.mp ha).2⟩
          have hnot : b0 ∉ (singBlocks.erase b0).filter fun b => v ∈ b := fun h =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at this
          have := hd_le4 v
          omega
        have hpart : ((singBlocks.erase b0).filter fun b => v ∈ b).card +
            ((singBlocks.erase b0).filter fun b => v ∉ b).card = (singBlocks.erase b0).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro b h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [Finset.card_erase_of_mem hb0_sing, hsing7] at hpart
        omega
      have hsubS4 : (singBlocks.erase b0).filter (fun b => v ∉ b) ⊆ S4.filter (fun b => v ∉ b) := by
        intro b' hb'
        obtain ⟨hb'e, hvnb'⟩ := Finset.mem_filter.mp hb'
        have hb'H := hsingBlocks_sub (Finset.mem_erase.mp hb'e).2
        let Hv := H.filter fun a => v ∈ a
        have hHv_le4 : Hv.card ≤ 4 := hd_le4 v
        have hHv_meet : ∀ a ∈ Hv, (b' ∩ a).Nonempty := fun a ha => by
          by_cases heq : b' = a
          · exact False.elim (hvnb' (heq ▸ (Finset.mem_filter.mp ha).2))
          · exact hsing_pw b' (Finset.mem_erase.mp hb'e).2 a (Finset.mem_filter.mp ha).1 heq
        -- b0 ∈ Hv and 9 = (H.erase b0).card ≤ ∑_{u ∈ b0} ... forces (H.filter (v ∈ ·)).card = 4!
        have hHv4 : Hv.card = 4 := by
          have hsum9 : 9 ≤ ∑ u ∈ b0, ((H.erase b0).filter fun a => u ∈ a).card := by
            have hcov_b0 : H.erase b0 ⊆ b0.biUnion (fun u => (H.erase b0).filter fun a => u ∈ a) := by
              intro a ha
              obtain ⟨u, hu⟩ := hsing_pw b0 hb0_sing a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1.symm
              exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).1,
                Finset.mem_filter.mpr ⟨ha, (Finset.mem_inter.mp hu).2⟩⟩
            have hle := Finset.card_le_card hcov_b0
            rw [Finset.card_erase_of_mem hb0H, hH10] at hle
            exact hle.trans Finset.card_biUnion_le
          have hle3 : ∀ u ∈ b0, ((H.erase b0).filter fun a => u ∈ a).card ≤ 3 := fun u hu => by
            have hu4 := hd_le4 u
            have hsubu : insert b0 ((H.erase b0).filter fun a => u ∈ a) ⊆ H.filter fun a => u ∈ a := by
              intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
              · exact Finset.mem_filter.mpr ⟨hb0H, hu⟩
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
                  (Finset.mem_filter.mp ha).2⟩
            have hnotu : b0 ∉ (H.erase b0).filter fun a => u ∈ a := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
            have := Finset.card_le_card hsubu
            rw [Finset.card_insert_of_notMem hnotu] at this
            omega
          by_contra hlt4
          have hv_le2 : ((H.erase b0).filter fun a => v ∈ a).card ≤ 2 := by
            have hsubv : insert b0 ((H.erase b0).filter fun a => v ∈ a) ⊆ Hv := by
              intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
              · exact Finset.mem_filter.mpr ⟨hb0H, hv⟩
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
                  (Finset.mem_filter.mp ha).2⟩
            have hnotv : b0 ∉ (H.erase b0).filter fun a => v ∈ a := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
            have := Finset.card_le_card hsubv
            rw [Finset.card_insert_of_notMem hnotv] at this
            omega
          have hsum_le8 : ∑ u ∈ b0, ((H.erase b0).filter fun a => u ∈ a).card ≤ 8 := by
            have h1 : ∑ u ∈ b0.erase v, ((H.erase b0).filter fun a => u ∈ a).card ≤ ∑ _u ∈ b0.erase v, 3 :=
              Finset.sum_le_sum fun u hu => hle3 u (Finset.mem_erase.mp hu).2
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv, hb03] at h1
            rw [← Finset.add_sum_erase _ _ hv]
            omega
          omega
        have hb'4 : 4 ≤ b'.card := by
          have := card_ge_hits_erase_v hL H hH v (Finset.Subset.refl Hv) hvnb' hHv_meet
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb'e, hb'4⟩, hvnb'⟩
      exact hmiss_ge3.trans (Finset.card_le_card hsubS4)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < b0.card)
    have hS4_pos : 0 < S4.card := by
      have := hS4_miss_ge3 v0 hv0
      have hle := Finset.card_le_card (Finset.filter_subset (fun b => v0 ∉ b) S4)
      omega
    have hS4_all : ∀ v ∈ b0, ∀ b' ∈ S4, v ∉ b' := by
      intro v hv b' hb'
      have hmiss := hS4_miss_ge3 v hv
      have hsub := Finset.filter_subset (fun b => v ∉ b) S4
      have heq : S4.filter (fun b => v ∉ b) = S4 :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hb'f : b' ∈ S4.filter (fun b => v ∉ b) := by rw [heq]; exact hb'
      exact (Finset.mem_filter.mp hb'f).2
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp hS4_pos
    have hb'_sing := (Finset.mem_erase.mp (Finset.mem_filter.mp hb').1).2
    have hb'_ne : b0 ≠ b' := (Finset.mem_erase.mp (Finset.mem_filter.mp hb').1).1.symm
    obtain ⟨x, hx⟩ := hsing_pw b0 hb0_sing b' (hsingBlocks_sub hb'_sing) hb'_ne
    exact hS4_all x (Finset.mem_inter.mp hx).1 b' hb' (Finset.mem_inter.mp hx).2
  by_cases hH11 : H.card = 11
  · have hsing5 : 5 ≤ singBlocks.card := by omega
    have hsub4 : singBlocks ⊆ H.filter fun b => 4 ≤ b.card := fun b hb => by
      have := hsing_lb_sz b hb; exact Finset.mem_filter.mpr ⟨hsingBlocks_sub hb, by omega⟩
    have := Finset.card_le_card hsub4
    omega
  by_cases hH12 : H.card = 12
  · have hsing3 : 3 ≤ singBlocks.card := by omega
    have hsub4 : singBlocks ⊆ H.filter fun b => 4 ≤ b.card := fun b hb => by
      have := hsing_lb_sz b hb; exact Finset.mem_filter.mpr ⟨hsingBlocks_sub hb, by omega⟩
    have := Finset.card_le_card hsub4
    omega
  -- H.card = 13:
  have hH13 : H.card = 13 := by omega
  have hsing_ge1 : 1 ≤ singBlocks.card := by omega
  have hge4_le1 : (H.filter fun b => 4 ≤ b.card).card ≤ 1 := by omega
  have hsub4 : singBlocks ⊆ H.filter fun b => 4 ≤ b.card := fun b hb => by
    have := hsing_lb_sz b hb; exact Finset.mem_filter.mpr ⟨hsingBlocks_sub hb, by omega⟩
  have hsing_eq1 : singBlocks.card = 1 := by
    have := Finset.card_le_card hsub4; omega
  have hge4_eq1 : (H.filter fun b => 4 ≤ b.card).card = 1 := by
    have := Finset.card_le_card hsub4; omega
  have hodd_eq5 : oddComps.card = 5 := by omega
  obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hsing_eq1
  have hb0_sing : b0 ∈ singBlocks := hb0_eq ▸ Finset.mem_singleton_self b0
  have hb0H := hsingBlocks_sub hb0_sing
  have hb0_ge4 : 4 ≤ b0.card := by have := hsing_lb_sz b0 hb0_sing; omega
  have hb0_mem4 : b0 ∈ H.filter fun b => 4 ≤ b.card := Finset.mem_filter.mpr ⟨hb0H, hb0_ge4⟩
  have hge4_eq_b0 : H.filter (fun b => 4 ≤ b.card) = {b0} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb0_mem4)
      (by rw [Finset.card_singleton]; omega)).symm
  have hrem_card3 : ∀ b ∈ H.erase b0, b.card = 3 := fun b hb => by
    have hbH := (Finset.mem_erase.mp hb).2
    have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (hH hbH)).2
    by_contra hne
    have hmem : b ∈ H.filter fun x => 4 ≤ x.card := Finset.mem_filter.mpr ⟨hbH, by omega⟩
    rw [hge4_eq_b0, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp hb).1 hmem
  have hb0_le4 : b0.card = 4 := by
    have hsum := sum_excess_bound hL H hH
    have hb05 := hL.hmax5 b0 (Finset.mem_filter.mp (hH hb0H)).1
    by_contra hne
    have hb0_5 : b0.card = 5 := by omega
    have hmem5 : b0 ∈ H.filter fun b => b.card = 5 := Finset.mem_filter.mpr ⟨hb0H, hb0_5⟩
    have := Finset.card_pos.mpr ⟨b0, hmem5⟩
    omega
  -- For every v ∈ b0, ((H.erase b0).filter (v ∈ ·)).card = 3!
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < b0.card)
  let K1 := (H.erase b0).filter fun a => v0 ∈ a
  have hK1_card3 : K1.card = 3 := by
    have hsum12 : 12 ≤ ∑ v ∈ b0, ((H.erase b0).filter fun a => v ∈ a).card := by
      have hcov_b0 : H.erase b0 ⊆ b0.biUnion (fun v => (H.erase b0).filter fun a => v ∈ a) := by
        intro a ha
        obtain ⟨v, hv⟩ := hsing_pw b0 hb0_sing a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1.symm
        exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
          Finset.mem_filter.mpr ⟨ha, (Finset.mem_inter.mp hv).2⟩⟩
      have hle := Finset.card_le_card hcov_b0
      rw [Finset.card_erase_of_mem hb0H, hH13] at hle
      exact hle.trans Finset.card_biUnion_le
    have hle3 : ∀ v ∈ b0, ((H.erase b0).filter fun a => v ∈ a).card ≤ 3 := fun v hv => by
      have hv4 := hd_le4 v
      have hsubv : insert b0 ((H.erase b0).filter fun a => v ∈ a) ⊆ H.filter fun a => v ∈ a := by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_filter.mpr ⟨hb0H, hv⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
            (Finset.mem_filter.mp ha).2⟩
      have hnotv : b0 ∉ (H.erase b0).filter fun a => v ∈ a := fun h =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have := Finset.card_le_card hsubv
      rw [Finset.card_insert_of_notMem hnotv] at this
      omega
    by_contra hne
    have hlt3 : ((H.erase b0).filter fun a => v0 ∈ a).card ≤ 2 := by
      have hK1eq : K1.card = ((H.erase b0).filter fun a => v0 ∈ a).card := rfl
      have := hle3 v0 hv0; omega
    have hsum_le11 : ∑ v ∈ b0, ((H.erase b0).filter fun a => v ∈ a).card ≤ 11 := by
      have h1 : ∑ v ∈ b0.erase v0, ((H.erase b0).filter fun a => v ∈ a).card ≤ ∑ _v ∈ b0.erase v0, 3 :=
        Finset.sum_le_sum fun v hv => hle3 v (Finset.mem_erase.mp hv).2
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv0, hb0_le4] at h1
      rw [← Finset.add_sum_erase _ _ hv0]
      omega
    omega
  -- Pigeonhole: (oddComps \ singles).card = 4 > 3 = K1.card → some Ck ∈ oddComps \ singles misses K1!
  let C0 := G.connectedComponentMk ⟨b0, hb0H⟩
  have hC0_in : C0 ∈ singles := by
    obtain ⟨C0', hC0's, hb0C0'⟩ := Finset.mem_biUnion.mp hb0_sing
    have hC0_eq : C0 = C0' := by
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hb0C0'
      have hx_eq : x = ⟨b0, hb0H⟩ := Subtype.ext heq
      have hxC := (Finset.mem_filter.mp hx).2
      rw [hx_eq] at hxC
      exact hxC
    exact hC0_eq ▸ hC0's
  let hitK1 := (oddComps \ singles).filter fun C => (K1 ∩ cFin C).Nonempty
  have hhitK1_le3 : hitK1.card ≤ 3 := by
    choose f hf using fun C (hC : C ∈ hitK1) => (Finset.mem_filter.mp hC).2
    have hinj : Set.InjOn (fun C => if hC : C ∈ hitK1 then f C hC else ∅) (hitK1 : Set Comp) := by
      intro C1 h1 C2 h2 heq
      simp only [Finset.mem_coe] at h1 h2; simp only [h1, h2, dif_pos] at heq
      by_contra hC12
      exact Finset.disjoint_left.mp (hcFin_disj C1 C2 hC12)
        (Finset.mem_inter.mp (hf C1 h1)).2 (heq ▸ (Finset.mem_inter.mp (hf C2 h2)).2)
    have hsub : hitK1.image (fun C => if hC : C ∈ hitK1 then f C hC else ∅) ⊆ K1 := by
      intro b hb; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
      simp only [hC, dif_pos]; exact (Finset.mem_inter.mp (hf C hC)).1
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans hK1_card3.le
  have hsub_os : singles ⊆ oddComps := Finset.filter_subset _ _
  have hdiff4 : (oddComps \ singles).card = 4 := by
    rw [Finset.card_sdiff_of_subset hsub_os, hodd_eq5, ← hsingBlocks_card, hsing_eq1]
  have hex_miss : ((oddComps \ singles) \ hitK1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    omega
  obtain ⟨Ck, hCk⟩ := hex_miss
  have hCk_os := (Finset.mem_sdiff.mp hCk).1
  have hCk_not := (Finset.mem_sdiff.mp hCk).2
  have hCk_odd := (Finset.mem_sdiff.mp hCk_os).1
  have hCk_neC0 : Ck ≠ C0 := fun he => (Finset.mem_sdiff.mp hCk_os).2 (he ▸ hC0_in)
  obtain ⟨B, hB⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hCk_odd).2.pos
  have hBH := hcFin_sub Ck hB
  have hB_ne_b0 : B ≠ b0 := fun he => by
    have hb0C0 : b0 ∈ cFin C0 := Finset.mem_image.mpr
      ⟨⟨b0, hb0H⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    exact Finset.disjoint_left.mp (hcFin_disj Ck C0 hCk_neC0) hB (he ▸ hb0C0)
  have hv0_not_B : v0 ∉ B := fun hv => hCk_not (Finset.mem_filter.mpr ⟨hCk_os,
    ⟨B, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hB_ne_b0, hBH⟩, hv⟩, hB⟩⟩⟩)
  let K4 := insert b0 K1
  have hK4_sub : K4 ⊆ H.filter fun a => v0 ∈ a := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨hb0H, hv0⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
        (Finset.mem_filter.mp ha).2⟩
  have hK4_card : K4.card = 4 := by
    have hnot : b0 ∉ K1 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    rw [Finset.card_insert_of_notMem hnot, hK1_card3]
  have hB_meet : ∀ a ∈ K4, (B ∩ a).Nonempty := fun a ha => by
    rcases Finset.mem_insert.mp ha with heq | ha
    · rw [heq]
      exact hsing_pw b0 hb0_sing B hBH hB_ne_b0.symm |>.mono fun _ hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
    · have haH := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
      let Ca := G.connectedComponentMk ⟨a, haH⟩
      have ha_mem : a ∈ cFin Ca := Finset.mem_image.mpr
        ⟨⟨a, haH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have hne : Ck ≠ Ca := fun he => hCk_not (Finset.mem_filter.mpr
        ⟨hCk_os, ⟨a, Finset.mem_inter.mpr ⟨ha, he ▸ ha_mem⟩⟩⟩)
      exact hcFin_meet Ck Ca hne B hB a ha_mem
  have hB4 := card_ge_hits_erase_v hL H hH v0 hK4_sub hv0_not_B hB_meet
  have hB3 := hrem_card3 B (Finset.mem_erase.mpr ⟨hB_ne_b0, hBH⟩)
  omega

private lemma eight_coloring_H4 {L : Space} (hL : Frame L) (h9 : 9 ≤ (L3 L).card) :
    ∃ c3 : ↑(L3 L) → Fin 8,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 8, ((L3 L).attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let K := L3 L
  let d := 16 - K.card
  have hK_le13 : K.card ≤ 13 := hL.hL3_hi
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm
          | exact True.intro⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq
          apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨8, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · have hpos : 1 ≤ U.ncard := Nat.pos_of_ne_zero hU0
        exact hle1.trans hpos
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩
            rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]
                  rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj
                  rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]
                    exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent :=
          iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntv := no_tutte_violator_H4 hL H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v
    rw [h] at h'
    exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq16 : W ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq16 v < eq16 (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq16 (partner v) < eq16 v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq16 v ≠ eq16 (partner v) := fun h => hpart_ne v (eq16.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h
      have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps8 : reps.card = 8 := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin 8 := Finset.equivFinOfCardEq hreps8
  let rep (v : W) : W := if eq16 v < eq16 (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq16 v ≠ eq16 (partner v) := fun h => hpart_ne v (eq16.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin 8 := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    have hcard_le2 : ({r, partner r} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans hcard_le2

end E19H3R1H4Red

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1

open Finset

def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    36 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 8 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    36 ≤ L.card →
    9 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 8, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = γ).card ≤ 2)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hmax5 hhas4 hn5 h36 hlo hhi hfull hnot5 _
  by_cases h8 : (L.filter fun b => 3 ≤ b.card).card ≤ 8
  · exact h1 L hsize hlin hcov hmax5 hhas4 hn5 h36 hlo h8 hfull hnot5
  have hL : E19H3R1H4Red.Frame L :=
    ⟨hsize, hlin, hcov, hmax5, hhas4, hn5, h36, hlo, hhi, hfull, hnot5⟩
  have h9' : 9 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
  have h9 : 9 ≤ (E19H3R1H4Red.L3 L).card := h9'
  obtain ⟨c3, hc3p, hc3c⟩ := E19H3R1H4Red.eight_coloring_H4 hL h9
  exact h2 L hsize hlin hcov hmax5 hhas4 hn5 h36 h9' hhi hfull
    ⟨c3, hc3p, fun γ => by
      refine le_trans (Finset.card_le_card_of_injOn (fun A => A) ?_ ?_) (hc3c γ)
      · intro A hA
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_attach, true_and] at hA ⊢
        exact hA
      · intro A1 _ A2 _ heq
        exact heq⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
