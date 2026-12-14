import OMAReductions.R_Erdos101_erdos_101_R1_H1_R9
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos101.erdos_101.R1.H1.R9.H1.lean (via LTS Wiki)

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R1_H1_R9.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R1_H2_R5.H1,
-- solved in proofs/Erdos101.erdos_101.R1.H2.R5.H1.lean (LTS 46a8ec2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46a8ec253e07c0e5272ef27311b2b7180b4480b3/proofs/Erdos101.erdos_101.R1.H2.R5.H1.lean (via LTS Wiki)

namespace OMA.P_Erdos101_erdos_101_R1_H2_R5_H1

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- For any 4-element subset `A ⊆ S`, `16 * |{SL ⊆ S | |SL ∩ A| = 2}| = 6 * 2^|S|`. -/
private lemma card_powerset_inter_eq_two {α : Type*} [DecidableEq α] (S A : Finset α)
    (hAS : A ⊆ S) (hA4 : A.card = 4) :
    16 * (S.powerset.filter (fun SL => (SL ∩ A).card = 2)).card = 6 * S.powerset.card := by
  let F := S.powerset.filter (fun SL => (SL ∩ A).card = 2)
  let G := (A.powersetCard 2) ×ˢ (S \ A).powerset
  have hcard_eq : F.card = G.card := by
    refine Finset.card_bij (fun SL _ => (SL ∩ A, SL \ A)) ?_ ?_ ?_
    · intro SL hSL
      obtain ⟨hSLsub, hcard2⟩ := Finset.mem_filter.mp hSL
      have hSLsub' : SL ⊆ S := Finset.mem_powerset.mp hSLsub
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard2⟩,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSLsub' (Finset.Subset.refl A))⟩
    · intro SL1 _ SL2 _ heq
      have h1 : SL1 ∩ A = SL2 ∩ A := congrArg Prod.fst heq
      have h2 : SL1 \ A = SL2 \ A := congrArg Prod.snd heq
      ext x
      by_cases hxA : x ∈ A
      · have : x ∈ SL1 ∩ A ↔ x ∈ SL2 ∩ A := by rw [h1]
        simpa [hxA] using this
      · have : x ∈ SL1 \ A ↔ x ∈ SL2 \ A := by rw [h2]
        simpa [hxA] using this
    · intro ⟨X, Y⟩ hXY
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
      obtain ⟨hXA, hX2⟩ := Finset.mem_powersetCard.mp hX
      have hYSA : Y ⊆ S \ A := Finset.mem_powerset.mp hY
      have hdisjYA : ∀ x, x ∈ Y → x ∉ A := fun x hxY hxA => (Finset.mem_sdiff.mp (hYSA hxY)).2 hxA
      refine ⟨X ∪ Y, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hXA.trans hAS) (hYSA.trans Finset.sdiff_subset)), ?_⟩
        have hinter : (X ∪ Y) ∩ A = X := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact hxX; exact absurd hxA (hdisjYA x hxY),
            fun hxX => ⟨Or.inl hxX, hXA hxX⟩⟩
        rw [hinter, hX2]
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact hxX; exact absurd hxA (hdisjYA x hxY),
            fun hxX => ⟨Or.inl hxX, hXA hxX⟩⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact absurd (hXA hxX) hxA; exact hxY,
            fun hxY => ⟨Or.inr hxY, hdisjYA x hxY⟩⟩
  have hsdiff : (S \ A).card = S.card - 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hA4]
  rw [hcard_eq, Finset.card_product, Finset.card_powersetCard, hA4, Finset.card_powerset,
      Finset.card_powerset, hsdiff]
  have hS4 : 4 ≤ S.card := by rw [← hA4]; exact Finset.card_le_card hAS
  have hpow : 16 * 2 ^ (S.card - 4) = 2 ^ S.card := by
    calc 16 * 2 ^ (S.card - 4) = 2 ^ 4 * 2 ^ (S.card - 4) := by norm_num
      _ = 2 ^ (4 + (S.card - 4)) := (pow_add 2 4 (S.card - 4)).symm
      _ = 2 ^ S.card := by rw [Nat.add_sub_of_le hS4]
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hchoose]
  calc 16 * (6 * 2 ^ (S.card - 4)) = 6 * (16 * 2 ^ (S.card - 4)) := by ring
    _ = 6 * 2 ^ S.card := by rw [hpow]

/-- Abstract greedy degree-pruning induction on any `(2,2)`-bipartite incidence system. -/
private lemma prune_bipartite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (inc : α → β → Prop) [∀ a b, Decidable (inc a b)] (t : ℝ) (ht : 0 ≤ t) :
    ∀ k : ℕ, ∀ (SL SR : Finset α) (B0 : Finset β),
      SL.card + SR.card = k →
      Disjoint SL SR →
      (∀ L ∈ B0, (SL.filter (fun p => inc p L)).card = 2 ∧ (SR.filter (fun p => inc p L)).card = 2) →
      ∃ (SL' SR' : Finset α) (B' : Finset β),
        SL' ⊆ SL ∧ SR' ⊆ SR ∧ B' ⊆ B0 ∧
        (B0.card : ℝ) ≤ (B'.card : ℝ) + ((SL.card + SR.card - (SL'.card + SR'.card) : ℕ) : ℝ) * t ∧
        (∀ L ∈ B', (SL'.filter (fun p => inc p L)).card = 2 ∧ (SR'.filter (fun p => inc p L)).card = 2) ∧
        (∀ p ∈ SL' ∪ SR', t ≤ ((B'.filter (fun L => inc p L)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro SL SR B0 hk hdisj h22
    by_cases hall : ∀ p ∈ SL ∪ SR, t ≤ ((B0.filter (fun L => inc p L)).card : ℝ)
    · refine ⟨SL, SR, B0, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, ?_, h22, hall⟩
      simp
    · have hex : ∃ p ∈ SL ∪ SR, ((B0.filter (fun L => inc p L)).card : ℝ) < t := by
        by_contra hno
        exact hall fun p hp => not_lt.mp fun hlt => hno ⟨p, hp, hlt⟩
      obtain ⟨p, hpU, hpdeg⟩ := hex
      let SL1 := SL.erase p
      let SR1 := SR.erase p
      let B1 := B0.filter (fun L => ¬ inc p L)
      have hdisj1 : Disjoint SL1 SR1 :=
        Finset.disjoint_left.mpr fun x hxL hxR =>
          Finset.disjoint_left.mp hdisj (Finset.erase_subset p SL hxL) (Finset.erase_subset p SR hxR)
      have hcard1 : SL1.card + SR1.card + 1 = SL.card + SR.card := by
        dsimp only [SL1, SR1]
        rcases Finset.mem_union.mp hpU with hpL | hpR
        · have hpnotR : p ∉ SR := Finset.disjoint_left.mp hdisj hpL
          rw [Finset.card_erase_of_mem hpL, Finset.erase_eq_of_notMem hpnotR]
          have : 1 ≤ SL.card := Finset.one_le_card.mpr ⟨p, hpL⟩
          omega
        · have hpnotL : p ∉ SL := Finset.disjoint_right.mp hdisj hpR
          rw [Finset.erase_eq_of_notMem hpnotL, Finset.card_erase_of_mem hpR]
          have : 1 ≤ SR.card := Finset.one_le_card.mpr ⟨p, hpR⟩
          omega
      have h22_1 : ∀ L ∈ B1,
          (SL1.filter (fun q => inc q L)).card = 2 ∧ (SR1.filter (fun q => inc q L)).card = 2 := by
        intro L hL
        obtain ⟨hLB0, hpnotL⟩ := Finset.mem_filter.mp hL
        have heqL : SL1.filter (fun q => inc q L) = SL.filter (fun q => inc q L) := by
          ext q; simp only [SL1, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hq⟩, hqL⟩ => ⟨hq, hqL⟩, fun ⟨hq, hqL⟩ => ⟨⟨fun h => hpnotL (h ▸ hqL), hq⟩, hqL⟩⟩
        have heqR : SR1.filter (fun q => inc q L) = SR.filter (fun q => inc q L) := by
          ext q; simp only [SR1, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hq⟩, hqL⟩ => ⟨hq, hqL⟩, fun ⟨hq, hqL⟩ => ⟨⟨fun h => hpnotL (h ▸ hqL), hq⟩, hqL⟩⟩
        rw [heqL, heqR]; exact h22 L hLB0
      obtain ⟨SL', SR', B', hSL', hSR', hB', hBcard, h22', hdeg'⟩ :=
        ih (SL1.card + SR1.card) (by omega) SL1 SR1 B1 rfl hdisj1 h22_1
      refine ⟨SL', SR', B', hSL'.trans (Finset.erase_subset p SL), hSR'.trans (Finset.erase_subset p SR),
        hB'.trans (Finset.filter_subset _ _), ?_, h22', hdeg'⟩
      have hsplitB : (B0.filter (fun L => inc p L)).card + B1.card = B0.card :=
        Finset.card_filter_add_card_filter_not (s := B0) (p := fun L => inc p L)
      have hB0_le : (B0.card : ℝ) ≤ (B1.card : ℝ) + t := by
        have hR : ((B0.filter (fun L => inc p L)).card : ℝ) + (B1.card : ℝ) = (B0.card : ℝ) := by
          exact_mod_cast hsplitB
        linarith
      have hle_sum : SL'.card + SR'.card ≤ SL1.card + SR1.card :=
        Nat.add_le_add (Finset.card_le_card hSL') (Finset.card_le_card hSR')
      have hdiff_nat : SL.card + SR.card - (SL'.card + SR'.card) =
          (SL1.card + SR1.card - (SL'.card + SR'.card)) + 1 := by omega
      have hdiff_R : ((SL.card + SR.card - (SL'.card + SR'.card) : ℕ) : ℝ) =
          ((SL1.card + SR1.card - (SL'.card + SR'.card) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdiff_nat
      rw [hdiff_R]
      linarith

/-- Master abstract `(2, 2)`-bipartition + `3η/16` min-degree pruning theorem! -/
private lemma abstract_bipartite_prune {α β : Type*} [DecidableEq α] [DecidableEq β]
    (inc : α → β → Prop) [∀ a b, Decidable (inc a b)]
    (S : Finset α) (B : Finset β) (η : ℝ) (hη : 0 < η)
    (hB4 : ∀ L ∈ B, (S.filter (fun p => inc p L)).card = 4)
    (hBcard : η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ)) :
    ∃ (SL SR : Finset α) (B' : Finset β),
      SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
      (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SL.filter (fun p => inc p L)).card = 2 ∧
        (SR.filter (fun p => inc p L)).card = 2) ∧
      (∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => inc p L)).card : ℝ)) := by
  let good : Finset α → Finset β :=
    fun SL => B.filter (fun L => (SL.filter (fun p => inc p L)).card = 2)
  have hsum_count : 16 * ∑ SL ∈ S.powerset, (good SL).card = 6 * S.powerset.card * B.card := by
    have hswap : ∑ SL ∈ S.powerset, (good SL).card =
        ∑ L ∈ B, (S.powerset.filter (fun SL => (SL ∩ S.filter (fun p => inc p L)).card = 2)).card := by
      have hL : ∀ SL ∈ S.powerset, (good SL).card =
          ∑ L ∈ B, if (SL ∩ S.filter (fun p => inc p L)).card = 2 then 1 else 0 := by
        intro SL hSL
        have hSLsub : SL ⊆ S := Finset.mem_powerset.mp hSL
        rw [← Finset.card_filter]
        congr 1; ext L; simp only [good, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have heq : SL.filter (fun p => inc p L) = SL ∩ S.filter (fun p => inc p L) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨hp, hpL⟩ => ⟨hp, hSLsub hp, hpL⟩, fun ⟨hp, _, hpL⟩ => ⟨hp, hpL⟩⟩
        rw [heq]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    have heach : ∀ L ∈ B,
        16 * (S.powerset.filter (fun SL => (SL ∩ S.filter (fun p => inc p L)).card = 2)).card =
        6 * S.powerset.card := fun L hL =>
      card_powerset_inter_eq_two S (S.filter (fun p => inc p L)) (Finset.filter_subset _ _) (hB4 L hL)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]; ring
  have hne : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset S⟩
  obtain ⟨SL0, hSL0_mem, hSL0_ge⟩ : ∃ SL0 ∈ S.powerset, 6 * B.card ≤ 16 * (good SL0).card := by
    by_contra hall
    have hlt : ∀ SL ∈ S.powerset, 16 * (good SL).card < 6 * B.card := fun SL hSL =>
      lt_of_not_ge fun hge => hall ⟨SL, hSL, hge⟩
    have hsum_lt : ∑ SL ∈ S.powerset, 16 * (good SL).card < ∑ _SL ∈ S.powerset, (6 * B.card) :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum_count] at hsum_lt
    have : S.powerset.card * (6 * B.card) = 6 * S.powerset.card * B.card := by ring
    omega
  have hSL0_sub : SL0 ⊆ S := Finset.mem_powerset.mp hSL0_mem
  let SR0 := S \ SL0
  let B0 := good SL0
  have hdisj0 : Disjoint SL0 SR0 := Finset.disjoint_sdiff
  have h22_0 : ∀ L ∈ B0,
      (SL0.filter (fun p => inc p L)).card = 2 ∧ (SR0.filter (fun p => inc p L)).card = 2 := by
    intro L hL
    obtain ⟨hLB, hL2⟩ := Finset.mem_filter.mp hL
    refine ⟨hL2, ?_⟩
    have hunion : SL0.filter (fun p => inc p L) ∪ SR0.filter (fun p => inc p L) = S.filter (fun p => inc p L) := by
      ext p; simp only [SR0, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hp, hpL⟩ | ⟨⟨hp, _⟩, hpL⟩)
        · exact ⟨hSL0_sub hp, hpL⟩
        · exact ⟨hp, hpL⟩
      · rintro ⟨hp, hpL⟩
        by_cases h : p ∈ SL0
        · exact Or.inl ⟨h, hpL⟩
        · exact Or.inr ⟨⟨hp, h⟩, hpL⟩
    have hdisjF : Disjoint (SL0.filter (fun p => inc p L)) (SR0.filter (fun p => inc p L)) :=
      Finset.disjoint_left.mpr fun x hxL hxR =>
        Finset.disjoint_left.mp hdisj0 (Finset.mem_filter.mp hxL).1 (Finset.mem_filter.mp hxR).1
    have hsum4 : (SL0.filter (fun p => inc p L)).card + (SR0.filter (fun p => inc p L)).card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisjF, hunion, hB4 L hLB]
    omega
  set t : ℝ := (3 * η / 16) * (S.card : ℝ)
  have ht : 0 ≤ t := by positivity
  obtain ⟨SL', SR', B', hSL', hSR', hB', hBprune, h22', hdeg'⟩ :=
    prune_bipartite inc t ht (SL0.card + SR0.card) SL0 SR0 B0 rfl hdisj0 h22_0
  have hsumS : SL0.card + SR0.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj0, Finset.union_sdiff_of_subset hSL0_sub]
  have hB0_ge : (3 * η / 8) * (S.card : ℝ) ^ 2 ≤ (B0.card : ℝ) := by
    have hR : 6 * (B.card : ℝ) ≤ 16 * (B0.card : ℝ) := by exact_mod_cast hSL0_ge
    linarith
  have hdiff_le : ((SL0.card + SR0.card - (SL'.card + SR'.card) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (show SL0.card + SR0.card - (SL'.card + SR'.card) ≤ S.card by omega)
  have hB'_ge : (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
    have hmul : ((SL0.card + SR0.card - (SL'.card + SR'.card) : ℕ) : ℝ) * t ≤ (S.card : ℝ) * t :=
      mul_le_mul_of_nonneg_right hdiff_le ht
    have hSt : (S.card : ℝ) * t = (3 * η / 16) * (S.card : ℝ) ^ 2 := by dsimp [t]; ring
    linarith
  have hdisj' : Disjoint SL' SR' :=
    Finset.disjoint_left.mpr fun x hxL hxR =>
      Finset.disjoint_left.mp hdisj0 (hSL' hxL) (hSR' hxR)
  exact ⟨SL', SR', B', hSL'.trans hSL0_sub, hSR'.trans Finset.sdiff_subset,
    hdisj', hB'.trans (Finset.filter_subset _ _), hB'_ge, h22', hdeg'⟩

private theorem h1_85600 :
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
      0 < η →
      (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
      η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      ∃ (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
        SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
        (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
        (∀ L ∈ B',
          (SL.filter (fun p => p ∈ L)).card = 2 ∧
          (SR.filter (fun p => p ∈ L)).card = 2) ∧
        (∀ p ∈ SL ∪ SR,
          (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro S B η hη hB4 hBcard
  exact abstract_bipartite_prune (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
    S B η hη hB4 hBcard

end OMA.P_Erdos101_erdos_101_R1_H2_R5_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R9.H1 :=
  OMA.P_Erdos101_erdos_101_R1_H2_R5_H1.h1_85600
