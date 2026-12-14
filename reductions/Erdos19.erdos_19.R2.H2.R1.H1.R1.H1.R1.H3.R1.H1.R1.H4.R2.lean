import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-!
# Reduction `Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R2`: finite canonical enumeration

Alternative to `.H4.R1` (which splits chromatically).  This reduction splits by the large-block
support: every input family reduces to a permutation image of one of finitely many canonical
dense big-line families, each of which admits a proper coloring of its implicit pair completion.
- `H1`: support exactly `12` (finite enumeration plus coloring, fused).
- `H2`: support exactly `13` (finite enumeration plus coloring, fused).
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2

open Finset
open scoped Classical

/-- Large blocks of a line family. -/
private def largeBlocks {n : Nat} (L : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  L.filter fun a => 3 ≤ a.card

/-- Uncovered pair-lines of a big-line family. -/
private def uncoveredPairLines (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  ((Finset.univ : Finset (Fin 13)).powersetCard 2).filter fun e =>
    ∀ A ∈ B, ¬ e ⊆ A

/-- Semantic pair-completion of a big-line family. -/
private def pairCompletion (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B ∪ uncoveredPairLines B

/-! ### Cost slice -/

private lemma sum_choose_two_eq {n : ℕ} (L : Finset (Finset (Fin n)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = n.choose 2 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hP_card : P.card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpw : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa hpb
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card hsub
    have := hlin a ha b hb hab
    omega
  have hunion : L.biUnion (fun a => a.powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hc⟩; exact hc
    · intro hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, hc⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

private lemma sum_excess_add_card {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, (a.card.choose 2 - 1) + L.card = n.choose 2 := by
  have hsum := sum_choose_two_eq L hsize hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  omega

private lemma div_cost_eq_choose_cost (a : Finset (Fin 13)) :
    a.card * (a.card - 1) / 2 - 1 = a.card.choose 2 - 1 := by
  rw [Nat.choose_two_right]

private lemma largeBlock_cost_eq_global_excess
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) :
    (∑ a ∈ largeBlocks L, (a.card.choose 2 - 1)) =
      ∑ a ∈ L, (a.card.choose 2 - 1) := by
  refine Finset.sum_subset (by intro x hx; exact (Finset.mem_filter.mp hx).1) ?_
  intro x hxL hxlarge
  have hlt3 : x.card < 3 := by
    by_contra hnot
    exact hxlarge (Finset.mem_filter.mpr ⟨hxL, Nat.le_of_not_gt hnot⟩)
  have hx2 := hsize x hxL
  have hcard2 : x.card = 2 := by omega
  simp [hcard2]

private theorem largeBlock_cost_le_23_of_card55
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard : 55 ≤ L.card) :
    (∑ a ∈ largeBlocks L, (a.card.choose 2 - 1)) ≤ 23 := by
  have hid := sum_excess_add_card L hsize hlin hcov
  have h78 : (13 : ℕ).choose 2 = 78 := by decide
  rw [h78] at hid
  rw [largeBlock_cost_eq_global_excess L hsize]
  omega

private theorem largeBlock_support_le_13 (L : Finset (Finset (Fin 13))) :
    ((largeBlocks L).biUnion id).card ≤ 13 := by
  simpa using Finset.card_le_univ ((largeBlocks L).biUnion id)

/-! ### Reconstruction -/

/-- The exact geometric reconstruction (unbundled hypotheses). -/
private theorem eq_largeBlocks_union_uncoveredPairLines
    {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    L = largeBlocks L ∪ uncoveredPairLines (largeBlocks L) := by
  classical
  ext e
  constructor
  · intro he
    rw [Finset.mem_union]
    by_cases hl : 3 ≤ e.card
    · left
      exact Finset.mem_filter.mpr ⟨he, hl⟩
    · right
      have hcard2 : e.card = 2 := by
        have h2 := hsize e he
        omega
      rw [uncoveredPairLines, Finset.mem_filter]
      constructor
      · simp [hcard2]
      · intro A hA hes
        have haL : A ∈ L := (Finset.mem_filter.mp hA).1
        have hne : e ≠ A := by
          intro heq
          rw [heq] at hcard2
          have := (Finset.mem_filter.mp hA).2
          omega
        have hinter : e ∩ A = e := Finset.inter_eq_left.mpr hes
        have hle := hlin e he A haL hne
        rw [hinter, hcard2] at hle
        omega
  · intro he
    rw [Finset.mem_union] at he
    rcases he with hl | hp
    · exact (Finset.mem_filter.mp hl).1
    · rw [uncoveredPairLines, Finset.mem_filter] at hp
      have hp2raw : e ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hp.1
      have hcard2 : e.card = 2 := by
        have : e ⊆ (Finset.univ : Finset (Fin 13)) ∧ e.card = 2 := by
          simpa using hp2raw
        exact this.2
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨a, haL, hai, haj⟩ := hcov i j hij
      have hpairsub : {i,j} ⊆ a := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hai
        · exact haj
      by_cases hla : 3 ≤ a.card
      · have haLarge : a ∈ largeBlocks L := Finset.mem_filter.mpr ⟨haL, hla⟩
        exfalso
        exact hp.2 a haLarge hpairsub
      · have hcarda : a.card = 2 := by
          have h2 := hsize a haL
          omega
        have heq : {i,j} = a :=
          Finset.eq_of_subset_of_card_le hpairsub (by omega)
        rw [heq]
        exact haL

/-! ### Equivariance -/

private theorem map_map_symm_eq (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
  ext v
  simp

private theorem uncoveredPairLines_image_equiv (e : Fin 13 ≃ Fin 13)
    (B : Finset (Finset (Fin 13))) :
    uncoveredPairLines (B.image (Finset.map e.toEmbedding)) =
      (uncoveredPairLines B).image (Finset.map e.toEmbedding) := by
  classical
  ext x
  constructor
  · intro hx
    rw [uncoveredPairLines, Finset.mem_filter] at hx
    let y := x.map e.symm.toEmbedding
    have hy2raw : y ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
      have hx2 : x ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hx.1
      have hxcard : x.card = 2 := by
        have : x ⊆ (Finset.univ : Finset (Fin 13)) ∧ x.card = 2 := by simpa using hx2
        exact this.2
      have hycard : y.card = 2 := by
        dsimp [y]
        rw [Finset.card_map]
        exact hxcard
      simp [hycard]
    have hyunc : ∀ A ∈ B, ¬ y ⊆ A := by
      intro A hA hysub
      have hmapsub : y.map e.toEmbedding ⊆ A.map e.toEmbedding :=
        (Finset.map_subset_map).mpr hysub
      have hxeq : y.map e.toEmbedding = x := by
        dsimp [y]
        exact map_map_symm_eq e x
      rw [hxeq] at hmapsub
      exact hx.2 (A.map e.toEmbedding) (Finset.mem_image.mpr ⟨A,hA,rfl⟩) hmapsub
    apply Finset.mem_image.mpr
    refine ⟨y, ?_, ?_⟩
    · rw [uncoveredPairLines, Finset.mem_filter]
      exact ⟨hy2raw, hyunc⟩
    · dsimp [y]
      exact map_map_symm_eq e x
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [uncoveredPairLines, Finset.mem_filter] at hy
    rw [uncoveredPairLines, Finset.mem_filter]
    constructor
    · have hy2 : y ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hy.1
      have hycard : y.card = 2 := by
        have : y ⊆ (Finset.univ : Finset (Fin 13)) ∧ y.card = 2 := by simpa using hy2
        exact this.2
      simp [Finset.card_map, hycard]
    · intro A' hA' hsub
      rw [Finset.mem_image] at hA'
      rcases hA' with ⟨A,hA,rfl⟩
      have hysub : y ⊆ A :=
        (Finset.map_subset_map (f := e.toEmbedding) (s₁ := y) (s₂ := A)).mp hsub
      exact hy.2 A hA hysub

private theorem pairCompletion_image_equiv (e : Fin 13 ≃ Fin 13)
    (B : Finset (Finset (Fin 13))) :
    pairCompletion (B.image (Finset.map e.toEmbedding)) =
      (pairCompletion B).image (Finset.map e.toEmbedding) := by
  unfold pairCompletion
  rw [uncoveredPairLines_image_equiv, Finset.image_union]

/-! ### Coloring transport -/

private theorem proper_coloring_transport_completion
    (e : Fin 13 ≃ Fin 13) (F L : Finset (Finset (Fin 13)))
    (hproper0 : ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ pairCompletion F → B ∈ pairCompletion F →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)
    (htrans : L = (pairCompletion F).image (Finset.map e.toEmbedding)) :
    ∃ cl : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := hproper0
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ L) :
      A.map e.symm.toEmbedding ∈ pairCompletion F := by
    have him : A ∈ (pairCompletion F).image (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp
    rwa [hback]
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

/-! ### Hypotheses (verbatim of planned reduction H1/H2) -/

def H1 : Prop := ∃ T : Finset (Finset (Finset (Fin 13))),
  (∀ F ∈ T, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
    6 ≤ F.card ∧ F.card ≤ 11 ∧ (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 ∧
    (F.biUnion id).card = 12) ∧
  (∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
    B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
  ∀ G : Finset (Finset (Fin 13)),
    (∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) →
    (∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1) →
    6 ≤ G.card → G.card ≤ 11 → (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23 →
    (G.biUnion id).card = 12 →
    ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding)

def H2 : Prop := ∃ T : Finset (Finset (Finset (Fin 13))),
  (∀ F ∈ T, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
    6 ≤ F.card ∧ F.card ≤ 11 ∧ (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 ∧
    (F.biUnion id).card = 13) ∧
  (∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
    B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
  ∀ G : Finset (Finset (Fin 13)),
    (∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) →
    (∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1) →
    6 ≤ G.card → G.card ≤ 11 → (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23 →
    (G.biUnion id).card = 13 →
    ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  classical
  intro h1 h2 L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  set G := largeBlocks L with hG
  -- validity of G
  have hGsz : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5 := by
    intro a ha
    have haL : a ∈ L := (Finset.mem_filter.mp ha).1
    exact ⟨(Finset.mem_filter.mp ha).2, hmax5 a haL⟩
  have hGlin : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hab
    exact hlin a ((Finset.mem_filter.mp ha).1) b ((Finset.mem_filter.mp hb).1) hab
  have hGcost : (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23 :=
    largeBlock_cost_le_23_of_card55 L hsize hlin hcov hcard55
  have hsup12 : 12 ≤ (G.biUnion id).card := hsupport12
  have hGsupp : (G.biUnion id).card = 12 ∨ (G.biUnion id).card = 13 := by
    have hle : (G.biUnion id).card ≤ 13 := largeBlock_support_le_13 L
    omega
  -- largeBlocks unfolds back to the filter form used in the input hypotheses
  have hGcard6 : 6 ≤ G.card := hm6
  have hGcard11 : G.card ≤ 11 := hm11
  -- dispatch on support
  rcases hGsupp with hs12 | hs13
  · obtain ⟨T, hTvalid, hTcolor, hTcover⟩ := h1
    obtain ⟨F, hFT, e, hGimg⟩ := hTcover G hGsz hGlin hGcard6 hGcard11 hGcost hs12
    have hcolorF := hTcolor F hFT
    -- completion coloring statement uses the same union expression as pairCompletion
    have hcomp : F ∪ ((Finset.univ.powersetCard 2).filter fun x => ∀ a ∈ F, ¬ x ⊆ a) =
        pairCompletion F := rfl
    rw [hcomp] at hcolorF
    -- L equals the image of completion F
    have hrecon : L = pairCompletion G :=
      eq_largeBlocks_union_uncoveredPairLines hsize hlin hcov
    have hcompimg : pairCompletion G = (pairCompletion F).image (Finset.map e.toEmbedding) := by
      rw [hGimg]
      exact pairCompletion_image_equiv e F
    have htrans : L = (pairCompletion F).image (Finset.map e.toEmbedding) := by
      rw [hrecon, hcompimg]
    exact proper_coloring_transport_completion e F L hcolorF htrans
  · obtain ⟨T, hTvalid, hTcolor, hTcover⟩ := h2
    obtain ⟨F, hFT, e, hGimg⟩ := hTcover G hGsz hGlin hGcard6 hGcard11 hGcost hs13
    have hcolorF := hTcolor F hFT
    have hcomp : F ∪ ((Finset.univ.powersetCard 2).filter fun x => ∀ a ∈ F, ¬ x ⊆ a) =
        pairCompletion F := rfl
    rw [hcomp] at hcolorF
    have hrecon : L = pairCompletion G :=
      eq_largeBlocks_union_uncoveredPairLines hsize hlin hcov
    have hcompimg : pairCompletion G = (pairCompletion F).image (Finset.map e.toEmbedding) := by
      rw [hGimg]
      exact pairCompletion_image_equiv e F
    have htrans : L = (pairCompletion F).image (Finset.map e.toEmbedding) := by
      rw [hrecon, hcompimg]
    exact proper_coloring_transport_completion e F L hcolorF htrans

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2
