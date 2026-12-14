import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

/-! Match disjoint large blocks into color classes and absorb edges at the two cone vertices. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private lemma L2_pair_card {L : Finset (Finset (Fin 12))} {e : Finset (Fin 12)}
    (he : e ∈ L.filter fun a => a.card = 2) : e.card = 2 :=
  (Finset.mem_filter.mp he).2

private lemma mem_L2_of_not_W (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v)
    (hu : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    ({u, v} : Finset (Fin 12)) ∈ L.filter fun e => e.card = 2 := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have hge2 : 2 ≤ e.card := hsize e heL
  have hlt3 : ¬ 3 ≤ e.card := by
    intro h3
    exact hu (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heL, h3⟩, hue⟩)
  have he2 : e.card = 2 := by omega
  have heq : e = ({u, v} : Finset (Fin 12)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hxn
      have hsub : insert u (insert v {x}) ⊆ e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hxc1 : x ≠ u := fun h => hxn (by simp [h])
      have hxc2 : x ≠ v := fun h => hxn (by simp [h])
      have h3 : (insert u (insert v {x}) : Finset (Fin 12)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxc2.symm]
        · simp [huv, hxc1.symm]
      have := Finset.card_le_card hsub
      omega
    · rw [Finset.card_pair huv]; omega
  rw [← heq]
  exact Finset.mem_filter.mpr ⟨heL, he2⟩

private lemma deg2_cone_eq_11 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c : Fin 12} (hc : c ∉ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    (L.filter fun e => e.card = 2 ∧ c ∈ e).card = 11 := by
  have himg : (Finset.univ.erase c).image (fun v : Fin 12 => ({c, v} : Finset (Fin 12))) =
      L.filter fun e => e.card = 2 ∧ c ∈ e := by
    ext e
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter]
    constructor
    · rintro ⟨v, hvc, rfl⟩
      have hmem := mem_L2_of_not_W L hsize hcov hvc.symm hc
      obtain ⟨heL, he2⟩ := Finset.mem_filter.mp hmem
      exact ⟨heL, he2, by simp⟩
    · rintro ⟨heL, he2, hce⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hce
      rcases hce with rfl | rfl
      · exact ⟨v, huv.symm, rfl⟩
      · exact ⟨u, huv, Finset.pair_comm _ u⟩
  rw [← himg, Finset.card_image_of_injOn]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  · intro u hu v hv heq
    have huc : u ≠ c := (Finset.mem_erase.mp hu).1
    have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
    dsimp only at heq
    have huin : u ∈ ({c, v} : Finset (Fin 12)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at huin
    rcases huin with rfl | rfl
    · exact absurd rfl huc
    · rfl

private lemma deg2_le_9_of_mem_W (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {w : Fin 12} (hw : w ∈ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 9 := by
  obtain ⟨b, hb3, hwb⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hbL, hbcard⟩ := Finset.mem_filter.mp hb3
  let nbrs := (L.filter fun e => e.card = 2 ∧ w ∈ e).biUnion (fun e => e.erase w)
  have hcard_eq : (L.filter fun e => e.card = 2 ∧ w ∈ e).card = nbrs.card := by
    have hinj : ∀ e ∈ L.filter fun e => e.card = 2 ∧ w ∈ e, (e.erase w).card = 1 := by
      intro e he
      obtain ⟨_, he2, hwe⟩ := Finset.mem_filter.mp he
      rw [Finset.card_erase_of_mem hwe, he2]
    have hdisj : (L.filter fun e => e.card = 2 ∧ w ∈ e : Set (Finset (Fin 12))).PairwiseDisjoint
        (fun e => e.erase w) := by
      intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨he₁L, he₁2, hw₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂L, he₂2, hw₂⟩ := Finset.mem_filter.mp he₂
      have hzw : z ≠ w := (Finset.mem_erase.mp hz₁).1
      have hz₁e : z ∈ e₁ := (Finset.mem_erase.mp hz₁).2
      have hz₂e : z ∈ e₂ := (Finset.mem_erase.mp hz₂).2
      have h2sub : ({w, z} : Finset (Fin 12)) ⊆ e₁ ∩ e₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have := hlin e₁ he₁L e₂ he₂L hne
      have h2le := Finset.card_le_card h2sub
      rw [Finset.card_pair hzw.symm] at h2le
      omega
    have := Finset.card_biUnion hdisj
    rw [Finset.sum_congr rfl hinj, Finset.sum_const, smul_eq_mul, mul_one] at this
    exact this.symm
  have hsub : nbrs ⊆ Finset.univ.erase w \ b.erase w := by
    intro z hz
    obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨heL, he2, hwe⟩ := Finset.mem_filter.mp he
    have hzw : z ≠ w := (Finset.mem_erase.mp hze).1
    have hze' : z ∈ e := (Finset.mem_erase.mp hze).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ _⟩, ?_⟩
    intro hzb
    have hzb' : z ∈ b := (Finset.mem_erase.mp hzb).2
    have hne_eb : e ≠ b := by intro h; rw [h] at he2; omega
    have h2sub : ({w, z} : Finset (Fin 12)) ⊆ e ∩ b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have := hlin e heL b hbL hne_eb
    have h2le := Finset.card_le_card h2sub
    rw [Finset.card_pair hzw.symm] at h2le
    omega
  have hdiff : (Finset.univ.erase w \ b.erase w).card ≤ 9 := by
    have hb_sub : b.erase w ⊆ Finset.univ.erase w := Finset.erase_subset_erase w (Finset.subset_univ b)
    rw [Finset.card_sdiff_of_subset hb_sub, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (show w ∈ b from hwb)]
    omega
  exact hcard_eq ▸ (Finset.card_le_card hsub).trans hdiff

private lemma deg3_le_4 (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (v : Fin 12) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set W := L3.biUnion id
  set Fv := L3.filter fun b => v ∈ b
  by_cases hv : v ∈ W
  · have hsum_le : ∑ b ∈ Fv, (b.erase v).card ≤ (W.erase v).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro z hz
        obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
        have hzv : z ≠ v := (Finset.mem_erase.mp hzb).1
        have hzb' : z ∈ b := (Finset.mem_erase.mp hzb).2
        have hbL3 : b ∈ L3 := (Finset.mem_filter.mp hb).1
        exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_biUnion.mpr ⟨b, hbL3, hzb'⟩⟩
      · intro b₁ hb₁ b₂ hb₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have hb₁L3 : b₁ ∈ L3 := (Finset.mem_filter.mp hb₁).1
        have hv₁ : v ∈ b₁ := (Finset.mem_filter.mp hb₁).2
        have hb₂L3 : b₂ ∈ L3 := (Finset.mem_filter.mp hb₂).1
        have hv₂ : v ∈ b₂ := (Finset.mem_filter.mp hb₂).2
        have hzv : z ≠ v := (Finset.mem_erase.mp hz₁).1
        have hz₁' : z ∈ b₁ := (Finset.mem_erase.mp hz₁).2
        have hz₂' : z ∈ b₂ := (Finset.mem_erase.mp hz₂).2
        have hsub : ({v, z} : Finset (Fin 12)) ⊆ b₁ ∩ b₂ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
        have hle1 := hlin b₁ (Finset.mem_filter.mp hb₁L3).1 b₂ (Finset.mem_filter.mp hb₂L3).1 hne
        have h2le := Finset.card_le_card hsub
        rw [Finset.card_pair hzv.symm] at h2le
        omega
    have hge2 : ∀ b ∈ Fv, 2 ≤ (b.erase v).card := by
      intro b hb
      have hbL3 := (Finset.mem_filter.mp hb).1
      have hvb := (Finset.mem_filter.mp hb).2
      have h3 := (Finset.mem_filter.mp hbL3).2
      rw [Finset.card_erase_of_mem hvb]
      omega
    have h2mul : 2 * Fv.card ≤ ∑ b ∈ Fv, (b.erase v).card := by
      calc 2 * Fv.card = ∑ _ ∈ Fv, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ Fv, (b.erase v).card := Finset.sum_le_sum hge2
    have hW9 : (W.erase v).card = 9 := by
      rw [Finset.card_erase_of_mem hv, hw10]
    omega
  · have hzero : Fv = ∅ := by
      ext b; simp only [Fv, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hbL3 hvb
      exact hv (Finset.mem_biUnion.mpr ⟨b, hbL3, hvb⟩)
    rw [hzero, Finset.card_empty]; omega

private lemma L3_card_le_13 (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10) :
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set W := L3.biUnion id
  have h3le : 3 * L3.card ≤ ∑ b ∈ L3, b.card := by
    calc 3 * L3.card = ∑ _ ∈ L3, 3 := by simp [mul_comm]
      _ ≤ ∑ b ∈ L3, b.card := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
  have hswap : ∑ b ∈ L3, b.card = ∑ v ∈ W, (L3.filter fun b => v ∈ b).card := by
    trans ∑ b ∈ L3, ∑ v ∈ W, (if v ∈ b then 1 else 0)
    · apply Finset.sum_congr rfl; intro b hb
      have hsub : b ⊆ W := fun v hv => Finset.mem_biUnion.mpr ⟨b, hb, hv⟩
      simp [Finset.inter_eq_right.mpr hsub]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      simp [Finset.sum_boole]
  have hle40 : ∑ v ∈ W, (L3.filter fun b => v ∈ b).card ≤ 40 := by
    calc ∑ v ∈ W, (L3.filter fun b => v ∈ b).card
        ≤ ∑ _ ∈ W, 4 := Finset.sum_le_sum fun v _ => deg3_le_4 L hlin hw10 v
      _ = 40 := by simp [W, hw10]
  omega

private lemma sum_ex_le_30 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hLcard : 36 ≤ L.card) :
    ∑ b ∈ L.filter fun b => 3 ≤ b.card, (b.card.choose 2 - 1) ≤ 30 := by
  set P2 := (Finset.univ : Finset (Fin 12)).powersetCard 2
  have hP2card : P2.card = 66 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hpart : P2 = L.biUnion (fun b => b.powersetCard 2) := by
    ext p
    simp only [P2, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hp2
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hp2
      obtain ⟨b, hbL, hib, hjb⟩ := hcov i j hij
      refine ⟨b, hbL, ?_, Finset.card_pair hij⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rintro ⟨b, _, _, hpc⟩; exact hpc
  have hdisj : (L : Set (Finset (Fin 12))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpa' := Finset.mem_powersetCard.mp hpa
    have hpb' := Finset.mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa'.1 hpb'.1
    have := hlin a ha b hb hne
    have := Finset.card_le_card hsub
    omega
  have hsum66 : 66 = ∑ b ∈ L, b.card.choose 2 := by
    rw [← hP2card, hpart, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.card_powersetCard]
  have hsplit : L = (L.filter fun b => b.card = 2) ∪ (L.filter fun b => 3 ≤ b.card) := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hbL; have := hsize b hbL; by_cases h3 : 3 ≤ b.card <;> [exact Or.inr ⟨hbL, h3⟩; exact Or.inl ⟨hbL, by omega⟩]
    · rintro (⟨hbL, _⟩ | ⟨hbL, _⟩) <;> exact hbL
  have hdisjL : Disjoint (L.filter fun b => b.card = 2) (L.filter fun b => 3 ≤ b.card) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hLsum : L.card = (L.filter fun b => b.card = 2).card + (L.filter fun b => 3 ≤ b.card).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint hdisjL
  have hsum_split : ∑ b ∈ L, b.card.choose 2 =
      (L.filter fun b => b.card = 2).card + ∑ b ∈ L.filter fun b => 3 ≤ b.card, b.card.choose 2 := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisjL]
    congr 1
    trans ∑ _ ∈ L.filter fun b => b.card = 2, 1
    · apply Finset.sum_congr rfl; intro b hb
      rw [(Finset.mem_filter.mp hb).2]; decide
    · simp
  have hge1 : ∀ b ∈ L.filter fun b => 3 ≤ b.card, 1 ≤ b.card.choose 2 := by
    intro b hb
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
    calc 1 ≤ 3 := by omega
      _ = Nat.choose 3 2 := by decide
      _ ≤ b.card.choose 2 := Nat.choose_le_choose 2 h3
  have hex_add : ∑ b ∈ L.filter fun b => 3 ≤ b.card, (b.card.choose 2 - 1) +
      (L.filter fun b => 3 ≤ b.card).card =
      ∑ b ∈ L.filter fun b => 3 ≤ b.card, b.card.choose 2 := by
    trans ∑ b ∈ L.filter fun b => 3 ≤ b.card, ((b.card.choose 2 - 1) + 1)
    · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    · apply Finset.sum_congr rfl; intro b hb
      have := hge1 b hb; omega
  omega

set_option maxHeartbeats 4000000 in
private lemma exists_mdisj_coloring (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hm4 : 4 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (hno2 : ¬ ∃ c2 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c2 A ≠ c2 B) :
    ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      3 ≤ k ∧ k ≤ 10 ∧
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c : Fin k, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2) ∧
      (∀ c : Fin k, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9) ∧
      (Finset.univ.filter fun c : Fin k =>
        9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set W := L3.biUnion id
  set Edisj := (L3.powersetCard 2).filter fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  set validM := Edisj.powerset.filter fun M => ∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → Disjoint P Q
  have hvalid_ne : validM.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨M, hMvalid, hMmax⟩ := Finset.exists_max_image validM Finset.card hvalid_ne
  have hMsub : M ⊆ Edisj := Finset.mem_powerset.mp (Finset.mem_filter.mp hMvalid).1
  have hMdisj : ∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → Disjoint P Q := (Finset.mem_filter.mp hMvalid).2
  set paired := M.biUnion id
  set K := L3 \ paired
  have hpaired_sub : paired ⊆ L3 := by
    intro A hA
    obtain ⟨P, hPM, hAP⟩ := Finset.mem_biUnion.mp hA
    have hPE := Finset.mem_filter.mp (hMsub hPM)
    exact (Finset.mem_powersetCard.mp hPE.1).1 hAP
  have hpaired_card : paired.card = 2 * M.card := by
    calc
      paired.card = ∑ P ∈ M, P.card :=
        Finset.card_biUnion (s := M) (t := id) hMdisj
      _ = ∑ _ ∈ M, 2 := by
        apply Finset.sum_congr rfl
        intro P hP
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hMsub hP)).1).2
      _ = 2 * M.card := by simp [mul_comm]
  have hL3_split : L3.card = 2 * M.card + K.card := by
    rw [← hpaired_card, ← Finset.card_sdiff_add_card_eq_card hpaired_sub]
    simp [K, add_comm]
  have hK_clique : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty := by
    intro A hAK B hBK hne
    by_contra hnot
    have hdisjAB : Disjoint A B := Finset.not_nonempty_iff_eq_empty.mp hnot |> Finset.disjoint_iff_inter_eq_empty.mpr
    let P := ({A, B} : Finset (Finset (Fin 12)))
    have hAL3 : A ∈ L3 := (Finset.mem_sdiff.mp hAK).1
    have hBL3 : B ∈ L3 := (Finset.mem_sdiff.mp hBK).1
    have hAnP : A ∉ paired := (Finset.mem_sdiff.mp hAK).2
    have hBnP : B ∉ paired := (Finset.mem_sdiff.mp hBK).2
    have hPE : P ∈ Edisj := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
      · intro X hX; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> assumption
      · intro X hX Y hY hXY
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hXY
        · exact hdisjAB
        · exact hdisjAB.symm
        · exact absurd rfl hXY
    have hPnM : P ∉ M := fun h => hAnP (Finset.mem_biUnion.mpr ⟨P, h, by simp [P]⟩)
    have hM' : insert P M ∈ validM := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hPE, hMsub⟩), ?_⟩
      intro Q₁ hQ₁ Q₂ hQ₂ hQne
      have hdisjPQ : ∀ Q ∈ M, Disjoint P Q := by
        intro Q hQM
        rw [Finset.disjoint_left]
        intro X hXP hXQ
        have hXPd : X ∈ paired := Finset.mem_biUnion.mpr ⟨Q, hQM, hXQ⟩
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hXP
        rcases hXP with rfl | rfl <;> contradiction
      simp only [Finset.mem_insert] at hQ₁ hQ₂
      rcases hQ₁ with rfl | hQ₁ <;> rcases hQ₂ with rfl | hQ₂
      · exact absurd rfl hQne
      · exact hdisjPQ Q₂ hQ₂
      · exact (hdisjPQ Q₁ hQ₁).symm
      · exact hMdisj Q₁ hQ₁ Q₂ hQ₂ hQne
    have hle := hMmax (insert P M) hM'
    rw [Finset.card_insert_of_notMem hPnM] at hle
    omega
  have hK_le7 : K.card ≤ 7 := by
    by_contra hK8
    have h8K : 8 ≤ K.card := by omega
    by_cases hv4 : ∃ v ∈ W, 4 ≤ (K.filter fun b => v ∈ b).card
    · obtain ⟨v, hvW, hv4'⟩ := hv4
      set Kv := K.filter fun b => v ∈ b
      have hKv4 : Kv.card = 4 := by
        have hsub : Kv ⊆ L3.filter fun b => v ∈ b := Finset.filter_subset_filter _ (Finset.sdiff_subset)
        have := (Finset.card_le_card hsub).trans (deg3_le_4 L hlin hw10 v)
        omega
      set Krem := K \ Kv
      have hKrem4 : 4 ≤ Krem.card := by
        have : Kv ⊆ K := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset this]
        omega
      obtain ⟨K4, hK4sub, hK4card⟩ := Finset.exists_subset_card_eq hKrem4
      have hhit : ∀ A ∈ K4, 4 ≤ (A ∩ W.erase v).card := by
        intro A hAK4
        have hAKrem := hK4sub hAK4
        have hAK : A ∈ K := (Finset.mem_sdiff.mp hAKrem).1
        have hAnKv : A ∉ Kv := (Finset.mem_sdiff.mp hAKrem).2
        have hAL3 : A ∈ L3 := (Finset.mem_sdiff.mp hAK).1
        have hvA : v ∉ A := fun hvA' => hAnKv (Finset.mem_filter.mpr ⟨hAK, hvA'⟩)
        have hsub : Kv.biUnion (fun B => A ∩ B.erase v) ⊆ A ∩ W.erase v := by
          intro x hx
          obtain ⟨B, hBKv, hxAB⟩ := Finset.mem_biUnion.mp hx
          have hBL3 : B ∈ L3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hBKv).1).1
          have hxA := (Finset.mem_inter.mp hxAB).1
          have hxBv := (Finset.mem_inter.mp hxAB).2
          exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hxBv).1, Finset.mem_biUnion.mpr ⟨B, hBL3, (Finset.mem_erase.mp hxBv).2⟩⟩⟩
        have hdisj_Kv : (Kv : Set (Finset (Fin 12))).PairwiseDisjoint (fun B => A ∩ B.erase v) := by
          intro B₁ hB₁ B₂ hB₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz₁ hz₂
          have hzB₁ := (Finset.mem_inter.mp hz₁).2
          have hzB₂ := (Finset.mem_inter.mp hz₂).2
          have hzv := (Finset.mem_erase.mp hzB₁).1
          have hB₁L3 : B₁ ∈ L3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB₁).1).1
          have hB₂L3 : B₂ ∈ L3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB₂).1).1
          have hvB₁ := (Finset.mem_filter.mp hB₁).2
          have hvB₂ := (Finset.mem_filter.mp hB₂).2
          have h2sub : ({v, z} : Finset (Fin 12)) ⊆ B₁ ∩ B₂ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hvB₁, hvB₂⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hzB₁).2, (Finset.mem_erase.mp hzB₂).2⟩
          have := hlin B₁ (Finset.mem_filter.mp hB₁L3).1 B₂ (Finset.mem_filter.mp hB₂L3).1 hne
          have h2le := Finset.card_le_card h2sub
          rw [Finset.card_pair hzv.symm] at h2le; omega
        have hge1 : ∀ B ∈ Kv, 1 ≤ (A ∩ B.erase v).card := by
          intro B hBKv
          have hBK : B ∈ K := (Finset.mem_filter.mp hBKv).1
          have hneAB : A ≠ B := fun h => hAnKv (h ▸ hBKv)
          obtain ⟨z, hz⟩ := hK_clique A hAK B hBK hneAB
          have hzA := (Finset.mem_inter.mp hz).1
          have hzB := (Finset.mem_inter.mp hz).2
          have hzv : z ≠ v := fun h => hvA (h ▸ hzA)
          exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzA, Finset.mem_erase.mpr ⟨hzv, hzB⟩⟩⟩
        calc 4 = ∑ _ ∈ Kv, 1 := by simp [hKv4]
          _ ≤ ∑ B ∈ Kv, (A ∩ B.erase v).card := Finset.sum_le_sum hge1
          _ = (Kv.biUnion (fun B => A ∩ B.erase v)).card := (Finset.card_biUnion hdisj_Kv).symm
          _ ≤ (A ∩ W.erase v).card := Finset.card_le_card hsub
      let deg4 : Fin 12 → ℕ := fun u => (K4.filter fun A => u ∈ A).card
      have hsum_deg4 : 16 ≤ ∑ u ∈ W.erase v, deg4 u := by
        have hswap4 : ∑ u ∈ W.erase v, deg4 u = ∑ A ∈ K4, (A ∩ W.erase v).card := by
          trans ∑ u ∈ W.erase v, ∑ A ∈ K4, (if u ∈ A then 1 else 0)
          · apply Finset.sum_congr rfl; intro u _; simp [deg4, Finset.sum_boole]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro A _
            simp [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
        rw [hswap4]
        calc 16 = ∑ _ ∈ K4, 4 := by simp [hK4card]
          _ ≤ ∑ A ∈ K4, (A ∩ W.erase v).card := Finset.sum_le_sum hhit
      have hquad : ∀ u ∈ W.erase v, 2 * deg4 u ≤ deg4 u * (deg4 u - 1) + 2 := by
        intro u _
        by_cases hLarge : 3 ≤ deg4 u
        · have hMul := Nat.mul_le_mul_left (deg4 u) (show 2 ≤ deg4 u - 1 by omega)
          omega
        · have hSmall : deg4 u = 0 ∨ deg4 u = 1 ∨ deg4 u = 2 := by omega
          rcases hSmall with h | h | h <;> rw [h] <;> decide
      have hpair_lb : 14 ≤ ∑ u ∈ W.erase v, deg4 u * (deg4 u - 1) := by
        have hW9 : (W.erase v).card = 9 := by rw [Finset.card_erase_of_mem hvW, hw10]
        have := Finset.sum_le_sum hquad
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW9] at this
        omega
      have hpair_ub : ∑ u ∈ W.erase v, deg4 u * (deg4 u - 1) ≤ 12 := by
        have hstep1 : ∑ u ∈ W.erase v, deg4 u * (deg4 u - 1) =
            ∑ A ∈ K4, ∑ B ∈ K4.erase A, ((A ∩ B) ∩ W.erase v).card := by
          have h1 : ∀ u ∈ W.erase v, deg4 u * (deg4 u - 1) =
              ∑ A ∈ K4, ∑ B ∈ K4.erase A, (if u ∈ A ∧ u ∈ B then 1 else 0) := by
            intro u _
            trans ∑ A ∈ K4.filter (u ∈ ·), ((K4.filter (u ∈ ·)).erase A).card
            · have hErase : ∀ A ∈ K4.filter (u ∈ ·),
                  ((K4.filter (u ∈ ·)).erase A).card = deg4 u - 1 := by
                  intro A hA
                  exact Finset.card_erase_of_mem hA
              rw [Finset.sum_congr rfl hErase, Finset.sum_const, smul_eq_mul]
            · rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro A _
              by_cases huA : u ∈ A
              · simp only [huA, ↓reduceIte, true_and]
                rw [Finset.sum_boole]
                apply congrArg Finset.card
                ext B
                simp only [Finset.mem_erase, Finset.mem_filter]
                tauto
              · simp [huA]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro B _
          simp only [Finset.sum_boole, Finset.mem_inter]
          apply congrArg Finset.card
          ext u
          simp only [Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [hstep1]
        have hle1 : ∀ A ∈ K4, ∑ B ∈ K4.erase A, ((A ∩ B) ∩ W.erase v).card ≤ 3 := by
          intro A hA
          have hleB : ∀ B ∈ K4.erase A, ((A ∩ B) ∩ W.erase v).card ≤ 1 := by
            intro B hB
            have hne := (Finset.mem_erase.mp hB).1.symm
            have hAL3 : A ∈ L3 :=
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hK4sub hA)).1).1
            have hBL3 : B ∈ L3 :=
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hK4sub (Finset.mem_erase.mp hB).2)).1).1
            have := hlin A (Finset.mem_filter.mp hAL3).1 B (Finset.mem_filter.mp hBL3).1 hne
            exact (Finset.card_le_card Finset.inter_subset_left).trans this
          calc ∑ B ∈ K4.erase A, ((A ∩ B) ∩ W.erase v).card
              ≤ ∑ _ ∈ K4.erase A, 1 := Finset.sum_le_sum hleB
            _ = (K4.erase A).card := by simp
            _ = 3 := by rw [Finset.card_erase_of_mem hA, hK4card]
        calc ∑ A ∈ K4, ∑ B ∈ K4.erase A, ((A ∩ B) ∩ W.erase v).card
            ≤ ∑ _ ∈ K4, 3 := Finset.sum_le_sum hle1
          _ = 12 := by simp [hK4card]
      omega
    · push Not at hv4
      have h4_all : ∀ B ∈ K, 4 ≤ B.card := by
        intro B hBK
        have hB_W : B ⊆ W := fun v hv => Finset.mem_biUnion.mpr ⟨B, (Finset.mem_sdiff.mp hBK).1, hv⟩
        have hhit_le : ∀ v ∈ B, ((K.erase B).filter fun A => v ∈ A).card ≤ 2 := by
          intro v hvB
          have hvW := hB_W hvB
          have hv3 : (K.filter fun A => v ∈ A).card ≤ 3 := Nat.lt_succ_iff.mp (hv4 v hvW)
          have hsub : (K.erase B).filter (fun A => v ∈ A) = (K.filter fun A => v ∈ A).erase B := by
            ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBK, hvB⟩)]
          omega
        have hsum_ge : 7 ≤ ∑ v ∈ B, ((K.erase B).filter fun A => v ∈ A).card := by
          have hswap : ∑ v ∈ B, ((K.erase B).filter fun A => v ∈ A).card =
              ∑ A ∈ K.erase B, (A ∩ B).card := by
            trans ∑ v ∈ B, ∑ A ∈ K.erase B, (if v ∈ A then 1 else 0)
            · apply Finset.sum_congr rfl; intro v _; simp [Finset.sum_boole]
            · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro A _
              simp [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
          rw [hswap]
          have hge1 : ∀ A ∈ K.erase B, 1 ≤ (A ∩ B).card := by
            intro A hA
            have hne := (Finset.mem_erase.mp hA).1
            exact Finset.card_pos.mpr (hK_clique A (Finset.mem_erase.mp hA).2 B hBK hne)
          have hK7 : 7 ≤ (K.erase B).card := by rw [Finset.card_erase_of_mem hBK]; omega
          calc 7 ≤ (K.erase B).card := hK7
            _ = ∑ _ ∈ K.erase B, 1 := by simp
            _ ≤ ∑ A ∈ K.erase B, (A ∩ B).card := Finset.sum_le_sum hge1
        have hsum_le : ∑ v ∈ B, ((K.erase B).filter fun A => v ∈ A).card ≤ 2 * B.card := by
          calc ∑ v ∈ B, ((K.erase B).filter fun A => v ∈ A).card
              ≤ ∑ _ ∈ B, 2 := Finset.sum_le_sum hhit_le
            _ = 2 * B.card := by simp [mul_comm]
        omega
      have hex_K : 40 ≤ ∑ B ∈ K, (B.card.choose 2 - 1) := by
        have hge5 : ∀ B ∈ K, 5 ≤ B.card.choose 2 - 1 := by
          intro B hBK
          have h4 := h4_all B hBK
          have : 6 ≤ B.card.choose 2 := by
            calc 6 = Nat.choose 4 2 := by decide
              _ ≤ B.card.choose 2 := Nat.choose_le_choose 2 h4
          omega
        calc 40 = 8 * 5 := by norm_num
          _ ≤ K.card * 5 := Nat.mul_le_mul_right 5 h8K
          _ = ∑ _ ∈ K, 5 := by simp
          _ ≤ ∑ B ∈ K, (B.card.choose 2 - 1) := Finset.sum_le_sum hge5
      have hex_le : ∑ B ∈ K, (B.card.choose 2 - 1) ≤ ∑ b ∈ L3, (b.card.choose 2 - 1) :=
        Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
      have h30 : ∑ b ∈ L3, (b.card.choose 2 - 1) ≤ 30 :=
        sum_ex_le_30 L hsize hlin hcov hLcard
      omega
  have hL3_13 : L3.card ≤ 13 := L3_card_le_13 L hlin hw10
  set k := M.card + K.card
  have hk_le10 : k ≤ 10 := by omega
  have huniq : ∀ A ∈ paired, ∃! P ∈ M, A ∈ P := by
    intro A hA
    obtain ⟨P, hPM, hAP⟩ := Finset.mem_biUnion.mp hA
    refine ⟨P, ⟨hPM, hAP⟩, ?_⟩
    rintro Q ⟨hQM, hAQ⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hMdisj Q hQM P hPM hne) hAQ hAP
  let eM := M.equivFin.symm
  let eK := K.equivFin.symm
  let c3 : ↑L3 → Fin k := fun A =>
    if hA : A.1 ∈ paired then
      let P := Classical.choose (huniq A.1 hA).exists
      have hPM : P ∈ M := (Classical.choose_spec (huniq A.1 hA).exists).1
      Fin.castAdd K.card (eM.symm ⟨P, hPM⟩)
    else
      have hAK : A.1 ∈ K := Finset.mem_sdiff.mpr ⟨A.2, hA⟩
      Fin.natAdd M.card (eK.symm ⟨A.1, hAK⟩)
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hinter heq
    by_cases hA : A.1 ∈ paired <;> by_cases hB : B.1 ∈ paired
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 := Fin.castAdd_injective M.card K.card heq
      have h2 := eM.symm.injective h1
      have hP_eq : Classical.choose (huniq A.1 hA).exists = Classical.choose (huniq B.1 hB).exists :=
        congrArg Subtype.val h2
      set P := Classical.choose (huniq A.1 hA).exists
      have hPM : P ∈ M := (Classical.choose_spec (huniq A.1 hA).exists).1
      have hAP : A.1 ∈ P := (Classical.choose_spec (huniq A.1 hA).exists).2
      have hBP : B.1 ∈ P := hP_eq ▸ (Classical.choose_spec (huniq B.1 hB).exists).2
      have hPE := Finset.mem_filter.mp (hMsub hPM)
      have hdisj := hPE.2 A.1 hAP B.1 hBP (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_iff_inter_eq_empty.mp hdisj |> (Finset.nonempty_iff_ne_empty.mp hinter)
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have hVal := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
      have hAidx := (eM.symm ⟨Classical.choose (huniq A.1 hA).exists,
        (Classical.choose_spec (huniq A.1 hA).exists).1⟩).isLt
      omega
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have hVal := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
      have hAidx := (eM.symm ⟨Classical.choose (huniq B.1 hB).exists,
        (Classical.choose_spec (huniq B.1 hB).exists).1⟩).isLt
      omega
    · simp only [c3, dif_neg hA, dif_neg hB] at heq
      have h1 := (Fin.natAddEmb M.card).injective heq
      have h2 := eK.symm.injective h1
      exact hne (Subtype.ext (congrArg (fun x : ↑K => x.1) h2))
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt2
    apply hno2
    have hle2 : k ≤ 2 := by omega
    exact ⟨fun A => ⟨(c3 A).val, (c3 A).isLt.trans_le hle2⟩,
      fun A B hne hinter h => hc3 A B hne hinter (Fin.ext (Fin.mk.inj h))⟩
  have hsupp_sub_W : ∀ c : Fin k,
      (((L3.attach.filter fun A => c3 A = c).image Subtype.val).biUnion id) ⊆ W := by
    intro c x hx
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxB⟩
  have hcolor_le2 : ∀ c : Fin k,
      (L3.attach.filter fun A => c3 A = c).card ≤ 2 := by
    intro c
    set Fc := L3.attach.filter fun A => c3 A = c
    by_cases hc : c.val < M.card
    · let idx : Fin M.card := ⟨c.val, hc⟩
      let P : Finset (Finset (Fin 12)) := (eM idx).1
      have hPM : P ∈ M := (eM idx).2
      have hsubP : Fc.image Subtype.val ⊆ P := by
        intro X hX
        obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hX
        have heq : c3 A = c := (Finset.mem_filter.mp hAF).2
        by_cases hA : A.1 ∈ paired
        · simp only [c3, dif_pos hA] at heq
          have hid : eM.symm ⟨Classical.choose (huniq A.1 hA).exists,
              (Classical.choose_spec (huniq A.1 hA).exists).1⟩ = idx := by
            apply Fin.ext
            simpa [Fin.castAdd, idx] using congrArg Fin.val heq
          have hP_eq : Classical.choose (huniq A.1 hA).exists = P := by
            have := congrArg (fun x => (eM x).1) hid
            simpa [P] using this
          exact hP_eq ▸ (Classical.choose_spec (huniq A.1 hA).exists).2
        · simp only [c3, dif_neg hA] at heq
          have hval : (Fin.natAdd M.card (eK.symm ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hA⟩⟩)).val = c.val :=
            congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hval
          omega
      have hinj : Function.Injective (Subtype.val : ↑L3 → Finset (Fin 12)) := Subtype.val_injective
      calc Fc.card = (Fc.image Subtype.val).card := (Finset.card_image_of_injective Fc hinj).symm
        _ ≤ P.card := Finset.card_le_card hsubP
        _ = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hMsub hPM)).1).2
    · let idx : Fin K.card := ⟨c.val - M.card, by have := c.isLt; omega⟩
      let B : Finset (Fin 12) := (eK idx).1
      have hsubB : Fc.image Subtype.val ⊆ {B} := by
        intro X hX
        obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hX
        have heq : c3 A = c := (Finset.mem_filter.mp hAF).2
        by_cases hA : A.1 ∈ paired
        · simp only [c3, dif_pos hA] at heq
          have hlt := (eM.symm ⟨Classical.choose (huniq A.1 hA).exists,
              (Classical.choose_spec (huniq A.1 hA).exists).1⟩).isLt
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd] at hval
          omega
        · simp only [c3, dif_neg hA] at heq
          have hid : eK.symm ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hA⟩⟩ = idx := by
            apply Fin.ext
            have hval := congrArg Fin.val heq
            simp only [Fin.val_natAdd] at hval
            change M.card + (eK.symm _).val = c.val at hval
            change (eK.symm _).val = c.val - M.card
            omega
          have hB_eq : A.1 = B := by
            have := congrArg (fun x => (eK x).1) hid
            simpa [B] using this
          simp [hB_eq]
      calc Fc.card = (Fc.image Subtype.val).card := (Finset.card_image_of_injective Fc Subtype.val_injective).symm
        _ ≤ ({B} : Finset (Finset (Fin 12))).card := Finset.card_le_card hsubB
        _ = 1 := Finset.card_singleton B
        _ ≤ 2 := by omega
  have hFc_card_eq : ∀ c : Fin k,
      (((L3.attach.filter fun A => c3 A = c).image Subtype.val).biUnion id).card =
      ∑ A ∈ L3.attach.filter fun A => c3 A = c, A.1.card := by
    intro c
    set Fc := L3.attach.filter fun A => c3 A = c
    rw [Finset.card_biUnion]
    · exact Finset.sum_image (fun A _ B _ h => Subtype.ext h)
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
      change Disjoint A₁.1 A₂.1
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hinter
      exact hc3 A₁ A₂ (fun h => hne (congrArg Subtype.val h)) hinter
        ((Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm)
  have hm0 : ∀ c : Fin k,
      ∑ A ∈ L3.attach.filter fun A => c3 A = c, A.1.card ≤ 9 := by
    intro c
    set Fc := L3.attach.filter fun A => c3 A = c
    set S_c := (Fc.image Subtype.val).biUnion id
    by_contra hgt9
    change ¬ ∑ A ∈ Fc, A.1.card ≤ 9 at hgt9
    have h10 : 10 ≤ S_c.card := by
      change 10 ≤ ((Fc.image Subtype.val).biUnion id).card
      rw [hFc_card_eq c]
      change 10 ≤ ∑ A ∈ Fc, A.1.card
      omega
    have heqW : S_c = W := by
      apply Finset.eq_of_subset_of_card_le (hsupp_sub_W c)
      rw [hw10]; exact h10
    have hFc_lt : Fc.card < L3.attach.card := by
      rw [Finset.card_attach]
      exact lt_of_le_of_lt (hcolor_le2 c) (by omega)
    obtain ⟨B, -, hBnF⟩ := Finset.exists_mem_notMem_of_card_lt_card hFc_lt
    have hBW : B.1 ⊆ W := fun x hx => Finset.mem_biUnion.mpr ⟨B.1, B.2, hx⟩
    rw [← heqW] at hBW
    have hBsub : B.1 ⊆ Fc.biUnion fun A => B.1 ∩ A.1 := by
      intro x hx
      obtain ⟨A_val, hAF_im, hxA⟩ := Finset.mem_biUnion.mp (hBW hx)
      obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hAF_im
      exact Finset.mem_biUnion.mpr ⟨A, hAF, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩
    have hB3 : 3 ≤ B.1.card := (Finset.mem_filter.mp B.2).2
    have hle2 : B.1.card ≤ Fc.card := by
      calc B.1.card ≤ (Fc.biUnion fun A => B.1 ∩ A.1).card := Finset.card_le_card hBsub
        _ ≤ ∑ A ∈ Fc, (B.1 ∩ A.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Fc, 1 := by
          apply Finset.sum_le_sum; intro A hAF
          have hne : B.1 ≠ A.1 := fun h => hBnF ((show B = A from Subtype.ext h) ▸ hAF)
          exact hlin B.1 (Finset.mem_filter.mp B.2).1 A.1 (Finset.mem_filter.mp A.2).1 hne
        _ = Fc.card := by simp
    have hFc2 : Fc.card ≤ 2 := hcolor_le2 c
    omega
  have hm1 : (Finset.univ.filter fun c : Fin k =>
      9 ≤ ∑ A ∈ L3.attach.filter fun A => c3 A = c, A.1.card).card ≤ 1 := by
    by_contra hgt1
    have h2 : 1 < (Finset.univ.filter fun c : Fin k =>
        9 ≤ ∑ A ∈ L3.attach.filter fun A => c3 A = c, A.1.card).card := by omega
    obtain ⟨c, hc, c', hc', hcc'⟩ := Finset.one_lt_card.mp h2
    have hc9 : 9 ≤ ∑ A ∈ L3.attach.filter fun A => c3 A = c, A.1.card :=
      (Finset.mem_filter.mp hc).2
    have hc'9 : 9 ≤ ∑ A ∈ L3.attach.filter fun A => c3 A = c', A.1.card :=
      (Finset.mem_filter.mp hc').2
    set Fc := L3.attach.filter fun A => c3 A = c
    set Fc' := L3.attach.filter fun A => c3 A = c'
    set S_c := (Fc.image Subtype.val).biUnion id
    set S_c' := (Fc'.image Subtype.val).biUnion id
    have hSc9 : 9 ≤ S_c.card := by
      change 9 ≤ (((L3.attach.filter fun A => c3 A = c).image Subtype.val).biUnion id).card
      rwa [hFc_card_eq c]
    have hSc'9 : 9 ≤ S_c'.card := by
      change 9 ≤ (((L3.attach.filter fun A => c3 A = c').image Subtype.val).biUnion id).card
      rwa [hFc_card_eq c']
    have hinter_ge : 8 ≤ (S_c ∩ S_c').card := by
      have hu : (S_c ∪ S_c').card ≤ 10 := by
        rw [← hw10]
        exact Finset.card_le_card (Finset.union_subset (hsupp_sub_W c) (hsupp_sub_W c'))
      have := Finset.card_inter_add_card_union S_c S_c'
      omega
    have hsub_inter : S_c ∩ S_c' ⊆
        Fc.biUnion fun A => Fc'.biUnion fun B => A.1 ∩ B.1 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      obtain ⟨A_v, hA_im, hxA⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA_im
      obtain ⟨B_v, hB_im, hxB⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB_im
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩⟩
    have hinter_le : (S_c ∩ S_c').card ≤ 4 := by
      calc (S_c ∩ S_c').card
          ≤ (Fc.biUnion fun A => Fc'.biUnion fun B => A.1 ∩ B.1).card := Finset.card_le_card hsub_inter
        _ ≤ ∑ A ∈ Fc, (Fc'.biUnion fun B => A.1 ∩ B.1).card := Finset.card_biUnion_le
        _ ≤ ∑ A ∈ Fc, ∑ B ∈ Fc', (A.1 ∩ B.1).card :=
          Finset.sum_le_sum fun A _ => Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Fc, ∑ _ ∈ Fc', 1 := by
          apply Finset.sum_le_sum; intro A hA
          apply Finset.sum_le_sum; intro B hB
          have hne : A.1 ≠ B.1 := by
            intro heq
            have hAB : A = B := Subtype.ext heq
            exact hcc' ((Finset.mem_filter.mp hA).2.symm.trans (hAB ▸ (Finset.mem_filter.mp hB).2))
          exact hlin A.1 (Finset.mem_filter.mp A.2).1 B.1 (Finset.mem_filter.mp B.2).1 hne
        _ = Fc.card * Fc'.card := by simp [mul_comm]
        _ ≤ 2 * 2 := Nat.mul_le_mul (hcolor_le2 c) (hcolor_le2 c')
        _ = 4 := by norm_num
    omega
  exact ⟨k, c3, hk_ge3, hk_le10, hc3, hcolor_le2, hm0, hm1⟩

private lemma nat_three_mul_le_choose2 (n : ℕ) (hn : 3 ≤ n) :
    3 * n ≤ (n.choose 2 - 1) + 7 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · have hih := ih hm
      have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
      have h3 : 3 ≤ m.choose 2 := by
        calc 3 = Nat.choose 3 2 := by decide
          _ ≤ m.choose 2 := Nat.choose_le_choose 2 hm
      rw [hch, Nat.choose_one_right]
      omega
    · have hm3 : m = 2 := by omega
      subst hm3
      decide

private lemma nat_pair_choose2_6 (a b : ℕ) (hab : 6 ≤ a + b) :
    6 ≤ a.choose 2 + b.choose 2 := by
  have hBound : ∀ n : ℕ, 4 ≤ n → 6 ≤ n.choose 2 := fun n hn =>
    calc 6 = Nat.choose 4 2 := by decide
      _ ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  by_cases ha : 4 ≤ a
  · exact (hBound a ha).trans (Nat.le_add_right _ _)
  by_cases hb : 4 ≤ b
  · exact (hBound b hb).trans (Nat.le_add_left _ _)
  have ha3 : a = 3 := by omega
  have hb3 : b = 3 := by omega
  rw [ha3, hb3]
  decide

private lemma nat_pair_choose2_7 (a b : ℕ) (hab : 7 ≤ a + b) :
    9 ≤ a.choose 2 + b.choose 2 := by
  have hBound : ∀ n : ℕ, 5 ≤ n → 9 ≤ n.choose 2 := fun n hn =>
    calc 9 ≤ Nat.choose 5 2 := by decide
      _ ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  by_cases ha : 5 ≤ a
  · exact (hBound a ha).trans (Nat.le_add_right _ _)
  by_cases hb : 5 ≤ b
  · exact (hBound b hb).trans (Nat.le_add_left _ _)
  have hChoose3 : Nat.choose 3 2 = 3 := by decide
  have hChoose4 : Nat.choose 4 2 = 6 := by decide
  by_cases ha4 : 4 ≤ a
  · have hA := Nat.choose_le_choose 2 ha4
    have hB := Nat.choose_le_choose 2 (show 3 ≤ b by omega)
    omega
  · have hA := Nat.choose_le_choose 2 (show 3 ≤ a by omega)
    have hB := Nat.choose_le_choose 2 (show 4 ≤ b by omega)
    omega

set_option maxHeartbeats 1000000 in
private lemma ex_ge_of_supp8 {k : ℕ} {L : Finset (Finset (Fin 12))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hFc_le2 : ∀ c : Fin k, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2)
    (c : Fin k)
    (hsupp : 8 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card) :
    10 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c,
      (A.1.card.choose 2 - 1) := by
  set Fc := (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c
  have h3le : ∑ A ∈ Fc, 3 * A.1.card ≤ ∑ A ∈ Fc, ((A.1.card.choose 2 - 1) + 7) := by
    apply Finset.sum_le_sum; intro A _
    exact nat_three_mul_le_choose2 A.1.card (Finset.mem_filter.mp A.2).2
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h3le
  have hFc2 : Fc.card ≤ 2 := hFc_le2 c
  omega

set_option maxHeartbeats 1000000 in
private lemma pair_sum_ge_of_supp_Z {k : ℕ} {L : Finset (Finset (Fin 12))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin k, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2)
    (c : Fin k) (Z : Finset (Fin 12))
    (m : ℕ) (hm6 : m = 6 ∨ m = 7)
    (hsuppZ : m ≤ ∑ B ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, (B.1 ∩ Z).card) :
    (if m = 6 then 6 else 9) ≤
      (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion
        fun B => (B.1 ∩ Z).powersetCard 2).card := by
  set Fc := (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c
  have hdisj : ∀ A ∈ Fc, ∀ B ∈ Fc, A ≠ B → Disjoint A.1 B.1 := by
    intro A hA B hB hne
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hinter
    exact hc3 A B hne hinter ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)
  have hdisjP : ∀ A ∈ Fc, ∀ B ∈ Fc, A ≠ B →
      Disjoint ((A.1 ∩ Z).powersetCard 2) ((B.1 ∩ Z).powersetCard 2) := by
    intro A hA B hB hne
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨heSubA, he2⟩ := Finset.mem_powersetCard.mp heA
    obtain ⟨heSubB, _⟩ := Finset.mem_powersetCard.mp heB
    have h1 : (A.1 ∩ B.1).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heSubA hx)).1, (Finset.mem_inter.mp (heSubB hx)).1⟩⟩
    exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj A hA B hB hne) |> (Finset.nonempty_iff_ne_empty.mp h1)
  have hcardP : (Fc.biUnion fun B => (B.1 ∩ Z).powersetCard 2).card =
      ∑ B ∈ Fc, (B.1 ∩ Z).card.choose 2 := by
    rw [Finset.card_biUnion hdisjP]
    apply Finset.sum_congr rfl; intro B _
    exact Finset.card_powersetCard 2 (B.1 ∩ Z)
  change (if m = 6 then 6 else 9) ≤ (Fc.biUnion fun B => (B.1 ∩ Z).powersetCard 2).card
  rw [hcardP]
  have hsum_ge : m ≤ ∑ B ∈ Fc, (B.1 ∩ Z).card := hsuppZ
  have hFc2 : Fc.card ≤ 2 := hFc_le2 c
  rcases Nat.lt_trichotomy Fc.card 1 with h0 | h1 | h2
  · have hF0 : Fc = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hF0, Finset.sum_empty] at hsum_ge
    rcases hm6 with rfl | rfl <;> omega
  · obtain ⟨A, hFA⟩ := Finset.card_eq_one.mp h1
    rw [hFA, Finset.sum_singleton] at hsum_ge ⊢
    rcases hm6 with rfl | rfl
    · simp only [↓reduceIte]
      have : 15 ≤ (A.1 ∩ Z).card.choose 2 := by
        calc 15 = Nat.choose 6 2 := by decide
          _ ≤ (A.1 ∩ Z).card.choose 2 := Nat.choose_le_choose 2 hsum_ge
      omega
    · simp only [show (7 : ℕ) ≠ 6 by decide, if_false]
      have : 21 ≤ (A.1 ∩ Z).card.choose 2 := by
        calc 21 = Nat.choose 7 2 := by decide
          _ ≤ (A.1 ∩ Z).card.choose 2 := Nat.choose_le_choose 2 hsum_ge
      omega
  · have hF2 : Fc.card = 2 := by omega
    obtain ⟨A, B, hAB, hFAB⟩ := Finset.card_eq_two.mp hF2
    rw [hFAB, Finset.sum_pair hAB] at hsum_ge ⊢
    rcases hm6 with rfl | rfl
    · simp only [↓reduceIte]
      exact nat_pair_choose2_6 (A.1 ∩ Z).card (B.1 ∩ Z).card hsum_ge
    · simp only [show (7 : ℕ) ≠ 6 by decide, if_false]
      exact nat_pair_choose2_7 (A.1 ∩ Z).card (B.1 ∩ Z).card hsum_ge

private lemma sum_pairs_Z_le {k : ℕ} {L : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (S : Finset (Fin k)) (Z : Finset (Fin 12)) :
    ∑ c ∈ S,
      (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion
        fun B => (B.1 ∩ Z).powersetCard 2).card ≤ Z.card.choose 2 := by
  let P : Fin k → Finset (Finset (Fin 12)) := fun c =>
    ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion
      fun B => (B.1 ∩ Z).powersetCard 2
  have hdisj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (P c₁) (P c₂) := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨B₁, hB₁, heB₁⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨B₂, hB₂, heB₂⟩ := Finset.mem_biUnion.mp he₂
    obtain ⟨heSub₁, he2⟩ := Finset.mem_powersetCard.mp heB₁
    obtain ⟨heSub₂, _⟩ := Finset.mem_powersetCard.mp heB₂
    have hBne : B₁.1 ≠ B₂.1 := by
      intro heq
      have : B₁ = B₂ := Subtype.ext heq
      exact hne ((Finset.mem_filter.mp hB₁).2.symm.trans (this ▸ (Finset.mem_filter.mp hB₂).2))
    have hle1 := hlin B₁.1 (Finset.mem_filter.mp B₁.2).1 B₂.1 (Finset.mem_filter.mp B₂.2).1 hBne
    have hsub : e ⊆ B₁.1 ∩ B₂.1 := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heSub₁ hx)).1, (Finset.mem_inter.mp (heSub₂ hx)).1⟩
    have := Finset.card_le_card hsub
    omega
  have hsubZ : S.biUnion P ⊆ Z.powersetCard 2 := by
    intro e he
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨B, _, heB⟩ := Finset.mem_biUnion.mp hec
    obtain ⟨heSub, he2⟩ := Finset.mem_powersetCard.mp heB
    exact Finset.mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_inter.mp (heSub hx)).2, he2⟩
  calc ∑ c ∈ S, (P c).card = (S.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Z.powersetCard 2).card := Finset.card_le_card hsubZ
    _ = Z.card.choose 2 := Finset.card_powersetCard 2 Z

set_option maxHeartbeats 6000000 in
private lemma stage1_cone_cover (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (k : ℕ) (hk3 : 3 ≤ k) (hk10 : k ≤ 10)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin k, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2)
    (hm0 : ∀ c : Fin k, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9)
    (hm1 : (Finset.univ.filter fun c : Fin k =>
      9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1) :
    ∃ N : Fin k → Finset (Finset (Fin 12)),
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12) ∧
      (∃ c₁ ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        ∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id, v ≠ c₁ →
          k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 11) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  let W := L3.biUnion id
  change W.card = 10 at hw10
  have hW_sub : W ⊆ Finset.univ := Finset.subset_univ W
  have hC_card : (Finset.univ \ W).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hW_sub
    rw [Finset.card_univ, Fintype.card_fin, hw10] at this
    omega
  obtain ⟨c₀, c₁, hc01, hC_eq⟩ := Finset.card_eq_two.mp hC_card
  have hc0_notW : c₀ ∉ W := by
    have : c₀ ∈ Finset.univ \ W := by rw [hC_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hc1_notW : c₁ ∉ W := by
    have : c₁ ∈ Finset.univ \ W := by rw [hC_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hW_compl : ∀ v : Fin 12, v ∉ W → v = c₀ ∨ v = c₁ := by
    intro v hv
    have : v ∈ ({c₀, c₁} : Finset (Fin 12)) := by
      rw [← hC_eq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  let Fc : Fin k → Finset ↑L3 := fun c => L3.attach.filter fun A => c3 A = c
  let supp : Fin k → Finset (Fin 12) := fun c => ((Fc c).image Subtype.val).biUnion id
  have hmem_supp : ∀ {c : Fin k} {u : Fin 12}, u ∈ supp c ↔ ∃ A ∈ Fc c, u ∈ A.1 := by
    intro c u
    simp only [supp, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨A, hAF, rfl⟩, hu⟩; exact ⟨A, hAF, hu⟩
    · rintro ⟨A, hAF, hu⟩; exact ⟨A.1, ⟨A, hAF, rfl⟩, hu⟩
  have hFc_disj_im : ∀ c : Fin k, ∀ B₁ ∈ (Fc c).image Subtype.val, ∀ B₂ ∈ (Fc c).image Subtype.val,
      B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro c B₁ hB₁ B₂ hB₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hinter
    exact hc3 A₁ A₂ (fun h => hne (congrArg Subtype.val h)) hinter
      ((Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm)
  have hsupp_card : ∀ c : Fin k, (supp c).card = ∑ A ∈ Fc c, A.1.card := by
    intro c
    calc
      (supp c).card = ∑ B ∈ (Fc c).image Subtype.val, B.card :=
        Finset.card_biUnion (t := id) (hFc_disj_im c)
      _ = ∑ A ∈ Fc c, A.1.card :=
        Finset.sum_image (fun A _ B _ h => Subtype.ext h)
  have hsupp_inter_card : ∀ (c : Fin k) (Z : Finset (Fin 12)),
      (supp c ∩ Z).card = ∑ B ∈ Fc c, (B.1 ∩ Z).card := by
    intro c Z
    have heq : supp c ∩ Z = ((Fc c).image Subtype.val).biUnion fun B => B ∩ Z := by
      ext x
      simp only [supp, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨⟨B, hB, hxB⟩, hxZ⟩; exact ⟨B, hB, hxB, hxZ⟩
      · rintro ⟨B, hB, hxB, hxZ⟩; exact ⟨⟨B, hB, hxB⟩, hxZ⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_image (fun A _ B _ h => Subtype.ext h)
    · intro B₁ hB₁ B₂ hB₂ hne
      exact (hFc_disj_im c B₁ hB₁ B₂ hB₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsupp_sub_W : ∀ c : Fin k, supp c ⊆ W := by
    intro c x hx
    obtain ⟨A, _, hxA⟩ := hmem_supp.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  let freeW : Fin k → Finset (Fin 12) := fun c => W \ supp c
  have hfreeW_card : ∀ c : Fin k, (freeW c).card = 10 - (supp c).card := by
    intro c
    have hPart : (freeW c).card + (supp c).card = W.card :=
      Finset.card_sdiff_add_card_eq_card (hsupp_sub_W c)
    omega
  set C₂ : Finset (Fin k) := Finset.univ.filter fun c => (supp c).card ≤ 8
  have hfreeW_ge2 : ∀ c ∈ C₂, 2 ≤ (freeW c).card := by
    intro c hc
    have h8 : (supp c).card ≤ 8 := (Finset.mem_filter.mp hc).2
    rw [hfreeW_card c]
    omega
  have hdeg3 : ∀ v ∈ W, (L3.filter fun b => v ∈ b).card ≤ 4 :=
    fun v _ => deg3_le_4 L hlin hw10 v
  have hsum_ex : ∑ b ∈ L3, (b.card.choose 2 - 1) ≤ 30 :=
    sum_ex_le_30 L hsize hlin hcov hLcard
  have hHall0 : ∀ S : Finset ↑C₂, S.card ≤ (S.biUnion fun x => freeW x.1).card := by
    intro S
    by_contra hlt
    have hlt' : (S.biUnion fun x => freeW x.1).card < S.card := by omega
    let U := S.biUnion fun x => freeW x.1
    change U.card < S.card at hlt'
    have hU_sub : U ⊆ W := Finset.biUnion_subset.mpr fun x _ => Finset.sdiff_subset
    have hS_le10 : S.card ≤ 10 := by
      calc S.card ≤ (Finset.univ : Finset ↑C₂).card := Finset.card_le_univ S
        _ = C₂.card := by rw [Finset.card_univ, Fintype.card_coe]
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ C₂
        _ = k := by simp
        _ ≤ 10 := hk10
    have hU_ltW : U.card < W.card := by omega
    rcases Nat.lt_trichotomy S.card 3 with hS_lt3 | hS3 | hS_gt3
    · have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have hS0 : S.card = 0 := by simp [h0]
        omega
      obtain ⟨x₀, hx₀⟩ := hSne
      have h2 := hfreeW_ge2 x₀.1 x₀.2
      have hsubU : freeW x₀.1 ⊆ U :=
        fun w hw => Finset.mem_biUnion.mpr ⟨x₀, hx₀, hw⟩
      have := Finset.card_le_card hsubU
      omega
    · let Z := W \ U
      have hZ_sub : Z ⊆ W := Finset.sdiff_subset
      have hZ_ge8 : 8 ≤ Z.card := by
        have hPart : Z.card + U.card = W.card :=
          Finset.card_sdiff_add_card_eq_card hU_sub
        omega
      have hZ_sub_supp : ∀ x ∈ S, Z ⊆ supp x.1 := by
        intro x hx z hz
        have hzW : z ∈ W := hZ_sub hz
        have hznU : z ∉ U := (Finset.mem_sdiff.mp hz).2
        have hznF : z ∉ freeW x.1 := fun h => hznU (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
        by_contra hznS
        exact hznF (Finset.mem_sdiff.mpr ⟨hzW, hznS⟩)
      have hex_S : 30 ≤ ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
        have hge10 : ∀ x ∈ S, 10 ≤ ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
          intro x hx
          exact ex_ge_of_supp8 c3 hFc_le2 x.1 (by rw [← hsupp_card x.1]; exact hZ_ge8.trans (Finset.card_le_card (hZ_sub_supp x hx)))
        calc 30 = 3 * 10 := by norm_num
          _ = S.card * 10 := by rw [hS3]
          _ = ∑ _ ∈ S, 10 := by simp
          _ ≤ ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := Finset.sum_le_sum hge10
      have hU_ne : U.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hpos : 0 < (freeW x₀.1).card := by have := hfreeW_ge2 x₀.1 x₀.2; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, Finset.mem_biUnion.mpr ⟨x₀, hx₀, hu⟩⟩
      obtain ⟨u, huU⟩ := hU_ne
      have huW : u ∈ W := hU_sub huU
      obtain ⟨Bu, hBuL3, huBu⟩ := Finset.mem_biUnion.mp huW
      have hu_not_supp : ∀ x ∈ S, u ∉ supp x.1 := by
        intro x hx huS
        have : supp x.1 = Z :=
          (Finset.eq_of_subset_of_card_le (hZ_sub_supp x hx)
            (by have h8 := (Finset.mem_filter.mp x.2).2; omega)).symm
        rw [this] at huS
        exact (Finset.mem_sdiff.mp huS).2 huU
      let Sblocks := S.biUnion fun x => (Fc x.1).image Subtype.val
      have hBu_not_Sblocks : Bu ∉ Sblocks := by
        intro hmem
        obtain ⟨x, hx, hBx⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨A, hAF, hAB⟩ := Finset.mem_image.mp hBx
        have : u ∈ supp x.1 := hmem_supp.mpr ⟨A, hAF, hAB.symm ▸ huBu⟩
        exact hu_not_supp x hx this
      have hSblocks_sub : insert Bu Sblocks ⊆ L3 := by
        intro b hb
        simp only [Finset.mem_insert, Sblocks, Finset.mem_biUnion, Finset.mem_image] at hb
        rcases hb with rfl | ⟨x, _, A, _, rfl⟩
        · exact hBuL3
        · exact A.2
      have hSblocks_sum : ∑ b ∈ Sblocks, (b.card.choose 2 - 1) =
          ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
        have hdisj_x : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
            Disjoint ((Fc x.1).image Subtype.val) ((Fc y.1).image Subtype.val) := by
          intro x _ y _ hxy
          rw [Finset.disjoint_left]
          intro B hBx hBy
          obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hBx
          obtain ⟨A', hAF', hAA'⟩ := Finset.mem_image.mp hBy
          have hAeq : A = A' := Subtype.ext hAA'.symm
          have hceq : x.1 = y.1 := (Finset.mem_filter.mp hAF).2.symm.trans (hAeq ▸ (Finset.mem_filter.mp hAF').2)
          exact hxy (Subtype.ext hceq)
        dsimp only [Sblocks]
        rw [Finset.sum_biUnion hdisj_x]
        apply Finset.sum_congr rfl; intro x _
        exact Finset.sum_image (fun A _ B _ h => Subtype.ext h)
      have hBu2 : 2 ≤ Bu.card.choose 2 - 1 := by
        have h3 : 3 ≤ Bu.card := (Finset.mem_filter.mp hBuL3).2
        have : 3 ≤ Bu.card.choose 2 := by
          calc 3 = Nat.choose 3 2 := by decide
            _ ≤ Bu.card.choose 2 := Nat.choose_le_choose 2 h3
        omega
      have h32 : 32 ≤ ∑ b ∈ L3, (b.card.choose 2 - 1) := by
        calc 32 = 2 + 30 := by norm_num
          _ ≤ (Bu.card.choose 2 - 1) + ∑ b ∈ Sblocks, (b.card.choose 2 - 1) := by rw [hSblocks_sum]; omega
          _ = ∑ b ∈ insert Bu Sblocks, (b.card.choose 2 - 1) :=
              (Finset.sum_insert (f := fun b => b.card.choose 2 - 1) hBu_not_Sblocks).symm
          _ ≤ ∑ b ∈ L3, (b.card.choose 2 - 1) := Finset.sum_le_sum_of_subset hSblocks_sub
      omega
    · by_cases hS4 : S.card = 4
      · let Z := W \ U
        have hZ_sub : Z ⊆ W := Finset.sdiff_subset
        have hZ_ge7 : 7 ≤ Z.card := by
          have hPart : Z.card + U.card = W.card :=
            Finset.card_sdiff_add_card_eq_card hU_sub
          omega
        have hZ_sub_supp : ∀ x ∈ S, Z ⊆ supp x.1 := by
          intro x hx z hz
          by_contra hznS
          exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨hZ_sub hz, hznS⟩⟩)
        have hZ_le8 : Z.card ≤ 8 := by
          obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          calc Z.card ≤ (supp x₀.1).card := Finset.card_le_card (hZ_sub_supp x₀ hx₀)
            _ ≤ 8 := (Finset.mem_filter.mp x₀.2).2
        let P : Fin k → Finset (Finset (Fin 12)) := fun c =>
          (Fc c).biUnion fun B => (B.1 ∩ Z).powersetCard 2
        have hsumP_ge : 36 ≤ ∑ x ∈ S, (P x.1).card := by
          have hge9 : ∀ x ∈ S, 9 ≤ (P x.1).card := by
            intro x hx
            have hinterZ : supp x.1 ∩ Z = Z := Finset.inter_eq_right.mpr (hZ_sub_supp x hx)
            have := pair_sum_ge_of_supp_Z c3 hc3 hFc_le2 x.1 Z 7 (Or.inr rfl)
              (by rw [← hsupp_inter_card x.1 Z, hinterZ]; exact hZ_ge7)
            simpa [P] using this
          calc 36 = 4 * 9 := by norm_num
            _ = S.card * 9 := by rw [hS4]
            _ = ∑ _ ∈ S, 9 := by simp
            _ ≤ ∑ x ∈ S, (P x.1).card := Finset.sum_le_sum hge9
        have hsumP_eq : ∑ x ∈ S, (P x.1).card = ∑ c ∈ S.image Subtype.val, (P c).card :=
          (Finset.sum_image (f := fun c => (P c).card) (fun x _ y _ h => Subtype.ext h)).symm
        have hsumP_le : ∑ c ∈ S.image Subtype.val, (P c).card ≤ Z.card.choose 2 :=
          sum_pairs_Z_le hlin c3 (S.image Subtype.val) Z
        have hZ_ch : Z.card.choose 2 ≤ 28 := by
          calc Z.card.choose 2 ≤ Nat.choose 8 2 := Nat.choose_le_choose 2 hZ_le8
            _ = 28 := by decide
        omega
      · have hS_ge5 : 5 ≤ S.card := by omega
        obtain ⟨u, huZ⟩ := Finset.card_pos.mp (by
          have hPart : (W \ U).card + U.card = W.card :=
            Finset.card_sdiff_add_card_eq_card hU_sub
          omega : 0 < (W \ U).card)
        have huW : u ∈ W := Finset.sdiff_subset huZ
        have hu_supp : ∀ x ∈ S, u ∈ supp x.1 := by
          intro x hx
          by_contra hnot
          exact (Finset.mem_sdiff.mp huZ).2 (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨huW, hnot⟩⟩)
        have hS_sub : S.image Subtype.val ⊆ (L3.filter fun b => u ∈ b).attach.image
            fun B => c3 ⟨B.1, (Finset.mem_filter.mp B.2).1⟩ := by
          intro c hc
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨A, hAF, huA⟩ := hmem_supp.mp (hu_supp x hxS)
          exact Finset.mem_image.mpr ⟨⟨A.1, Finset.mem_filter.mpr ⟨A.2, huA⟩⟩, Finset.mem_attach _ _,
            by simpa using (Finset.mem_filter.mp hAF).2⟩
        have hcard_le4 : S.card ≤ 4 := by
          calc S.card = (S.image Subtype.val).card := (Finset.card_image_of_injective S Subtype.val_injective).symm
            _ ≤ ((L3.filter fun b => u ∈ b).attach.image fun B => c3 ⟨B.1, (Finset.mem_filter.mp B.2).1⟩).card :=
              Finset.card_le_card hS_sub
            _ ≤ (L3.filter fun b => u ∈ b).attach.card := Finset.card_image_le
            _ = (L3.filter fun b => u ∈ b).card := Finset.card_attach
            _ ≤ 4 := hdeg3 u huW
        omega
  obtain ⟨f₀, hf₀_inj, hf₀_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : ↑C₂ => freeW x.1)).mp hHall0
  let t' : ↑C₂ → Finset (Option (Fin 12)) := fun x =>
    insert none ((freeW x.1 \ {f₀ x}).image some)
  have hHall1 : ∀ S : Finset ↑C₂, S.card ≤ (S.biUnion t').card := by
    intro S
    by_contra hlt
    have hlt' : (S.biUnion t').card < S.card := by omega
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0; rw [h0] at hlt'; simp at hlt'
    let U' := S.biUnion fun x => freeW x.1 \ {f₀ x}
    have hU'_sub : U' ⊆ W := Finset.biUnion_subset.mpr fun x _ => Finset.sdiff_subset.trans Finset.sdiff_subset
    have hbiU_eq : S.biUnion t' = insert none (U'.image some) := by
      ext o
      rcases o with _ | v
      · constructor
        · intro _
          exact Finset.mem_insert_self _ _
        · intro _
          obtain ⟨x₀, hx₀⟩ := hSne
          exact Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_insert_self _ _⟩
      · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
          reduceCtorEq, false_or, t', U']
        constructor
        · rintro ⟨x, hxS, ⟨w, hw, rfl⟩⟩
          exact ⟨w, ⟨x, hxS, hw⟩, rfl⟩
        · rintro ⟨w, ⟨x, hxS, hw⟩, rfl⟩
          exact ⟨x, hxS, ⟨w, hw, rfl⟩⟩
    have hbiU_card : (S.biUnion t').card = 1 + U'.card := by
      rw [hbiU_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective U' (Option.some_injective (Fin 12)), add_comm]
      simp
    have hU'_le : U'.card + 2 ≤ S.card := by omega
    have hfree1_ge1 : ∀ x : ↑C₂, 1 ≤ (freeW x.1 \ {f₀ x}).card := by
      intro x
      have h2 := hfreeW_ge2 x.1 x.2
      have hsub : {f₀ x} ⊆ freeW x.1 := Finset.singleton_subset_iff.mpr (hf₀_mem x)
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_singleton] at this
      omega
    have hU'_ge1 : 1 ≤ U'.card := by
      obtain ⟨x₀, hx₀⟩ := hSne
      have hSub : freeW x₀.1 \ {f₀ x₀} ⊆ U' :=
        fun w hw => Finset.mem_biUnion.mpr ⟨x₀, hx₀, hw⟩
      exact (hfree1_ge1 x₀).trans (Finset.card_le_card hSub)
    have hS_le10 : S.card ≤ 10 := by
      calc S.card ≤ (Finset.univ : Finset ↑C₂).card := Finset.card_le_univ S
        _ = C₂.card := by rw [Finset.card_univ, Fintype.card_coe]
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ C₂
        _ = k := by simp
        _ ≤ 10 := hk10
    rcases Nat.lt_trichotomy S.card 3 with hS_lt3 | hS3 | hS_gt3
    · omega
    · have hU'1 : U'.card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hU'1
      have huW : u ∈ W := hU'_sub (by rw [hu_eq]; exact Finset.mem_singleton_self u)
      let Z := W \ U'
      have hZ9 : Z.card = 9 := by
        have hPart : Z.card + U'.card = W.card :=
          Finset.card_sdiff_add_card_eq_card hU'_sub
        omega
      have hfree1_eq : ∀ x ∈ S, freeW x.1 \ {f₀ x} = {u} := by
        intro x hx
        have hsub : freeW x.1 \ {f₀ x} ⊆ {u} := by
          rw [← hu_eq]
          intro w hw; exact Finset.mem_biUnion.mpr ⟨x, hx, hw⟩
        exact Finset.eq_of_subset_of_card_le hsub (by simpa using hfree1_ge1 x)
      have hu_not_supp : ∀ x ∈ S, u ∉ supp x.1 := by
        intro x hx
        have hu_mem : u ∈ freeW x.1 \ {f₀ x} := by rw [hfree1_eq x hx]; exact Finset.mem_singleton_self u
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu_mem).1).2
      have hsupp_ge8 : ∀ x ∈ S, 8 ≤ (supp x.1).card := by
        intro x hx
        have hZ_erase_sub : Z.erase (f₀ x) ⊆ supp x.1 := by
          intro z hz
          have hzZ := (Finset.mem_erase.mp hz).2
          have hzne := (Finset.mem_erase.mp hz).1
          have hzW : z ∈ W := Finset.sdiff_subset hzZ
          have hznU' : z ∉ U' := (Finset.mem_sdiff.mp hzZ).2
          by_contra hznS
          have hzf : z ∈ freeW x.1 \ {f₀ x} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzW, hznS⟩, by simpa using hzne⟩
          exact hznU' (Finset.mem_biUnion.mpr ⟨x, hx, hzf⟩)
        have h8 : 8 ≤ (Z.erase (f₀ x)).card := by
          have := Finset.pred_card_le_card_erase (s := Z) (a := f₀ x)
          omega
        exact h8.trans (Finset.card_le_card hZ_erase_sub)
      have hex_S : 30 ≤ ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
        have hge10 : ∀ x ∈ S, 10 ≤ ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) :=
          fun x hx => ex_ge_of_supp8 c3 hFc_le2 x.1 (by rw [← hsupp_card x.1]; exact hsupp_ge8 x hx)
        calc 30 = 3 * 10 := by norm_num
          _ = S.card * 10 := by rw [hS3]
          _ = ∑ _ ∈ S, 10 := by simp
          _ ≤ ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := Finset.sum_le_sum hge10
      obtain ⟨Bu, hBuL3, huBu⟩ := Finset.mem_biUnion.mp huW
      let Sblocks := S.biUnion fun x => (Fc x.1).image Subtype.val
      have hBu_not_Sblocks : Bu ∉ Sblocks := by
        intro hmem
        obtain ⟨x, hx, hBx⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨A, hAF, hAB⟩ := Finset.mem_image.mp hBx
        exact hu_not_supp x hx (hmem_supp.mpr ⟨A, hAF, hAB.symm ▸ huBu⟩)
      have hSblocks_sub : insert Bu Sblocks ⊆ L3 := by
        intro b hb
        simp only [Finset.mem_insert, Sblocks, Finset.mem_biUnion, Finset.mem_image] at hb
        rcases hb with rfl | ⟨x, _, A, _, rfl⟩
        · exact hBuL3
        · exact A.2
      have hSblocks_sum : ∑ b ∈ Sblocks, (b.card.choose 2 - 1) =
          ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
        have hdisj_x : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
            Disjoint ((Fc x.1).image Subtype.val) ((Fc y.1).image Subtype.val) := by
          intro x _ y _ hxy
          rw [Finset.disjoint_left]
          intro B hBx hBy
          obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hBx
          obtain ⟨A', hAF', hAA'⟩ := Finset.mem_image.mp hBy
          have hAeq : A = A' := Subtype.ext hAA'.symm
          exact hxy (Subtype.ext ((Finset.mem_filter.mp hAF).2.symm.trans (hAeq ▸ (Finset.mem_filter.mp hAF').2)))
        dsimp only [Sblocks]
        rw [Finset.sum_biUnion hdisj_x]
        apply Finset.sum_congr rfl; intro x _
        exact Finset.sum_image (fun A _ B _ h => Subtype.ext h)
      have hBu2 : 2 ≤ Bu.card.choose 2 - 1 := by
        have h3 : 3 ≤ Bu.card := (Finset.mem_filter.mp hBuL3).2
        have : 3 ≤ Bu.card.choose 2 := by
          calc 3 = Nat.choose 3 2 := by decide
            _ ≤ Bu.card.choose 2 := Nat.choose_le_choose 2 h3
        omega
      have h32 : 32 ≤ ∑ b ∈ L3, (b.card.choose 2 - 1) := by
        calc 32 = 2 + 30 := by norm_num
          _ ≤ (Bu.card.choose 2 - 1) + ∑ b ∈ Sblocks, (b.card.choose 2 - 1) := by rw [hSblocks_sum]; omega
          _ = ∑ b ∈ insert Bu Sblocks, (b.card.choose 2 - 1) :=
              (Finset.sum_insert (f := fun b => b.card.choose 2 - 1) hBu_not_Sblocks).symm
          _ ≤ ∑ b ∈ L3, (b.card.choose 2 - 1) := Finset.sum_le_sum_of_subset hSblocks_sub
      omega
    · let Z := W \ U'
      have hZ_sub : Z ⊆ W := Finset.sdiff_subset
      have hZ_le9 : Z.card ≤ 9 := by
        have hPart : Z.card + U'.card = W.card :=
          Finset.card_sdiff_add_card_eq_card hU'_sub
        omega
      have hsuppZ_ge : ∀ x ∈ S, Z.card - 1 ≤ (supp x.1 ∩ Z).card := by
        intro x hx
        have hZ_erase_sub : Z.erase (f₀ x) ⊆ supp x.1 ∩ Z := by
          intro z hz
          have hzZ := (Finset.mem_erase.mp hz).2
          have hzne := (Finset.mem_erase.mp hz).1
          refine Finset.mem_inter.mpr ⟨?_, hzZ⟩
          have hzW : z ∈ W := hZ_sub hzZ
          have hznU' : z ∉ U' := (Finset.mem_sdiff.mp hzZ).2
          by_contra hznS
          exact hznU' (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzW, hznS⟩, by simpa using hzne⟩⟩)
        exact le_trans (Finset.pred_card_le_card_erase) (Finset.card_le_card hZ_erase_sub)
      by_cases hS6 : 6 ≤ S.card
      · have hU'_lt10 : U'.card < 10 := by omega
        obtain ⟨u, huZ⟩ := Finset.card_pos.mp (by
          have hPart : Z.card + U'.card = W.card :=
            Finset.card_sdiff_add_card_eq_card hU'_sub
          omega : 0 < Z.card)
        have huW : u ∈ W := hZ_sub huZ
        let S_f := S.filter fun x => f₀ x = u
        let S_s := S.filter fun x => u ∈ supp x.1
        have hS_split : S ⊆ S_f ∪ S_s := by
          intro x hx
          by_cases hfx : f₀ x = u
          · exact Finset.mem_union_left S_s (Finset.mem_filter.mpr ⟨hx, hfx⟩)
          · refine Finset.mem_union_right S_f (Finset.mem_filter.mpr ⟨hx, ?_⟩)
            by_contra hunS
            exact (Finset.mem_sdiff.mp huZ).2
              (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huW, hunS⟩,
                fun h => hfx (Finset.mem_singleton.mp h).symm⟩⟩)
        have hSf_le1 : S_f.card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          exact hf₀_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hSs_ge5 : 5 ≤ S_s.card := by
          have := Finset.card_le_card hS_split
          have := Finset.card_union_le S_f S_s
          omega
        have hSs_sub : S_s.image Subtype.val ⊆ (L3.filter fun b => u ∈ b).attach.image
            fun B => c3 ⟨B.1, (Finset.mem_filter.mp B.2).1⟩ := by
          intro c hc
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨A, hAF, huA⟩ := hmem_supp.mp (Finset.mem_filter.mp hxS).2
          exact Finset.mem_image.mpr ⟨⟨A.1, Finset.mem_filter.mpr ⟨A.2, huA⟩⟩, Finset.mem_attach _ _,
            by simpa using (Finset.mem_filter.mp hAF).2⟩
        have hSs_le4 : S_s.card ≤ 4 := by
          calc S_s.card = (S_s.image Subtype.val).card := (Finset.card_image_of_injective S_s Subtype.val_injective).symm
            _ ≤ ((L3.filter fun b => u ∈ b).attach.image fun B => c3 ⟨B.1, (Finset.mem_filter.mp B.2).1⟩).card :=
              Finset.card_le_card hSs_sub
            _ ≤ (L3.filter fun b => u ∈ b).attach.card := Finset.card_image_le
            _ = (L3.filter fun b => u ∈ b).card := Finset.card_attach
            _ ≤ 4 := hdeg3 u huW
        omega
      · have hS45 : S.card = 4 ∨ S.card = 5 := by omega
        by_cases hZ9 : Z.card = 9
        · have hex_ge40 : 40 ≤ ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
            have hge10 : ∀ x ∈ S, 10 ≤ ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
              intro x hx
              have h1 := hsuppZ_ge x hx
              have h2 : (supp x.1 ∩ Z).card ≤ (supp x.1).card := Finset.card_le_card Finset.inter_subset_left
              exact ex_ge_of_supp8 c3 hFc_le2 x.1 (by rw [← hsupp_card x.1]; omega)
            calc 40 = 4 * 10 := by norm_num
              _ ≤ S.card * 10 := by rcases hS45 with h | h <;> rw [h] <;> omega
              _ = ∑ _ ∈ S, 10 := by simp
              _ ≤ ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := Finset.sum_le_sum hge10
          let Sblocks := S.biUnion fun x => (Fc x.1).image Subtype.val
          have hSblocks_sub : Sblocks ⊆ L3 := by
            intro b hb
            obtain ⟨x, _, hbx⟩ := Finset.mem_biUnion.mp hb
            obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hbx
            exact A.2
          have hSblocks_sum : ∑ b ∈ Sblocks, (b.card.choose 2 - 1) =
              ∑ x ∈ S, ∑ A ∈ Fc x.1, (A.1.card.choose 2 - 1) := by
            have hdisj_x : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
                Disjoint ((Fc x.1).image Subtype.val) ((Fc y.1).image Subtype.val) := by
              intro x _ y _ hxy
              rw [Finset.disjoint_left]
              intro B hBx hBy
              obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hBx
              obtain ⟨A', hAF', hAA'⟩ := Finset.mem_image.mp hBy
              have hAeq : A = A' := Subtype.ext hAA'.symm
              exact hxy (Subtype.ext ((Finset.mem_filter.mp hAF).2.symm.trans (hAeq ▸ (Finset.mem_filter.mp hAF').2)))
            dsimp only [Sblocks]
            rw [Finset.sum_biUnion hdisj_x]
            apply Finset.sum_congr rfl; intro x _
            exact Finset.sum_image (fun A _ B _ h => Subtype.ext h)
          have : ∑ b ∈ Sblocks, (b.card.choose 2 - 1) ≤ ∑ b ∈ L3, (b.card.choose 2 - 1) :=
            Finset.sum_le_sum_of_subset hSblocks_sub
          omega
        · have hZ_le8 : Z.card ≤ 8 := by omega
          let P : Fin k → Finset (Finset (Fin 12)) := fun c =>
            (Fc c).biUnion fun B => (B.1 ∩ Z).powersetCard 2
          have hsumP_eq : ∑ x ∈ S, (P x.1).card = ∑ c ∈ S.image Subtype.val, (P c).card :=
            (Finset.sum_image (f := fun c => (P c).card) (fun x _ y _ h => Subtype.ext h)).symm
          have hsumP_le : ∑ c ∈ S.image Subtype.val, (P c).card ≤ Z.card.choose 2 :=
            sum_pairs_Z_le hlin c3 (S.image Subtype.val) Z
          rcases hS45 with hS4 | hS5
          · have hZ8 : Z.card = 8 := by
              have hPart : Z.card + U'.card = W.card :=
                Finset.card_sdiff_add_card_eq_card hU'_sub
              omega
            have hsumP_ge : 36 ≤ ∑ x ∈ S, (P x.1).card := by
              have hge9 : ∀ x ∈ S, 9 ≤ (P x.1).card := by
                intro x hx
                have := pair_sum_ge_of_supp_Z c3 hc3 hFc_le2 x.1 Z 7 (Or.inr rfl)
                  (by rw [← hsupp_inter_card x.1 Z]; have := hsuppZ_ge x hx; omega)
                simpa [P] using this
              calc 36 = 4 * 9 := by norm_num
                _ = S.card * 9 := by rw [hS4]
                _ = ∑ _ ∈ S, 9 := by simp
                _ ≤ ∑ x ∈ S, (P x.1).card := Finset.sum_le_sum hge9
            have hZ_ch : Z.card.choose 2 = 28 := by rw [hZ8]; decide
            omega
          · have hZ78 : 7 ≤ Z.card := by
              have hPart : Z.card + U'.card = W.card :=
                Finset.card_sdiff_add_card_eq_card hU'_sub
              omega
            have hsumP_ge : 30 ≤ ∑ x ∈ S, (P x.1).card := by
              have hge6 : ∀ x ∈ S, 6 ≤ (P x.1).card := by
                intro x hx
                have := pair_sum_ge_of_supp_Z c3 hc3 hFc_le2 x.1 Z 6 (Or.inl rfl)
                  (by rw [← hsupp_inter_card x.1 Z]; have := hsuppZ_ge x hx; omega)
                simpa [P] using this
              calc 30 = 5 * 6 := by norm_num
                _ = S.card * 6 := by rw [hS5]
                _ = ∑ _ ∈ S, 6 := by simp
                _ ≤ ∑ x ∈ S, (P x.1).card := Finset.sum_le_sum hge6
            have hZ_ch : Z.card.choose 2 ≤ 28 := by
              calc Z.card.choose 2 ≤ Nat.choose 8 2 := Nat.choose_le_choose 2 hZ_le8
                _ = 28 := by decide
            omega
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t').mp hHall1
  let N : Fin k → Finset (Finset (Fin 12)) := fun c =>
    if hc : c ∈ C₂ then
      insert ({c₀, f₀ ⟨c, hc⟩} : Finset (Fin 12))
        (match f₁ ⟨c, hc⟩ with
        | some w => {({c₁, w} : Finset (Fin 12))}
        | none => ∅)
    else
      {({c₀, c₁} : Finset (Fin 12))}
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro c e he
    by_cases hc : c ∈ C₂
    · simp only [N, dif_pos hc, Finset.mem_insert] at he
      rcases he with rfl | he1
      · have hf0_inW : f₀ ⟨c, hc⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨c, hc⟩)
        exact mem_L2_of_not_W L hsize hcov (fun h => hc0_notW (h ▸ hf0_inW)) hc0_notW
      · rcases hfx : f₁ ⟨c, hc⟩ with _ | w
        · rw [hfx] at he1; simp at he1
        · rw [hfx] at he1
          obtain rfl := Finset.mem_singleton.mp he1
          have hw_mem := hf₁_mem ⟨c, hc⟩
          rw [hfx] at hw_mem
          simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hw_mem
          obtain ⟨w', hw', rfl⟩ := hw_mem
          have hw_inW : w' ∈ W := Finset.sdiff_subset (Finset.sdiff_subset hw')
          exact mem_L2_of_not_W L hsize hcov (fun h => hc1_notW (h ▸ hw_inW)) hc1_notW
    · simp only [N, dif_neg hc, Finset.mem_singleton] at he
      rw [he]
      exact mem_L2_of_not_W L hsize hcov hc01 hc0_notW
  · intro c e₁ he₁ e₂ he₂ hne
    by_cases hc : c ∈ C₂
    · simp only [N, dif_pos hc, Finset.mem_insert] at he₁ he₂
      have hf0_inW : f₀ ⟨c, hc⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨c, hc⟩)
      rcases hfx : f₁ ⟨c, hc⟩ with _ | w
      · rw [hfx] at he₁ he₂
        simp only [Finset.notMem_empty, or_false] at he₁ he₂
        exact absurd (he₁.trans he₂.symm) hne
      · have hw_mem := hf₁_mem ⟨c, hc⟩
        rw [hfx] at hw_mem he₁ he₂
        simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hw_mem
        obtain ⟨w', hw', rfl⟩ := hw_mem
        have hw_inW : w' ∈ W := Finset.sdiff_subset (Finset.sdiff_subset hw')
        have hw_ne_f0 : w' ≠ f₀ ⟨c, hc⟩ := by
          simpa using (Finset.mem_sdiff.mp hw').2
        simp only [Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
          · exact hc01 rfl
          · exact hc0_notW hw_inW
          · exact hc1_notW hf0_inW
          · exact hw_ne_f0.symm rfl
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
          · exact hc01.symm rfl
          · exact hc1_notW hf0_inW
          · exact hc0_notW hw_inW
          · exact hw_ne_f0 rfl
        · exact absurd rfl hne
    · simp only [N, dif_neg hc, Finset.mem_singleton] at he₁ he₂
      exact absurd (he₁.trans he₂.symm) hne
  · intro A e he
    have hAW : A.1 ⊆ W := fun z hz => Finset.mem_biUnion.mpr ⟨A.1, A.2, hz⟩
    by_cases hc : c3 A ∈ C₂
    · have hA_supp : A.1 ⊆ supp (c3 A) := fun z hz =>
        hmem_supp.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ A, rfl⟩, hz⟩
      simp only [N, dif_pos hc, Finset.mem_insert] at he
      rcases he with rfl | he1
      · have hf0_nA : f₀ ⟨c3 A, hc⟩ ∉ A.1 := fun h =>
          (Finset.mem_sdiff.mp (hf₀_mem ⟨c3 A, hc⟩)).2 (hA_supp h)
        rw [Finset.disjoint_left]; intro z hzA hze
        simp only [Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with rfl | rfl
        · exact hc0_notW (hAW hzA)
        · exact hf0_nA hzA
      · rcases hfx : f₁ ⟨c3 A, hc⟩ with _ | w
        · rw [hfx] at he1; simp at he1
        · rw [hfx] at he1
          obtain rfl := Finset.mem_singleton.mp he1
          have hw_mem := hf₁_mem ⟨c3 A, hc⟩
          rw [hfx] at hw_mem
          simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hw_mem
          obtain ⟨w', hw', rfl⟩ := hw_mem
          have hw_nA : w' ∉ A.1 := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw').1).2 (hA_supp h)
          rw [Finset.disjoint_left]; intro z hzA hze
          simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact hc1_notW (hAW hzA)
          · exact hw_nA hzA
    · simp only [N, dif_neg hc, Finset.mem_singleton] at he
      rw [he, Finset.disjoint_left]
      intro z hzA hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact hc0_notW (hAW hzA)
      · exact hc1_notW (hAW hzA)
  · have hc0_edges_card : k ≤ ((L.filter fun e => e.card = 2 ∧ c₀ ∈ e) ∩ Finset.univ.biUnion N).card := by
      let g₀ : Fin k → Finset (Fin 12) := fun c =>
        if hc : c ∈ C₂ then {c₀, f₀ ⟨c, hc⟩} else {c₀, c₁}
      have hg₀_inj : Function.Injective g₀ := by
        intro a b hab
        by_cases ha : a ∈ C₂ <;> by_cases hb : b ∈ C₂
        · simp only [g₀, dif_pos ha, dif_pos hb] at hab
          have hf0a : f₀ ⟨a, ha⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨a, ha⟩)
          have hf0b : f₀ ⟨b, hb⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨b, hb⟩)
          have hin : f₀ ⟨a, ha⟩ ∈ ({c₀, f₀ ⟨b, hb⟩} : Finset (Fin 12)) := by
            rw [← hab]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with heq | heq
          · exact absurd (heq ▸ hf0a) hc0_notW
          · exact congrArg Subtype.val (hf₀_inj heq)
        · simp only [g₀, dif_pos ha, dif_neg hb] at hab
          have hf0a : f₀ ⟨a, ha⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨a, ha⟩)
          have hin : f₀ ⟨a, ha⟩ ∈ ({c₀, c₁} : Finset (Fin 12)) := by
            rw [← hab]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with heq | heq
          · exact absurd (heq ▸ hf0a) hc0_notW
          · exact absurd (heq ▸ hf0a) hc1_notW
        · simp only [g₀, dif_neg ha, dif_pos hb] at hab
          have hf0b : f₀ ⟨b, hb⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨b, hb⟩)
          have hin : f₀ ⟨b, hb⟩ ∈ ({c₀, c₁} : Finset (Fin 12)) := by
            rw [hab]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with heq | heq
          · exact absurd (heq ▸ hf0b) hc0_notW
          · exact absurd (heq ▸ hf0b) hc1_notW
        · have hnotC2_sub : Finset.univ \ C₂ ⊆ Finset.univ.filter fun c : Fin k => 9 ≤ ∑ A ∈ Fc c, A.1.card := by
            intro c hc
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
            rw [← hsupp_card c]
            by_contra hlt9
            exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩)
          have hcard1 : (Finset.univ \ C₂).card ≤ 1 := (Finset.card_le_card hnotC2_sub).trans hm1
          exact Finset.card_le_one.mp hcard1 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
            b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
      have hg₀_sub : Finset.univ.image g₀ ⊆ (L.filter fun e => e.card = 2 ∧ c₀ ∈ e) ∩ Finset.univ.biUnion N := by
        intro e he
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
        have heN : g₀ c ∈ Finset.univ.biUnion N := by
          refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
          by_cases hc : c ∈ C₂
          · simp only [g₀, N, dif_pos hc, Finset.mem_insert, true_or]
          · simp only [g₀, N, dif_neg hc, Finset.mem_singleton]
        have heL2 : g₀ c ∈ L2 := by
          by_cases hc : c ∈ C₂
          · simp only [g₀, dif_pos hc]
            have hf0W : f₀ ⟨c, hc⟩ ∈ W := Finset.sdiff_subset (hf₀_mem ⟨c, hc⟩)
            exact mem_L2_of_not_W L hsize hcov (fun h => hc0_notW (h ▸ hf0W)) hc0_notW
          · simp only [g₀, dif_neg hc]
            exact mem_L2_of_not_W L hsize hcov hc01 hc0_notW
        have hc0e : c₀ ∈ g₀ c := by
          by_cases hc : c ∈ C₂ <;> simp [g₀, hc]
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, hc0e⟩, heN⟩
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image g₀).card := (Finset.card_image_of_injective Finset.univ hg₀_inj).symm
        _ ≤ ((L.filter fun e => e.card = 2 ∧ c₀ ∈ e) ∩ Finset.univ.biUnion N).card := Finset.card_le_card hg₀_sub
    have hc1_edges_card : k - 1 ≤ ((L.filter fun e => e.card = 2 ∧ c₁ ∈ e) ∩ Finset.univ.biUnion N).card := by
      let S₁ : Finset (Fin k) := Finset.univ.filter fun c =>
        if hc : c ∈ C₂ then (f₁ ⟨c, hc⟩).isSome else True
      have hS₁_ge : k - 1 ≤ S₁.card := by
        let Bad := Finset.univ.filter fun c : Fin k => ∃ hc : c ∈ C₂, f₁ ⟨c, hc⟩ = none
        have hBad_le1 : Bad.card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          obtain ⟨haC, hfa⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨hbC, hfb⟩ := (Finset.mem_filter.mp hb).2
          exact congrArg Subtype.val (hf₁_inj (hfa.trans hfb.symm))
        have huniv_sub : Finset.univ ⊆ S₁ ∪ Bad := by
          intro c _
          by_cases hc : c ∈ C₂
          · rcases hfx : f₁ ⟨c, hc⟩ with _ | w
            · exact Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨hc, hfx⟩⟩)
            · exact Finset.mem_union_left Bad (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simp [S₁, hc, hfx]⟩)
          · exact Finset.mem_union_left Bad (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simp [S₁, hc]⟩)
        have hCover := Finset.card_le_card huniv_sub
        have hUnion := Finset.card_union_le S₁ Bad
        rw [Finset.card_univ, Fintype.card_fin] at hCover
        omega
      let g₁ : Fin k → Finset (Fin 12) := fun c =>
        if hc : c ∈ C₂ then
          match f₁ ⟨c, hc⟩ with
          | some w => {c₁, w}
          | none => ∅
        else {c₀, c₁}
      have hg₁_inj : Set.InjOn g₁ (S₁ : Set (Fin k)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, S₁] at ha hb
        by_cases haC : a ∈ C₂ <;> by_cases hbC : b ∈ C₂
        · simp only [g₁, dif_pos haC, dif_pos hbC] at hab
          rcases hfa : f₁ ⟨a, haC⟩ with _ | wa <;> rcases hfb : f₁ ⟨b, hbC⟩ with _ | wb
          · simp [haC, hfa] at ha
          · simp [haC, hfa] at ha
          · simp [hbC, hfb] at hb
          · simp only [hfa, hfb] at hab
            have hwa_mem := hf₁_mem ⟨a, haC⟩
            rw [hfa] at hwa_mem
            simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hwa_mem
            obtain ⟨wa', hwa', hwa_eq⟩ := hwa_mem
            have hwa_W : wa ∈ W := hwa_eq ▸ Finset.sdiff_subset (Finset.sdiff_subset hwa')
            have hin : wa ∈ ({c₁, wb} : Finset (Fin 12)) := by rw [← hab]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with heq | heq
            · exact absurd (heq ▸ hwa_W) hc1_notW
            · have : f₁ ⟨a, haC⟩ = f₁ ⟨b, hbC⟩ := by rw [hfa, hfb, heq]
              exact congrArg Subtype.val (hf₁_inj this)
        · simp only [g₁, dif_pos haC, dif_neg hbC] at hab
          rcases hfa : f₁ ⟨a, haC⟩ with _ | wa
          · simp [haC, hfa] at ha
          · simp only [hfa] at hab
            have hwa_mem := hf₁_mem ⟨a, haC⟩
            rw [hfa] at hwa_mem
            simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hwa_mem
            obtain ⟨wa', hwa', hwa_eq⟩ := hwa_mem
            have hwa_W : wa ∈ W := hwa_eq ▸ Finset.sdiff_subset (Finset.sdiff_subset hwa')
            have hin : wa ∈ ({c₀, c₁} : Finset (Fin 12)) := by rw [← hab]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with heq | heq
            · exact absurd (heq ▸ hwa_W) hc0_notW
            · exact absurd (heq ▸ hwa_W) hc1_notW
        · simp only [g₁, dif_neg haC, dif_pos hbC] at hab
          rcases hfb : f₁ ⟨b, hbC⟩ with _ | wb
          · simp [hbC, hfb] at hb
          · simp only [hfb] at hab
            have hwb_mem := hf₁_mem ⟨b, hbC⟩
            rw [hfb] at hwb_mem
            simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hwb_mem
            obtain ⟨wb', hwb', hwb_eq⟩ := hwb_mem
            have hwb_W : wb ∈ W := hwb_eq ▸ Finset.sdiff_subset (Finset.sdiff_subset hwb')
            have hin : wb ∈ ({c₀, c₁} : Finset (Fin 12)) := by rw [hab]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with heq | heq
            · exact absurd (heq ▸ hwb_W) hc0_notW
            · exact absurd (heq ▸ hwb_W) hc1_notW
        · have hnotC2_sub : Finset.univ \ C₂ ⊆ Finset.univ.filter fun c : Fin k => 9 ≤ ∑ A ∈ Fc c, A.1.card := by
            intro c hc
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
            rw [← hsupp_card c]
            by_contra hlt9
            exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩)
          have hcard1 : (Finset.univ \ C₂).card ≤ 1 := (Finset.card_le_card hnotC2_sub).trans hm1
          exact Finset.card_le_one.mp hcard1 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haC⟩)
            b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbC⟩)
      have hg₁_sub : S₁.image g₁ ⊆ (L.filter fun e => e.card = 2 ∧ c₁ ∈ e) ∩ Finset.univ.biUnion N := by
        intro e he
        obtain ⟨c, hcS₁, rfl⟩ := Finset.mem_image.mp he
        have hcS₁' := (Finset.mem_filter.mp hcS₁).2
        by_cases hc : c ∈ C₂
        · rcases hfc : f₁ ⟨c, hc⟩ with _ | w
          · simp [hc, hfc] at hcS₁'
          · have hw_mem := hf₁_mem ⟨c, hc⟩
            rw [hfc] at hw_mem
            simp only [t', Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq, false_or] at hw_mem
            obtain ⟨w', hw', rfl⟩ := hw_mem
            have hw_inW : w' ∈ W := Finset.sdiff_subset (Finset.sdiff_subset hw')
            have heL2 : ({c₁, w'} : Finset (Fin 12)) ∈ L2 :=
              mem_L2_of_not_W L hsize hcov (fun h => hc1_notW (h ▸ hw_inW)) hc1_notW
            have heN : ({c₁, w'} : Finset (Fin 12)) ∈ Finset.univ.biUnion N := by
              refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
              simp [N, hc, hfc]
            have heCone : ({c₁, w'} : Finset (Fin 12)) ∈
                L.filter fun e => e.card = 2 ∧ c₁ ∈ e :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, by simp⟩
            simpa [g₁, hc, hfc] using Finset.mem_inter.mpr ⟨heCone, heN⟩
        · have heL2 : ({c₀, c₁} : Finset (Fin 12)) ∈ L2 :=
            mem_L2_of_not_W L hsize hcov hc01 hc0_notW
          have heN : ({c₀, c₁} : Finset (Fin 12)) ∈ Finset.univ.biUnion N :=
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, by simp [N, hc]⟩
          have heCone : ({c₀, c₁} : Finset (Fin 12)) ∈
              L.filter fun e => e.card = 2 ∧ c₁ ∈ e :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, by simp⟩
          simpa [g₁, hc] using Finset.mem_inter.mpr ⟨heCone, heN⟩
      calc k - 1 ≤ S₁.card := hS₁_ge
        _ = (S₁.image g₁).card := (Finset.card_image_of_injOn hg₁_inj).symm
        _ ≤ ((L.filter fun e => e.card = 2 ∧ c₁ ∈ e) ∩ Finset.univ.biUnion N).card := Finset.card_le_card hg₁_sub
    have hc0_deg11 : (L.filter fun e => e.card = 2 ∧ c₀ ∈ e).card = 11 := by
      simpa using deg2_cone_eq_11 L hsize hcov hc0_notW
    have hc1_deg11 : (L.filter fun e => e.card = 2 ∧ c₁ ∈ e).card = 11 := by
      simpa using deg2_cone_eq_11 L hsize hcov hc1_notW
    have hc0_rem : k + ((L.filter fun e => e.card = 2 ∧ c₀ ∈ e) \ Finset.univ.biUnion N).card ≤ 11 := by
      have hpart := Finset.card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ c₀ ∈ e) (Finset.univ.biUnion N)
      omega
    have hc1_rem : k + ((L.filter fun e => e.card = 2 ∧ c₁ ∈ e) \ Finset.univ.biUnion N).card ≤ 12 := by
      have hpart := Finset.card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ c₁ ∈ e) (Finset.univ.biUnion N)
      omega
    refine ⟨?_, c₁, hc1_notW, ?_⟩
    · intro v hv
      rcases hW_compl v hv with rfl | rfl
      · omega
      · exact hc1_rem
    · intro v hv hne
      rcases hW_compl v hv with rfl | rfl
      · exact hc0_rem
      · exact absurd rfl hne

set_option maxHeartbeats 1000000 in
private lemma close_all_w_lt (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (k : ℕ) (hk3 : 3 ≤ k) (hk10 : k ≤ 10)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin k, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2)
    (hm0 : ∀ c : Fin k, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9)
    (hm1 : (Finset.univ.filter fun c : Fin k =>
      9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1)
    (hlt : ∀ w ∈ (L.filter fun b => 3 ≤ b.card).biUnion id,
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card < 12 - k) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨N, hNL2, hNmatch, hNL3, hcone12, c₁, hc1_notW, hcone11⟩ :=
    stage1_cone_cover L hsize hlin hcov hle5 hLcard hw10 k hk3 hk10 c3 hc3 hFc_le2 hm0 hm1
  have hdeg : ∀ v : Fin 12,
      k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12 := by
    intro v
    by_cases hv : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id
    · have h1 := hlt v hv
      have h2 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := Finset.card_le_card Finset.sdiff_subset
      omega
    · exact hcone12 v hv
  have hS_sub : Finset.univ.filter (fun v : Fin 12 =>
      k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 12) ⊆ ({c₁} : Finset (Fin 12)) := by
    intro v hv
    have hv12 : k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 12 :=
      (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id
    · have h1 := hlt v hvW
      have h2 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := Finset.card_le_card Finset.sdiff_subset
      omega
    · by_contra hne
      have hne' : v ≠ c₁ := by simpa using hne
      have := hcone11 v hvW hne'
      omega
  refine E19H2R1Analytic.color_of_match_absorb_fournier_12
    L hsize k (by omega) c3 N hc3 hNmatch hNL3 hdeg ?_
  intro B hB hBne
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hBcard : B.card ≤ 1 := by
    simpa using Finset.card_le_card (hB.trans hS_sub)
  have hEmpty : (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
      fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heRem, _, heB⟩ := Finset.mem_filter.mp he
    have he2 : e.card = 2 := L2_pair_card (Finset.mem_sdiff.mp heRem).1
    have heCard := Finset.card_le_card heB
    omega
  simp [hEmpty]

set_option maxHeartbeats 4000000 in
private lemma close_k3 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin 3, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2)
    (hm0 : ∀ c : Fin 3, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9)
    (hm1 : (Finset.univ.filter fun c : Fin 3 =>
      9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  let W := L3.biUnion id
  change W.card = 10 at hw10
  obtain ⟨N₀, hN0L2, hN0match, hN0L3, hN0c12, c₁, hc1_notW, hN0c11⟩ :=
    stage1_cone_cover L hsize hlin hcov hle5 hLcard hw10 3 (le_refl 3) (by decide) c3 hc3 hFc_le2 hm0 hm1
  let validN : Finset (Fin 3 → Finset (Finset (Fin 12))) :=
    (Fintype.piFinset fun _ : Fin 3 => L2.powerset).filter fun N =>
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (A : ↑L3) e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v ∉ W, 3 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12) ∧
      (∀ v ∉ W, v ≠ c₁ → 3 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 11)
  have hN0_valid : N₀ ∈ validN := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c => Finset.mem_powerset.mpr (hN0L2 c), ?_⟩
    exact ⟨hN0match, hN0L3, hN0c12, hN0c11⟩
  obtain ⟨N, hN_valid, hN_max⟩ := Finset.exists_max_image validN (fun N => ∑ c : Fin 3, (N c).card) ⟨N₀, hN0_valid⟩
  have hN_mem := Finset.mem_filter.mp hN_valid
  have hN_L2 : ∀ c, N c ⊆ L2 := fun c => Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hN_mem.1 c)
  have hN_match := hN_mem.2.1
  have hN_L3 := hN_mem.2.2.1
  have hN_c12 := hN_mem.2.2.2.1
  have hN_c11 := hN_mem.2.2.2.2
  have hdegW : ∀ w ∈ W, (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 9 := by
    intro w hw
    exact deg2_le_9_of_mem_W L hlin hw
  have hdeg : ∀ v : Fin 12,
      3 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12 := by
    intro v
    by_cases hv : v ∈ W
    · have := hdegW v hv
      have hsub : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := Finset.card_le_card Finset.sdiff_subset
      omega
    · exact hN_c12 v hv
  set T : Finset (Fin 12) := Finset.univ.filter fun v : Fin 12 =>
    3 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 12
  have hT_W : ∀ w ∈ T ∩ W,
      (L3.filter fun b => w ∈ b).card = 1 ∧
      ∀ e ∈ Finset.univ.biUnion N, w ∉ e := by
    intro w hw
    obtain ⟨hwT, hwW⟩ := Finset.mem_inter.mp hw
    have hw12 : 3 + ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N).card = 12 :=
      (Finset.mem_filter.mp hwT).2
    have hdeg_eq9 : (L.filter fun e => e.card = 2 ∧ w ∈ e).card = 9 := by
      have h1 := hdegW w hwW
      have h2 : ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ w ∈ e).card := Finset.card_le_card Finset.sdiff_subset
      omega
    have hno_cov : ∀ e ∈ Finset.univ.biUnion N, w ∉ e := by
      intro e he hwe
      have heL2 : e ∈ L2 := by
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
        exact hN_L2 c hec
      have he_filt : e ∈ L.filter fun e => e.card = 2 ∧ w ∈ e :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, hwe⟩
      have he_inter : e ∈ (L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N :=
        Finset.mem_inter.mpr ⟨he_filt, he⟩
      have hpos : 0 < ((L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N).card :=
        Finset.card_pos.mpr ⟨e, he_inter⟩
      have hpart := Finset.card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      omega
    have hdeg3_le1 : (L3.filter fun b => w ∈ b).card ≤ 1 := by
      set Bw := L3.filter fun b => w ∈ b
      let F := Bw.biUnion fun b => b.erase w
      have hdisj_er : ∀ b₁ ∈ Bw, ∀ b₂ ∈ Bw, b₁ ≠ b₂ → Disjoint (b₁.erase w) (b₂.erase w) := by
        intro b₁ hb₁ b₂ hb₂ hne
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have hz_ne : z ≠ w := (Finset.mem_erase.mp hz₁).1
        have h1 : b₁ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
        have h2 : b₂ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
        have hsub : ({w, z} : Finset (Fin 12)) ⊆ b₁ ∩ b₂ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz₁).2, (Finset.mem_erase.mp hz₂).2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hz_ne.symm] at this
        have := hlin b₁ h1 b₂ h2 hne
        omega
      have hF_ge : 2 * Bw.card ≤ F.card := by
        rw [Finset.card_biUnion hdisj_er]
        calc 2 * Bw.card = ∑ _ ∈ Bw, 2 := by simp [mul_comm]
          _ ≤ ∑ b ∈ Bw, (b.erase w).card := by
            apply Finset.sum_le_sum; intro b hb
            have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2]
            omega
      have hF_sub : F ⊆ Finset.univ.erase w := by
        intro z hz
        obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzb).1, Finset.mem_univ z⟩
      have h2L_sub : (L.filter fun e => e.card = 2 ∧ w ∈ e).image (fun e => (e.erase w)) ⊆
          (Finset.univ.erase w \ F).image singleton := by
        -- better: map each e ∈ L2(w) to its other vertex x ∈ Finset.univ.erase w \ F
        intro s hs
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        have heL : e ∈ L := (Finset.mem_filter.mp he).1
        have he2 : e.card = 2 := (Finset.mem_filter.mp he).2.1
        have hwe : w ∈ e := (Finset.mem_filter.mp he).2.2
        have her1 : (e.erase w).card = 1 := by rw [Finset.card_erase_of_mem hwe, he2]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her1
        have hxw : x ≠ w := by
          have : x ∈ e.erase w := by rw [hx_eq]; simp
          exact (Finset.mem_erase.mp this).1
        have hxe : x ∈ e := by
          have : x ∈ e.erase w := by rw [hx_eq]; simp
          exact (Finset.mem_erase.mp this).2
        have hx_notF : x ∉ F := by
          intro hxF
          obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxF
          have hbe : b ≠ e := by
            intro heq
            have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            rw [heq] at h3
            omega
          have hsub : ({w, x} : Finset (Fin 12)) ⊆ b ∩ e := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, hwe⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hxb).2, hxe⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hxw.symm] at this
          have := hlin b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 e heL hbe
          omega
        refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩, hx_notF⟩, hx_eq.symm⟩
      have hinj_er : Set.InjOn (fun e : Finset (Fin 12) => e.erase w) ↑(L.filter fun e => e.card = 2 ∧ w ∈ e) := by
        intro e₁ he₁ e₂ he₂ heq
        have hw₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.2
        have hw₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.2
        change e₁.erase w = e₂.erase w at heq
        rw [← Finset.insert_erase hw₁, ← Finset.insert_erase hw₂, heq]
      have h9_le : 9 ≤ (Finset.univ.erase w \ F).card := by
        calc 9 = (L.filter fun e => e.card = 2 ∧ w ∈ e).card := hdeg_eq9.symm
          _ = ((L.filter fun e => e.card = 2 ∧ w ∈ e).image (fun e => e.erase w)).card :=
            (Finset.card_image_of_injOn hinj_er).symm
          _ ≤ ((Finset.univ.erase w \ F).image singleton).card := Finset.card_le_card h2L_sub
          _ ≤ (Finset.univ.erase w \ F).card := Finset.card_image_le
      have hpart := Finset.card_sdiff_add_card_eq_card hF_sub
      have her_card : (Finset.univ.erase w).card = 11 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      omega
    have hdeg3_ge1 : 1 ≤ (L3.filter fun b => w ∈ b).card := by
      obtain ⟨b, hbL3, hwb⟩ := Finset.mem_biUnion.mp hwW
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL3, hwb⟩⟩
    exact ⟨by omega, hno_cov⟩
  have hTW_indep : ∀ u ∈ T ∩ W, ∀ v ∈ T ∩ W,
      ({u, v} : Finset (Fin 12)) ∉ (L2 \ Finset.univ.biUnion N) := by
    intro u hu v hv huv
    have huvL2 : ({u, v} : Finset (Fin 12)) ∈ L2 := (Finset.mem_sdiff.mp huv).1
    have huv_nN : ({u, v} : Finset (Fin 12)) ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp huv).2
    have hAu := (hT_W u hu).1
    have hAv := (hT_W v hv).1
    have hu_nN := (hT_W u hu).2
    have hv_nN := (hT_W v hv).2
    obtain ⟨Au, hAu_eq⟩ := Finset.card_eq_one.mp hAu
    obtain ⟨Av, hAv_eq⟩ := Finset.card_eq_one.mp hAv
    have hAu_mem : Au ∈ L3.filter fun b => u ∈ b := by rw [hAu_eq]; exact Finset.mem_singleton_self Au
    have hAv_mem : Av ∈ L3.filter fun b => v ∈ b := by rw [hAv_eq]; exact Finset.mem_singleton_self Av
    let cu : Fin 3 := c3 ⟨Au, (Finset.mem_filter.mp hAu_mem).1⟩
    let cv : Fin 3 := c3 ⟨Av, (Finset.mem_filter.mp hAv_mem).1⟩
    have hex_c : ∃ c : Fin 3, c ≠ cu ∧ c ≠ cv := by
      have hcard_lt : ({cu, cv} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
        have := (Finset.card_insert_le cu {cv}).trans (by simp : ({cv} : Finset (Fin 3)).card + 1 ≤ 2)
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact ⟨c, fun h => hc_not (by simp [h]), fun h => hc_not (by simp [h])⟩
    obtain ⟨c, hcu, hcv⟩ := hex_c
    let N' := Function.update N c (insert ({u, v} : Finset (Fin 12)) (N c))
    have hN'_valid : N' ∈ validN := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_, ?_, ?_⟩
      · intro c'
        by_cases hc' : c' = c
        · subst c'
          simp only [N', Function.update_self, Finset.mem_powerset]
          exact Finset.insert_subset huvL2 (hN_L2 c)
        · simp only [N', Function.update_of_ne hc', Finset.mem_powerset]
          exact hN_L2 c'
      · intro c' e₁ he₁ e₂ he₂ hne
        by_cases hc' : c' = c
        · subst c'
          simp only [N', Function.update_self, Finset.mem_insert] at he₁ he₂
          rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            have he2N : e₂ ∈ Finset.univ.biUnion N := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hu_nN e₂ he2N hz2
            · exact hv_nN e₂ he2N hz2
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            have he1N : e₁ ∈ Finset.univ.biUnion N := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he₁⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact hu_nN e₁ he1N hz1
            · exact hv_nN e₁ he1N hz1
          · exact hN_match c e₁ he₁ e₂ he₂ hne
        · simp only [N', Function.update_of_ne hc'] at he₁ he₂
          exact hN_match c' e₁ he₁ e₂ he₂ hne
      · intro A e he
        by_cases hcA : c3 A = c
        · simp only [N', hcA, Function.update_self, Finset.mem_insert] at he
          rcases he with rfl | he
          · rw [Finset.disjoint_left]; intro z hzA hze
            simp only [Finset.mem_insert, Finset.mem_singleton] at hze
            rcases hze with hzu | hzv
            · rw [hzu] at hzA
              have hA_in : A.1 ∈ L3.filter fun b => u ∈ b := Finset.mem_filter.mpr ⟨A.2, hzA⟩
              rw [hAu_eq] at hA_in
              have hA_eq : A = ⟨Au, (Finset.mem_filter.mp hAu_mem).1⟩ := Subtype.ext (Finset.mem_singleton.mp hA_in)
              rw [hA_eq] at hcA
              exact hcu hcA.symm
            · rw [hzv] at hzA
              have hA_in : A.1 ∈ L3.filter fun b => v ∈ b := Finset.mem_filter.mpr ⟨A.2, hzA⟩
              rw [hAv_eq] at hA_in
              have hA_eq : A = ⟨Av, (Finset.mem_filter.mp hAv_mem).1⟩ := Subtype.ext (Finset.mem_singleton.mp hA_in)
              rw [hA_eq] at hcA
              exact hcv hcA.symm
          · exact hN_L3 A e (hcA ▸ he)
        · simp only [N', Function.update_of_ne hcA] at he
          exact hN_L3 A e he
      · intro w hw
        have hsub : ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N') ⊆
            ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N) := by
          apply Finset.sdiff_subset_sdiff Finset.Subset.rfl
          intro e he
          obtain ⟨c', _, hec'⟩ := Finset.mem_biUnion.mp he
          refine Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ c', ?_⟩
          by_cases hc' : c' = c
          · subst c'; simp [N', Function.update_self, Finset.mem_insert, hec']
          · simp [N', Function.update_of_ne hc', hec']
        exact le_trans (by have := Finset.card_le_card hsub; omega) (hN_c12 w hw)
      · intro w hw hne
        have hsub : ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N') ⊆
            ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N) := by
          apply Finset.sdiff_subset_sdiff Finset.Subset.rfl
          intro e he
          obtain ⟨c', _, hec'⟩ := Finset.mem_biUnion.mp he
          refine Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ c', ?_⟩
          by_cases hc' : c' = c
          · subst c'; simp [N', Function.update_self, Finset.mem_insert, hec']
          · simp [N', Function.update_of_ne hc', hec']
        exact le_trans (by have := Finset.card_le_card hsub; omega) (hN_c11 w hw hne)
    have hgt : ∑ c' : Fin 3, (N c').card < ∑ c' : Fin 3, (N' c').card := by
      have huv_nNc : ({u, v} : Finset (Fin 12)) ∉ N c :=
        fun h => huv_nN (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, h⟩)
      have hsplitN : ∑ c' : Fin 3, (N c').card =
          (N c).card + ∑ c' ∈ (Finset.univ : Finset (Fin 3)).erase c, (N c').card :=
        (Finset.add_sum_erase Finset.univ (fun c' => (N c').card) (Finset.mem_univ c)).symm
      have hsplitN' : ∑ c' : Fin 3, (N' c').card =
          (N' c).card + ∑ c' ∈ (Finset.univ : Finset (Fin 3)).erase c, (N' c').card :=
        (Finset.add_sum_erase Finset.univ (fun c' => (N' c').card) (Finset.mem_univ c)).symm
      have her_eq : ∑ c' ∈ (Finset.univ : Finset (Fin 3)).erase c, (N' c').card =
          ∑ c' ∈ (Finset.univ : Finset (Fin 3)).erase c, (N c').card := by
        apply Finset.sum_congr rfl; intro c' hc'
        simp [N', Function.update_of_ne (Finset.mem_erase.mp hc').1]
      rw [hsplitN, hsplitN', her_eq]
      simp [N', Function.update_self, Finset.card_insert_of_notMem huv_nNc]
    have hmax := hN_max N' hN'_valid
    omega
  have hforest : ∀ B : Finset (Fin 12),
      B ⊆ T → B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hBT hBne
    by_cases hBW : (B ∩ W).Nonempty
    · obtain ⟨x, hx⟩ := hBW
      obtain ⟨hxB, hxW⟩ := Finset.mem_inter.mp hx
      have hxT : x ∈ T := hBT hxB
      refine ⟨x, hxB, ?_⟩
      have hsub1 : (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B) ⊆ {({x, c₁} : Finset (Fin 12))} := by
        intro e he
        obtain ⟨heL2N, hxe, heB⟩ := Finset.mem_filter.mp he
        have heL2 : e ∈ L2 := (Finset.mem_sdiff.mp heL2N).1
        have he2 : e.card = 2 := (Finset.mem_filter.mp heL2).2
        have her1 : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe, he2]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her1
        have hyx : y ≠ x := by
          have : y ∈ e.erase x := by rw [hy_eq]; simp
          exact (Finset.mem_erase.mp this).1
        have hye : y ∈ e := by
          have : y ∈ e.erase x := by rw [hy_eq]; simp
          exact (Finset.mem_erase.mp this).2
        have hyB : y ∈ B := heB hye
        have hyT : y ∈ T := hBT hyB
        have he_pair : e = {x, y} := by
          rw [← Finset.insert_erase hxe, hy_eq]
        by_cases hyW : y ∈ W
        · exfalso
          exact hTW_indep x (Finset.mem_inter.mpr ⟨hxT, hxW⟩) y (Finset.mem_inter.mpr ⟨hyT, hyW⟩)
            (he_pair ▸ heL2N)
        · have hyc₁ : y = c₁ := by
            by_contra hne
            have := hN_c11 y hyW hne
            have hy12 : 3 + ((L.filter fun e => e.card = 2 ∧ y ∈ e) \ Finset.univ.biUnion N).card = 12 :=
              (Finset.mem_filter.mp hyT).2
            omega
          simp [he_pair, hyc₁]
      exact (Finset.card_le_card hsub1).trans (by simp)
    · obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      have hB_sub_c1 : B ⊆ {c₁} := by
        intro y hyB
        have hy_notW : y ∉ W := fun hyW => hBW ⟨y, Finset.mem_inter.mpr ⟨hyB, hyW⟩⟩
        have hyT : y ∈ T := hBT hyB
        by_contra hne
        have hne' : y ≠ c₁ := by simpa using hne
        have := hN_c11 y hy_notW hne'
        have hy12 : 3 + ((L.filter fun e => e.card = 2 ∧ y ∈ e) \ Finset.univ.biUnion N).card = 12 :=
          (Finset.mem_filter.mp hyT).2
        omega
      have hB1 : B.card ≤ 1 := (Finset.card_le_card hB_sub_c1).trans (by simp)
      have hemp : (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heL2N, _, heB⟩ := Finset.mem_filter.mp he
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heL2N).1).2
        have := Finset.card_le_card heB
        omega
      rw [hemp]
      simp
  exact E19H2R1Analytic.color_of_match_absorb_fournier_12
    L hsize 3 (by decide) c3 N hc3 hN_match hN_L3 hdeg hforest

set_option maxHeartbeats 1000000 in
def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∀ (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      (∀ c, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2) →
      (∀ c, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9) →
      (Finset.univ.filter fun c => 9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1 →
    ∀ (N : Fin 4 → Finset (Finset (Fin 12))),
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) →
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) e, e ∈ N (c3 A) → Disjoint A.1 e) →
      (∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        4 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12) →
      (∃ c₁ ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        ∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id, v ≠ c₁ →
          4 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 11) →
      (∃ w ∈ (L.filter fun b => 3 ≤ b.card).biUnion id,
        8 ≤ (L.filter fun e => e.card = 2 ∧ w ∈ e).card) →
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

set_option maxHeartbeats 1000000 in
def H2 : Prop :=
  ∀ (k : ℕ), 5 ≤ k → k ≤ 6 →
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∀ (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      (∀ c, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2) →
      (∀ c, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9) →
      (Finset.univ.filter fun c => 9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1 →
    ∀ (N : Fin k → Finset (Finset (Fin 12))),
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) →
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) e, e ∈ N (c3 A) → Disjoint A.1 e) →
      (∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12) →
      (∃ c₁ ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        ∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id, v ≠ c₁ →
          k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 11) →
      (∃ w ∈ (L.filter fun b => 3 ≤ b.card).biUnion id,
        12 - k ≤ (L.filter fun e => e.card = 2 ∧ w ∈ e).card) →
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

set_option maxHeartbeats 1000000 in
def H3 : Prop :=
  ∀ (k : ℕ), 7 ≤ k → k ≤ 10 →
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∀ (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      (∀ c, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card ≤ 2) →
      (∀ c, ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card ≤ 9) →
      (Finset.univ.filter fun c => 9 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c, A.1.card).card ≤ 1 →
    ∀ (N : Fin k → Finset (Finset (Fin 12))),
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) →
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) e, e ∈ N (c3 A) → Disjoint A.1 e) →
      (∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12) →
      (∃ c₁ ∉ (L.filter fun b => 3 ≤ b.card).biUnion id,
        ∀ v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id, v ≠ c₁ →
          k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 11) →
      (∃ w ∈ (L.filter fun b => 3 ≤ b.card).biUnion id,
        12 - k ≤ (L.filter fun e => e.card = 2 ∧ w ∈ e).card) →
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 L hsize hlin hcov hle5 hLcard hm4 _hm15 hw10 hno2 _hM _hcone2
  obtain ⟨k, c3, hk3, hk10, hc3, hFc_le2, hm0, hm1⟩ :=
    exists_mdisj_coloring L hsize hlin hcov hle5 hLcard hm4 hw10 hno2
  by_cases hk_eq3 : k = 3
  · subst hk_eq3
    exact close_k3 L hsize hlin hcov hle5 hLcard hw10 c3 hc3 hFc_le2 hm0 hm1
  · by_cases hall_lt : ∀ w ∈ (L.filter fun b => 3 ≤ b.card).biUnion id,
        (L.filter fun e => e.card = 2 ∧ w ∈ e).card < 12 - k
    · exact close_all_w_lt L hsize hlin hcov hle5 hLcard hw10 k hk3 hk10 c3 hc3 hFc_le2 hm0 hm1 hall_lt
    · push Not at hall_lt
      obtain ⟨N, hNL2, hNmatch, hNL3, hcone12, c₁, hc1_notW, hcone11⟩ :=
        stage1_cone_cover L hsize hlin hcov hle5 hLcard hw10 k hk3 hk10 c3 hc3 hFc_le2 hm0 hm1
      by_cases hk4 : k = 4
      · subst hk4
        exact h1 L hsize hlin hcov hle5 hLcard hm4 hw10 c3 hc3 hFc_le2 hm0 hm1
          N hNL2 hNmatch hNL3 hcone12 ⟨c₁, hc1_notW, hcone11⟩ (by simpa using hall_lt)
      · by_cases hk6 : k ≤ 6
        · exact h2 k (by omega) hk6 L hsize hlin hcov hle5 hLcard hm4 hw10 c3 hc3 hFc_le2 hm0 hm1
            N hNL2 hNmatch hNL3 hcone12 ⟨c₁, hc1_notW, hcone11⟩ hall_lt
        · exact h3 k (by omega) hk10 L hsize hlin hcov hle5 hLcard hm4 hw10 c3 hc3 hFc_le2 hm0 hm1
            N hNL2 hNmatch hNL3 hcone12 ⟨c₁, hc1_notW, hcone11⟩ hall_lt

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
