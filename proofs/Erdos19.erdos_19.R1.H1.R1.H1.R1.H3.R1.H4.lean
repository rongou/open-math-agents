-- Step 1: 5-color T_out!
-- Step 2: 3-color G_in (K_4 on 4 vertices has 1-factorization of size 3!)
-- Step 3: 8-color T_hit via singleton swap!
-- Step 4: List-color B_sp in the SAME 8 colors (Fin 8) via Galvin's theorem!
-- Step 5: Assemble proper 13-coloring of L = L3 L ∪ G' ⊇ S'!
-- Step 0: pick γ_in ∈ F13 h₁ ∩ F13 h₂ (card >= 10 + 11 - 13 = 8 > 0)
-- Step 1: Hall on N₁ into F₁' (card >= 9)!
-- Step 2: Hall on N₂ into F₂' (card >= 10) avoiding f₁ on N₁!
-- Credit: @MBimrose

import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_R1

open scoped Classical

private lemma exists_min_noncolorable {L : Finset (Finset (Fin 13))}
    (hnot : ¬ ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ S' ⊆ L,
      (¬ ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  suffices ∀ (k : ℕ) (S : Finset (Finset (Fin 13))), S.card ≤ k → S ⊆ L →
      (¬ ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
      ∃ S' ⊆ S,
        (¬ ∃ c : Finset (Fin 13) → Fin 13,
          ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
        (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
          ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) by
    exact this L.card L le_rfl Finset.Subset.rfl hnot
  intro k
  induction k with
  | zero =>
    intro S hSk _ hSnot
    exfalso; apply hSnot
    refine ⟨fun _ => 0, fun a ha => ?_⟩
    have := Finset.card_pos.mpr ⟨a, ha⟩; omega
  | succ k ih =>
    intro S hSk hSL hSnot
    by_cases hmin : ∀ e ∈ S, ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
    · exact ⟨S, Finset.Subset.rfl, hSnot, hmin⟩
    · have hex : ∃ e ∈ S, ¬ ∃ c : Finset (Fin 13) → Fin 13,
          ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
        by_contra h; apply hmin; intro e he; by_contra hn; exact h ⟨e, he, hn⟩
      obtain ⟨e, heS, henot⟩ := hex
      have hcard : (S.erase e).card ≤ k := by
        rw [Finset.card_erase_of_mem heS]; omega
      obtain ⟨S', hS'sub, hS'not, hS'min⟩ :=
        ih (S.erase e) hcard ((Finset.erase_subset e S).trans hSL) henot
      exact ⟨S', hS'sub.trans (Finset.erase_subset e S), hS'not, hS'min⟩

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∀ (S' : Finset (Finset (Fin 13))), S' ⊆ L →
    (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
    (((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card ≠ 3 ∨
      (∃ b ∈ L, 4 ≤ b.card) ∨
      3 ≤ ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
        9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
        ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card) →
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∀ (S' : Finset (Finset (Fin 13))), S' ⊆ L →
    (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
    ((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card = 3 →
    (∀ b ∈ L, b.card ≤ 3) →
    ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
      9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
      ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card ≤ 2 →
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hcore _ _ _ _ hL3
  suffices hcol : ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b by
    obtain ⟨c, hc⟩ := hcol
    exact ⟨fun A => c A.val, fun A B hne hint =>
      hc A.val A.property B.val B.property (fun h => hne (Subtype.ext h)) hint⟩
  by_contra hnot
  obtain ⟨S', hS'L, hS'not, hS'min⟩ := exists_min_noncolorable hnot
  by_cases hcond :
      ((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card ≠ 3 ∨
      (∃ b ∈ L, 4 ≤ b.card) ∨
      3 ≤ ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
        9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
        ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card
  · exact hS'not (h1 L hsize hlin hcov hcore hL3 S' hS'L hS'min hcond)
  · push Not at hcond
    rcases hcond with ⟨hH9_3, hle3, hZ2⟩
    exact hS'not (h2 L hsize hlin hcov hcore hL3 S' hS'L hS'min hH9_3
      (fun b hb => by have := hle3 b hb; omega) (by omega))

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_R1

namespace OMACombCase1

section

open Finset
open scoped Classical

namespace E19H4

abbrev Block := Finset (Fin 13)
abbrev Space := Finset Block

structure IsLinSpace (L : Space) : Prop where
  hcard : ∀ a ∈ L, 2 ≤ a.card
  hinter : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcover : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e

def IsProper (S : Space) (k : ℕ) (c : Block → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def Colorable (S : Space) (k : ℕ) : Prop :=
  ∃ c : Block → Fin k, IsProper S k c

lemma colorable_to_subtype13 (L : Space) (h : Colorable L 13) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun A => c A.val, fun A B hne hint =>
    hc A.val A.2 B.val B.2 (fun h => hne (Subtype.ext h)) hint⟩

lemma colorable_mono {S T : Space} {k : ℕ} (hST : S ⊆ T) (hT : Colorable T k) :
    Colorable S k := by
  obtain ⟨c, hc⟩ := hT
  exact ⟨c, fun a ha b hb hne hint => hc a (hST ha) b (hST hb) hne hint⟩

def inc (S : Space) (v : Fin 13) : Space := S.filter (fun b => v ∈ b)

def deg (S : Space) (v : Fin 13) : ℕ := (inc S v).card

def bdeg (S : Space) (a : Block) : ℕ :=
  ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

def L3 (L : Space) : Space := L.filter (fun b => 3 ≤ b.card)
def E2 (L : Space) : Space := L.filter (fun b => b.card = 2)

lemma unique_block_of_pair {L : Space} (hL : IsLinSpace L) {i j : Fin 13} (hij : i ≠ j)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b := by
  by_contra hne
  have h1 := hL.hinter a ha b hb hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have : ({i, j} : Block).card = 2 := card_pair hij
    exact this ▸ card_le_card hsub
  omega

lemma pair_eq_block_of_card_le_one {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {i j : Fin 13} (hij : i ≠ j) {a b : Block} (ha : a ∈ S) (hb : b ∈ S)
    (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b := by
  by_contra hne
  have h1 := hinter a ha b hb hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have : ({i, j} : Block).card = 2 := card_pair hij
    exact this ▸ card_le_card hsub
  omega

lemma biUnion_inc_erase {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
    (inc L v).biUnion (fun b => b.erase v) = univ.erase v := by
  ext w
  simp only [mem_biUnion, inc, mem_filter, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨b, ⟨_, _⟩, hwv, _⟩
    exact hwv
  · intro hwv
    obtain ⟨e, heL, hve, hwe⟩ := hL.hcover v w hwv.symm
    exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩

lemma pairwiseDisjoint_inc_erase {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    Set.PairwiseDisjoint (inc S v : Set Block) (fun b => b.erase v) := by
  intro a ha b hb hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwa hwb
  simp only [mem_coe, inc, mem_filter] at ha hb
  rw [mem_erase] at hwa hwb
  exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2 hb.2 hwb.2)

lemma sum_inc_card_sub_one_eq_12 {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
    ∑ b ∈ inc L v, (b.card - 1) = 12 := by
  have h1 : ∑ b ∈ inc L v, (b.erase v).card = ((inc L v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hL.hinter v)).symm
  rw [biUnion_inc_erase hL v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
  have h2 : ∀ b ∈ inc L v, (b.erase v).card = b.card - 1 := fun b hb =>
    card_erase_of_mem (mem_filter.mp hb).2
  rw [sum_congr rfl h2] at h1
  exact h1

lemma sum_inc_card_sub_one_le_12 {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ∑ b ∈ inc S v, (b.card - 1) ≤ 12 := by
  have h1 : ∑ b ∈ inc S v, (b.erase v).card = ((inc S v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hinter v)).symm
  have h2 : ∀ b ∈ inc S v, (b.erase v).card = b.card - 1 := fun b hb =>
    card_erase_of_mem (mem_filter.mp hb).2
  rw [sum_congr rfl h2] at h1
  rw [h1]
  have hsub : (inc S v).biUnion (fun b => b.erase v) ⊆ univ.erase v := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨b, _, hwb⟩ := hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, mem_univ w⟩
  calc ((inc S v).biUnion (fun b => b.erase v)).card
      ≤ (univ.erase v).card := card_le_card hsub
    _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

lemma sum_pairs_eq_156 {L : Space} (hL : IsLinSpace L) :
    ∑ b ∈ L, b.card * (b.card - 1) = 156 := by
  have h1 : ∑ v : Fin 13, ∑ b ∈ inc L v, (b.card - 1) = 156 := by
    simp_rw [sum_inc_card_sub_one_eq_12 hL]
    simp
  rw [← h1]
  trans ∑ v : Fin 13, ∑ b ∈ L, (if v ∈ b then b.card - 1 else 0)
  · rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
  · refine sum_congr rfl fun v _ => ?_
    rw [inc, sum_filter]

lemma sum_pairs_sub_le_156 {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) :
    ∑ b ∈ S, b.card * (b.card - 1) ≤ 156 := by
  have h1 : ∑ v : Fin 13, ∑ b ∈ inc S v, (b.card - 1) ≤ 156 := by
    calc ∑ v : Fin 13, ∑ b ∈ inc S v, (b.card - 1)
        ≤ ∑ _v : Fin 13, 12 := sum_le_sum fun v _ => sum_inc_card_sub_one_le_12 hinter v
      _ = 156 := by simp
  calc ∑ b ∈ S, b.card * (b.card - 1)
      = ∑ b ∈ S, ∑ v : Fin 13, (if v ∈ b then b.card - 1 else 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
    _ = ∑ v : Fin 13, ∑ b ∈ inc S v, (b.card - 1) := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [inc, sum_filter]
    _ ≤ 156 := h1

lemma sum_pairs_in_subset {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (Q : Block) :
    ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1) ≤ Q.card * (Q.card - 1) := by
  have h1 : ∀ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) ≤ Q.card - 1 := by
    intro v hv
    have hdisj : Set.PairwiseDisjoint (inc S v : Set Block) (fun b => (b ∩ Q).erase v) := by
      intro a ha b hb hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwa hwb
      simp only [mem_coe, inc, mem_filter] at ha hb
      rw [mem_erase, mem_inter] at hwa hwb
      exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2.1 hb.2 hwb.2.1)
    have hcard : ∑ b ∈ inc S v, ((b ∩ Q).erase v).card =
        ((inc S v).biUnion (fun b => (b ∩ Q).erase v)).card :=
      (card_biUnion hdisj).symm
    have heq : ∀ b ∈ inc S v, ((b ∩ Q).erase v).card = (b ∩ Q).card - 1 := fun b hb =>
      card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2, hv⟩)
    rw [sum_congr rfl heq] at hcard
    rw [hcard]
    have hsub : (inc S v).biUnion (fun b => (b ∩ Q).erase v) ⊆ Q.erase v := by
      intro w hw
      rw [mem_biUnion] at hw
      obtain ⟨b, _, hwb⟩ := hw
      rw [mem_erase, mem_inter] at hwb
      exact mem_erase.mpr ⟨hwb.1, hwb.2.2⟩
    exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)
  calc ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1)
      = ∑ b ∈ S, ∑ v ∈ Q, (if v ∈ b then (b ∩ Q).card - 1 else 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, show Q.filter (fun v => v ∈ b) = b ∩ Q by
          ext x; simp [and_comm], sum_const, smul_eq_mul]
    _ = ∑ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [inc, sum_filter]
    _ ≤ ∑ _v ∈ Q, (Q.card - 1) := sum_le_sum h1
    _ = Q.card * (Q.card - 1) := by rw [sum_const, smul_eq_mul]

lemma bdeg_le_sum_deg_sub_one {S : Space} (a : Block) (ha : a ∈ S) :
    bdeg S a ≤ ∑ v ∈ a, (deg S v - 1) := by
  have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion (fun v => (inc S v).erase a) := by
    intro b hb
    rw [mem_filter, mem_erase] at hb
    obtain ⟨v, hv⟩ := hb.2
    rw [mem_inter] at hv
    rw [mem_biUnion]
    exact ⟨v, hv.1, mem_erase.mpr ⟨hb.1.1, mem_filter.mpr ⟨hb.1.2, hv.2⟩⟩⟩
  calc bdeg S a
      ≤ (a.biUnion (fun v => (inc S v).erase a)).card := card_le_card hsub
    _ ≤ ∑ v ∈ a, ((inc S v).erase a).card := card_biUnion_le
    _ = ∑ v ∈ a, (deg S v - 1) := by
        refine sum_congr rfl fun v hv => ?_
        rw [deg, card_erase_of_mem (show a ∈ inc S v from mem_filter.mpr ⟨ha, hv⟩)]

lemma bdeg_eq_sum_deg_sub_one {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Block} (ha : a ∈ S) :
    bdeg S a = ∑ v ∈ a, (deg S v - 1) := by
  have hset : (S.erase a).filter (fun b => (a ∩ b).Nonempty) =
      a.biUnion (fun v => (inc S v).erase a) := by
    ext b
    simp only [mem_filter, mem_erase, mem_biUnion, inc]
    constructor
    · rintro ⟨⟨hne, hbS⟩, ⟨v, hv⟩⟩
      rw [mem_inter] at hv
      exact ⟨v, hv.1, hne, hbS, hv.2⟩
    · rintro ⟨v, hva, hne, hbS, hvb⟩
      exact ⟨⟨hne, hbS⟩, ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩⟩
  rw [bdeg, hset, card_biUnion]
  · refine sum_congr rfl fun v hv => ?_
    rw [deg, card_erase_of_mem (show a ∈ inc S v from mem_filter.mpr ⟨ha, hv⟩)]
  · intro u hu v hv huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hbu hbv
    simp only [mem_erase, inc, mem_filter] at hbu hbv
    exact hbu.1 (pair_eq_block_of_card_le_one hinter huv hbu.2.1 ha hbu.2.2 hbv.2.2 hu hv)

lemma pair_budget_le_five {L : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) :
    3 * (L3 L).card + 3 * (L.filter (fun b => b.card = 4)).card +
      7 * (L.filter (fun b => b.card = 5)).card + (E2 L).card = 78 := by
  have hsum := sum_pairs_eq_156 hL
  have hpt : ∀ b ∈ L, b.card * (b.card - 1) =
      (if 3 ≤ b.card then 6 else 0) +
      (if b.card = 4 then 6 else 0) +
      (if b.card = 5 then 14 else 0) +
      (if b.card = 2 then 2 else 0) := by
    intro b hb
    have h2 := hL.hcard b hb
    have h5 := hmax b hb
    interval_cases b.card <;> decide
  rw [sum_congr rfl hpt] at hsum
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hsum
  rw [L3, E2]
  omega

lemma max_block_le_five {L : Space} (hL : IsLinSpace L)
    (hcore : ∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, 13 ≤ bdeg S a)
    (hL3 : 20 ≤ (L3 L).card) :
    ∀ b ∈ L, b.card ≤ 5 := by
  intro b0 hb0
  by_contra hgt
  push Not at hgt
  set Q : Block := univ \ b0
  have hQcard : Q.card = 13 - b0.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hsub_ge2 : ∀ a ∈ (L3 L).erase b0, 2 ≤ (a ∩ Q).card := by
    intro a ha
    rw [mem_erase, L3, mem_filter] at ha
    have h1 := hL.hinter a ha.2.1 b0 hb0 ha.1
    have hpart : a.card = (a ∩ b0).card + (a ∩ Q).card := by
      have hu : (a ∩ b0) ∪ (a ∩ Q) = a := by
        ext x; simp [Q]; tauto
      have hd : Disjoint (a ∩ b0) (a ∩ Q) := by
        rw [disjoint_left]; intro x hx1 hx2; simp [Q] at hx1 hx2; exact hx2.2 hx1.2
      rw [← card_union_of_disjoint hd, hu]
    omega
  have hpairQ := sum_pairs_in_subset (S := (L3 L).erase b0)
    (fun a ha b hb hne => hL.hinter a (mem_filter.mp (mem_of_mem_erase ha)).1
      b (mem_filter.mp (mem_of_mem_erase hb)).1 hne) Q
  by_cases h7 : 7 ≤ b0.card
  ·
    have h1 : 2 * ((L3 L).erase b0).card ≤ ∑ a ∈ (L3 L).erase b0, (a ∩ Q).card * ((a ∩ Q).card - 1) := by
      calc 2 * ((L3 L).erase b0).card
          = ∑ _a ∈ (L3 L).erase b0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ (L3 L).erase b0, (a ∩ Q).card * ((a ∩ Q).card - 1) := by
            refine sum_le_sum fun a ha => ?_
            have h2 := hsub_ge2 a ha
            have : 1 ≤ (a ∩ Q).card - 1 := by omega
            nlinarith
    have h19 : 19 ≤ ((L3 L).erase b0).card := by
      have : b0 ∈ L3 L := mem_filter.mpr ⟨hb0, by omega⟩
      rw [card_erase_of_mem this]; omega
    have hQ6 : Q.card ≤ 6 := by omega
    have hQ30 : Q.card * (Q.card - 1) ≤ 30 := by
      interval_cases Q.card <;> decide
    omega
  ·
    have hb6 : b0.card = 6 := by omega
    have hQ7 : Q.card = 7 := by omega
    set Rest : Space := (L3 L).erase b0
    have hb0L3 : b0 ∈ L3 L := mem_filter.mpr ⟨hb0, by omega⟩
    have hRest19 : 19 ≤ Rest.card := by
      rw [card_erase_of_mem hb0L3]; omega
    set Rin : Space := Rest.filter (fun a => 3 ≤ (a ∩ Q).card)
    set Rcr : Space := Rest.filter (fun a => (a ∩ Q).card = 2)
    have hRest_split : Rest.card = Rin.card + Rcr.card := by
      have hu : Rin ∪ Rcr = Rest := by
        ext a; simp only [Rin, Rcr, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ha
          have h2 := hsub_ge2 a ha
          by_cases h3 : 3 ≤ (a ∩ Q).card
          · exact Or.inl ⟨ha, h3⟩
          · exact Or.inr ⟨ha, by omega⟩
      have hd : Disjoint Rin Rcr := by
        rw [disjoint_left]; intro a ha1 ha2
        simp only [Rin, Rcr, mem_filter] at ha1 ha2; omega
      rw [← hu, card_union_of_disjoint hd]

    have hpair42 : 6 * Rin.card + 2 * Rcr.card ≤ 42 := by
      have hlb : 6 * Rin.card + 2 * Rcr.card ≤ ∑ a ∈ Rest, (a ∩ Q).card * ((a ∩ Q).card - 1) := by
        have hpt : ∀ a ∈ Rest,
            (if 3 ≤ (a ∩ Q).card then 6 else 0) + (if (a ∩ Q).card = 2 then 2 else 0) ≤
              (a ∩ Q).card * ((a ∩ Q).card - 1) := by
          intro a ha
          have h2 := hsub_ge2 a ha
          by_cases h3 : 3 ≤ (a ∩ Q).card
          · have h2' : ¬ (a ∩ Q).card = 2 := by omega
            simp only [h3, h2', ↓reduceIte, add_zero]
            have : 2 ≤ (a ∩ Q).card - 1 := by omega
            nlinarith
          · have h2' : (a ∩ Q).card = 2 := by omega
            simp only [h2', ↓reduceIte]; decide
        calc 6 * Rin.card + 2 * Rcr.card
            = ∑ a ∈ Rest, ((if 3 ≤ (a ∩ Q).card then 6 else 0) +
                (if (a ∩ Q).card = 2 then 2 else 0)) := by
              simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
                smul_eq_mul, Rin, Rcr]; ring
          _ ≤ ∑ a ∈ Rest, (a ∩ Q).card * ((a ∩ Q).card - 1) := sum_le_sum hpt
      have hQ42 : Q.card * (Q.card - 1) = 42 := by rw [hQ7]
      omega

    have hRcr_hit : ∀ a ∈ Rcr, (a ∩ b0).card = 1 ∧ a.card = 3 := by
      intro a ha
      have haRest : a ∈ Rest := (mem_filter.mp ha).1
      have haQ : (a ∩ Q).card = 2 := (mem_filter.mp ha).2
      have haL3 := mem_of_mem_erase haRest
      have haL := (mem_filter.mp haL3).1
      have ha3 := (mem_filter.mp haL3).2
      have h1 := hL.hinter a haL b0 hb0 (ne_of_mem_erase haRest)
      have hpart : a.card = (a ∩ b0).card + (a ∩ Q).card := by
        have hu : (a ∩ b0) ∪ (a ∩ Q) = a := by ext x; simp [Q]; tauto
        have hd : Disjoint (a ∩ b0) (a ∩ Q) := by
          rw [disjoint_left]; intro x hx1 hx2; simp [Q] at hx1 hx2; exact hx2.2 hx1.2
        rw [← card_union_of_disjoint hd, hu]
      omega

    have hRcr_x : ∀ x ∈ b0, (Rcr.filter (fun a => x ∈ a)).card ≤ 3 := by
      intro x hx
      have h12 := sum_inc_card_sub_one_eq_12 hL x
      have hb0_in : b0 ∈ inc L x := mem_filter.mpr ⟨hb0, hx⟩
      have hsub : Rcr.filter (fun a => x ∈ a) ⊆ (inc L x).erase b0 := by
        intro a ha
        rw [mem_filter] at ha
        have haRest := (mem_filter.mp ha.1).1
        exact mem_erase.mpr ⟨ne_of_mem_erase haRest,
          mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase haRest)).1, ha.2⟩⟩
      have hsum_er : ∑ a ∈ (inc L x).erase b0, (a.card - 1) = 7 := by
        have := add_sum_erase (inc L x) (fun a => a.card - 1) hb0_in
        omega
      have h2 : 2 * (Rcr.filter (fun a => x ∈ a)).card ≤
          ∑ a ∈ (inc L x).erase b0, (a.card - 1) := by
        calc 2 * (Rcr.filter (fun a => x ∈ a)).card
            = ∑ _a ∈ Rcr.filter (fun a => x ∈ a), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ Rcr.filter (fun a => x ∈ a), (a.card - 1) := by
              refine sum_le_sum fun a ha => ?_
              have := (hRcr_hit a (mem_filter.mp ha).1).2
              omega
          _ ≤ ∑ a ∈ (inc L x).erase b0, (a.card - 1) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      omega
    have hRcr18 : Rcr.card ≤ 18 := by
      have hbi : Rcr ⊆ b0.biUnion (fun x => Rcr.filter (fun a => x ∈ a)) := by
        intro a ha
        have h1 := (hRcr_hit a ha).1
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (a ∩ b0).card)
        rw [mem_inter] at hx
        exact mem_biUnion.mpr ⟨x, hx.2, mem_filter.mpr ⟨ha, hx.1⟩⟩
      calc Rcr.card
          ≤ (b0.biUnion (fun x => Rcr.filter (fun a => x ∈ a))).card := card_le_card hbi
        _ ≤ ∑ x ∈ b0, (Rcr.filter (fun a => x ∈ a)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ b0, 3 := sum_le_sum hRcr_x
        _ = 18 := by rw [sum_const, smul_eq_mul, hb6]

    have hRin1 : Rin.card = 1 := by omega
    have hRcr_eq : Rcr.card = 18 := by omega
    obtain ⟨T, hT_eq⟩ := card_eq_one.mp hRin1
    have hT_in : T ∈ Rin := hT_eq ▸ mem_singleton_self T
    have hT_Rest : T ∈ Rest := (mem_filter.mp hT_in).1
    have hT_L3 : T ∈ L3 L := mem_of_mem_erase hT_Rest
    have hT_L : T ∈ L := (mem_filter.mp hT_L3).1

    have hTQ3 : (T ∩ Q).card = 3 := by
      have h3 := (mem_filter.mp hT_in).2
      have hRest_sum : ∑ a ∈ Rest, (a ∩ Q).card * ((a ∩ Q).card - 1) =
          (T ∩ Q).card * ((T ∩ Q).card - 1) + 36 := by
        have hsplit : Rest = Rin ∪ Rcr := by
          ext a; simp only [Rin, Rcr, mem_union, mem_filter]
          constructor
          · intro ha
            have h2 := hsub_ge2 a ha
            by_cases h3' : 3 ≤ (a ∩ Q).card
            · exact Or.inl ⟨ha, h3'⟩
            · exact Or.inr ⟨ha, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hd : Disjoint Rin Rcr := by
          rw [disjoint_left]; intro a ha1 ha2; simp only [Rin, Rcr, mem_filter] at ha1 ha2; omega
        rw [hsplit, sum_union hd, hT_eq, sum_singleton]
        congr 1
        have hpt2 : ∀ a ∈ Rcr, (a ∩ Q).card * ((a ∩ Q).card - 1) = 2 := fun a ha => by
          rw [(mem_filter.mp ha).2]
        rw [sum_congr rfl hpt2, sum_const, smul_eq_mul, hRcr_eq]
      have hQ42 : Q.card * (Q.card - 1) = 42 := by rw [hQ7]
      have hle6 : (T ∩ Q).card * ((T ∩ Q).card - 1) ≤ 6 := by omega
      have : (T ∩ Q).card ≤ 3 := by
        by_contra h4
        have : 4 ≤ (T ∩ Q).card := by omega
        have : 3 ≤ (T ∩ Q).card - 1 := by omega
        nlinarith
      omega

    have hT_sub_Q : T ⊆ Q := by

      intro x hxT
      by_contra hxQ
      have hxb0 : x ∈ b0 := by
        simp only [Q, mem_sdiff, mem_univ, true_and] at hxQ
        exact not_not.mp hxQ

      have hx3 : (Rcr.filter (fun a => x ∈ a)).card = 3 := by
        by_contra hne3
        have hlt3 : (Rcr.filter (fun a => x ∈ a)).card ≤ 2 := by
          have := hRcr_x x hxb0; omega
        have hsum_lt : ∑ y ∈ b0, (Rcr.filter (fun a => y ∈ a)).card < 18 := by
          have := add_sum_erase b0 (fun y => (Rcr.filter (fun a => y ∈ a)).card) hxb0
          have hrest : ∑ y ∈ b0.erase x, (Rcr.filter (fun a => y ∈ a)).card ≤ 15 := by
            calc ∑ y ∈ b0.erase x, (Rcr.filter (fun a => y ∈ a)).card
                ≤ ∑ _y ∈ b0.erase x, 3 := sum_le_sum fun y hy => hRcr_x y (mem_of_mem_erase hy)
              _ = 15 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hxb0, hb6]
          omega
        have hbi : Rcr ⊆ b0.biUnion (fun y => Rcr.filter (fun a => y ∈ a)) := by
          intro a ha
          have h1 := (hRcr_hit a ha).1
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (a ∩ b0).card)
          rw [mem_inter] at hy
          exact mem_biUnion.mpr ⟨y, hy.2, mem_filter.mpr ⟨ha, hy.1⟩⟩
        have := (card_le_card hbi).trans card_biUnion_le
        omega

      have hT_not_Rcr : T ∉ Rcr := by
        intro hTR; have := (mem_filter.mp hTR).2; omega
      have hsub_inc : insert T (Rcr.filter (fun a => x ∈ a)) ⊆ (inc L x).erase b0 := by
        intro a ha
        rw [mem_insert] at ha
        rcases ha with rfl | ha
        · exact mem_erase.mpr ⟨ne_of_mem_erase hT_Rest, mem_filter.mpr ⟨hT_L, hxT⟩⟩
        · rw [mem_filter] at ha
          have haRest := (mem_filter.mp ha.1).1
          exact mem_erase.mpr ⟨ne_of_mem_erase haRest,
            mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase haRest)).1, ha.2⟩⟩
      have h12 := sum_inc_card_sub_one_eq_12 hL x
      have hsum_er : ∑ a ∈ (inc L x).erase b0, (a.card - 1) = 7 := by
        have := add_sum_erase (inc L x) (fun a => a.card - 1) (mem_filter.mpr ⟨hb0, hxb0⟩)
        omega
      have hge8 : 8 ≤ ∑ a ∈ insert T (Rcr.filter (fun a => x ∈ a)), (a.card - 1) := by
        rw [sum_insert (fun h => hT_not_Rcr (mem_filter.mp h).1)]
        have hT4 : 4 ≤ T.card := by
          have : insert x (T ∩ Q) ⊆ T := by
            intro z hz; rw [mem_insert] at hz
            rcases hz with rfl | hz
            · exact hxT
            · exact (mem_inter.mp hz).1
          have hxni : x ∉ T ∩ Q := fun h => hxQ (mem_inter.mp h).2
          have := card_le_card this
          rw [card_insert_of_notMem hxni, hTQ3] at this
          omega
        have h6 : ∑ a ∈ Rcr.filter (fun a => x ∈ a), (a.card - 1) = 6 := by
          have hpt : ∀ a ∈ Rcr.filter (fun a => x ∈ a), a.card - 1 = 2 := fun a ha => by
            have := (hRcr_hit a (mem_filter.mp ha).1).2; omega
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hx3]
        omega
      have := sum_le_sum_of_subset_of_nonneg (f := fun a => a.card - 1) hsub_inc
        fun _ _ _ => Nat.zero_le _
      omega
    have hTcard : T.card = 3 := by
      have : T ∩ Q = T := inter_eq_left.mpr hT_sub_Q
      rw [← this, hTQ3]

    have hE2_cross : ∀ e ∈ E2 L, (e ∩ b0).card = 1 ∧ (e ∩ Q).card = 1 := by
      intro e he
      rw [E2, mem_filter] at he
      have hpart : e.card = (e ∩ b0).card + (e ∩ Q).card := by
        have hu : (e ∩ b0) ∪ (e ∩ Q) = e := by ext x; simp [Q]; tauto
        have hd : Disjoint (e ∩ b0) (e ∩ Q) := by
          rw [disjoint_left]; intro x hx1 hx2; simp [Q] at hx1 hx2; exact hx2.2 hx1.2
        rw [← card_union_of_disjoint hd, hu]
      have h1 : (e ∩ b0).card ≤ 1 := hL.hinter e he.1 b0 hb0 (by intro h; subst h; omega)
      have h2 : (e ∩ Q).card ≤ 1 := by
        by_contra hgt1
        have heQ2 : (e ∩ Q).card = 2 := by omega
        have he_not_Rest : e ∉ Rest := by
          intro hR; have := (mem_filter.mp (mem_of_mem_erase hR)).2; omega
        have hbig := sum_pairs_in_subset (S := insert e Rest)
          (fun a ha b hb hne => by
            have haL : a ∈ L := by
              rcases mem_insert.mp ha with rfl | hR
              · exact he.1
              · exact (mem_filter.mp (mem_of_mem_erase hR)).1
            have hbL : b ∈ L := by
              rcases mem_insert.mp hb with rfl | hR
              · exact he.1
              · exact (mem_filter.mp (mem_of_mem_erase hR)).1
            exact hL.hinter a haL b hbL hne) Q
        rw [sum_insert he_not_Rest, heQ2] at hbig
        have hRest42 : ∑ a ∈ Rest, (a ∩ Q).card * ((a ∩ Q).card - 1) = 42 := by
          have hsplit : Rest = Rin ∪ Rcr := by
            ext a; simp only [Rin, Rcr, mem_union, mem_filter]
            constructor
            · intro ha
              have h2' := hsub_ge2 a ha
              by_cases h3' : 3 ≤ (a ∩ Q).card
              · exact Or.inl ⟨ha, h3'⟩
              · exact Or.inr ⟨ha, by omega⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          have hd : Disjoint Rin Rcr := by
            rw [disjoint_left]; intro a ha1 ha2; simp only [Rin, Rcr, mem_filter] at ha1 ha2; omega
          rw [hsplit, sum_union hd, hT_eq, sum_singleton, hTQ3]
          have hpt2 : ∀ a ∈ Rcr, (a ∩ Q).card * ((a ∩ Q).card - 1) = 2 := fun a ha => by
            rw [(mem_filter.mp ha).2]
          rw [sum_congr rfl hpt2, sum_const, smul_eq_mul, hRcr_eq]
        rw [hRest42, hQ7] at hbig
        omega
      omega

    have hdeg_b0 : ∀ x ∈ b0, deg L x ≤ 5 := by
      intro x hx

      have h12 := sum_inc_card_sub_one_eq_12 hL x
      have hx3 : (Rcr.filter (fun a => x ∈ a)).card = 3 := by
        by_contra hne3
        have hlt3 : (Rcr.filter (fun a => x ∈ a)).card ≤ 2 := by
          have := hRcr_x x hx; omega
        have hsum_lt : ∑ y ∈ b0, (Rcr.filter (fun a => y ∈ a)).card < 18 := by
          have := add_sum_erase b0 (fun y => (Rcr.filter (fun a => y ∈ a)).card) hx
          have hrest : ∑ y ∈ b0.erase x, (Rcr.filter (fun a => y ∈ a)).card ≤ 15 := by
            calc ∑ y ∈ b0.erase x, (Rcr.filter (fun a => y ∈ a)).card
                ≤ ∑ _y ∈ b0.erase x, 3 := sum_le_sum fun y hy => hRcr_x y (mem_of_mem_erase hy)
              _ = 15 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hb6]
          omega
        have hbi : Rcr ⊆ b0.biUnion (fun y => Rcr.filter (fun a => y ∈ a)) := by
          intro a ha
          have h1 := (hRcr_hit a ha).1
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (a ∩ b0).card)
          rw [mem_inter] at hy
          exact mem_biUnion.mpr ⟨y, hy.2, mem_filter.mpr ⟨ha, hy.1⟩⟩
        have := (card_le_card hbi).trans card_biUnion_le
        omega

      have hsub : insert b0 (Rcr.filter (fun a => x ∈ a)) ⊆ inc L x := by
        intro a ha
        rw [mem_insert] at ha
        rcases ha with rfl | ha
        · exact mem_filter.mpr ⟨hb0, hx⟩
        · rw [mem_filter] at ha
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase (mem_filter.mp ha.1).1)).1, ha.2⟩
      have hb0_not_Rcr : b0 ∉ Rcr := fun h => ne_of_mem_erase (mem_filter.mp h).1 rfl
      have hcard_sub : (insert b0 (Rcr.filter (fun a => x ∈ a))).card = 4 := by
        rw [card_insert_of_notMem (fun h => hb0_not_Rcr (mem_filter.mp h).1), hx3]
      have hsum_sub : ∑ a ∈ insert b0 (Rcr.filter (fun a => x ∈ a)), (a.card - 1) = 11 := by
        rw [sum_insert (fun h => hb0_not_Rcr (mem_filter.mp h).1), hb6]
        have hpt : ∀ a ∈ Rcr.filter (fun a => x ∈ a), a.card - 1 = 2 := fun a ha => by
          have := (hRcr_hit a (mem_filter.mp ha).1).2; omega
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hx3]
      have hsdiff := sum_sdiff hsub (f := fun a => a.card - 1)
      have hrem_ge : (inc L x \ insert b0 (Rcr.filter (fun a => x ∈ a))).card ≤
          ∑ a ∈ inc L x \ insert b0 (Rcr.filter (fun a => x ∈ a)), (a.card - 1) := by
        calc (inc L x \ insert b0 (Rcr.filter (fun a => x ∈ a))).card
            = ∑ _a ∈ inc L x \ insert b0 (Rcr.filter (fun a => x ∈ a)), 1 := by
              rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ a ∈ inc L x \ insert b0 (Rcr.filter (fun a => x ∈ a)), (a.card - 1) := by
              refine sum_le_sum fun a ha => ?_
              have := hL.hcard a (mem_filter.mp (mem_sdiff.mp ha).1).1
              omega
      have hcard_split : (inc L x \ insert b0 (Rcr.filter (fun a => x ∈ a))).card =
          (inc L x).card - (insert b0 (Rcr.filter (fun a => x ∈ a))).card := by
        rw [card_sdiff, inter_eq_left.mpr hsub]
      rw [deg]
      omega

    have hdeg_Q : ∀ y ∈ Q, deg L y = 6 + (if y ∈ T then 1 else 0) ∧
        (Rcr.filter (fun a => y ∈ a)).card + 2 * (if y ∈ T then 1 else 0) = 6 := by
      intro y hy
      have hy_not_b0 : y ∉ b0 := (mem_sdiff.mp hy).2

      have hinc_split : ∀ a ∈ inc L y, a = T ∨ a ∈ Rcr ∨ a ∈ E2 L := by
        intro a ha
        rw [inc, mem_filter] at ha
        have h2 := hL.hcard a ha.1
        by_cases h3 : 3 ≤ a.card
        · have haL3 : a ∈ L3 L := mem_filter.mpr ⟨ha.1, h3⟩
          have hneb0 : a ≠ b0 := fun h => hy_not_b0 (h ▸ ha.2)
          have haRest : a ∈ Rest := mem_erase.mpr ⟨hneb0, haL3⟩
          by_cases hQ3 : 3 ≤ (a ∩ Q).card
          · have haRin : a ∈ Rin := mem_filter.mpr ⟨haRest, hQ3⟩
            rw [hT_eq, mem_singleton] at haRin
            exact Or.inl haRin
          · have := hsub_ge2 a haRest
            exact Or.inr (Or.inl (mem_filter.mpr ⟨haRest, by omega⟩))
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨ha.1, by omega⟩))

      have hbi_b0 : b0 = ((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)).biUnion (fun a => a ∩ b0) := by
        ext x
        simp only [mem_biUnion, mem_filter, mem_inter, inc]
        constructor
        · intro hxb0
          have hxy : y ≠ x := fun h => hy_not_b0 (h ▸ hxb0)
          obtain ⟨e, heL, hye, hxe⟩ := hL.hcover y x hxy
          have hsp := hinc_split e (mem_filter.mpr ⟨heL, hye⟩)
          rcases hsp with rfl | hR | hE
          · exact (hy_not_b0 (by
              have := hT_sub_Q hxe
              exact ((mem_sdiff.mp this).2 hxb0).elim)).elim
          · exact ⟨e, ⟨⟨heL, hye⟩, Or.inl hR⟩, hxe, hxb0⟩
          · exact ⟨e, ⟨⟨heL, hye⟩, Or.inr hE⟩, hxe, hxb0⟩
        · rintro ⟨_, _, _, hxb0⟩; exact hxb0
      have hdisj_b0 : Set.PairwiseDisjoint
          (((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)) : Set Block) (fun a => a ∩ b0) := by
        intro a ha b hb hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [mem_coe, mem_filter, inc] at ha hb
        rw [mem_inter] at hxa hxb
        have hyx : y ≠ x := fun h => hy_not_b0 (h ▸ hxa.2)
        exact hne (unique_block_of_pair hL hyx ha.1.1 hb.1.1 ha.1.2 hxa.1 hb.1.2 hxb.1)
      have hcard_b0 : ((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)).card = 6 := by
        have hc := card_biUnion hdisj_b0
        rw [← hbi_b0, hb6] at hc
        have h1 : ∀ a ∈ (inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L), (a ∩ b0).card = 1 := by
          intro a ha
          rcases (mem_filter.mp ha).2 with hR | hE
          · exact (hRcr_hit a hR).1
          · exact (hE2_cross a hE).1
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one] at hc
        omega

      have hT_disj : T ∉ (inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L) := by
        rw [mem_filter]; rintro ⟨_, hR | hE⟩
        · have := (mem_filter.mp hR).2; omega
        · have := (mem_filter.mp hE).2; omega
      have hdeg_eq : deg L y = 6 + (if y ∈ T then 1 else 0) := by
        rw [deg]
        by_cases hyT : y ∈ T
        · have heq : inc L y = insert T ((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)) := by
            ext a; simp only [mem_insert, mem_filter]
            constructor
            · intro ha
              rcases hinc_split a ha with rfl | hR | hE
              · exact Or.inl rfl
              · exact Or.inr ⟨ha, Or.inl hR⟩
              · exact Or.inr ⟨ha, Or.inr hE⟩
            · rintro (rfl | ⟨ha, _⟩)
              · exact mem_filter.mpr ⟨hT_L, hyT⟩
              · exact ha
          rw [heq, card_insert_of_notMem hT_disj, hcard_b0, if_pos hyT]
        · have heq : inc L y = (inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L) := by
            ext a; simp only [mem_filter]
            constructor
            · intro ha
              rcases hinc_split a ha with rfl | hR | hE
              · exact (hyT (mem_filter.mp ha).2).elim
              · exact ⟨ha, Or.inl hR⟩
              · exact ⟨ha, Or.inr hE⟩
            · exact And.left
          rw [heq, hcard_b0, if_neg hyT]

      have h12 := sum_inc_card_sub_one_eq_12 hL y
      have hRcr_sub : Rcr.filter (fun a => y ∈ a) = (inc L y).filter (fun a => a ∈ Rcr) := by
        ext a; simp only [mem_filter, inc]
        exact ⟨fun ⟨hR, hy⟩ => ⟨⟨(mem_filter.mp (mem_of_mem_erase (mem_filter.mp hR).1)).1, hy⟩, hR⟩,
               fun ⟨⟨_, hy⟩, hR⟩ => ⟨hR, hy⟩⟩
      have hRE_split : ((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)) =
          (inc L y).filter (fun a => a ∈ Rcr) ∪ (inc L y).filter (fun a => a ∈ E2 L) := by
        ext a; simp only [mem_filter, mem_union]; tauto
      have hRE_disj : Disjoint ((inc L y).filter (fun a => a ∈ Rcr))
          ((inc L y).filter (fun a => a ∈ E2 L)) := by
        rw [disjoint_left]; intro a ha1 ha2
        simp only [mem_filter] at ha1 ha2
        have := (hRcr_hit a ha1.2).2; have := (mem_filter.mp ha2.2).2; omega
      have hRE_card : ((inc L y).filter (fun a => a ∈ Rcr)).card +
          ((inc L y).filter (fun a => a ∈ E2 L)).card = 6 := by
        rw [← card_union_of_disjoint hRE_disj, ← hRE_split, hcard_b0]
      have hsum_RE : ∑ a ∈ (inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L), (a.card - 1) =
          2 * ((inc L y).filter (fun a => a ∈ Rcr)).card +
          ((inc L y).filter (fun a => a ∈ E2 L)).card := by
        rw [hRE_split, sum_union hRE_disj]
        congr 1
        · have hpt : ∀ a ∈ (inc L y).filter (fun a => a ∈ Rcr), a.card - 1 = 2 := fun a ha => by
            have := (hRcr_hit a (mem_filter.mp ha).2).2; omega
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
        · have hpt : ∀ a ∈ (inc L y).filter (fun a => a ∈ E2 L), a.card - 1 = 1 := fun a ha => by
            have := (mem_filter.mp (mem_filter.mp ha).2).2; omega
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
      have hsum_all : 12 = 2 * ((inc L y).filter (fun a => a ∈ Rcr)).card +
          ((inc L y).filter (fun a => a ∈ E2 L)).card + 2 * (if y ∈ T then 1 else 0) := by
        by_cases hyT : y ∈ T
        · have heq : inc L y = insert T ((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)) := by
            ext a; simp only [mem_insert, mem_filter]
            constructor
            · intro ha
              rcases hinc_split a ha with rfl | hR | hE
              · exact Or.inl rfl
              · exact Or.inr ⟨ha, Or.inl hR⟩
              · exact Or.inr ⟨ha, Or.inr hE⟩
            · rintro (rfl | ⟨ha, _⟩)
              · exact mem_filter.mpr ⟨hT_L, hyT⟩
              · exact ha
          have h12' : ∑ a ∈ insert T ((inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L)), (a.card - 1) = 12 :=
            heq ▸ h12
          rw [sum_insert hT_disj, hsum_RE, hTcard] at h12'
          rw [if_pos hyT]; omega
        · have heq : inc L y = (inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L) := by
            ext a; simp only [mem_filter]
            constructor
            · intro ha
              rcases hinc_split a ha with rfl | hR | hE
              · exact (hyT (mem_filter.mp ha).2).elim
              · exact ⟨ha, Or.inl hR⟩
              · exact ⟨ha, Or.inr hE⟩
            · exact And.left
          have h12' : ∑ a ∈ (inc L y).filter (fun a => a ∈ Rcr ∨ a ∈ E2 L), (a.card - 1) = 12 :=
            heq ▸ h12
          rw [hsum_RE] at h12'
          rw [if_neg hyT]; omega
      rw [hRcr_sub]
      exact ⟨hdeg_eq, by omega⟩

    obtain ⟨S, hSL, hL3S, hS13⟩ := hcore
    have hS_eq_L3 : S = L3 L := by
      apply Subset.antisymm
      · intro e heS
        by_contra heL3
        have heE2 : e ∈ E2 L := by
          rw [E2, mem_filter]
          have hge2 := hL.hcard e (hSL heS)
          have hlt3 : ¬ 3 ≤ e.card := fun h3 => heL3 (mem_filter.mpr ⟨hSL heS, h3⟩)
          exact ⟨hSL heS, by omega⟩
        have hcr := hE2_cross e heE2
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (e ∩ b0).card)
        obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (e ∩ Q).card)
        rw [mem_inter] at hx hy
        have hxy : x ≠ y := fun h => (mem_sdiff.mp hy.2).2 (h ▸ hx.2)
        have he_eq : e = {x, y} := by
          symm
          apply eq_of_subset_of_card_le
          · intro z hz
            rw [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hx.1
            · exact hy.1
          · rw [card_pair hxy, (mem_filter.mp heE2).2]
        have h13 := hS13 e heS
        have hleL : bdeg S e ≤ bdeg L e := by
          apply card_le_card
          intro a ha
          rw [mem_filter, mem_erase] at ha ⊢
          exact ⟨⟨ha.1.1, hSL ha.1.2⟩, ha.2⟩
        have hsum_e := bdeg_le_sum_deg_sub_one e (hSL heS)
        rw [he_eq] at h13 hleL hsum_e
        rw [sum_pair hxy] at hsum_e
        have hdx := hdeg_b0 x hx.2
        have hdy := (hdeg_Q y hy.2).1
        split_ifs at hdy <;> omega
      · intro a ha; exact hL3S a (mem_filter.mp ha).1 (mem_filter.mp ha).2

    have hT_S : T ∈ S := hS_eq_L3 ▸ hT_L3
    have h13 := hS13 T hT_S
    rw [hS_eq_L3] at h13
    have hT_deg : bdeg (L3 L) T ≤ ∑ y ∈ T, (deg (L3 L) y - 1) := bdeg_le_sum_deg_sub_one T hT_L3
    have hdegL3_T : ∀ y ∈ T, deg (L3 L) y - 1 = 4 := by
      intro y hyT
      have hyQ := hT_sub_Q hyT
      have hRcr_y := (hdeg_Q y hyQ).2
      rw [if_pos hyT] at hRcr_y

      have heq : inc (L3 L) y = insert T (Rcr.filter (fun a => y ∈ a)) := by
        ext a
        simp only [inc, mem_filter, mem_insert]
        constructor
        · rintro ⟨haL3, hya⟩
          have hneb0 : a ≠ b0 := fun h => (mem_sdiff.mp hyQ).2 (h ▸ hya)
          have haRest : a ∈ Rest := mem_erase.mpr ⟨hneb0, haL3⟩
          by_cases h3 : 3 ≤ (a ∩ Q).card
          · have haRin : a ∈ Rin := mem_filter.mpr ⟨haRest, h3⟩
            rw [hT_eq, mem_singleton] at haRin
            exact Or.inl haRin
          · have := hsub_ge2 a haRest
            exact Or.inr ⟨mem_filter.mpr ⟨haRest, by omega⟩, hya⟩
        · rintro (rfl | ⟨hR, hya⟩)
          · exact ⟨hT_L3, hyT⟩
          · exact ⟨mem_of_mem_erase (mem_filter.mp hR).1, hya⟩
      have hT_not : T ∉ Rcr.filter (fun a => y ∈ a) := fun h => by
        have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      rw [deg, heq, card_insert_of_notMem hT_not]; omega
    rw [sum_congr rfl hdegL3_T, sum_const, smul_eq_mul, hTcard] at hT_deg
    omega

lemma colorable_by_singleton_swap {H : Space} {k : ℕ} (hk : 0 < k)
    (hstep : ∀ (M : Space) (c : Block → Fin k), M ⊆ H → IsProper M k c →
      ∀ B ∈ H \ M,
      (∀ γ : Fin k, ∃ a ∈ M, c a = γ ∧ (a ∩ B).Nonempty) →
      (∀ γ : Fin k, ((M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty)).card = 1) →
        ∀ a ∈ M, c a = γ → (a ∩ B).Nonempty → B.card ≤ a.card) →
      ∃ γ₀ : Fin k, ∃ A₀ ∈ M,
        (M.filter (fun a => c a = γ₀) = {A₀}) ∧ (A₀ ∩ B).Nonempty ∧
        ∃ γ₁ : Fin k, ∃ A₁ ∈ M,
          γ₁ ≠ γ₀ ∧ (M.filter (fun a => c a = γ₁ ∧ (a ∩ B).Nonempty) = {A₁}) ∧
          Disjoint A₀ A₁) :
    Colorable H k := by
  let W : Space → ℕ := fun M => ∑ a ∈ M, 100 ^ a.card
  let Cands : Finset Space := H.powerset.filter (fun M => Colorable M k)
  have hempty : (∅ : Space) ∈ Cands := by
    rw [mem_filter, mem_powerset]
    exact ⟨empty_subset H, ⟨fun _ => ⟨0, hk⟩, fun _ ha => (notMem_empty _ ha).elim⟩⟩
  obtain ⟨M, hMC, hMmax⟩ := exists_max_image Cands W ⟨∅, hempty⟩
  rw [mem_filter, mem_powerset] at hMC
  obtain ⟨hMH, ⟨c, hc⟩⟩ := hMC
  by_cases hEq : M = H
  · exact hEq ▸ ⟨c, hc⟩
  · exfalso
    have hdiff : (H \ M).Nonempty := by
      rw [sdiff_nonempty]; intro hHM; exact hEq (Subset.antisymm hMH hHM)
    obtain ⟨B, hB⟩ := hdiff
    have hBH : B ∈ H := (mem_sdiff.mp hB).1
    have hBM : B ∉ M := (mem_sdiff.mp hB).2

    have hhit : ∀ γ : Fin k, ∃ a ∈ M, c a = γ ∧ (a ∩ B).Nonempty := by
      intro γ
      by_contra hno
      push Not at hno
      let M' := insert B M
      let c' : Block → Fin k := fun a => if a = B then γ else c a
      have hc' : IsProper M' k c' := by
        intro a ha b hb hne hint
        rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
        · exact (hne rfl).elim
        · simp only [c', ↓reduceIte, if_neg (Ne.symm hne)]
          intro heq
          have hno' := hno b hbM heq.symm
          rw [inter_comm] at hint
          exact not_nonempty_iff_eq_empty.mpr hno' hint
        · simp only [c', if_neg hne, ↓reduceIte]
          intro heq
          exact not_nonempty_iff_eq_empty.mpr (hno a haM heq) hint
        · have haB : a ≠ B := fun h => hBM (h ▸ haM)
          have hbB : b ≠ B := fun h => hBM (h ▸ hbM)
          simp only [c', if_neg haB, if_neg hbB]
          exact hc a haM b hbM hne hint
      have hM'C : M' ∈ Cands := mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hBH hMH), ⟨c', hc'⟩⟩
      have hle := hMmax M' hM'C
      have hlt : W M < W M' := by
        simp only [W, M', sum_insert hBM]
        have : 0 < 100 ^ B.card := Nat.pos_of_ne_zero (by positivity)
        omega
      omega

    have hS1card : ∀ γ : Fin k,
        (M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty)).card = 1 →
        ∀ a ∈ M, c a = γ → (a ∩ B).Nonempty → B.card ≤ a.card := by
      intro γ hcard1 a haM hca hint
      by_contra hlt
      push Not at hlt
      let M' := insert B (M.erase a)
      let c' : Block → Fin k := fun x => if x = B then γ else c x
      have huniq : ∀ x ∈ M, c x = γ → (x ∩ B).Nonempty → x = a := by
        intro x hxM hcx hxB
        obtain ⟨u, hu⟩ := card_eq_one.mp hcard1
        have ha1 : a ∈ ({u} : Space) := hu ▸ mem_filter.mpr ⟨haM, hca, hint⟩
        have hx1 : x ∈ ({u} : Space) := hu ▸ mem_filter.mpr ⟨hxM, hcx, hxB⟩
        rw [mem_singleton] at ha1 hx1
        exact hx1.trans ha1.symm
      have hc' : IsProper M' k c' := by
        intro x hx y hy hne hxy
        rcases mem_insert.mp hx with rfl | hxE <;> rcases mem_insert.mp hy with rfl | hyE
        · exact (hne rfl).elim
        · simp only [c', ↓reduceIte, if_neg (Ne.symm hne)]
          intro heq
          have hyM := mem_of_mem_erase hyE
          have hyne := ne_of_mem_erase hyE
          rw [inter_comm] at hxy
          exact hyne (huniq y hyM heq.symm hxy)
        · simp only [c', if_neg hne, ↓reduceIte]
          intro heq
          have hxM := mem_of_mem_erase hxE
          have hxne := ne_of_mem_erase hxE
          exact hxne (huniq x hxM heq hxy)
        · have hxM := mem_of_mem_erase hxE
          have hyM := mem_of_mem_erase hyE
          have hxB : x ≠ B := fun h => hBM (h ▸ hxM)
          have hyB : y ≠ B := fun h => hBM (h ▸ hyM)
          simp only [c', if_neg hxB, if_neg hyB]
          exact hc x hxM y hyM hne hxy
      have hM'C : M' ∈ Cands := mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hBH ((erase_subset a M).trans hMH)), ⟨c', hc'⟩⟩
      have hle := hMmax M' hM'C
      have hB_not_er : B ∉ M.erase a := fun h => hBM (mem_of_mem_erase h)
      have hWM : W M = 100 ^ a.card + W (M.erase a) := (add_sum_erase M _ haM).symm
      have hWM' : W M' = 100 ^ B.card + W (M.erase a) := sum_insert hB_not_er
      have hpow : 100 ^ a.card < 100 ^ B.card := Nat.pow_lt_pow_right (by norm_num) hlt
      omega

    obtain ⟨γ₀, A₀, hA₀M, hMγ₀, hA₀B, γ₁, A₁, hA₁M, hγne, hMγ₁, hdisj⟩ :=
      hstep M c hMH hc B hB hhit hS1card
    let M' := insert B M
    let c' : Block → Fin k := fun x => if x = B then γ₁ else if x = A₁ then γ₀ else c x
    have hA₁neB : A₁ ≠ B := fun h => hBM (h ▸ hA₁M)
    have hc' : IsProper M' k c' := by
      intro x hx y hy hne hxy
      have check_one : ∀ u v : Block, u ∈ M' → v ∈ M' → u ≠ v → (u ∩ v).Nonempty →
          (u = B → c' u ≠ c' v) ∧ (u = A₁ → v ≠ B → c' u ≠ c' v) := by
        intro u v hu hv huv huv_int
        constructor
        · intro huB
          rw [huB] at huv huv_int ⊢
          have hvM : v ∈ M := by
            rcases mem_insert.mp hv with rfl | hvM
            · exact (huv rfl).elim
            · exact hvM
          by_cases hvA1 : v = A₁
          · subst hvA1
            simp only [c', ↓reduceIte, if_neg hA₁neB]
            exact hγne
          · simp only [c', ↓reduceIte, if_neg (Ne.symm huv), if_neg hvA1]
            intro heq
            have hv_in : v ∈ M.filter (fun a => c a = γ₁ ∧ (a ∩ B).Nonempty) := by
              rw [mem_filter]; rw [inter_comm] at huv_int
              exact ⟨hvM, heq.symm, huv_int⟩
            rw [hMγ₁, mem_singleton] at hv_in
            exact hvA1 hv_in
        · intro huA1 hvB
          rw [huA1] at huv huv_int ⊢
          have hvM : v ∈ M := by
            rcases mem_insert.mp hv with rfl | hvM
            · exact (hvB rfl).elim
            · exact hvM
          simp only [c', if_neg hA₁neB, ↓reduceIte, if_neg hvB, if_neg (Ne.symm huv)]
          intro heq
          have hv_in : v ∈ M.filter (fun a => c a = γ₀) := mem_filter.mpr ⟨hvM, heq.symm⟩
          rw [hMγ₀, mem_singleton] at hv_in
          subst hv_in
          rw [inter_comm] at huv_int
          exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdisj) huv_int
      by_cases hxB : x = B
      · exact (check_one x y hx hy hne hxy).1 hxB
      · by_cases hyB : y = B
        · exact ((check_one y x hy hx hne.symm (inter_comm x y ▸ hxy)).1 hyB).symm
        · by_cases hxA1 : x = A₁
          · exact (check_one x y hx hy hne hxy).2 hxA1 hyB
          · by_cases hyA1 : y = A₁
            · exact ((check_one y x hy hx hne.symm (inter_comm x y ▸ hxy)).2 hyA1 hxB).symm
            · simp only [c', if_neg hxB, if_neg hxA1, if_neg hyB, if_neg hyA1]
              have hxM : x ∈ M := (mem_insert.mp hx).resolve_left hxB
              have hyM : y ∈ M := (mem_insert.mp hy).resolve_left hyB
              exact hc x hxM y hyM hne hxy
    have hM'C : M' ∈ Cands := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hBH hMH), ⟨c', hc'⟩⟩
    have hle := hMmax M' hM'C
    have hlt : W M < W M' := by
      simp only [W, M', sum_insert hBM]
      have : 0 < 100 ^ B.card := Nat.pos_of_ne_zero (by positivity)
      omega
    omega

lemma count_inter_in_N_le {H M : Space} {A₀ B : Block}
    (hMH : M ⊆ H)
    (hinter : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    (hA₀M : A₀ ∈ M) (hBH : B ∈ H) (hBM : B ∉ M)
    (hA₀3 : A₀.card = 3) (hB3 : B.card = 3) (hA₀B : (A₀ ∩ B).Nonempty)
    {D : ℕ} (hD : ∀ x ∈ A₀ ∩ B, deg H x ≤ D) :
    ((M.filter (fun a => (a ∩ B).Nonempty)).erase A₀ |>.filter (fun a => (a ∩ A₀).Nonempty)).card ≤
      (D - 2) + 4 := by
  have hA₀H : A₀ ∈ H := hMH hA₀M
  have hA₀neB : A₀ ≠ B := fun h => hBM (h ▸ hA₀M)
  have h1 : (A₀ ∩ B).card = 1 := by
    have hle := hinter A₀ hA₀H B hBH hA₀neB
    have hpos := card_pos.mpr hA₀B
    omega
  obtain ⟨x₀, hx₀eq⟩ := card_eq_one.mp h1
  have hx₀in : x₀ ∈ A₀ ∩ B := hx₀eq.symm ▸ mem_singleton_self x₀
  have hx₀A₀ : x₀ ∈ A₀ := (mem_inter.mp hx₀in).1
  have hx₀B : x₀ ∈ B := (mem_inter.mp hx₀in).2
  set T := ((M.filter (fun a => (a ∩ B).Nonempty)).erase A₀).filter (fun a => (a ∩ A₀).Nonempty)
  set T₁ := T.filter (fun a => x₀ ∈ a)
  set T₂ := T.filter (fun a => x₀ ∉ a)
  have hsplit : T.card = T₁.card + T₂.card := by
    have hu : T₁ ∪ T₂ = T := by ext a; simp [T₁, T₂]; tauto
    have hd : Disjoint T₁ T₂ := by rw [disjoint_left]; intro a h1 h2; simp [T₁, T₂] at h1 h2; exact h2.2 h1.2
    rw [← hu, card_union_of_disjoint hd]

  have hT₁ : T₁.card ≤ D - 2 := by
    have hsub : T₁ ⊆ ((inc H x₀).erase B).erase A₀ := by
      intro a ha
      rw [mem_filter, mem_filter, mem_erase, mem_filter] at ha
      refine mem_erase.mpr ⟨ha.1.1.1, mem_erase.mpr ⟨fun h => hBM (h ▸ ha.1.1.2.1), ?_⟩⟩
      exact mem_filter.mpr ⟨hMH ha.1.1.2.1, ha.2⟩
    calc T₁.card
        ≤ (((inc H x₀).erase B).erase A₀).card := card_le_card hsub
      _ = deg H x₀ - 2 := by
          have hB_in : B ∈ inc H x₀ := mem_filter.mpr ⟨hBH, hx₀B⟩
          have hA₀_in : A₀ ∈ (inc H x₀).erase B :=
            mem_erase.mpr ⟨hA₀neB, mem_filter.mpr ⟨hA₀H, hx₀A₀⟩⟩
          rw [card_erase_of_mem hA₀_in, card_erase_of_mem hB_in, deg]; omega
      _ ≤ D - 2 := Nat.sub_le_sub_right (hD x₀ hx₀in) 2

  have hT₂ : T₂.card ≤ 4 := by
    have hmap : ∀ a ∈ T₂, ∃ p ∈ (A₀.erase x₀) ×ˢ (B.erase x₀), p.1 ∈ a ∧ p.2 ∈ a := by
      intro a ha
      rw [mem_filter, mem_filter, mem_erase, mem_filter] at ha
      obtain ⟨u, hu⟩ := ha.1.2
      obtain ⟨v, hv⟩ := ha.1.1.2.2
      rw [mem_inter] at hu hv
      refine ⟨(u, v), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => ha.2 (h ▸ hu.1), hu.2⟩,
        mem_erase.mpr ⟨fun h => ha.2 (h ▸ hv.1), hv.2⟩⟩, hu.1, hv.1⟩

    let f : Block → Fin 13 × Fin 13 := fun a =>
      if h : a ∈ T₂ then Classical.choose (hmap a h) else (x₀, x₀)
    have hf_mem : ∀ a ∈ T₂, f a ∈ (A₀.erase x₀) ×ˢ (B.erase x₀) := by
      intro a ha; simp only [f, dif_pos ha]; exact (Classical.choose_spec (hmap a ha)).1
    have hf_inj : Set.InjOn f (T₂ : Set Block) := by
      intro a ha b hb hab
      have ha' : a ∈ T₂ := mem_coe.mp ha
      have hb' : b ∈ T₂ := mem_coe.mp hb
      dsimp only [f] at hab
      rw [dif_pos ha', dif_pos hb'] at hab
      set pa := Classical.choose (hmap a ha')
      set pb := Classical.choose (hmap b hb')
      have hpa := Classical.choose_spec (hmap a ha')
      have hpb := Classical.choose_spec (hmap b hb')
      have hpeq : pa = pb := hab
      have hne : pa.1 ≠ pa.2 := by
        intro heq
        have h1' : pa.1 ∈ A₀ ∩ B := mem_inter.mpr
          ⟨(mem_erase.mp (mem_product.mp hpa.1).1).2, heq ▸ (mem_erase.mp (mem_product.mp hpa.1).2).2⟩
        rw [hx₀eq, mem_singleton] at h1'
        exact (mem_erase.mp (mem_product.mp hpa.1).1).1 h1'
      have haH : a ∈ H := hMH (mem_filter.mp (mem_of_mem_erase (mem_filter.mp (mem_filter.mp ha').1).1)).1
      have hbH : b ∈ H := hMH (mem_filter.mp (mem_of_mem_erase (mem_filter.mp (mem_filter.mp hb').1).1)).1
      exact pair_eq_block_of_card_le_one hinter hne haH hbH
        hpa.2.1 hpa.2.2 (hpeq ▸ hpb.2.1) (hpeq ▸ hpb.2.2)
    calc T₂.card
        = (T₂.image f).card := (card_image_of_injOn hf_inj).symm
      _ ≤ ((A₀.erase x₀) ×ˢ (B.erase x₀)).card := card_le_card (image_subset_iff.mpr hf_mem)
      _ = (A₀.erase x₀).card * (B.erase x₀).card := card_product _ _
      _ = 4 := by rw [card_erase_of_mem hx₀A₀, card_erase_of_mem hx₀B, hA₀3, hB3]
  omega

theorem large_blocks_13_colorable {L : Space} (hL : IsLinSpace L)
    (hmax : ∀ b ∈ L, b.card ≤ 5) (hL3 : 20 ≤ (L3 L).card) :
    Colorable (L3 L) 13 := by
  set H := L3 L
  have hbud := pair_budget_le_five hL hmax
  set c4 := (L.filter (fun b => b.card = 4)).card
  set c5 := (L.filter (fun b => b.card = 5)).card
  have hc4_eq : (H.filter (fun b => b.card = 4)).card = c4 := by
    congr 1; ext a; simp [H, L3]; omega
  have hc5_eq : (H.filter (fun b => b.card = 5)).card = c5 := by
    congr 1; ext a; simp [H, L3]; omega
  have hH_eq : H.card = (L3 L).card := rfl
  have hc5_le : c5 ≤ 2 := by omega
  have hc45_le : c4 + c5 ≤ 6 := by omega
  have hH_le : H.card ≤ 26 - c4 - 2 * c5 := by omega
  have hinterH : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  apply colorable_by_singleton_swap (by norm_num)
  intro M c hMH hc B hB hhit hS1card
  have hBH : B ∈ H := (mem_sdiff.mp hB).1
  have hBM : B ∉ M := (mem_sdiff.mp hB).2
  set N := M.filter (fun a => (a ∩ B).Nonempty)
  set S1 := (univ : Finset (Fin 13)).filter (fun γ => (N.filter (fun a => c a = γ)).card = 1)

  have hN_lb : 26 - S1.card ≤ N.card := by
    have hpart : N.card = ∑ γ : Fin 13, (N.filter (fun a => c a = γ)).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    have h2 : ∑ γ : Fin 13, (if γ ∈ S1 then 1 else 2) ≤
        ∑ γ : Fin 13, (N.filter (fun a => c a = γ)).card := by
      refine sum_le_sum fun γ _ => ?_
      have hpos : 1 ≤ (N.filter (fun a => c a = γ)).card := by
        obtain ⟨a, haM, hca, hint⟩ := hhit γ
        exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨haM, hint⟩, hca⟩⟩
      by_cases hγ : γ ∈ S1
      · simp only [hγ, ↓reduceIte]; exact hpos
      · simp only [hγ, ↓reduceIte]
        have hne1 : (N.filter (fun a => c a = γ)).card ≠ 1 := by
          intro h1; exact hγ (mem_filter.mpr ⟨mem_univ γ, h1⟩)
        omega
    have hsum_ite : ∑ γ : Fin 13, (if γ ∈ S1 then 1 else 2) = 26 - S1.card := by
      have h1 : ∑ γ : Fin 13, (if γ ∈ S1 then 1 else 2) + S1.card = 26 := by
        calc ∑ γ : Fin 13, (if γ ∈ S1 then 1 else 2) + S1.card
            = ∑ γ : Fin 13, ((if γ ∈ S1 then 1 else 2) + (if γ ∈ S1 then 1 else 0)) := by
              rw [sum_add_distrib]; congr 1
              rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one,
                filter_mem_eq_inter, univ_inter]
          _ = ∑ _γ : Fin 13, 2 := by refine sum_congr rfl fun γ _ => by split_ifs <;> omega
          _ = 26 := by simp
      omega
    omega

  have hN_ub : ∀ (d : ℕ), (∀ x ∈ B, deg H x ≤ d) → N.card ≤ B.card * (d - 1) := by
    intro d hd
    have hsub : N ⊆ (H.erase B).filter (fun a => (a ∩ B).Nonempty) := by
      intro a ha
      rw [mem_filter] at ha
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hBM (h ▸ ha.1), hMH ha.1⟩, ha.2⟩
    have hbd := bdeg_le_sum_deg_sub_one B hBH
    have hcomm : (H.erase B).filter (fun a => (a ∩ B).Nonempty) =
        (H.erase B).filter (fun a => (B ∩ a).Nonempty) := by
      ext a; simp only [mem_filter, inter_comm]
    calc N.card
        ≤ ((H.erase B).filter (fun a => (a ∩ B).Nonempty)).card := card_le_card hsub
      _ = bdeg H B := by rw [hcomm, bdeg]
      _ ≤ ∑ x ∈ B, (deg H x - 1) := hbd
      _ ≤ ∑ _x ∈ B, (d - 1) := sum_le_sum fun x hx => Nat.sub_le_sub_right (hd x hx) 1
      _ = B.card * (d - 1) := by rw [sum_const, smul_eq_mul]

  have hdeg_x : ∀ x ∈ B, 2 * (deg H x - 1) + (B.card - 1) ≤ 12 := by
    intro x hx
    have h12 := sum_inc_card_sub_one_le_12 hinterH x
    have hB_in : B ∈ inc H x := mem_filter.mpr ⟨hBH, hx⟩
    have hsplit := add_sum_erase (inc H x) (fun a => a.card - 1) hB_in
    have hge : 2 * ((inc H x).erase B).card ≤ ∑ a ∈ (inc H x).erase B, (a.card - 1) := by
      calc 2 * ((inc H x).erase B).card
          = ∑ _a ∈ (inc H x).erase B, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ (inc H x).erase B, (a.card - 1) := sum_le_sum fun a ha => by
            have := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase ha)).1).2; omega
    rw [card_erase_of_mem hB_in] at hge
    rw [deg]; omega

  have hS1_ex : ∀ γ ∈ S1, ∃ a ∈ M, c a = γ ∧ (a ∩ B).Nonempty := fun γ hγ => hhit γ
  let A_of : Fin 13 → Block := fun γ =>
    if h : γ ∈ S1 then Classical.choose (hS1_ex γ h) else ∅
  have hA_spec : ∀ γ ∈ S1, A_of γ ∈ M ∧ c (A_of γ) = γ ∧ (A_of γ ∩ B).Nonempty := by
    intro γ hγ; simp only [A_of, dif_pos hγ]; exact Classical.choose_spec (hS1_ex γ hγ)
  have hA_uniq : ∀ γ ∈ S1, M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty) = {A_of γ} := by
    intro γ hγ
    have h1 : (N.filter (fun a => c a = γ)).card = 1 := (mem_filter.mp hγ).2
    have heq : M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty) = N.filter (fun a => c a = γ) := by
      ext a; simp only [N, mem_filter]; tauto
    rw [heq]
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hA_in : A_of γ ∈ ({u} : Space) := hu ▸ mem_filter.mpr
      ⟨mem_filter.mpr ⟨(hA_spec γ hγ).1, (hA_spec γ hγ).2.2⟩, (hA_spec γ hγ).2.1⟩
    rw [mem_singleton] at hA_in
    rw [hu, hA_in]
  have hA_inj : Set.InjOn A_of S1 := by
    intro γ₁ h₁ γ₂ h₂ heq
    have := (hA_spec γ₁ h₁).2.1.symm.trans (congrArg c heq)
    exact this.trans (hA_spec γ₂ h₂).2.1
  have hA_geB : ∀ γ ∈ S1, B.card ≤ (A_of γ).card := by
    intro γ hγ
    have h1 : (M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty)).card = 1 := by
      rw [hA_uniq γ hγ, card_singleton]
    exact hS1card γ h1 (A_of γ) (hA_spec γ hγ).1 (hA_spec γ hγ).2.1 (hA_spec γ hγ).2.2

  have hB3 : B.card = 3 := by
    have hBge3 : 3 ≤ B.card := (mem_filter.mp hBH).2
    have hBle5 : B.card ≤ 5 := hmax B (mem_filter.mp hBH).1
    by_cases hB5 : B.card = 5
    · exfalso
      have hN20 : N.card ≤ 20 := by
        have := hN_ub 5 (fun x hx => by have := hdeg_x x hx; omega)
        rw [hB5] at this; exact this
      have hS1_6 : 6 ≤ S1.card := by omega
      have hsub : S1.image A_of ⊆ H.filter (fun a => a.card = 5) := by
        intro a ha
        rw [mem_image] at ha; obtain ⟨γ, hγ, rfl⟩ := ha
        have hM := (hA_spec γ hγ).1
        have hge := hA_geB γ hγ
        have hle := hmax (A_of γ) (mem_filter.mp (hMH hM)).1
        exact mem_filter.mpr ⟨hMH hM, by omega⟩
      have := (card_image_of_injOn hA_inj).symm.trans_le (card_le_card hsub)
      omega
    · by_cases hB4 : B.card = 4
      · exfalso
        have hN16 : N.card ≤ 16 := by
          have := hN_ub 5 (fun x hx => by have := hdeg_x x hx; omega)
          rw [hB4] at this; exact this
        have hS1_10 : 10 ≤ S1.card := by omega
        have hsub : S1.image A_of ⊆
            H.filter (fun a => a.card = 4) ∪ H.filter (fun a => a.card = 5) := by
          intro a ha
          rw [mem_image] at ha; obtain ⟨γ, hγ, rfl⟩ := ha
          have hM := (hA_spec γ hγ).1
          have hge := hA_geB γ hγ
          have hle := hmax (A_of γ) (mem_filter.mp (hMH hM)).1
          rw [mem_union, mem_filter, mem_filter]
          by_cases h4' : (A_of γ).card = 4
          · exact Or.inl ⟨hMH hM, h4'⟩
          · exact Or.inr ⟨hMH hM, by omega⟩
        have := (card_image_of_injOn hA_inj).symm.trans_le
          ((card_le_card hsub).trans (card_union_le _ _))
        omega
      · omega

  have hN15 : N.card ≤ 15 := by
    have := hN_ub 6 (fun x hx => by have := hdeg_x x hx; omega)
    rw [hB3] at this; exact this
  have hS1_11 : 11 ≤ S1.card := by omega

  set G1 := S1.filter (fun γ => (M.filter (fun a => c a = γ)).card = 1)
  have hS1_diff_le : (S1 \ G1).card ≤ (M \ N).card := by

    have hex : ∀ γ ∈ S1 \ G1, ∃ a ∈ M \ N, c a = γ := by
      intro γ hγ
      rw [mem_sdiff] at hγ
      have hγS1 := hγ.1
      have hne1 : (M.filter (fun a => c a = γ)).card ≠ 1 :=
        fun h1 => hγ.2 (mem_filter.mpr ⟨hγS1, h1⟩)
      have hA_in : A_of γ ∈ M.filter (fun a => c a = γ) :=
        mem_filter.mpr ⟨(hA_spec γ hγS1).1, (hA_spec γ hγS1).2.1⟩
      have hgt1 : 1 < (M.filter (fun a => c a = γ)).card := by
        have := card_pos.mpr ⟨A_of γ, hA_in⟩; omega
      obtain ⟨a, ha_in, hane⟩ := exists_mem_ne hgt1 (A_of γ)
      rw [mem_filter] at ha_in
      refine ⟨a, mem_sdiff.mpr ⟨ha_in.1, fun haN => ?_⟩, ha_in.2⟩
      have ha_f : a ∈ M.filter (fun x => c x = γ ∧ (x ∩ B).Nonempty) :=
        mem_filter.mpr ⟨ha_in.1, ha_in.2, (mem_filter.mp haN).2⟩
      rw [hA_uniq γ hγS1, mem_singleton] at ha_f
      exact hane ha_f
    let g : Fin 13 → Block := fun γ => if h : γ ∈ S1 \ G1 then Classical.choose (hex γ h) else ∅
    have hg_mem : ∀ γ ∈ S1 \ G1, g γ ∈ M \ N := fun γ hγ => by
      simp only [g, dif_pos hγ]; exact (Classical.choose_spec (hex γ hγ)).1
    have hg_inj : Set.InjOn g ((S1 \ G1 : Finset (Fin 13)) : Set (Fin 13)) := by
      intro γ₁ h₁ γ₂ h₂ heq
      have h₁' : γ₁ ∈ S1 \ G1 := mem_coe.mp h₁
      have h₂' : γ₂ ∈ S1 \ G1 := mem_coe.mp h₂
      have h1' : c (g γ₁) = γ₁ := by dsimp only [g]; rw [dif_pos h₁']; exact (Classical.choose_spec (hex γ₁ h₁')).2
      have h2' : c (g γ₂) = γ₂ := by dsimp only [g]; rw [dif_pos h₂']; exact (Classical.choose_spec (hex γ₂ h₂')).2
      exact h1'.symm.trans ((congrArg c heq).trans h2')
    exact (card_image_of_injOn hg_inj).symm.trans_le (card_le_card (image_subset_iff.mpr hg_mem))
  have hM_le : M.card ≤ H.card - 1 := by
    have hsub : M ⊆ H.erase B := fun a ha => mem_erase.mpr ⟨fun h => hBM (h ▸ ha), hMH ha⟩
    exact (card_le_card hsub).trans_eq (card_erase_of_mem hBH)
  have hMN_eq : M.card = N.card + (M \ N).card := by
    have hNM : N ⊆ M := filter_subset _ M
    have h1 : (M \ N).card = M.card - N.card := by rw [card_sdiff, inter_eq_left.mpr hNM]
    have h2 : N.card ≤ M.card := card_le_card hNM
    omega
  have hG1_lb : 1 + c4 + 2 * c5 ≤ G1.card := by
    have hG1S1 : G1 ⊆ S1 := filter_subset _ S1
    have h1 : (S1 \ G1).card = S1.card - G1.card := by rw [card_sdiff, inter_eq_left.mpr hG1S1]
    have h2 : G1.card ≤ S1.card := card_le_card hG1S1
    omega

  have hex_γ₀ : ∃ γ₀ ∈ G1, (A_of γ₀).card = 3 := by
    by_contra hall
    push Not at hall
    have hsub : G1.image A_of ⊆
        H.filter (fun a => a.card = 4) ∪ H.filter (fun a => a.card = 5) := by
      intro a ha
      rw [mem_image] at ha; obtain ⟨γ, hγ, rfl⟩ := ha
      have hγS1 := (mem_filter.mp hγ).1
      have hM := (hA_spec γ hγS1).1
      have hge3 := (mem_filter.mp (hMH hM)).2
      have hle5 := hmax (A_of γ) (mem_filter.mp (hMH hM)).1
      have hne3 := hall γ hγ
      rw [mem_union, mem_filter, mem_filter]
      by_cases h4' : (A_of γ).card = 4
      · exact Or.inl ⟨hMH hM, h4'⟩
      · exact Or.inr ⟨hMH hM, by omega⟩
    have hG1_inj : Set.InjOn A_of G1 := hA_inj.mono (filter_subset _ S1)
    have := (card_image_of_injOn hG1_inj).symm.trans_le
      ((card_le_card hsub).trans (card_union_le _ _))
    omega
  obtain ⟨γ₀, hγ₀G1, hA₀3⟩ := hex_γ₀
  have hγ₀S1 : γ₀ ∈ S1 := (mem_filter.mp hγ₀G1).1
  have hA₀M : A_of γ₀ ∈ M := (hA_spec γ₀ hγ₀S1).1
  have hA₀B : (A_of γ₀ ∩ B).Nonempty := (hA_spec γ₀ hγ₀S1).2.2
  have hMγ₀ : M.filter (fun a => c a = γ₀) = {A_of γ₀} := by
    obtain ⟨u, hu⟩ := card_eq_one.mp (mem_filter.mp hγ₀G1).2
    have h1 : A_of γ₀ ∈ ({u} : Space) := hu ▸ mem_filter.mpr ⟨hA₀M, (hA_spec γ₀ hγ₀S1).2.1⟩
    rw [mem_singleton] at h1
    rw [hu, h1]

  have hbad_le : ((S1.erase γ₀).filter (fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)).card ≤ 8 := by
    have hsub : ((S1.erase γ₀).filter (fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)).image A_of ⊆
        (N.erase (A_of γ₀)).filter (fun a => (a ∩ A_of γ₀).Nonempty) := by
      intro a ha
      rw [mem_image] at ha; obtain ⟨γ₁, hγ₁, rfl⟩ := ha
      rw [mem_filter, mem_erase] at hγ₁
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun heq => hγ₁.1.1 (hA_inj hγ₁.1.2 hγ₀S1 heq),
        mem_filter.mpr ⟨(hA_spec γ₁ hγ₁.1.2).1, (hA_spec γ₁ hγ₁.1.2).2.2⟩⟩, hγ₁.2⟩
    have hinj : Set.InjOn A_of ((S1.erase γ₀).filter (fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)) :=
      hA_inj.mono ((filter_subset _ _).trans (erase_subset _ _))
    have hcnt := count_inter_in_N_le (D := 6) hMH hinterH hA₀M hBH hBM hA₀3 hB3 hA₀B
      (fun x hx => by
        have := hdeg_x x (mem_inter.mp hx).2; omega)
    exact ((card_image_of_injOn hinj).symm.trans_le (card_le_card hsub)).trans hcnt
  have hS1er : 10 ≤ (S1.erase γ₀).card := by rw [card_erase_of_mem hγ₀S1]; omega
  have hgood_pos : 0 < ((S1.erase γ₀).filter (fun γ₁ => ¬ (A_of γ₁ ∩ A_of γ₀).Nonempty)).card := by
    have h1 := card_filter_add_card_filter_not (s := S1.erase γ₀)
      (p := fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)
    omega
  obtain ⟨γ₁, hγ₁⟩ := card_pos.mp hgood_pos
  rw [mem_filter, mem_erase] at hγ₁
  refine ⟨γ₀, A_of γ₀, hA₀M, hMγ₀, hA₀B, γ₁, A_of γ₁, (hA_spec γ₁ hγ₁.1.2).1,
    hγ₁.1.1, hA_uniq γ₁ hγ₁.1.2, ?_⟩
  rw [disjoint_iff_inter_eq_empty, inter_comm]
  exact not_nonempty_iff_eq_empty.mp hγ₁.2

lemma kempe_color_hits_partner {M : Space} {u v : Fin 13} (_huv : u ≠ v)
    (heM : ({u, v} : Block) ∉ M)
    (hnotcol : ¬ Colorable (insert ({u, v} : Block) M) 13)
    {c : Block → Fin 13} (hc : IsProper M 13 c)
    {γa γb : Fin 13}
    (hfree_u : ∀ x ∈ M, u ∈ x → c x ≠ γa)
    (hfree_v : ∀ y ∈ M, v ∈ y → c y ≠ γb) :
    γa ≠ γb ∧
    ∃ X ∈ M, c X = γb ∧ u ∈ X ∧
    ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧
    ∃ z ∈ X.erase u, ∃ Z ∈ M, c Z = γa ∧ z ∈ Z := by
  have hne_ab : γa ≠ γb := by
    intro heq; subst heq
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy
      obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hfree_u y hyM hw.2 hcy.symm
      · exact hfree_v y hyM hw.2 hcy.symm
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx
      obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hfree_u x hxM hw.1 hcx
      · exact hfree_v x hxM hw.1 hcx
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint

  have hexX : ∃ X ∈ M, c X = γb ∧ u ∈ X := by
    by_contra hno; push Not at hno
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γb else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hno y hyM hcy.symm hw.2
      · exact hfree_v y hyM hw.2 hcy.symm
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hno x hxM hcx hw.1
      · exact hfree_v x hxM hw.1 hcx
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  have hexY : ∃ Y ∈ M, c Y = γa ∧ v ∈ Y := by
    by_contra hno; push Not at hno
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hfree_u y hyM hw.2 hcy.symm
      · exact hno y hyM hcy.symm hw.2
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hfree_u x hxM hw.1 hcx
      · exact hno x hxM hcx hw.1
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  obtain ⟨X, hXM, hcX, huX⟩ := hexX
  obtain ⟨Y, hYM, hcY, hvY⟩ := hexY

  let step : Block → Block → Prop := fun P Q =>
    P ∈ M ∧ Q ∈ M ∧ P ≠ Q ∧ (c P = γa ∨ c P = γb) ∧ (c Q = γa ∨ c Q = γb) ∧ (P ∩ Q).Nonempty
  let Reach : Block → Prop := Relation.ReflTransGen step X

  have hReachY : Reach Y := by
    by_contra hnotY
    let swap : Fin 13 → Fin 13 := fun γ => if γ = γa then γb else if γ = γb then γa else γ
    let c' : Block → Fin 13 := fun P =>
      if P = {u, v} then γb else if Reach P then swap (c P) else c P
    have hR_col : ∀ P, Reach P → c P = γa ∨ c P = γb := by
      intro P hP
      induction hP with
      | refl => exact Or.inr hcX
      | tail _ hst _ => exact hst.2.2.2.2.1
    have hR_edge : ∀ P Q, P ∈ M → Q ∈ M → P ≠ Q → (c P = γa ∨ c P = γb) → (c Q = γa ∨ c Q = γb) →
        (P ∩ Q).Nonempty → (Reach P ↔ Reach Q) := by
      intro P Q hPM hQM hPQ hcP hcQ hint
      exact ⟨fun h => Relation.ReflTransGen.tail h ⟨hPM, hQM, hPQ, hcP, hcQ, hint⟩,
             fun h => Relation.ReflTransGen.tail h ⟨hQM, hPM, hPQ.symm, hcQ, hcP, inter_comm P Q ▸ hint⟩⟩
    have hswap_inj : Function.Injective swap := by
      intro x y hxy; dsimp only [swap] at hxy
      by_cases hx1 : x = γa <;> by_cases hx2 : x = γb <;>
        by_cases hy1 : y = γa <;> by_cases hy2 : y = γb <;> simp_all
    have hswap_ab : ∀ x, (x = γa ∨ x = γb) → (swap x = γa ∨ swap x = γb) := by
      rintro x (rfl | rfl) <;> simp [swap, hne_ab, hne_ab.symm]
    apply hnotcol
    refine ⟨c', ?_⟩
    have hcheck_e : ∀ P ∈ M, (({u, v} : Block) ∩ P).Nonempty → c' P ≠ γb := by
      intro P hPM hint
      have hneP : P ≠ {u, v} := fun h => heM (h ▸ hPM)
      simp only [c', if_neg hneP]
      obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · by_cases hRP : Reach P
        · rw [if_pos hRP]
          rcases hR_col P hRP with hPa | hPb
          · exact (hfree_u P hPM hw.2 hPa).elim
          · simp [swap, hPb, hne_ab.symm, hne_ab]
        · rw [if_neg hRP]
          intro hPb
          have hPX : P = X := by
            by_contra hnePX
            exact hc P hPM X hXM hnePX ⟨u, mem_inter.mpr ⟨hw.2, huX⟩⟩ (hPb.trans hcX.symm)
          subst hPX
          exact hRP Relation.ReflTransGen.refl
      · by_cases hRP : Reach P
        · rw [if_pos hRP]
          rcases hR_col P hRP with hPa | hPb
          · have hPY : P = Y := by
              by_contra hnePY
              exact hc P hPM Y hYM hnePY ⟨v, mem_inter.mpr ⟨hw.2, hvY⟩⟩ (hPa.trans hcY.symm)
            subst hPY
            exact (hnotY hRP).elim
          · exact (hfree_v P hPM hw.2 hPb).elim
        · rw [if_neg hRP]
          exact hfree_v P hPM hw.2
    intro P hP Q hQ hne hint
    rcases mem_insert.mp hP with rfl | hPM <;> rcases mem_insert.mp hQ with rfl | hQM
    · exact (hne rfl).elim
    · simp only [c', ↓reduceIte]
      exact (hcheck_e Q hQM hint).symm
    · simp only [c', ↓reduceIte]
      exact hcheck_e P hPM (inter_comm P {u, v} ▸ hint)
    · have hPne : P ≠ {u, v} := fun h => heM (h ▸ hPM)
      have hQne : Q ≠ {u, v} := fun h => heM (h ▸ hQM)
      simp only [c', if_neg hPne, if_neg hQne]
      have hdiff := hc P hPM Q hQM hne hint
      by_cases hRP : Reach P <;> by_cases hRQ : Reach Q
      · simp only [hRP, hRQ, ↓reduceIte]; exact fun h => hdiff (hswap_inj h)
      · simp only [hRP, hRQ, ↓reduceIte]
        intro heq
        have hcQ : c Q = γa ∨ c Q = γb := heq ▸ hswap_ab (c P) (hR_col P hRP)
        exact hRQ ((hR_edge P Q hPM hQM hne (hR_col P hRP) hcQ hint).mp hRP)
      · simp only [hRP, hRQ, ↓reduceIte]
        intro heq
        have hcP : c P = γa ∨ c P = γb := heq.symm ▸ hswap_ab (c Q) (hR_col Q hRQ)
        exact hRP ((hR_edge P Q hPM hQM hne hcP (hR_col Q hRQ) hint).mpr hRQ)
      · simp only [hRP, hRQ, ↓reduceIte]; exact hdiff

  have hXY : X ≠ Y := fun h => hne_ab (hcY.symm.trans (h ▸ hcX))
  rcases Relation.ReflTransGen.cases_head hReachY with hEq | ⟨Z, hXZ, _⟩
  · exact (hXY hEq).elim
  · obtain ⟨_, hZM, hXZne, _, hcZ, ⟨z, hz⟩⟩ := hXZ
    rw [mem_inter] at hz
    have hcZa : c Z = γa := by
      rcases hcZ with h | h
      · exact h
      · exact (hc X hXM Z hZM hXZne ⟨z, mem_inter.mpr hz⟩ (hcX.trans h.symm)).elim
    exact ⟨hne_ab, X, hXM, hcX, huX, Y, hYM, hcY, hvY, z,
      mem_erase.mpr ⟨fun hzu => hfree_u Z hZM (hzu ▸ hz.2) hcZa, hz.1⟩, Z, hZM, hcZa, hz.2⟩

lemma exists_min_core {L : Space} (hnot : ¬ Colorable L 13) :
    ∃ S' ⊆ L, ¬ Colorable S' 13 ∧ ∀ e ∈ S', Colorable (S'.erase e) 13 := by
  let Bad := L.powerset.filter (fun S => ¬ Colorable S 13)
  have hLbad : L ∈ Bad := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hnot⟩
  obtain ⟨S', hS'B, hS'min⟩ := exists_min_image Bad Finset.card ⟨L, hLbad⟩
  rw [mem_filter, mem_powerset] at hS'B
  refine ⟨S', hS'B.1, hS'B.2, fun e he => ?_⟩
  by_contra hnc
  have hmem : S'.erase e ∈ Bad :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e S').trans hS'B.1), hnc⟩
  have hle := hS'min (S'.erase e) hmem
  have hlt : (S'.erase e).card < S'.card := card_erase_lt_of_mem he
  omega

lemma min_core_bdeg_ge_13 {S' : Space} (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) {e : Block} (he : e ∈ S') :
    13 ≤ bdeg S' e := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := hmin e he
  set N := (S'.erase e).filter (fun b => (e ∩ b).Nonempty)
  have hcard : (N.image c).card < (univ : Finset (Fin 13)).card := by
    rw [card_univ, Fintype.card_fin]
    exact card_image_le.trans_lt hlt
  obtain ⟨γ, _, hγ⟩ := exists_mem_notMem_of_card_lt_card hcard
  apply hnot
  refine ⟨fun x => if x = e then γ else c x, ?_⟩
  intro x hx y hy hne hint
  by_cases hxe : x = e
  · subst hxe
    simp only [↓reduceIte, if_neg (Ne.symm hne)]
    intro heq
    exact hγ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hy⟩, hint⟩, heq.symm⟩)
  · by_cases hye : y = e
    · subst hye
      simp only [if_neg hne, ↓reduceIte]
      intro heq
      exact hγ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hx⟩, inter_comm x y ▸ hint⟩, heq⟩)
    · simp only [if_neg hxe, if_neg hye]
      exact hc x (mem_erase.mpr ⟨hxe, hx⟩) y (mem_erase.mpr ⟨hye, hy⟩) hne hint

lemma kempe_edge_bounds {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    {u v : Fin 13} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
    let du := deg S' u
    let dv := deg S' v
    let p := 14 - du
    let q := 14 - dv
    let r := du + dv - 15
    let c4' := (S'.filter (fun b => b.card = 4)).card
    let c5' := (S'.filter (fun b => b.card = 5)).card
    15 ≤ du + dv ∧ du ≤ 12 ∧ dv ≤ 12 ∧
    p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 ∧
    (du = 8 → dv = 8 → 39 ≤ S'.card + c4' + c5') ∧
    (du = 7 → dv = 9 → 36 ≤ S'.card + c4' + c5') := by
  intro du dv p q r c4' c5'
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne

  have h13 : 13 ≤ bdeg S' {u, v} := min_core_bdeg_ge_13 hnot hmin heS'
  have hbd : bdeg S' {u, v} ≤ (du - 1) + (dv - 1) := by
    have := bdeg_le_sum_deg_sub_one ({u, v} : Block) heS'
    rw [sum_pair huv] at this; exact this
  have hdu_pos : 1 ≤ du := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩⟩
  have hdv_pos : 1 ≤ dv := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩⟩
  have hsum15 : 15 ≤ du + dv := by omega
  have hdu12 : du ≤ 12 := by
    have h12 := sum_inc_card_sub_one_le_12 hinterS' u
    have hge : du ≤ ∑ b ∈ inc S' u, (b.card - 1) := by
      calc du = ∑ _b ∈ inc S' u, 1 := by dsimp only [du, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' u, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  have hdv12 : dv ≤ 12 := by
    have h12 := sum_inc_card_sub_one_le_12 hinterS' v
    have hge : dv ≤ ∑ b ∈ inc S' v, (b.card - 1) := by
      calc dv = ∑ _b ∈ inc S' v, 1 := by dsimp only [dv, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' v, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega

  set M := S'.erase ({u, v} : Block)
  have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hnot_ins : ¬ Colorable (insert ({u, v} : Block) M) 13 := by
    rw [insert_erase heS']; exact hnot
  obtain ⟨c, hc⟩ := hmin ({u, v} : Block) heS'

  set A : Finset (Fin 13) := univ.filter (fun γ => ∀ x ∈ M, u ∈ x → c x ≠ γ)
  set B : Finset (Fin 13) := univ.filter (fun γ => ∀ y ∈ M, v ∈ y → c y ≠ γ)
  set C : Finset (Fin 13) := univ \ (A ∪ B)

  have hA_card : A.card = p := by
    have hincM : inc M u = (inc S' u).erase ({u, v} : Block) := by
      ext x; simp [inc, M, mem_filter, mem_erase]; tauto
    have hused_eq : univ \ A = (inc M u).image c := by
      ext γ; simp only [A, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
      push Not; constructor
      · rintro ⟨x, hxM, hux, hcx⟩; exact ⟨x, ⟨hxM, hux⟩, hcx⟩
      · rintro ⟨x, ⟨hxM, hux⟩, hcx⟩; exact ⟨x, hxM, hux, hcx⟩
    have hinj : Set.InjOn c (inc M u : Set Block) := by
      intro x hx y hy heq
      by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨u, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hucard : (univ \ A).card = du - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' u from mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩)]
      rfl
    have hAsdiff : (univ \ A).card = 13 - A.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hA13 : A.card ≤ 13 := (card_le_univ A).trans_eq (Fintype.card_fin 13)
    omega
  have hB_card : B.card = q := by
    have hincM : inc M v = (inc S' v).erase ({u, v} : Block) := by
      ext x; simp [inc, M, mem_filter, mem_erase]; tauto
    have hused_eq : univ \ B = (inc M v).image c := by
      ext γ; simp only [B, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
      push Not; constructor
      · rintro ⟨x, hxM, hvx, hcx⟩; exact ⟨x, ⟨hxM, hvx⟩, hcx⟩
      · rintro ⟨x, ⟨hxM, hvx⟩, hcx⟩; exact ⟨x, hxM, hvx, hcx⟩
    have hinj : Set.InjOn c (inc M v : Set Block) := by
      intro x hx y hy heq
      by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hvcard : (univ \ B).card = dv - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
          mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
      rfl
    have hBsdiff : (univ \ B).card = 13 - B.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hB13 : B.card ≤ 13 := (card_le_univ B).trans_eq (Fintype.card_fin 13)
    omega

  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]; intro γ hγA hγB
    have hA' := (mem_filter.mp hγA).2
    have hB' := (mem_filter.mp hγB).2
    exact (kempe_color_hits_partner huv heM hnot_ins hc hA' hB').1 rfl
  have hC_card : C.card = r := by
    have h1 : C.card = 13 - (A ∪ B).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    rw [card_union_of_disjoint hAB_disj, hA_card, hB_card] at h1
    omega

  have hMγ_vol : ∀ γ : Fin 13, ((M.filter (fun x => c x = γ)).biUnion id).card =
      ∑ x ∈ M.filter (fun x => c x = γ), x.card := by
    intro γ
    rw [card_biUnion]
    · rfl
    · intro x hx y hy hne
      dsimp only [Function.onFun, id]
      rw [disjoint_iff_inter_eq_empty]
      by_contra hne_emp
      have hint := nonempty_iff_ne_empty.mpr hne_emp
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne hint (hx'.2.trans hy'.2.symm)

  have hvol_A : ∀ γa ∈ A, q + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γa), x.card ∧
      ∃ Y ∈ M, c Y = γa ∧ v ∈ Y := by
    intro γa hγa
    have hfa := (mem_filter.mp hγa).2

    have hBpos : 0 < B.card := by omega
    obtain ⟨γb0, hγb0⟩ := card_pos.mp hBpos
    have hkp0 := kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb0).2
    obtain ⟨_, _, _, _, _, Y0, hY0M, hcY0, hvY0, _⟩ := hkp0
    refine ⟨?_, Y0, hY0M, hcY0, hvY0⟩
    rw [← hMγ_vol γa]
    set Vγ := (M.filter (fun x => c x = γa)).biUnion id
    have hv_in : v ∈ Vγ := mem_biUnion.mpr ⟨Y0, mem_filter.mpr ⟨hY0M, hcY0⟩, hvY0⟩

    have hpick : ∀ γb ∈ B, ∃ z ∈ Vγ, ∃ X ∈ M, c X = γb ∧ u ∈ X ∧ z ∈ X.erase u := by
      intro γb hγb
      obtain ⟨_, X, hXM, hcX, huX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, X, hXM, hcX, huX, hzX⟩
    let zf : Fin 13 → Fin 13 := fun γb => if h : γb ∈ B then Classical.choose (hpick γb h) else v
    have hzf_mem : ∀ γb ∈ B, zf γb ∈ Vγ.erase v := by
      intro γb hγb
      dsimp only [zf]; rw [dif_pos hγb]
      set z := Classical.choose (hpick γb hγb)
      obtain ⟨hzV, X, hXM, _, huX, hzX⟩ := Classical.choose_spec (hpick γb hγb)
      refine mem_erase.mpr ⟨fun hzv => ?_, hzV⟩
      have hvX : v ∈ X := hzv ▸ mem_of_mem_erase hzX
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvX (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hzf_inj : Set.InjOn zf (B : Set (Fin 13)) := by
      intro b1 hb1 b2 hb2 heq
      have hb1' := mem_coe.mp hb1
      have hb2' := mem_coe.mp hb2
      dsimp only [zf] at heq; rw [dif_pos hb1', dif_pos hb2'] at heq
      obtain ⟨_, X1, hX1M, hcX1, huX1, hzX1⟩ := Classical.choose_spec (hpick b1 hb1')
      obtain ⟨_, X2, hX2M, hcX2, huX2, hzX2⟩ := Classical.choose_spec (hpick b2 hb2')
      have hzu : Classical.choose (hpick b1 hb1') ≠ u := (mem_erase.mp hzX1).1
      have hXeq : X1 = X2 := unique_block_of_pair hL hzu.symm
        (hS'L (mem_of_mem_erase hX1M)) (hS'L (mem_of_mem_erase hX2M))
        huX1 (mem_of_mem_erase hzX1) huX2 (heq ▸ mem_of_mem_erase hzX2)
      exact hcX1.symm.trans ((congrArg c hXeq).trans hcX2)
    have hle : q ≤ (Vγ.erase v).card := by
      rw [← hB_card, ← card_image_of_injOn hzf_inj]
      exact card_le_card (image_subset_iff.mpr hzf_mem)
    rw [card_erase_of_mem hv_in] at hle
    have := card_pos.mpr ⟨v, hv_in⟩
    omega

  have hvol_B : ∀ γb ∈ B, p + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γb), x.card := by
    intro γb hγb
    have hfb := (mem_filter.mp hγb).2
    have hApos : 0 < A.card := by omega
    obtain ⟨γa0, hγa0⟩ := card_pos.mp hApos
    have heM_sym : ({v, u} : Block) ∉ M := by rw [pair_comm]; exact heM
    have hnot_sym : ¬ Colorable (insert ({v, u} : Block) M) 13 := by rw [pair_comm]; exact hnot_ins
    have hkp0 := kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa0).2
    obtain ⟨_, _, _, _, _, X0, hX0M, hcX0, huX0, _⟩ := hkp0
    rw [← hMγ_vol γb]
    set Vγ := (M.filter (fun x => c x = γb)).biUnion id
    have hu_in : u ∈ Vγ := mem_biUnion.mpr ⟨X0, mem_filter.mpr ⟨hX0M, hcX0⟩, huX0⟩
    have hpick : ∀ γa ∈ A, ∃ z ∈ Vγ, ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧ z ∈ Y.erase v := by
      intro γa hγa
      obtain ⟨_, Y, hYM, hcY, hvY, _, _, _, _, z, hzY, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, Y, hYM, hcY, hvY, hzY⟩
    let zf : Fin 13 → Fin 13 := fun γa => if h : γa ∈ A then Classical.choose (hpick γa h) else u
    have hzf_mem : ∀ γa ∈ A, zf γa ∈ Vγ.erase u := by
      intro γa hγa
      dsimp only [zf]; rw [dif_pos hγa]
      set z := Classical.choose (hpick γa hγa)
      obtain ⟨hzV, Y, hYM, _, hvY, hzY⟩ := Classical.choose_spec (hpick γa hγa)
      refine mem_erase.mpr ⟨fun hzu => ?_, hzV⟩
      have huY : u ∈ Y := hzu ▸ mem_of_mem_erase hzY
      have hYeq : Y = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hYM)) (hS'L heS')
        huY hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hYeq ▸ hYM)
    have hzf_inj : Set.InjOn zf (A : Set (Fin 13)) := by
      intro a1 ha1 a2 ha2 heq
      have ha1' := mem_coe.mp ha1
      have ha2' := mem_coe.mp ha2
      dsimp only [zf] at heq; rw [dif_pos ha1', dif_pos ha2'] at heq
      obtain ⟨_, Y1, hY1M, hcY1, hvY1, hzY1⟩ := Classical.choose_spec (hpick a1 ha1')
      obtain ⟨_, Y2, hY2M, hcY2, hvY2, hzY2⟩ := Classical.choose_spec (hpick a2 ha2')
      have hzv : Classical.choose (hpick a1 ha1') ≠ v := (mem_erase.mp hzY1).1
      have hYeq : Y1 = Y2 := unique_block_of_pair hL hzv.symm
        (hS'L (mem_of_mem_erase hY1M)) (hS'L (mem_of_mem_erase hY2M))
        hvY1 (mem_of_mem_erase hzY1) hvY2 (heq ▸ mem_of_mem_erase hzY2)
      exact hcY1.symm.trans ((congrArg c hYeq).trans hcY2)
    have hle : p ≤ (Vγ.erase u).card := by
      rw [← hA_card, ← card_image_of_injOn hzf_inj]
      exact card_le_card (image_subset_iff.mpr hzf_mem)
    rw [card_erase_of_mem hu_in] at hle
    have := card_pos.mpr ⟨u, hu_in⟩
    omega

  have hvol_C : ∀ γc ∈ C, 2 ≤ (M.filter (fun x => c x = γc)).card ∧
      4 ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card := by
    intro γc hγc
    rw [mem_sdiff, mem_union] at hγc
    have hnotA : γc ∉ A := fun h => hγc.2 (Or.inl h)
    have hnotB : γc ∉ B := fun h => hγc.2 (Or.inr h)
    simp only [A, B, mem_filter, mem_univ, true_and] at hnotA hnotB
    push Not at hnotA hnotB
    obtain ⟨X, hXM, huX, hcX⟩ := hnotA
    obtain ⟨Y, hYM, hvY, hcY⟩ := hnotB
    have hXY : X ≠ Y := by
      intro heq; subst heq
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hsub : ({X, Y} : Space) ⊆ M.filter (fun x => c x = γc) := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hXM, hcX⟩
      · exact mem_filter.mpr ⟨hYM, hcY⟩
    refine ⟨(card_pair hXY).symm.trans_le (card_le_card hsub), ?_⟩
    have hX2 := hL.hcard X (hS'L (mem_of_mem_erase hXM))
    have hY2 := hL.hcard Y (hS'L (mem_of_mem_erase hYM))
    calc 4 ≤ X.card + Y.card := by omega
      _ = ∑ x ∈ ({X, Y} : Space), x.card := (sum_pair hXY).symm
      _ ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

  have huniv_eq : (A ∪ B) ∪ C = univ := by
    ext γ; simp only [C, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hABC_disj : Disjoint (A ∪ B) C := disjoint_sdiff

  have hfib : ∀ f : Block → ℕ, ∑ b ∈ M, f b = ∑ γ : Fin 13, ∑ b ∈ M.filter (fun x => c x = γ), f b := by
    intro f
    rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]

  have hS'pos : 1 ≤ S'.card := card_pos.mpr ⟨{u, v}, heS'⟩
  have hrule1 : p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 := by
    have hMsum : ∑ b ∈ M, b.card = (∑ b ∈ S', b.card) - 2 := by
      have hadd : ({u, v} : Block).card + ∑ b ∈ M, b.card = ∑ b ∈ S', b.card :=
        add_sum_erase S' (fun b => b.card) heS'
      rw [card_pair huv] at hadd
      omega
    rw [← hMsum, hfib (fun b => b.card), ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
    have hA_lb : p * (q + 1) ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc p * (q + 1) = ∑ _γ ∈ A, (q + 1) := by rw [sum_const, smul_eq_mul, hA_card]
        _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum fun γ hγ => (hvol_A γ hγ).1
    have hB_lb : q * (p + 1) ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc q * (p + 1) = ∑ _γ ∈ B, (p + 1) := by rw [sum_const, smul_eq_mul, hB_card]
        _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum fun γ hγ => hvol_B γ hγ
    have hC_lb : 4 * r ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc 4 * r = ∑ _γ ∈ C, 4 := by rw [sum_const, smul_eq_mul, hC_card, mul_comm]
        _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum fun γ hγ => (hvol_C γ hγ).2
    omega

  let w45 : Block → ℕ := fun b => if 4 ≤ b.card then 2 else 1
  have hsum_w45 : ∑ b ∈ M, w45 b ≤ S'.card - 1 + c4' + c5' := by
    have hpt : ∀ b ∈ S', w45 b ≤ 1 + (if b.card = 4 then 1 else 0) + (if b.card = 5 then 1 else 0) := by
      intro b hb
      have h5 := hmax b (hS'L hb)
      dsimp only [w45]
      split_ifs <;> omega
    have hM_le : ∑ b ∈ M, w45 b = (∑ b ∈ S', w45 b) - 1 := by
      have hadd : w45 ({u, v} : Block) + ∑ b ∈ M, w45 b = ∑ b ∈ S', w45 b :=
        add_sum_erase S' w45 heS'
      have hew : w45 ({u, v} : Block) = 1 := by simp [w45, card_pair huv]
      omega
    have hS'_le : ∑ b ∈ S', w45 b ≤ S'.card + c4' + c5' := by
      calc ∑ b ∈ S', w45 b
          ≤ ∑ b ∈ S', (1 + (if b.card = 4 then 1 else 0) + (if b.card = 5 then 1 else 0)) := sum_le_sum hpt
        _ = S'.card + c4' + c5' := by
            simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
            rfl
    omega

  have hw45_ge3 : ∀ F : Space, F ⊆ M → 7 ≤ ∑ b ∈ F, b.card → 3 ≤ ∑ b ∈ F, w45 b := by
    intro F hFM h7
    by_contra hlt
    push Not at hlt

    have hcard_le : F.card ≤ ∑ b ∈ F, w45 b := by
      calc F.card = ∑ _b ∈ F, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ F, w45 b := sum_le_sum fun b _ => by dsimp only [w45]; split_ifs <;> omega
    have hF2 : F.card ≤ 2 := by omega
    by_cases h1 : F.card ≤ 1
    · have hle5 : ∑ b ∈ F, b.card ≤ 5 := by
        calc ∑ b ∈ F, b.card ≤ ∑ _b ∈ F, 5 := sum_le_sum fun b hb => hmax b (hS'L (mem_of_mem_erase (hFM hb)))
          _ = F.card * 5 := by rw [sum_const, smul_eq_mul]
          _ ≤ 5 := by omega
      omega
    · have hF_eq2 : F.card = 2 := by omega

      have hall3 : ∀ b ∈ F, b.card ≤ 3 := by
        intro b hb
        by_contra h4
        push Not at h4
        have hge3 : 3 ≤ ∑ x ∈ F, w45 x := by
          have hs := add_sum_erase F w45 hb
          have hbw : w45 b = 2 := if_pos h4
          have her : 1 ≤ ∑ x ∈ F.erase b, w45 x := by
            calc 1 = (F.erase b).card := by rw [card_erase_of_mem hb, hF_eq2]
              _ = ∑ _x ∈ F.erase b, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ ∑ x ∈ F.erase b, w45 x := sum_le_sum fun x _ => by dsimp only [w45]; split_ifs <;> omega
          omega
        omega
      have hle6 : ∑ b ∈ F, b.card ≤ 6 := by
        calc ∑ b ∈ F, b.card ≤ ∑ _b ∈ F, 3 := sum_le_sum hall3
          _ = 6 := by rw [sum_const, smul_eq_mul, hF_eq2]
      omega

  have hw45_ge2_or3 : ∀ F : Space, F ⊆ M → 6 ≤ ∑ b ∈ F, b.card →
      2 ≤ ∑ b ∈ F, w45 b ∧ (∀ Y ∈ F, Y.card = 2 → 3 ≤ ∑ b ∈ F, w45 b) := by
    intro F hFM h6
    have hcard_le : F.card ≤ ∑ b ∈ F, w45 b := by
      calc F.card = ∑ _b ∈ F, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ F, w45 b := sum_le_sum fun b _ => by dsimp only [w45]; split_ifs <;> omega
    have hge2 : 2 ≤ F.card := by
      by_contra hlt
      have h1 : F.card ≤ 1 := by omega
      have hle5 : ∑ b ∈ F, b.card ≤ 5 := by
        calc ∑ b ∈ F, b.card ≤ ∑ _b ∈ F, 5 := sum_le_sum fun b hb => hmax b (hS'L (mem_of_mem_erase (hFM hb)))
          _ = F.card * 5 := by rw [sum_const, smul_eq_mul]
          _ ≤ 5 := by omega
      omega
    refine ⟨by omega, fun Y hYF hY2 => ?_⟩
    by_contra hlt
    push Not at hlt
    have hF_eq2 : F.card = 2 := by omega

    have hall3 : ∀ b ∈ F, b.card ≤ 3 := by
      intro b hb
      by_contra h4; push Not at h4
      have hs := add_sum_erase F w45 hb
      have hbw : w45 b = 2 := if_pos h4
      have her : 1 ≤ ∑ x ∈ F.erase b, w45 x := by
        calc 1 = (F.erase b).card := by rw [card_erase_of_mem hb, hF_eq2]
          _ = ∑ _x ∈ F.erase b, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ F.erase b, w45 x := sum_le_sum fun x _ => by dsimp only [w45]; split_ifs <;> omega
      omega
    have hsum_le5 : ∑ b ∈ F, b.card ≤ 5 := by
      have hs := add_sum_erase F (fun b => b.card) hYF
      have her : ∑ b ∈ F.erase Y, b.card ≤ 3 := by
        calc ∑ b ∈ F.erase Y, b.card ≤ ∑ _b ∈ F.erase Y, 3 :=
              sum_le_sum fun b hb => hall3 b (mem_of_mem_erase hb)
          _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hYF, hF_eq2]
      omega
    omega

  have hrule2_88 : du = 8 → dv = 8 → 39 ≤ S'.card + c4' + c5' := by
    intro hdu8 hdv8
    have hp6 : p = 6 := by omega
    have hq6 : q = 6 := by omega
    have hr1 : r = 1 := by omega
    have hlb : 38 ≤ ∑ b ∈ M, w45 b := by
      rw [hfib w45, ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
      have hA_lb : 18 ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
        calc 18 = ∑ _γ ∈ A, 3 := by rw [sum_const, smul_eq_mul, hA_card, hp6]
          _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ =>
              hw45_ge3 _ (filter_subset _ M) (by have := (hvol_A γ hγ).1; omega)
      have hB_lb : 18 ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
        calc 18 = ∑ _γ ∈ B, 3 := by rw [sum_const, smul_eq_mul, hB_card, hq6]
          _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ =>
              hw45_ge3 _ (filter_subset _ M) (by have := hvol_B γ hγ; omega)
      have hC_lb : 2 ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
        calc 2 = ∑ _γ ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC_card, hr1]
          _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ => by
              have h2 := (hvol_C γ hγ).1
              calc 2 ≤ (M.filter (fun x => c x = γ)).card := h2
                _ = ∑ _b ∈ M.filter (fun x => c x = γ), 1 := by rw [sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun b _ => by
                    dsimp only [w45]; split_ifs <;> omega
      omega
    omega

  have hrule2_79 : du = 7 → dv = 9 → 36 ≤ S'.card + c4' + c5' := by
    intro hdu7 hdv9
    have hp7 : p = 7 := by omega
    have hq5 : q = 5 := by omega
    have hr1 : r = 1 := by omega

    set A2 := A.filter (fun γ => ∃ Y ∈ M, c Y = γ ∧ v ∈ Y ∧ Y.card = 2)
    have hA2_ge4 : 4 ≤ A2.card := by
      set Mv2 := (inc M v).filter (fun b => b.card = 2)
      have hMv_card : (inc M v).card = 8 := by
        have hincM : inc M v = (inc S' v).erase ({u, v} : Block) := by
          ext x; simp [inc, M, mem_filter, mem_erase]; tauto
        have h1 : (inc M v).card = dv - 1 := by
          rw [hincM, card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
            mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
          rfl
        omega
      have hMv3_le : ((inc M v).filter (fun b => 3 ≤ b.card)).card ≤ 3 := by
        have h12 := sum_inc_card_sub_one_le_12 hinterS' v
        have hinc_sub : inc M v ⊆ (inc S' v).erase ({u, v} : Block) := by
          intro x hx; rw [inc, mem_filter] at hx
          exact mem_erase.mpr ⟨ne_of_mem_erase hx.1, mem_filter.mpr ⟨mem_of_mem_erase hx.1, hx.2⟩⟩
        have hsum_er : ∑ b ∈ inc M v, (b.card - 1) ≤ 11 := by
          have hs := add_sum_erase (inc S' v) (fun b => b.card - 1)
            (show ({u, v} : Block) ∈ inc S' v from mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)
          have hle := sum_le_sum_of_subset_of_nonneg (f := fun b => b.card - 1) hinc_sub fun _ _ _ => Nat.zero_le _
          rw [card_pair huv] at hs; omega
        have hlb : (inc M v).card + ((inc M v).filter (fun b => 3 ≤ b.card)).card ≤
            ∑ b ∈ inc M v, (b.card - 1) := by
          calc (inc M v).card + ((inc M v).filter (fun b => 3 ≤ b.card)).card
              = ∑ b ∈ inc M v, (1 + if 3 ≤ b.card then 1 else 0) := by
                rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero,
                  add_zero, sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ b ∈ inc M v, (b.card - 1) := sum_le_sum fun b hb => by
                have := hL.hcard b (hS'L (mem_of_mem_erase (mem_filter.mp hb).1))
                split_ifs <;> omega
        omega
      have hMv2_ge5 : 5 ≤ Mv2.card := by
        have hsplit : Mv2 ∪ (inc M v).filter (fun b => 3 ≤ b.card) = inc M v := by
          ext b; simp only [Mv2, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hb
            have h2 := hL.hcard b (hS'L (mem_of_mem_erase (mem_filter.mp hb).1))
            by_cases h3 : 3 ≤ b.card
            · exact Or.inr ⟨hb, h3⟩
            · exact Or.inl ⟨hb, by omega⟩
        have hdisj : Disjoint Mv2 ((inc M v).filter (fun b => 3 ≤ b.card)) := by
          rw [disjoint_left]; intro b h1 h2; simp only [Mv2, mem_filter] at h1 h2; omega
        have := card_union_of_disjoint hdisj
        rw [hsplit] at this; omega

      have hinj : Set.InjOn c (Mv2 : Set Block) := by
        intro x hx y hy heq
        by_contra hne
        have hx' := mem_filter.mp (mem_filter.mp (mem_coe.mp hx)).1
        have hy' := mem_filter.mp (mem_filter.mp (mem_coe.mp hy)).1
        exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
      have himg : Mv2.image c ⊆ A2 ∪ C := by
        intro γ hγ
        rw [mem_image] at hγ; obtain ⟨Y, hY, rfl⟩ := hγ
        rw [mem_filter, inc, mem_filter] at hY
        have hnotB : c Y ∉ B := by
          intro hB; exact (mem_filter.mp hB).2 Y hY.1.1 hY.1.2 rfl
        by_cases hA : c Y ∈ A
        · exact mem_union_left C (mem_filter.mpr ⟨hA, Y, hY.1.1, rfl, hY.1.2, hY.2⟩)
        · exact mem_union_right A2 (mem_sdiff.mpr ⟨mem_univ _, fun h => by
            rcases mem_union.mp h with h1 | h2
            · exact hA h1
            · exact hnotB h2⟩)
      have hle := (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans (card_union_le A2 C))
      omega
    have hlb : 35 ≤ ∑ b ∈ M, w45 b := by
      rw [hfib w45, ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
      have hA_lb : 14 + A2.card ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
        calc 14 + A2.card
            = ∑ γ ∈ A, (2 + if γ ∈ A2 then 1 else 0) := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, hA_card, hp7, sum_ite, sum_const_zero,
                add_zero, sum_const, smul_eq_mul, mul_one]
              congr 1; congr 1
              ext γ; simp [A2]
          _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ => by
              have h6 := (hvol_A γ hγ).1
              have hw := hw45_ge2_or3 (M.filter (fun x => c x = γ)) (filter_subset _ M) (by omega)
              by_cases h2 : γ ∈ A2
              · rw [if_pos h2]
                obtain ⟨Y, hYM, hcY, _, hY2⟩ := (mem_filter.mp h2).2
                exact hw.2 Y (mem_filter.mpr ⟨hYM, hcY⟩) hY2
              · rw [if_neg h2]; exact hw.1
      have hB_lb : 15 ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
        calc 15 = ∑ _γ ∈ B, 3 := by rw [sum_const, smul_eq_mul, hB_card, hq5]
          _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ =>
              hw45_ge3 _ (filter_subset _ M) (by have := hvol_B γ hγ; omega)
      have hC_lb : 2 ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
        calc 2 = ∑ _γ ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC_card, hr1]
          _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ => by
              have h2 := (hvol_C γ hγ).1
              calc 2 ≤ (M.filter (fun x => c x = γ)).card := h2
                _ = ∑ _b ∈ M.filter (fun x => c x = γ), 1 := by rw [sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun b _ => by
                    dsimp only [w45]; split_ifs <;> omega
      omega
    omega
  exact ⟨hsum15, hdu12, hdv12, hrule1, hrule2_88, hrule2_79⟩

lemma kempe_core_structure {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) :
    let G' := S'.filter (fun b => b.card = 2)
    let H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
    (G'.Nonempty) ∧
    (6 ≤ G'.card ∧ G'.card ≤ 18) ∧
    (∀ v : Fin 13, 2 * deg (L3 L) v + deg G' v ≤ 12) ∧
    (∀ v ∈ H9, 6 ≤ deg G' v ∧ deg (L3 L) v ≤ 3) ∧
    (∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ G' →
      (u ∈ H9 ∨ v ∈ H9) ∧
      ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
      ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ G'.card)) ∧
    (1 ≤ H9.card ∧ H9.card ≤ 4) := by
  intro G' H9
  have hbud := pair_budget_le_five hL hmax
  set c4 := (L.filter (fun b => b.card = 4)).card
  set c5 := (L.filter (fun b => b.card = 5)).card
  set L3' := S'.filter (fun b => 3 ≤ b.card)
  set c4' := (S'.filter (fun b => b.card = 4)).card
  set c5' := (S'.filter (fun b => b.card = 5)).card

  have hG'sub : G' ⊆ E2 L := fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hG'le18 : G'.card ≤ 18 := (card_le_card hG'sub).trans (by omega)
  have hS'_split : S'.card = L3'.card + G'.card := by
    have hu : L3' ∪ G' = S' := by
      ext b; simp only [L3', G', mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hb; have := hL.hcard b (hS'L hb)
        by_cases h3 : 3 ≤ b.card
        · exact Or.inl ⟨hb, h3⟩
        · exact Or.inr ⟨hb, by omega⟩
    have hd : Disjoint L3' G' := by
      rw [disjoint_left]; intro b h1 h2; simp only [L3', G', mem_filter] at h1 h2; omega
    rw [← hu, card_union_of_disjoint hd]

  have hS'_pair : 3 * L3'.card + 3 * c4' + 7 * c5' + G'.card ≤ 78 := by
    have h156 := sum_pairs_sub_le_156 (S := S') (fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne)
    have hpt : ∀ b ∈ S', b.card * (b.card - 1) =
        (if 3 ≤ b.card then 6 else 0) +
        (if b.card = 4 then 6 else 0) +
        (if b.card = 5 then 14 else 0) +
        (if b.card = 2 then 2 else 0) := by
      intro b hb
      have h2 := hL.hcard b (hS'L hb); have h5 := hmax b (hS'L hb)
      interval_cases b.card <;> decide
    rw [sum_congr rfl hpt] at h156
    simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at h156
    dsimp only [L3', c4', c5', G'] at *; omega

  have hS'_vol : ∑ b ∈ S', b.card = 3 * L3'.card + c4' + 2 * c5' + 2 * G'.card := by
    have hpt : ∀ b ∈ S', b.card =
        (if 3 ≤ b.card then 3 else 0) +
        (if b.card = 4 then 1 else 0) +
        (if b.card = 5 then 2 else 0) +
        (if b.card = 2 then 2 else 0) := by
      intro b hb
      have h2 := hL.hcard b (hS'L hb); have h5 := hmax b (hS'L hb)
      interval_cases b.card <;> decide
    rw [sum_congr rfl hpt]
    simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    dsimp only [L3', c4', c5', G']; omega

  have hG'ne : G'.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : S' ⊆ L3 L := by
      intro b hb
      have h2 := hL.hcard b (hS'L hb)
      by_cases h3 : 3 ≤ b.card
      · exact mem_filter.mpr ⟨hS'L hb, h3⟩
      · exfalso
        have : b ∈ G' := mem_filter.mpr ⟨hb, by omega⟩
        rw [hemp] at this; exact notMem_empty b this
    exact hnot (colorable_mono hsub (large_blocks_13_colorable hL hmax hL3))

  have hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg G' v ≤ 12 := by
    intro v
    have h12 := sum_inc_card_sub_one_eq_12 hL v
    have hsub : inc (L3 L) v ∪ inc G' v ⊆ inc L v := by
      intro b hb; rw [mem_union] at hb
      rcases hb with h1 | h2
      · rw [inc, mem_filter] at h1 ⊢; exact ⟨(mem_filter.mp h1.1).1, h1.2⟩
      · rw [inc, mem_filter] at h2 ⊢; exact ⟨hS'L (mem_filter.mp h2.1).1, h2.2⟩
    have hdisj : Disjoint (inc (L3 L) v) (inc G' v) := by
      rw [disjoint_left]; intro b h1 h2
      rw [inc, mem_filter, L3, mem_filter] at h1
      rw [inc, mem_filter] at h2
      have := (mem_filter.mp h2.1).2; omega
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun b => b.card - 1) hsub fun _ _ _ => Nat.zero_le _
    rw [sum_union hdisj, h12] at hle
    have h1 : 2 * deg (L3 L) v ≤ ∑ b ∈ inc (L3 L) v, (b.card - 1) := by
      calc 2 * deg (L3 L) v = ∑ _b ∈ inc (L3 L) v, 2 := by rw [deg, sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ inc (L3 L) v, (b.card - 1) := sum_le_sum fun b hb => by
            have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
    have h2 : deg G' v ≤ ∑ b ∈ inc G' v, (b.card - 1) := by
      calc deg G' v = ∑ _b ∈ inc G' v, 1 := by rw [deg, sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc G' v, (b.card - 1) := sum_le_sum fun b hb => by
            have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
    omega

  have hdegS'_le : ∀ v : Fin 13, deg S' v ≤ deg (L3 L) v + deg G' v := by
    intro v
    have hsub : inc S' v ⊆ inc (L3 L) v ∪ inc G' v := by
      intro b hb; rw [inc, mem_filter] at hb
      have h2 := hL.hcard b (hS'L hb.1)
      by_cases h3 : 3 ≤ b.card
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L hb.1, h3⟩, hb.2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1, by omega⟩, hb.2⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)

  have hH9_deg : ∀ v ∈ H9, 6 ≤ deg G' v ∧ deg (L3 L) v ≤ 3 := by
    intro v hv
    have h9 : 9 ≤ deg S' v := (mem_filter.mp hv).2
    have h1 := hdegS'_le v
    have h2 := hdeg_bal v
    omega

  have hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ G' →
      (u ∈ H9 ∨ v ∈ H9) ∧
      ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
      ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ G'.card) := by
    intro u v huv heG'
    have heS' : ({u, v} : Block) ∈ S' := (mem_filter.mp heG').1
    obtain ⟨h15, hdu12, hdv12, hvol, h88, h79⟩ := kempe_edge_bounds hL hmax hS'L hnot hmin huv heS'
    refine ⟨?_, ?_, ?_⟩
    ·
      by_contra hno
      push Not at hno
      have hdu8 : deg S' u ≤ 8 := by
        have : ¬ 9 ≤ deg S' u := fun h => hno.1 (mem_filter.mpr ⟨mem_univ u, h⟩); omega
      have hdv8 : deg S' v ≤ 8 := by
        have : ¬ 9 ≤ deg S' v := fun h => hno.2 (mem_filter.mpr ⟨mem_univ v, h⟩); omega
      by_cases h78 : deg S' u = 7 ∧ deg S' v = 8
      ·
        rw [h78.1, h78.2] at hvol; omega
      · by_cases h87 : deg S' u = 8 ∧ deg S' v = 7
        · rw [h87.1, h87.2] at hvol; omega
        ·
          have hu8 : deg S' u = 8 := by omega
          have hv8 : deg S' v = 8 := by omega
          have h39 := h88 hu8 hv8
          omega
    ·

      rintro ⟨hu6, hv9⟩
      rw [hu6, hv9] at hvol

      have hc40 : c4' = 0 := by omega
      have hc50 : c5' = 0 := by omega
      have hG18 : G'.card = 18 := by omega
      have hL3_20 : L3'.card = 20 := by omega

      have hS'eqL : S' = L := by
        have hE2ge18 : 18 ≤ (E2 L).card := hG18 ▸ card_le_card hG'sub
        have hL3eq : (L3 L).card = 20 := by omega
        have hE2eq : (E2 L).card = 18 := by omega
        have hL_split : L.card = (L3 L).card + (E2 L).card := by
          have hu' : L3 L ∪ E2 L = L := by
            ext b; simp only [L3, E2, mem_union, mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hb; have := hL.hcard b hb
              by_cases h3 : 3 ≤ b.card
              · exact Or.inl ⟨hb, h3⟩
              · exact Or.inr ⟨hb, by omega⟩
          have hd' : Disjoint (L3 L) (E2 L) := by
            rw [disjoint_left]; intro b h1 h2; simp only [L3, E2, mem_filter] at h1 h2; omega
          conv_lhs => rw [← hu']
          exact card_union_of_disjoint hd'
        exact eq_of_subset_of_card_le hS'L (by omega)

      have h12 := sum_inc_card_sub_one_eq_12 hL u
      rw [← hS'eqL] at h12
      have hle11 : ∑ b ∈ inc S' u, (b.card - 1) ≤ 11 := by
        have hall3 : ∀ b ∈ inc S' u, b.card ≤ 3 := by
          intro b hb
          have hbS' := (mem_filter.mp hb).1
          have h5 := hmax b (hS'L hbS')
          by_contra h4; push Not at h4
          by_cases hb4 : b.card = 4
          · have : 0 < c4' := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbS', hb4⟩⟩; omega
          · have : 0 < c5' := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbS', by omega⟩⟩; omega
        have he_in : ({u, v} : Block) ∈ inc S' u := mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩
        have hs := add_sum_erase (inc S' u) (fun b => b.card - 1) he_in
        have her : ∑ b ∈ (inc S' u).erase ({u, v} : Block), (b.card - 1) ≤ 2 * (deg S' u - 1) := by
          calc ∑ b ∈ (inc S' u).erase ({u, v} : Block), (b.card - 1)
              ≤ ∑ _b ∈ (inc S' u).erase ({u, v} : Block), 2 :=
                sum_le_sum fun b hb => by have := hall3 b (mem_of_mem_erase hb); omega
            _ = 2 * (deg S' u - 1) := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem he_in, mul_comm]; rfl
        rw [card_pair huv] at hs
        omega
      omega
    ·
      rintro ⟨hu7, hv9⟩
      have h36 := h79 hu7 hv9
      omega

  have hH9_pos : 1 ≤ H9.card := by
    obtain ⟨e, heG'⟩ := hG'ne
    have he2 : e.card = 2 := (mem_filter.mp heG').2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    rcases (hedge u v huv heG').1 with hu | hv
    · exact card_pos.mpr ⟨u, hu⟩
    · exact card_pos.mpr ⟨v, hv⟩
  have hG'ge6 : 6 ≤ G'.card := by
    obtain ⟨v0, hv0⟩ := card_pos.mp hH9_pos
    have h6 := (hH9_deg v0 hv0).1
    exact h6.trans (card_le_card (filter_subset _ G'))

  have hH9_le4 : H9.card ≤ 4 := by
    have hsum_deg : ∑ v ∈ H9, deg G' v = ∑ e ∈ G', (e ∩ H9).card := by
      trans ∑ v ∈ H9, ∑ e ∈ G', (if v ∈ e then 1 else 0)
      · refine sum_congr rfl fun v _ => ?_
        rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      · rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [and_comm]
    have hlb6 : 6 * H9.card ≤ ∑ v ∈ H9, deg G' v := by
      calc 6 * H9.card = ∑ _v ∈ H9, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ H9, deg G' v := sum_le_sum fun v hv => (hH9_deg v hv).1
    have hle2G : ∑ e ∈ G', (e ∩ H9).card ≤ 2 * G'.card := by
      calc ∑ e ∈ G', (e ∩ H9).card
          ≤ ∑ _e ∈ G', 2 := sum_le_sum fun e he =>
            (card_le_card inter_subset_left).trans_eq (mem_filter.mp he).2
        _ = 2 * G'.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hH9_le6 : H9.card ≤ 6 := by omega

    set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
    have hsum_in : ∑ e ∈ G', (e ∩ H9).card ≤ G'.card + G_in.card := by
      calc ∑ e ∈ G', (e ∩ H9).card
          ≤ ∑ e ∈ G', (1 + if (e ∩ H9).card = 2 then 1 else 0) := sum_le_sum fun e he => by
            have h2 : (e ∩ H9).card ≤ 2 := (card_le_card inter_subset_left).trans_eq (mem_filter.mp he).2
            split_ifs <;> omega
        _ = G'.card + G_in.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero,
              add_zero, sum_const, smul_eq_mul, mul_one]

    have hGin_ub : 2 * G_in.card ≤ H9.card * (H9.card - 1) := by
      have hp := sum_pairs_in_subset (S := G_in)
        (fun a ha b hb hne => hL.hinter a (hS'L (mem_filter.mp (mem_filter.mp ha).1).1)
          b (hS'L (mem_filter.mp (mem_filter.mp hb).1).1) hne) H9
      have hpt : ∀ e ∈ G_in, (e ∩ H9).card * ((e ∩ H9).card - 1) = 2 := fun e he => by
        rw [(mem_filter.mp he).2]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm] at hp
      exact hp
    have h12H : 12 * H9.card ≤ 36 + H9.card * (H9.card - 1) := by omega
    interval_cases H9.card <;> omega
  exact ⟨hG'ne, ⟨hG'ge6, hG'le18⟩, hdeg_bal, hH9_deg, hedge, ⟨hH9_pos, hH9_le4⟩⟩

private lemma exists_walk_of_reflTransGen {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapCol_inj {D : ℕ} (γ₁ γ₂ : Fin D) :
    Function.Injective (fun γ : Fin D => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ) := by
  intro x y hxy
  by_cases hx1 : x = γ₁ <;> by_cases hx2 : x = γ₂ <;>
    by_cases hy1 : y = γ₁ <;> by_cases hy2 : y = γ₂ <;> simp_all

lemma konig_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ) (hD : 0 < D)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : α × β → Fin D,
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hD⟩, fun _ he => (notMem_empty _ he).elim⟩
  | @insert ab E' hab ih =>
    rcases ab with ⟨a, b⟩
    have hL' : ∀ x : α, (E'.filter (fun e => e.1 = x)).card ≤ D := fun x =>
      (card_le_card (filter_subset_filter _ (subset_insert _ _))).trans (hL x)
    have hR' : ∀ y : β, (E'.filter (fun e => e.2 = y)).card ≤ D := fun y =>
      (card_le_card (filter_subset_filter _ (subset_insert _ _))).trans (hR y)
    obtain ⟨c', hc'⟩ := ih hL' hR'
    let cfn : α × β → Option (Fin D) := fun e => if e ∈ E' then some (c' e) else none
    have hcfn_L : ∀ x y₁ y₂ γ, cfn (x, y₁) = some γ → cfn (x, y₂) = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' (x, y₁) = c' (x, y₂) := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hc' (x, y₁) m₁ (x, y₂) m₂ (fun h => hne (Prod.mk.inj h).2) (Or.inl rfl) heq
    have hcfn_R : ∀ x₁ x₂ y γ, cfn (x₁, y) = some γ → cfn (x₂, y) = some γ → x₁ = x₂ := by
      intro x₁ x₂ y γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' (x₁, y) = c' (x₂, y) := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hc' (x₁, y) m₁ (x₂, y) m₂ (fun h => hne (Prod.mk.inj h).1) (Or.inr rfl) heq
    have hlt_a : (E'.filter (fun e => e.1 = a)).card < D := by
      have h1 := hL a
      rw [filter_insert, if_pos rfl, card_insert_of_notMem (by simp [hab])] at h1
      omega
    have hlt_b : (E'.filter (fun e => e.2 = b)).card < D := by
      have h1 := hR b
      rw [filter_insert, if_pos rfl, card_insert_of_notMem (by simp [hab])] at h1
      omega
    have hex_γ₁ : ∃ γ₁ : Fin D, ∀ y : β, cfn (a, y) ≠ some γ₁ := by
      let usedA : Finset (Fin D) := (E'.filter (fun e => e.1 = a)).image c'
      have hcard : usedA.card < (univ : Finset (Fin D)).card := by
        rw [card_univ, Fintype.card_fin]
        exact card_image_le.trans_lt hlt_a
      obtain ⟨γ₁, _, hγ₁⟩ := exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₁, fun y hy => hγ₁ ?_⟩
      dsimp only [cfn] at hy; split_ifs at hy with hm
      exact mem_image.mpr ⟨(a, y), mem_filter.mpr ⟨hm, rfl⟩, Option.some.inj hy⟩
    have hex_γ₂ : ∃ γ₂ : Fin D, ∀ x : α, cfn (x, b) ≠ some γ₂ := by
      let usedB : Finset (Fin D) := (E'.filter (fun e => e.2 = b)).image c'
      have hcard : usedB.card < (univ : Finset (Fin D)).card := by
        rw [card_univ, Fintype.card_fin]
        exact card_image_le.trans_lt hlt_b
      obtain ⟨γ₂, _, hγ₂⟩ := exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₂, fun x hx => hγ₂ ?_⟩
      dsimp only [cfn] at hx; split_ifs at hx with hm
      exact mem_image.mpr ⟨(x, b), mem_filter.mpr ⟨hm, rfl⟩, Option.some.inj hx⟩
    obtain ⟨γ₁, hγ₁⟩ := hex_γ₁
    obtain ⟨γ₂, hγ₂⟩ := hex_γ₂
    let Hstep : (α ⊕ β) → (α ⊕ β) → Prop := fun u v =>
      match u, v with
      | Sum.inl x, Sum.inr y => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | Sum.inr y, Sum.inl x => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | _, _ => False
    let Reach : α ⊕ β → Prop := Relation.ReflTransGen Hstep (Sum.inr b)
    have hnot_reach_a : γ₁ ≠ γ₂ → ¬ Reach (Sum.inl a) := by
      intro _ hreach
      have hex : ∃ k : ℕ, ∃ p : ℕ → α ⊕ β, p 0 = Sum.inr b ∧ p k = Sum.inl a ∧
          ∀ i < k, Hstep (p i) (p (i + 1)) := exists_walk_of_reflTransGen hreach
      let k := Nat.find hex
      obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ k → p (i + 2) ≠ p i := by
        intro i hi heq
        have hlt : k - 2 < k := by omega
        apply Nat.find_min hex hlt
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), ?_, ?_, ?_⟩
        · simp [hp0]
        · dsimp only; split_ifs with hji
          · have hki : k - 2 = i := by omega
            have hk2 : i + 2 = k := by omega
            rw [hki, ← heq, hk2, hpk]
          · have : k - 2 + 2 = k := by omega
            rw [this, hpk]
        · intro j hj
          by_cases h1 : j < i
          · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
          · by_cases h2 : j = i
            · subst h2
              have hle1 : ¬ j + 1 ≤ j := by omega
              simp only [le_refl, ↓reduceIte, hle1]
              rw [← heq]; exact hp (j + 2) (by omega)
            · have hle0 : ¬ j ≤ i := by omega
              have hle1 : ¬ j + 1 ≤ i := by omega
              simp only [hle0, hle1, ↓reduceIte]
              have : j + 1 + 2 = (j + 2) + 1 := by omega
              rw [this]; exact hp (j + 2) (by omega)
      have hinv : ∀ i ≤ k,
          (i % 2 = 0 → (∃ y, p i = Sum.inr y) ∧
            ∀ (hi : 0 < i), ∃ x y, p (i - 1) = Sum.inl x ∧ p i = Sum.inr y ∧ cfn (x, y) = some γ₂) ∧
          (i % 2 = 1 → (∃ x, p i = Sum.inl x) ∧
            ∃ x y, p (i - 1) = Sum.inr y ∧ p i = Sum.inl x ∧ cfn (x, y) = some γ₁) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨fun _ => ⟨⟨b, hp0⟩, fun h0 => (Nat.lt_irrefl 0 h0).elim⟩, fun h1 => by omega⟩
        | succ i ihi =>
          intro hik
          obtain ⟨heven, hodd⟩ := ihi (by omega)
          have hstep := hp i (by omega)
          constructor
          · intro hmod
            obtain ⟨⟨x, hpx⟩, x₀, y₀, hpim, hpx₀, hcol_in⟩ := hodd (by omega)
            have hx_eq : x₀ = x := Sum.inl.inj (hpx₀.symm.trans hpx)
            subst x₀; rw [hpx] at hstep
            cases hpi1 : p (i + 1) with
            | inl x' => rw [hpi1] at hstep; exact hstep.elim
            | inr y =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₂ := by
                rcases hstep with h1 | h2
                · exfalso
                  have hy_eq : y = y₀ := hcfn_L x y y₀ γ₁ h1 hcol_in
                  have hback : p (i - 1 + 2) = p (i - 1) := by
                    have : i - 1 + 2 = i + 1 := by omega
                    rw [this, hpi1, hpim, hy_eq]
                  exact hnoback (i - 1) (by omega) hback
                · exact h2
              exact ⟨⟨y, rfl⟩, fun _ => ⟨x, y, by simpa using hpx, rfl, hcol_out⟩⟩
          · intro hmod
            obtain ⟨⟨y, hpy⟩, hprev⟩ := heven (by omega)
            rw [hpy] at hstep
            cases hpi1 : p (i + 1) with
            | inr y' => rw [hpi1] at hstep; exact hstep.elim
            | inl x =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₁ := by
                rcases hstep with h1 | h2
                · exact h1
                · exfalso
                  rcases i with _ | i'
                  · have hyb : y = b := Sum.inr.inj (hpy.symm.trans hp0)
                    subst hyb; exact hγ₂ x h2
                  · obtain ⟨x₀, y₀, hpim, hpy₀, hcol_in⟩ := hprev (Nat.succ_pos i')
                    have hy_eq : y₀ = y := Sum.inr.inj (hpy₀.symm.trans hpy)
                    subst y₀
                    have hx_eq : x = x₀ := hcfn_R x x₀ y γ₂ h2 hcol_in
                    have hpim' : p i' = Sum.inl x₀ := by simpa using hpim
                    have hback : p (i' + 2) = p i' := by
                      have : i' + 2 = i' + 1 + 1 := by omega
                      rw [this, hpi1, hpim', hx_eq]
                    exact hnoback i' (by omega) hback
              exact ⟨⟨x, rfl⟩, x, y, by simpa using hpy, rfl, hcol_out⟩
      obtain ⟨heven_k, hodd_k⟩ := hinv k le_rfl
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨⟨y, hpy⟩, _⟩ := heven_k hk0
        have := hpk.symm.trans hpy; cases this
      · obtain ⟨_, x, y, _, hpx, hcol⟩ := hodd_k hk1
        have hxa : x = a := Sum.inl.inj (hpx.symm.trans hpk)
        subst hxa; exact hγ₁ y hcol
    let swapCol : Fin D → Fin D := fun γ => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ
    have hswap_inj : Function.Injective swapCol := swapCol_inj γ₁ γ₂
    let c'' : α × β → Fin D := fun e =>
      if e = (a, b) then γ₁
      else if Reach (Sum.inl e.1) ∧ (c' e = γ₁ ∨ c' e = γ₂) then swapCol (c' e) else c' e
    have hreach_edge : ∀ e ∈ E', (c' e = γ₁ ∨ c' e = γ₂) →
        (Reach (Sum.inl e.1) ↔ Reach (Sum.inr e.2)) := by
      intro e he hcol
      have hcfn_e : cfn e = some γ₁ ∨ cfn e = some γ₂ := by
        dsimp only [cfn]; rw [if_pos he]
        rcases hcol with h | h <;> [exact Or.inl (congrArg some h); exact Or.inr (congrArg some h)]
      exact ⟨fun h => Relation.ReflTransGen.tail h hcfn_e,
             fun h => Relation.ReflTransGen.tail h hcfn_e⟩
    have hswap_ab : ∀ x, (x = γ₁ ∨ x = γ₂) → (swapCol x = γ₁ ∨ swapCol x = γ₂) := by
      intro x hx; dsimp only [swapCol]
      rcases hx with rfl | rfl <;> split_ifs <;> tauto
    refine ⟨c'', ?_⟩
    have hcheck_ab : ∀ e ∈ E', (e.1 = a ∨ e.2 = b) → c'' e ≠ γ₁ := by
      intro e he hshare
      have hne : e ≠ (a, b) := fun h => hab (h ▸ he)
      simp only [c'', if_neg hne]
      rcases hshare with h1 | h2
      ·
        have hce1 : c' e ≠ γ₁ := by
          intro hc1; exact hγ₁ e.2 (by dsimp only [cfn]; rw [show (a, e.2) = e from Prod.ext h1.symm rfl, if_pos he, hc1])
        split_ifs with hr
        · have h12 : γ₁ = γ₂ := by
            by_contra hne12; exact hnot_reach_a hne12 (h1 ▸ hr.1)
          subst h12; simp [swapCol, hce1]
        · exact hce1
      ·
        have hce2 : c' e ≠ γ₂ := by
          intro hc2; exact hγ₂ e.1 (by dsimp only [cfn]; rw [show (e.1, b) = e from Prod.ext rfl h2.symm, if_pos he, hc2])
        split_ifs with hr
        · rcases hr.2 with hc1 | hc2
          · rw [hc1]; simp only [swapCol, ↓reduceIte]
            intro h21; exact hce2 (hc1.trans h21.symm)
          · exact (hce2 hc2).elim
        · intro hc1
          have hr1 : Reach (Sum.inl e.1) := (hreach_edge e he (Or.inl hc1)).mpr (h2 ▸ Relation.ReflTransGen.refl)
          exact hr ⟨hr1, Or.inl hc1⟩
    intro e₁ he₁ e₂ he₂ hne hshare
    rcases mem_insert.mp he₁ with rfl | he₁' <;> rcases mem_insert.mp he₂ with rfl | he₂'
    · exact (hne rfl).elim
    · simp only [c'', ↓reduceIte]
      exact (hcheck_ab e₂ he₂' (by rcases hshare with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])).symm
    · simp only [c'', ↓reduceIte]
      exact hcheck_ab e₁ he₁' hshare
    · have hne1 : e₁ ≠ (a, b) := fun h => hab (h ▸ he₁')
      have hne2 : e₂ ≠ (a, b) := fun h => hab (h ▸ he₂')
      simp only [c'', if_neg hne1, if_neg hne2]
      have hdiff := hc' e₁ he₁' e₂ he₂' hne hshare

      have hR_iff : (c' e₁ = γ₁ ∨ c' e₁ = γ₂) → (c' e₂ = γ₁ ∨ c' e₂ = γ₂) →
          (Reach (Sum.inl e₁.1) ↔ Reach (Sum.inl e₂.1)) := by
        intro hc1 hc2
        rcases hshare with h1 | h2
        · rw [h1]
        · rw [hreach_edge e₁ he₁' hc1, h2, ← hreach_edge e₂ he₂' hc2]
      by_cases hr1 : Reach (Sum.inl e₁.1) ∧ (c' e₁ = γ₁ ∨ c' e₁ = γ₂) <;>
        by_cases hr2 : Reach (Sum.inl e₂.1) ∧ (c' e₂ = γ₁ ∨ c' e₂ = γ₂)
      · rw [if_pos hr1, if_pos hr2]; exact fun h => hdiff (hswap_inj h)
      · rw [if_pos hr1, if_neg hr2]
        intro heq
        have hc2 : c' e₂ = γ₁ ∨ c' e₂ = γ₂ := heq ▸ hswap_ab (c' e₁) hr1.2
        exact hr2 ⟨(hR_iff hr1.2 hc2).mp hr1.1, hc2⟩
      · rw [if_neg hr1, if_pos hr2]
        intro heq
        have hc1 : c' e₁ = γ₁ ∨ c' e₁ = γ₂ := heq.symm ▸ hswap_ab (c' e₂) hr2.2
        exact hr1 ⟨(hR_iff hc1 hr2.2).mpr hr2.1, hc1⟩
      · rw [if_neg hr1, if_neg hr2]; exact hdiff

lemma gale_shapley_kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E F : Finset (α × β)} {D : ℕ} {c₀ : α × β → Fin D}
    (hFE : F ⊆ E)
    (hc₀ : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c₀ e₁ ≠ c₀ e₂) :
    ∃ K ⊆ F,
      (∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ F, e ∉ K → ∃ f ∈ K, (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f)) ∧
      (F.Nonempty → K.Nonempty) := by
  let Kof : Finset (α × β) → Finset (α × β) := fun R =>
    R.filter (fun f => ∀ g ∈ R, g.1 = f.1 → c₀ f ≤ c₀ g)
  let Valid : Finset (α × β) → Prop := fun R =>
    R ⊆ F ∧ ∀ e ∈ F, e ∉ R → ∃ f ∈ Kof R, f.2 = e.2 ∧ c₀ e < c₀ f
  let Cands := F.powerset.filter Valid
  have hFvalid : F ∈ Cands := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, Subset.rfl, fun _ _ h => (h ‹_›).elim⟩
  obtain ⟨R, hRC, hRmin⟩ := exists_min_image Cands Finset.card ⟨F, hFvalid⟩
  have hRvalid : Valid R := (mem_filter.mp hRC).2
  have hRF : R ⊆ F := hRvalid.1
  have hRE : R ⊆ E := hRF.trans hFE
  set K := Kof R
  have hKR : K ⊆ R := filter_subset _ R
  have hKF : K ⊆ F := hKR.trans hRF

  have hK_L : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 := by
    intro e₁ h₁ e₂ h₂ hne hL
    have h₁' := mem_filter.mp h₁
    have h₂' := mem_filter.mp h₂
    have hle1 : c₀ e₁ ≤ c₀ e₂ := h₁'.2 e₂ h₂'.1 hL.symm
    have hle2 : c₀ e₂ ≤ c₀ e₁ := h₂'.2 e₁ h₁'.1 hL
    exact hc₀ e₁ (hRE h₁'.1) e₂ (hRE h₂'.1) hne (Or.inl hL) (le_antisymm hle1 hle2)

  have hK_R : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.2 ≠ e₂.2 := by
    intro e₁ h₁ e₂ h₂ hne hR_eq
    have h1R : e₁ ∈ R := hKR h₁
    have h2R : e₂ ∈ R := hKR h₂
    have hne_c : c₀ e₁ ≠ c₀ e₂ := hc₀ e₁ (hRE h1R) e₂ (hRE h2R) hne (Or.inr hR_eq)

    have hkill : ∀ u v : α × β, u ∈ K → v ∈ K → u ≠ v → u.2 = v.2 → c₀ u < c₀ v → False := by
      intro u v huK hvK huv hRuv hlt
      have huR : u ∈ R := hKR huK
      set R' := R.erase u
      have hK_keep : ∀ f ∈ K, f ≠ u → f ∈ Kof R' := by
        intro f hfK hfne
        have hf' := mem_filter.mp hfK
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hfne, hf'.1⟩,
          fun g hg hg1 => hf'.2 g (mem_of_mem_erase hg) hg1⟩
      have hvK' : v ∈ Kof R' := hK_keep v hvK huv.symm
      have hR'valid : Valid R' := by
        refine ⟨(erase_subset u R).trans hRF, fun e heF heR' => ?_⟩
        by_cases heu : e = u
        · subst heu; exact ⟨v, hvK', hRuv.symm, hlt⟩
        · have heR : e ∉ R := fun h => heR' (mem_erase.mpr ⟨heu, h⟩)
          obtain ⟨f, hfK, hf2, hfc⟩ := hRvalid.2 e heF heR
          by_cases hfu : f = u
          · subst hfu; exact ⟨v, hvK', hRuv.symm.trans hf2, hfc.trans hlt⟩
          · exact ⟨f, hK_keep f hfK hfu, hf2, hfc⟩
      have hR'C : R' ∈ Cands := mem_filter.mpr ⟨mem_powerset.mpr hR'valid.1, hR'valid⟩
      have hle := hRmin R' hR'C
      have hcard_lt : R'.card < R.card := card_erase_lt_of_mem huR
      omega
    rcases lt_or_gt_of_ne hne_c with hlt | hgt
    · exact hkill e₁ e₂ h₁ h₂ hne hR_eq hlt
    · exact hkill e₂ e₁ h₂ h₁ hne.symm hR_eq.symm hgt
  refine ⟨K, hKF, fun e₁ h₁ e₂ h₂ hne => ⟨hK_L e₁ h₁ e₂ h₂ hne, hK_R e₁ h₁ e₂ h₂ hne⟩, ?_, ?_⟩
  ·
    intro e heF heK
    by_cases heR : e ∈ R
    ·
      set Ra := R.filter (fun g => g.1 = e.1)
      have hRa_ne : Ra.Nonempty := ⟨e, mem_filter.mpr ⟨heR, rfl⟩⟩
      obtain ⟨f, hfRa, hfmin⟩ := exists_min_image Ra (fun g => (c₀ g).val) hRa_ne
      rw [mem_filter] at hfRa
      have hfK : f ∈ K := mem_filter.mpr ⟨hfRa.1, fun g hg hg1 => by
        exact hfmin g (mem_filter.mpr ⟨hg, hg1.trans hfRa.2⟩)⟩
      have hfe : f ≠ e := fun h => heK (h ▸ hfK)
      have hle : c₀ f ≤ c₀ e := hfmin e (mem_filter.mpr ⟨heR, rfl⟩)
      have hne_c : c₀ f ≠ c₀ e := hc₀ f (hRE hfRa.1) e (hRE heR) hfe (Or.inl hfRa.2)
      exact ⟨f, hfK, Or.inl ⟨hfRa.2, lt_of_le_of_ne hle hne_c⟩⟩
    · obtain ⟨f, hfK, hf2, hfc⟩ := hRvalid.2 e heF heR
      exact ⟨f, hfK, Or.inr ⟨hf2, hfc⟩⟩
  ·
    intro ⟨e₀, he₀⟩
    by_cases heR : e₀ ∈ R
    · set Ra := R.filter (fun g => g.1 = e₀.1)
      obtain ⟨f, hfRa, hfmin⟩ := exists_min_image Ra (fun g => (c₀ g).val) ⟨e₀, mem_filter.mpr ⟨heR, rfl⟩⟩
      rw [mem_filter] at hfRa
      exact ⟨f, mem_filter.mpr ⟨hfRa.1, fun g hg hg1 => hfmin g (mem_filter.mpr ⟨hg, hg1.trans hfRa.2⟩)⟩⟩
    · obtain ⟨f, hfK, _, _⟩ := hRvalid.2 e₀ he₀ heR
      exact ⟨f, hfK⟩

theorem galvin_list_edge_coloring {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Fintype α] [Fintype β] [Inhabited γ]
    (E : Finset (α × β)) (D : ℕ) (hD : 0 < D)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D)
    (Lists : α × β → Finset γ)
    (hLists : ∀ e ∈ E, D ≤ (Lists e).card) :
    ∃ c : α × β → γ,
      (∀ e ∈ E, c e ∈ Lists e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
  obtain ⟨c₀, hc₀⟩ := konig_edge_coloring E D hD hL hR

  let outN : Finset (α × β) → α × β → Finset (α × β) := fun E' e =>
    E'.filter (fun f => (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f))
  have hmain : ∀ n : ℕ, ∀ E' ⊆ E, E'.card ≤ n →
      ∀ Ls : α × β → Finset γ, (∀ e ∈ E', (outN E' e).card + 1 ≤ (Ls e).card) →
      ∃ c : α × β → γ,
        (∀ e ∈ E', c e ∈ Ls e) ∧
        (∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
    intro n
    induction n with
    | zero =>
      intro E' _ hcard _ _
      have hemp : E' = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨fun _ => default, fun _ h => (hemp ▸ h |> notMem_empty _).elim,
        fun _ h => (hemp ▸ h |> notMem_empty _).elim⟩
    | succ n ih =>
      intro E' hE'E hcard Ls hLs
      by_cases hemp : E' = ∅
      · exact ⟨fun _ => default, fun _ h => (hemp ▸ h |> notMem_empty _).elim,
          fun _ h => (hemp ▸ h |> notMem_empty _).elim⟩
      · obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hemp
        have hpos : 0 < (Ls e₀).card := by have := hLs e₀ he₀; omega
        obtain ⟨col, hcol⟩ := card_pos.mp hpos
        set F := E'.filter (fun e => col ∈ Ls e)
        have hFne : F.Nonempty := ⟨e₀, mem_filter.mpr ⟨he₀, hcol⟩⟩
        obtain ⟨K, hKF, hKmatch, hKdom, hKne⟩ :=
          gale_shapley_kernel ((filter_subset (fun e => col ∈ Ls e) E').trans hE'E) hc₀
        have hKE' : K ⊆ E' := hKF.trans (filter_subset _ E')
        set E'' := E' \ K
        have hE''card : E''.card ≤ n := by
          have hs : E''.card = E'.card - K.card := by rw [card_sdiff, inter_eq_left.mpr hKE']
          have hKpos : 1 ≤ K.card := card_pos.mpr (hKne hFne)
          have hKle : K.card ≤ E'.card := card_le_card hKE'
          omega
        let Ls' : α × β → Finset γ := fun e => (Ls e).erase col
        have hLs' : ∀ e ∈ E'', (outN E'' e).card + 1 ≤ (Ls' e).card := by
          intro e he''
          rw [mem_sdiff] at he''
          have hbase := hLs e he''.1
          by_cases hcol_e : col ∈ Ls e
          · have heF : e ∈ F := mem_filter.mpr ⟨he''.1, hcol_e⟩
            obtain ⟨f, hfK, hfdom⟩ := hKdom e heF he''.2
            have hf_in : f ∈ outN E' e := mem_filter.mpr ⟨hKE' hfK, hfdom⟩
            have hsub_out : outN E'' e ⊆ (outN E' e).erase f := by
              intro g hg
              rw [mem_filter, mem_sdiff] at hg
              exact mem_erase.mpr ⟨fun h => hg.1.2 (h ▸ hfK), mem_filter.mpr ⟨hg.1.1, hg.2⟩⟩
            have hout_le : (outN E'' e).card ≤ (outN E' e).card - 1 :=
              (card_le_card hsub_out).trans_eq (card_erase_of_mem hf_in)
            have hout_pos : 1 ≤ (outN E' e).card := card_pos.mpr ⟨f, hf_in⟩
            have hLcard : (Ls' e).card = (Ls e).card - 1 := card_erase_of_mem hcol_e
            omega
          · have hsub_out : outN E'' e ⊆ outN E' e :=
              filter_subset_filter _ sdiff_subset
            have hout_le := card_le_card hsub_out
            have hLcard : (Ls' e).card = (Ls e).card := by dsimp only [Ls']; rw [erase_eq_of_notMem hcol_e]
            omega
        obtain ⟨c', hc'mem, hc'prop⟩ := ih E'' (sdiff_subset.trans hE'E) hE''card Ls' hLs'
        refine ⟨fun e => if e ∈ K then col else c' e, ?_, ?_⟩
        · intro e he'
          dsimp only
          by_cases heK : e ∈ K
          · rw [if_pos heK]; exact (mem_filter.mp (hKF heK)).2
          · rw [if_neg heK]
            exact mem_of_mem_erase (hc'mem e (mem_sdiff.mpr ⟨he', heK⟩))
        · intro e₁ he₁ e₂ he₂ hne hshare
          dsimp only
          by_cases h1K : e₁ ∈ K <;> by_cases h2K : e₂ ∈ K
          · exfalso
            have hm := hKmatch e₁ h1K e₂ h2K hne
            rcases hshare with h | h <;> [exact hm.1 h; exact hm.2 h]
          · simp only [h1K, h2K, ↓reduceIte]
            intro heq
            have hmem : c' e₂ ∈ (Ls e₂).erase col := hc'mem e₂ (mem_sdiff.mpr ⟨he₂, h2K⟩)
            exact (notMem_erase col (Ls e₂)) (heq ▸ hmem)
          · simp only [h1K, h2K, ↓reduceIte]
            intro heq
            have hmem : c' e₁ ∈ (Ls e₁).erase col := hc'mem e₁ (mem_sdiff.mpr ⟨he₁, h1K⟩)
            exact (notMem_erase col (Ls e₁)) (heq.symm ▸ hmem)
          · simp only [h1K, h2K, ↓reduceIte]
            exact hc'prop e₁ (mem_sdiff.mpr ⟨he₁, h1K⟩) e₂ (mem_sdiff.mpr ⟨he₂, h2K⟩) hne hshare

  apply hmain E.card E Subset.rfl le_rfl Lists
  intro e he
  set outL := E.filter (fun f => f.1 = e.1 ∧ c₀ f < c₀ e)
  set outR := E.filter (fun f => f.2 = e.2 ∧ c₀ e < c₀ f)
  have hout_sub : outN E e ⊆ outL ∪ outR := by
    intro f hf; rw [mem_filter] at hf
    rcases hf.2 with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hf.1, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hf.1, h2⟩)
  have hinjL : Set.InjOn c₀ (outL : Set (α × β)) := by
    intro f₁ h₁ f₂ h₂ heq; by_contra hne
    have h₁' := mem_filter.mp (mem_coe.mp h₁)
    have h₂' := mem_filter.mp (mem_coe.mp h₂)
    exact hc₀ f₁ h₁'.1 f₂ h₂'.1 hne (Or.inl (h₁'.2.1.trans h₂'.2.1.symm)) heq
  have hinjR : Set.InjOn c₀ (outR : Set (α × β)) := by
    intro f₁ h₁ f₂ h₂ heq; by_contra hne
    have h₁' := mem_filter.mp (mem_coe.mp h₁)
    have h₂' := mem_filter.mp (mem_coe.mp h₂)
    exact hc₀ f₁ h₁'.1 f₂ h₂'.1 hne (Or.inr (h₁'.2.1.trans h₂'.2.1.symm)) heq
  have hL_lt : outL.card ≤ (c₀ e).val := by
    have himg : outL.image (fun f => (c₀ f).val) ⊆ range (c₀ e).val := by
      intro k hk; rw [mem_image] at hk; obtain ⟨f, hf, rfl⟩ := hk
      exact mem_range.mpr (mem_filter.mp hf).2.2
    have hinj' : Set.InjOn (fun f => (c₀ f).val) (outL : Set (α × β)) := fun f₁ h₁ f₂ h₂ heq =>
      hinjL h₁ h₂ (Fin.ext heq)
    exact (card_image_of_injOn hinj').symm.trans_le ((card_le_card himg).trans_eq (card_range _))
  have hR_lt : outR.card ≤ D - 1 - (c₀ e).val := by
    have himg : outR.image (fun f => (c₀ f).val - ((c₀ e).val + 1)) ⊆ range (D - 1 - (c₀ e).val) := by
      intro k hk; rw [mem_image] at hk; obtain ⟨f, hf, rfl⟩ := hk
      have hlt1 : (c₀ e).val < (c₀ f).val := (mem_filter.mp hf).2.2
      have hlt2 : (c₀ f).val < D := (c₀ f).isLt
      exact mem_range.mpr (by omega)
    have hinj' : Set.InjOn (fun f => (c₀ f).val - ((c₀ e).val + 1)) (outR : Set (α × β)) := by
      intro f₁ h₁ f₂ h₂ heq
      dsimp only at heq
      have hlt1 : (c₀ e).val < (c₀ f₁).val := (mem_filter.mp (mem_coe.mp h₁)).2.2
      have hlt2 : (c₀ e).val < (c₀ f₂).val := (mem_filter.mp (mem_coe.mp h₂)).2.2
      exact hinjR h₁ h₂ (Fin.ext (by omega))
    exact (card_image_of_injOn hinj').symm.trans_le ((card_le_card himg).trans_eq (card_range _))
  have hle_out : (outN E e).card ≤ D - 1 := by
    have h1 := (card_le_card hout_sub).trans (card_union_le outL outR)
    have h2 : (c₀ e).val < D := (c₀ e).isLt
    omega
  have hList_e := hLists e he
  omega

private lemma card_insert_le3 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  have h1 := card_insert_le a {b, c}; have h2 := card_insert_le b {c}; rw [card_singleton] at h2; omega

private lemma card_insert_le4 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := card_insert_le a {b, c, d}; have h2 := card_insert_le3 b c d; omega

private lemma card_insert_le5 {α : Type*} [DecidableEq α] (a b c d e : α) :
    ({a, b, c, d, e} : Finset α).card ≤ 5 := by
  have h1 := card_insert_le a {b, c, d, e}; have h2 := card_insert_le4 b c d e; omega

private lemma pairwise_ne_of_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : a ∉ ({b, c, d} : Finset α) := fun hm => by
    have := card_insert_le3 b c d; rw [insert_eq_of_mem hm] at h; omega
  have h3 : ({b, c, d} : Finset α).card = 3 := by rw [card_insert_of_notMem h1] at h; omega
  have h2 : b ∉ ({c, d} : Finset α) := fun hm => by
    have := card_insert_le c ({d} : Finset α); rw [card_singleton] at this
    rw [insert_eq_of_mem hm] at h3; omega
  have h2c : ({c, d} : Finset α).card = 2 := by rw [card_insert_of_notMem h2] at h3; omega
  have hcd : c ≠ d := fun he => by subst he; rw [insert_eq_of_mem (mem_singleton_self c), card_singleton] at h2c; omega
  simp only [mem_insert, mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, hcd⟩

private lemma colorable_five_of_three_pairs {T : Space} (hT8 : T.card = 8)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Block}
    (ha₁ : a₁ ∈ T) (hb₁ : b₁ ∈ T) (ha₂ : a₂ ∈ T) (hb₂ : b₂ ∈ T) (ha₃ : a₃ ∈ T) (hb₃ : b₃ ∈ T)
    (h6 : ({a₁, b₁, a₂, b₂, a₃, b₃} : Space).card = 6)
    (hd₁ : Disjoint a₁ b₁) (hd₂ : Disjoint a₂ b₂) (hd₃ : Disjoint a₃ b₃) :
    Colorable T 5 := by
  set S6 : Space := {a₁, b₁, a₂, b₂, a₃, b₃}
  have hS6sub : S6 ⊆ T := by
    intro x hx; simp only [S6, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hrem_card : (T \ S6).card = 2 := by rw [card_sdiff, inter_eq_left.mpr hS6sub, hT8, h6]
  obtain ⟨r₁, r₂, hrne, hrem_eq⟩ := card_eq_two.mp hrem_card
  let col : Block → Fin 5 := fun x =>
    if x ∈ ({a₁, b₁} : Space) then 0
    else if x ∈ ({a₂, b₂} : Space) then 1
    else if x ∈ ({a₃, b₃} : Space) then 2
    else if x = r₁ then 3 else 4
  refine ⟨col, ?_⟩
  intro x hx y hy hxy hint heq
  dsimp only [col] at heq
  have hpair_bad : ∀ u v : Block, Disjoint u v → x ∈ ({u, v} : Space) → y ∈ ({u, v} : Space) → False := by
    intro u v hduv hxu hyu
    rw [mem_insert, mem_singleton] at hxu hyu
    rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
    · exact hxy rfl
    · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hduv) hint
    · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hduv.symm) hint
    · exact hxy rfl
  by_cases hx1 : x ∈ ({a₁, b₁} : Space) <;> by_cases hy1 : y ∈ ({a₁, b₁} : Space)
  · exact hpair_bad a₁ b₁ hd₁ hx1 hy1
  · simp only [hx1, hy1, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [hx1, hy1, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [hx1, hy1, ↓reduceIte] at heq
    by_cases hx2 : x ∈ ({a₂, b₂} : Space) <;> by_cases hy2 : y ∈ ({a₂, b₂} : Space)
    · exact hpair_bad a₂ b₂ hd₂ hx2 hy2
    · simp only [hx2, hy2, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [hx2, hy2, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [hx2, hy2, ↓reduceIte] at heq
      by_cases hx3 : x ∈ ({a₃, b₃} : Space) <;> by_cases hy3 : y ∈ ({a₃, b₃} : Space)
      · exact hpair_bad a₃ b₃ hd₃ hx3 hy3
      · simp only [hx3, hy3, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · simp only [hx3, hy3, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · simp only [hx3, hy3, ↓reduceIte] at heq
        have hxS : x ∉ S6 := fun h => by
          simp only [S6, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        have hyS : y ∉ S6 := fun h => by
          simp only [S6, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        have hxR : x = r₁ ∨ x = r₂ := by
          have : x ∈ ({r₁, r₂} : Space) := hrem_eq ▸ mem_sdiff.mpr ⟨hx, hxS⟩
          exact mem_insert.mp this |>.imp id mem_singleton.mp
        have hyR : y = r₁ ∨ y = r₂ := by
          have : y ∈ ({r₁, r₂} : Space) := hrem_eq ▸ mem_sdiff.mpr ⟨hy, hyS⟩
          exact mem_insert.mp this |>.imp id mem_singleton.mp
        rcases hxR with rfl | rfl <;> rcases hyR with rfl | rfl
        · exact hxy rfl
        · simp only [↓reduceIte, if_neg hrne.symm] at heq; exact absurd heq (by decide)
        · simp only [↓reduceIte, if_neg hrne.symm] at heq; exact absurd heq (by decide)
        · exact hxy rfl

private lemma colorable_five_of_triple_and_pair {T : Space} (hT8 : T.card = 8)
    {x₁ x₂ x₃ y₁ y₂ : Block}
    (hx₁ : x₁ ∈ T) (hx₂ : x₂ ∈ T) (hx₃ : x₃ ∈ T) (hy₁ : y₁ ∈ T) (hy₂ : y₂ ∈ T)
    (hdisjX : Disjoint x₁ x₂ ∧ Disjoint x₁ x₃ ∧ Disjoint x₂ x₃)
    (hdisjY : Disjoint y₁ y₂)
    (h5 : ({x₁, x₂, x₃, y₁, y₂} : Space).card = 5) :
    Colorable T 5 := by
  set S5 : Space := {x₁, x₂, x₃, y₁, y₂}
  have hS5sub : S5 ⊆ T := by
    intro z hz; simp only [S5, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hrem_card : (T \ S5).card = 3 := by rw [card_sdiff, inter_eq_left.mpr hS5sub, hT8, h5]
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hrem_eq⟩ := card_eq_three.mp hrem_card
  let col : Block → Fin 5 := fun z =>
    if z ∈ ({x₁, x₂, x₃} : Space) then 0
    else if z ∈ ({y₁, y₂} : Space) then 1
    else if z = r₁ then 2
    else if z = r₂ then 3 else 4
  refine ⟨col, ?_⟩
  intro a ha b hb hab hint heq
  dsimp only [col] at heq
  by_cases haX : a ∈ ({x₁, x₂, x₃} : Space) <;> by_cases hbX : b ∈ ({x₁, x₂, x₃} : Space)
  · simp only [mem_insert, mem_singleton] at haX hbX
    have hbad : ∀ u v : Block, Disjoint u v → (u ∩ v).Nonempty → False := fun u v hd h =>
      not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) h
    rcases haX with rfl | rfl | rfl <;> rcases hbX with rfl | rfl | rfl
    · exact hab rfl
    · exact hbad _ _ hdisjX.1 hint
    · exact hbad _ _ hdisjX.2.1 hint
    · exact hbad _ _ hdisjX.1.symm hint
    · exact hab rfl
    · exact hbad _ _ hdisjX.2.2 hint
    · exact hbad _ _ hdisjX.2.1.symm hint
    · exact hbad _ _ hdisjX.2.2.symm hint
    · exact hab rfl
  · simp only [haX, hbX, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [haX, hbX, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [haX, hbX, ↓reduceIte] at heq
    by_cases haY : a ∈ ({y₁, y₂} : Space) <;> by_cases hbY : b ∈ ({y₁, y₂} : Space)
    · simp only [mem_insert, mem_singleton] at haY hbY
      rcases haY with rfl | rfl <;> rcases hbY with rfl | rfl
      · exact hab rfl
      · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdisjY) hint
      · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdisjY.symm) hint
      · exact hab rfl
    · simp only [haY, hbY, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [haY, hbY, ↓reduceIte] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [haY, hbY, ↓reduceIte] at heq
      have haS : a ∉ S5 := fun h => by
        simp only [S5, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp_all
      have hbS : b ∉ S5 := fun h => by
        simp only [S5, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp_all
      have haR : a = r₁ ∨ a = r₂ ∨ a = r₃ := by
        have : a ∈ ({r₁, r₂, r₃} : Space) := hrem_eq ▸ mem_sdiff.mpr ⟨ha, haS⟩
        simp only [mem_insert, mem_singleton] at this; exact this
      have hbR : b = r₁ ∨ b = r₂ ∨ b = r₃ := by
        have : b ∈ ({r₁, r₂, r₃} : Space) := hrem_eq ▸ mem_sdiff.mpr ⟨hb, hbS⟩
        simp only [mem_insert, mem_singleton] at this; exact this
      rcases haR with rfl | rfl | rfl <;> rcases hbR with rfl | rfl | rfl
      · exact hab rfl
      · simp only [↓reduceIte, if_neg h12.symm] at heq; exact absurd heq (by decide)
      · simp only [↓reduceIte, if_neg h13.symm, if_neg h23.symm] at heq; exact absurd heq (by decide)
      · simp only [↓reduceIte, if_neg h12.symm] at heq; exact absurd heq (by decide)
      · exact hab rfl
      · simp only [↓reduceIte, if_neg h12.symm, if_neg h13.symm, if_neg h23.symm] at heq; exact absurd heq (by decide)
      · simp only [↓reduceIte, if_neg h13.symm, if_neg h23.symm] at heq; exact absurd heq (by decide)
      · simp only [↓reduceIte, if_neg h12.symm, if_neg h13.symm, if_neg h23.symm] at heq; exact absurd heq (by decide)
      · exact hab rfl

lemma colorable_T_out {U : Block} {T : Space}
    (hU9 : U.card = 9) (hT8 : T.card = 8)
    (hsubU : ∀ a ∈ T, a ⊆ U) (h3 : ∀ a ∈ T, a.card = 3)
    (hinter : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (hdeg : ∀ u ∈ U, 2 ≤ deg T u ∧ deg T u ≤ 4) :
    Colorable T 5 := by

  by_cases hmax4 : ∃ v₀ ∈ U, deg T v₀ = 4
  · obtain ⟨v₀, hv₀U, hv₀deg⟩ := hmax4
    set As := inc T v₀
    set Bs := T \ As
    have hAs_sub : As ⊆ T := filter_subset _ T
    have hAs4 : As.card = 4 := hv₀deg
    have hBs4 : Bs.card = 4 := by rw [card_sdiff, inter_eq_left.mpr hAs_sub, hT8, hAs4]

    have hpart_U : As.biUnion (fun a => a.erase v₀) = U.erase v₀ := by
      apply eq_of_subset_of_card_le
      · intro x hx; rw [mem_biUnion] at hx; obtain ⟨a, ha, hxa⟩ := hx
        exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, hsubU a (hAs_sub ha) (mem_of_mem_erase hxa)⟩
      · rw [card_biUnion (pairwiseDisjoint_inc_erase hinter v₀)]
        have hpt : ∀ a ∈ As, (a.erase v₀).card = 2 := fun a ha => by
          rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (hAs_sub ha)]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hAs4, card_erase_of_mem hv₀U, hU9]

    have huniq_miss : ∀ b ∈ Bs, (As.filter (fun a => Disjoint a b)).card = 1 := by
      intro b hb
      have hbT : b ∈ T := (mem_sdiff.mp hb).1
      have hv₀b : v₀ ∉ b := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbT, h⟩)
      have hb_sub : b ⊆ As.biUnion (fun a => a.erase v₀) := by
        rw [hpart_U]; intro x hx; exact mem_erase.mpr ⟨fun h => hv₀b (h ▸ hx), hsubU b hbT hx⟩
      have hsum_int : ∑ a ∈ As, (a ∩ b).card = 3 := by
        have heq : b = As.biUnion (fun a => (a.erase v₀) ∩ b) := by
          ext x; simp only [mem_biUnion, mem_inter]
          constructor
          · intro hx
            have := mem_biUnion.mp (hb_sub hx)
            obtain ⟨a, ha, hxa⟩ := this; exact ⟨a, ha, hxa, hx⟩
          · rintro ⟨_, _, _, hx⟩; exact hx
        have hdisj : Set.PairwiseDisjoint (As : Set Block) (fun a => (a.erase v₀) ∩ b) := by
          intro a₁ h₁ a₂ h₂ hne
          have hd := pairwiseDisjoint_inc_erase hinter v₀ h₁ h₂ hne
          exact hd.mono inter_subset_left inter_subset_left
        have h3' := h3 b hbT
        conv_lhs at h3' => rw [heq]
        rw [card_biUnion hdisj] at h3'
        have hpt : ∀ a ∈ As, ((a.erase v₀) ∩ b).card = (a ∩ b).card := fun a _ => by
          congr 1; ext x; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hv₀b (h ▸ h2), h1⟩, h2⟩⟩
        rw [sum_congr rfl hpt] at h3'; exact h3'
      have hle1 : ∀ a ∈ As, (a ∩ b).card ≤ 1 := fun a ha =>
        hinter a (hAs_sub ha) b hbT (fun h => (mem_sdiff.mp hb).2 (h ▸ ha))
      have hcnt : ∑ a ∈ As, (a ∩ b).card = (As.filter (fun a => ¬ Disjoint a b)).card := by
        have hpt : ∀ a ∈ As, (a ∩ b).card = if ¬ Disjoint a b then 1 else 0 := fun a ha => by
          have h1 := hle1 a ha
          by_cases hd : Disjoint a b
          · rw [if_neg (not_not.mpr hd), disjoint_iff_inter_eq_empty.mp hd, card_empty]
          · rw [if_pos hd]
            have hne : (a ∩ b).Nonempty := nonempty_iff_ne_empty.mpr
              (fun he => hd (disjoint_iff_inter_eq_empty.mpr he))
            have := card_pos.mpr hne; omega
        rw [sum_congr rfl hpt, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      have hsplit := card_filter_add_card_filter_not (s := As) (p := fun a => Disjoint a b)
      omega
    let miss : Block → Block := fun b =>
      if h : b ∈ Bs then Classical.choose (card_eq_one.mp (huniq_miss b h)) else ∅
    have hmiss_spec : ∀ b ∈ Bs, As.filter (fun a => Disjoint a b) = {miss b} := fun b hb => by
      dsimp only [miss]; rw [dif_pos hb]; exact Classical.choose_spec (card_eq_one.mp (huniq_miss b hb))
    have hmiss_in : ∀ b ∈ Bs, miss b ∈ As ∧ Disjoint (miss b) b := fun b hb => by
      have : miss b ∈ As.filter (fun a => Disjoint a b) := hmiss_spec b hb ▸ mem_singleton_self _
      exact mem_filter.mp this
    have hmiss_iff : ∀ b ∈ Bs, ∀ a ∈ As, Disjoint a b ↔ a = miss b := fun b hb a ha => by
      constructor
      · intro hd
        have : a ∈ ({miss b} : Space) := hmiss_spec b hb ▸ mem_filter.mpr ⟨ha, hd⟩
        exact mem_singleton.mp this
      · rintro rfl; exact (hmiss_in b hb).2

    have hhit_ge2 : ∀ a ∈ As, 2 ≤ (Bs.filter (fun b => ¬ Disjoint a b)).card := by
      intro a ha
      have haT := hAs_sub ha
      have ha2 : (a.erase v₀).card = 2 := by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a haT]
      obtain ⟨x₁, x₂, hxne, hax_eq⟩ := card_eq_two.mp ha2
      have hx₁a : x₁ ∈ a := mem_of_mem_erase (hax_eq.symm ▸ mem_insert_self x₁ {x₂})
      have hx₂a : x₂ ∈ a := mem_of_mem_erase (hax_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x₂))
      have hpick : ∀ x ∈ a.erase v₀, ∃ b ∈ Bs, x ∈ b := by
        intro x hx
        have hxU : x ∈ U := hsubU a haT (mem_of_mem_erase hx)
        have hd2 : 2 ≤ (inc T x).card := (hdeg x hxU).1
        obtain ⟨b, hb_inc, hba⟩ := exists_mem_ne (by omega : 1 < (inc T x).card) a
        rw [inc, mem_filter] at hb_inc
        refine ⟨b, mem_sdiff.mpr ⟨hb_inc.1, fun hbAs => ?_⟩, hb_inc.2⟩
        exact hba (pair_eq_block_of_card_le_one hinter (mem_erase.mp hx).1 hb_inc.1 haT
          hb_inc.2 (mem_filter.mp hbAs).2 (mem_of_mem_erase hx) (mem_filter.mp ha).2)
      obtain ⟨b₁, hb₁, hx₁b₁⟩ := hpick x₁ (hax_eq.symm ▸ mem_insert_self x₁ {x₂})
      obtain ⟨b₂, hb₂, hx₂b₂⟩ := hpick x₂ (hax_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x₂))
      have hbne : b₁ ≠ b₂ := by
        intro heq; subst heq
        exact (mem_sdiff.mp hb₁).2 ((pair_eq_block_of_card_le_one hinter hxne (mem_sdiff.mp hb₁).1 haT
          hx₁b₁ hx₂b₂ hx₁a hx₂a) ▸ ha)
      have hsub2 : ({b₁, b₂} : Space) ⊆ Bs.filter (fun b => ¬ Disjoint a b) := by
        intro b hb; rw [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hb₁, fun hd => not_nonempty_iff_eq_empty.mpr
            (disjoint_iff_inter_eq_empty.mp hd) ⟨x₁, mem_inter.mpr ⟨hx₁a, hx₁b₁⟩⟩⟩
        · exact mem_filter.mpr ⟨hb₂, fun hd => not_nonempty_iff_eq_empty.mpr
            (disjoint_iff_inter_eq_empty.mp hd) ⟨x₂, mem_inter.mpr ⟨hx₂a, hx₂b₂⟩⟩⟩
      exact (card_pair hbne).symm.trans_le (card_le_card hsub2)
    set Im := Bs.image miss
    have hIm_ge2 : 2 ≤ Im.card := by
      by_contra hlt
      have hIm_le1 : Im.card ≤ 1 := by omega
      have hBs_ne : Bs.Nonempty := card_pos.mp (by omega)
      obtain ⟨b0, hb0⟩ := hBs_ne
      have hIm_eq : Im = {miss b0} := by
        have hpos : 0 < Im.card := card_pos.mpr ⟨miss b0, mem_image_of_mem miss hb0⟩
        obtain ⟨a0, ha0⟩ := card_eq_one.mp (by omega : Im.card = 1)
        have hmem : miss b0 ∈ ({a0} : Space) := ha0 ▸ mem_image_of_mem miss hb0
        rw [mem_singleton] at hmem; rw [ha0, hmem]
      have h2 := hhit_ge2 (miss b0) (hmiss_in b0 hb0).1
      have hemp : Bs.filter (fun b => ¬ Disjoint (miss b0) b) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro b hb
        rw [mem_filter] at hb
        have hm : miss b ∈ ({miss b0} : Space) := hIm_eq ▸ mem_image_of_mem miss hb.1
        rw [mem_singleton] at hm
        exact hb.2 (hm ▸ (hmiss_in b hb.1).2)
      rw [hemp, card_empty] at h2; omega
    by_cases hIm3 : 3 ≤ Im.card
    ·
      obtain ⟨S3, hS3Im, hS3card⟩ := exists_subset_card_eq hIm3
      obtain ⟨a₁, a₂, a₃, h12, h13, h23, hS3eq⟩ := card_eq_three.mp hS3card
      have ha_im : a₁ ∈ Im ∧ a₂ ∈ Im ∧ a₃ ∈ Im :=
        ⟨hS3Im (hS3eq.symm ▸ by simp), hS3Im (hS3eq.symm ▸ by simp), hS3Im (hS3eq.symm ▸ by simp)⟩
      obtain ⟨b₁, hb₁, hmb₁⟩ := mem_image.mp ha_im.1
      obtain ⟨b₂, hb₂, hmb₂⟩ := mem_image.mp ha_im.2.1
      obtain ⟨b₃, hb₃, hmb₃⟩ := mem_image.mp ha_im.2.2
      have ha_in : a₁ ∈ As ∧ a₂ ∈ As ∧ a₃ ∈ As :=
        ⟨hmb₁ ▸ (hmiss_in b₁ hb₁).1, hmb₂ ▸ (hmiss_in b₂ hb₂).1, hmb₃ ▸ (hmiss_in b₃ hb₃).1⟩
      have hdisj : Disjoint a₁ b₁ ∧ Disjoint a₂ b₂ ∧ Disjoint a₃ b₃ :=
        ⟨hmb₁ ▸ (hmiss_in b₁ hb₁).2, hmb₂ ▸ (hmiss_in b₂ hb₂).2, hmb₃ ▸ (hmiss_in b₃ hb₃).2⟩
      have hb_ne : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ :=
        ⟨fun h => h12 (hmb₁.symm.trans ((congrArg miss h).trans hmb₂)),
         fun h => h13 (hmb₁.symm.trans ((congrArg miss h).trans hmb₃)),
         fun h => h23 (hmb₂.symm.trans ((congrArg miss h).trans hmb₃))⟩
      have hAB_ne : ∀ a ∈ As, ∀ b ∈ Bs, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
      have hcard6 : ({a₁, b₁, a₂, b₂, a₃, b₃} : Space).card = 6 := by
        have hne_ab := hAB_ne
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        all_goals simp only [mem_insert, mem_singleton, not_or]
        · exact hne_ab a₃ ha_in.2.2 b₃ hb₃
        · exact ⟨(hne_ab a₃ ha_in.2.2 b₂ hb₂).symm, hb_ne.2.2⟩
        · exact ⟨hne_ab a₂ ha_in.2.1 b₂ hb₂, h23, hne_ab a₂ ha_in.2.1 b₃ hb₃⟩
        · exact ⟨(hne_ab a₂ ha_in.2.1 b₁ hb₁).symm, hb_ne.1, (hne_ab a₃ ha_in.2.2 b₁ hb₁).symm, hb_ne.2.1⟩
        · exact ⟨hne_ab a₁ ha_in.1 b₁ hb₁, h12, hne_ab a₁ ha_in.1 b₂ hb₂, h13, hne_ab a₁ ha_in.1 b₃ hb₃⟩
      exact colorable_five_of_three_pairs hT8 (hAs_sub ha_in.1) (mem_sdiff.mp hb₁).1
        (hAs_sub ha_in.2.1) (mem_sdiff.mp hb₂).1 (hAs_sub ha_in.2.2) (mem_sdiff.mp hb₃).1
        hcard6 hdisj.1 hdisj.2.1 hdisj.2.2
    ·
      have hIm2 : Im.card = 2 := by omega
      obtain ⟨a₁, a₂, ha12, hIm_eq⟩ := card_eq_two.mp hIm2
      have ha₁As : a₁ ∈ As := by
        obtain ⟨b, hb, hm⟩ := mem_image.mp (hIm_eq.symm ▸ mem_insert_self a₁ {a₂})
        exact hm ▸ (hmiss_in b hb).1
      have ha₂As : a₂ ∈ As := by
        obtain ⟨b, hb, hm⟩ := mem_image.mp (hIm_eq.symm ▸ mem_insert_of_mem (mem_singleton_self a₂))
        exact hm ▸ (hmiss_in b hb).1
      set F₁ := Bs.filter (fun b => miss b = a₁)
      set F₂ := Bs.filter (fun b => miss b = a₂)
      have hF_split : F₁ ∪ F₂ = Bs ∧ Disjoint F₁ F₂ := by
        refine ⟨?_, ?_⟩
        · ext b; simp only [F₁, F₂, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hb
            have : miss b ∈ ({a₁, a₂} : Space) := hIm_eq ▸ mem_image_of_mem miss hb
            rw [mem_insert, mem_singleton] at this
            rcases this with h | h <;> [exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩]
        · rw [disjoint_left]; intro b h1 h2; exact ha12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

      have hF₂_eq : F₂ = Bs.filter (fun b => ¬ Disjoint a₁ b) := by
        ext b; simp only [F₂, mem_filter]
        constructor
        · rintro ⟨hb, hm⟩; exact ⟨hb, fun hd => ha12 ((hmiss_iff b hb a₁ ha₁As).mp hd |>.trans hm)⟩
        · rintro ⟨hb, hnd⟩
          have : miss b ∈ ({a₁, a₂} : Space) := hIm_eq ▸ mem_image_of_mem miss hb
          rw [mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact (hnd ((hmiss_iff b hb a₁ ha₁As).mpr h.symm)).elim
          · exact ⟨hb, h⟩
      have hF₁_eq : F₁ = Bs.filter (fun b => ¬ Disjoint a₂ b) := by
        ext b; simp only [F₁, mem_filter]
        constructor
        · rintro ⟨hb, hm⟩; exact ⟨hb, fun hd => ha12.symm ((hmiss_iff b hb a₂ ha₂As).mp hd |>.trans hm)⟩
        · rintro ⟨hb, hnd⟩
          have : miss b ∈ ({a₁, a₂} : Space) := hIm_eq ▸ mem_image_of_mem miss hb
          rw [mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact ⟨hb, h⟩
          · exact (hnd ((hmiss_iff b hb a₂ ha₂As).mpr h.symm)).elim
      have hF₁_ge2 : 2 ≤ F₁.card := hF₁_eq ▸ hhit_ge2 a₂ ha₂As
      have hF₂_ge2 : 2 ≤ F₂.card := hF₂_eq ▸ hhit_ge2 a₁ ha₁As
      have hFsum : F₁.card + F₂.card = 4 := by rw [← card_union_of_disjoint hF_split.2, hF_split.1, hBs4]
      obtain ⟨b₁, b₂, hb12, hF₁eq⟩ := card_eq_two.mp (by omega : F₁.card = 2)
      obtain ⟨b₃, b₄, hb34, hF₂eq⟩ := card_eq_two.mp (by omega : F₂.card = 2)
      have hb₁F : b₁ ∈ F₁ := hF₁eq.symm ▸ mem_insert_self _ _
      have hb₂F : b₂ ∈ F₁ := hF₁eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have hb₃F : b₃ ∈ F₂ := hF₂eq.symm ▸ mem_insert_self _ _
      have hb₄F : b₄ ∈ F₂ := hF₂eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have hb_Bs : b₁ ∈ Bs ∧ b₂ ∈ Bs ∧ b₃ ∈ Bs ∧ b₄ ∈ Bs :=
        ⟨(mem_filter.mp hb₁F).1, (mem_filter.mp hb₂F).1, (mem_filter.mp hb₃F).1, (mem_filter.mp hb₄F).1⟩
      have hd_a1 : Disjoint a₁ b₁ ∧ Disjoint a₁ b₂ :=
        ⟨(hmiss_iff b₁ hb_Bs.1 a₁ ha₁As).mpr (mem_filter.mp hb₁F).2.symm,
         (hmiss_iff b₂ hb_Bs.2.1 a₁ ha₁As).mpr (mem_filter.mp hb₂F).2.symm⟩
      have hd_a2 : Disjoint a₂ b₃ ∧ Disjoint a₂ b₄ :=
        ⟨(hmiss_iff b₃ hb_Bs.2.2.1 a₂ ha₂As).mpr (mem_filter.mp hb₃F).2.symm,
         (hmiss_iff b₄ hb_Bs.2.2.2 a₂ ha₂As).mpr (mem_filter.mp hb₄F).2.symm⟩
      have hF12_ne : ∀ x ∈ F₁, ∀ y ∈ F₂, x ≠ y := fun x hx y hy h =>
        disjoint_left.mp hF_split.2 hx (h ▸ hy)
      have hAB_ne : ∀ a ∈ As, ∀ b ∈ Bs, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)

      by_cases hcross : Disjoint b₁ b₃ ∨ Disjoint b₁ b₄ ∨ Disjoint b₂ b₃ ∨ Disjoint b₂ b₄
      · have hmk : ∀ (x₁ x₂ y₁ y₂ : Block),
            x₁ ∈ F₁ → x₂ ∈ F₁ → x₁ ≠ x₂ → y₁ ∈ F₂ → y₂ ∈ F₂ → y₁ ≠ y₂ →
            Disjoint x₁ y₁ → Colorable T 5 := by
          intro x₁ x₂ y₁ y₂ hx₁ hx₂ hxne hy₁ hy₂ hyne hdxy
          have hx₁B := (mem_filter.mp hx₁).1
          have hx₂B := (mem_filter.mp hx₂).1
          have hy₁B := (mem_filter.mp hy₁).1
          have hy₂B := (mem_filter.mp hy₂).1
          have hd1 : Disjoint a₁ x₂ := (hmiss_iff x₂ hx₂B a₁ ha₁As).mpr (mem_filter.mp hx₂).2.symm
          have hd2 : Disjoint a₂ y₂ := (hmiss_iff y₂ hy₂B a₂ ha₂As).mpr (mem_filter.mp hy₂).2.symm
          have hcard6 : ({x₁, y₁, a₁, x₂, a₂, y₂} : Space).card = 6 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
              card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            all_goals simp only [mem_insert, mem_singleton, not_or]
            · exact hAB_ne a₂ ha₂As y₂ hy₂B
            · exact ⟨(hAB_ne a₂ ha₂As x₂ hx₂B).symm, hF12_ne x₂ hx₂ y₂ hy₂⟩
            · exact ⟨hAB_ne a₁ ha₁As x₂ hx₂B, ha12, hAB_ne a₁ ha₁As y₂ hy₂B⟩
            · exact ⟨(hAB_ne a₁ ha₁As y₁ hy₁B).symm, (hF12_ne x₂ hx₂ y₁ hy₁).symm,
                (hAB_ne a₂ ha₂As y₁ hy₁B).symm, hyne⟩
            · exact ⟨hF12_ne x₁ hx₁ y₁ hy₁, (hAB_ne a₁ ha₁As x₁ hx₁B).symm, hxne,
                (hAB_ne a₂ ha₂As x₁ hx₁B).symm, hF12_ne x₁ hx₁ y₂ hy₂⟩
          exact colorable_five_of_three_pairs hT8 (mem_sdiff.mp hx₁B).1 (mem_sdiff.mp hy₁B).1
            (hAs_sub ha₁As) (mem_sdiff.mp hx₂B).1 (hAs_sub ha₂As) (mem_sdiff.mp hy₂B).1
            hcard6 hdxy hd1 hd2
        rcases hcross with h | h | h | h
        · exact hmk b₁ b₂ b₃ b₄ hb₁F hb₂F hb12 hb₃F hb₄F hb34 h
        · exact hmk b₁ b₂ b₄ b₃ hb₁F hb₂F hb12 hb₄F hb₃F hb34.symm h
        · exact hmk b₂ b₁ b₃ b₄ hb₂F hb₁F hb12.symm hb₃F hb₄F hb34 h
        · exact hmk b₂ b₁ b₄ b₃ hb₂F hb₁F hb12.symm hb₄F hb₃F hb34.symm h
      ·
        push Not at hcross
        have hdisj_b12 : Disjoint b₁ b₂ := by
          rw [disjoint_iff_inter_eq_empty]
          by_contra hne_emp
          obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne_emp
          rw [mem_inter] at hp

          have hpU : p ∈ U.erase v₀ := mem_erase.mpr ⟨fun h =>
            (mem_sdiff.mp hb_Bs.1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb_Bs.1).1, h ▸ hp.1⟩),
            hsubU b₁ (mem_sdiff.mp hb_Bs.1).1 hp.1⟩
          rw [← hpart_U, mem_biUnion] at hpU
          obtain ⟨ap, hapAs, hp_ap⟩ := hpU

          have hap1 : ap ≠ a₁ := fun h =>
            disjoint_left.mp hd_a1.1 (h ▸ mem_of_mem_erase hp_ap) hp.1

          have hap2 : ap ≠ a₂ := by
            intro h
            have ha2_2 : (a₂.erase v₀).card = 2 := by rw [card_erase_of_mem (mem_filter.mp ha₂As).2, h3 a₂ (hAs_sub ha₂As)]
            obtain ⟨q, hq_in, hqp⟩ := exists_mem_ne (by omega : 1 < (a₂.erase v₀).card) p
            have hqU : q ∈ U := hsubU a₂ (hAs_sub ha₂As) (mem_of_mem_erase hq_in)
            have hdq : 2 ≤ (inc T q).card := (hdeg q hqU).1
            obtain ⟨bq, hbq_inc, hbqa2⟩ := exists_mem_ne (by omega : 1 < (inc T q).card) a₂
            rw [inc, mem_filter] at hbq_inc
            have hbqBs : bq ∈ Bs := mem_sdiff.mpr ⟨hbq_inc.1, fun hAs =>
              hbqa2 (pair_eq_block_of_card_le_one hinter (mem_erase.mp hq_in).1 hbq_inc.1 (hAs_sub ha₂As)
                hbq_inc.2 (mem_filter.mp hAs).2 (mem_of_mem_erase hq_in) (mem_filter.mp ha₂As).2)⟩
            have hbqF1 : bq ∈ F₁ := by
              rw [hF₁_eq]; exact mem_filter.mpr ⟨hbqBs, fun hd =>
                disjoint_left.mp hd (mem_of_mem_erase hq_in) hbq_inc.2⟩
            rw [hF₁eq, mem_insert, mem_singleton] at hbqF1
            have hp_a2 : p ∈ a₂ := h ▸ mem_of_mem_erase hp_ap
            rcases hbqF1 with hbq | hbq
            · exact hAB_ne a₂ ha₂As b₁ hb_Bs.1 (pair_eq_block_of_card_le_one hinter hqp (hAs_sub ha₂As)
                (mem_sdiff.mp hb_Bs.1).1 (mem_of_mem_erase hq_in) hp_a2 (hbq ▸ hbq_inc.2) hp.1)
            · exact hAB_ne a₂ ha₂As b₂ hb_Bs.2.1 (pair_eq_block_of_card_le_one hinter hqp (hAs_sub ha₂As)
                (mem_sdiff.mp hb_Bs.2.1).1 (mem_of_mem_erase hq_in) hp_a2 (hbq ▸ hbq_inc.2) hp.2)

          have hap_2 : (ap.erase v₀).card = 2 := by rw [card_erase_of_mem (mem_filter.mp hapAs).2, h3 ap (hAs_sub hapAs)]
          have hremA : (As \ {a₁, a₂, ap}).card = 1 := by
            have hsub3 : ({a₁, a₂, ap} : Space) ⊆ As := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
            have hc3 : ({a₁, a₂, ap} : Space).card = 3 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              all_goals simp only [mem_insert, mem_singleton, not_or]
              · exact hap2.symm
              · exact ⟨ha12, hap1.symm⟩
            rw [card_sdiff, inter_eq_left.mpr hsub3, hAs4, hc3]
          obtain ⟨aq, haq_eq⟩ := card_eq_one.mp hremA
          have haq_in : aq ∈ As \ {a₁, a₂, ap} := haq_eq.symm ▸ mem_singleton_self aq
          have haqAs : aq ∈ As := (mem_sdiff.mp haq_in).1
          have haq_ne : aq ≠ a₁ ∧ aq ≠ a₂ ∧ aq ≠ ap := by
            have h := (mem_sdiff.mp haq_in).2; simp only [mem_insert, mem_singleton] at h; tauto

          have hhit_aq : ∀ b ∈ Bs, ∃ w ∈ aq.erase v₀, w ∈ b := by
            intro b hb
            have hnd : ¬ Disjoint aq b := by
              intro hd
              have hm := (hmiss_iff b hb aq haqAs).mp hd
              have : aq ∈ ({a₁, a₂} : Space) := hIm_eq ▸ (hm ▸ mem_image_of_mem miss hb)
              simp only [mem_insert, mem_singleton] at this
              rcases this with h | h <;> [exact haq_ne.1 h; exact haq_ne.2.1 h]
            obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hnd (disjoint_iff_inter_eq_empty.mpr he))
            rw [mem_inter] at hw
            exact ⟨w, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h ▸ hw.2⟩), hw.1⟩, hw.2⟩
          obtain ⟨w₁, hw₁q, hw₁b1⟩ := hhit_aq b₁ hb_Bs.1
          obtain ⟨w₂, hw₂q, hw₂b2⟩ := hhit_aq b₂ hb_Bs.2.1
          have hw12 : w₁ ≠ w₂ := by
            intro heq; subst heq
            have hpw : p ≠ w₁ := fun h =>
              disjoint_left.mp (pairwiseDisjoint_inc_erase hinter v₀ hapAs haqAs haq_ne.2.2.symm) hp_ap (h ▸ hw₁q)
            exact hb12 (pair_eq_block_of_card_le_one hinter hpw (mem_sdiff.mp hb_Bs.1).1 (mem_sdiff.mp hb_Bs.2.1).1
              hp.1 hw₁b1 hp.2 hw₂b2)

          have haq_eq2 : aq.erase v₀ = {w₁, w₂} := by
            symm; apply eq_of_subset_of_card_le
            · intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            · rw [card_pair hw12, card_erase_of_mem (mem_filter.mp haqAs).2, h3 aq (hAs_sub haqAs)]

          have hnotp : ∀ b ∈ F₂, p ∉ b := by
            intro b hb hpb
            have hbB := (mem_filter.mp hb).1
            obtain ⟨w, hwq, hwb⟩ := hhit_aq b hbB
            rw [haq_eq2, mem_insert, mem_singleton] at hwq
            have hpw : p ≠ w := fun h => by
              have hdisj_pq := pairwiseDisjoint_inc_erase hinter v₀ hapAs haqAs haq_ne.2.2.symm
              dsimp only [Function.onFun] at hdisj_pq
              have hw_aq : w ∈ aq.erase v₀ := haq_eq2.symm ▸ (by rcases hwq with rfl | rfl <;> simp)
              exact disjoint_left.mp hdisj_pq hp_ap (h ▸ hw_aq)
            rcases hwq with rfl | rfl
            · exact hF12_ne b₁ hb₁F b hb (pair_eq_block_of_card_le_one hinter hpw (mem_sdiff.mp hb_Bs.1).1
                (mem_sdiff.mp hbB).1 hp.1 hw₁b1 hpb hwb)
            · exact hF12_ne b₂ hb₂F b hb (pair_eq_block_of_card_le_one hinter hpw (mem_sdiff.mp hb_Bs.2.1).1
                (mem_sdiff.mp hbB).1 hp.2 hw₂b2 hpb hwb)
          have hdisj_check : ∀ (x : Block) (wx : Fin 13), x ∈ F₁ → p ∈ x → wx ∈ aq.erase v₀ → wx ∈ x →
              ∀ (y : Block) (wy : Fin 13), y ∈ F₂ → wy ∈ aq.erase v₀ → wy ∈ y → wx ≠ wy → Disjoint x y := by
            intro x wx hxF hpx hwxq hwxx y wy hyF hwyq hwyy hwne
            rw [disjoint_left]; intro z hzx hzy
            have hxB := (mem_filter.mp hxF).1
            have hyB := (mem_filter.mp hyF).1
            have hzU : z ∈ U.erase v₀ := mem_erase.mpr ⟨fun h =>
              (mem_sdiff.mp hxB).2 (mem_filter.mpr ⟨(mem_sdiff.mp hxB).1, h ▸ hzx⟩),
              hsubU x (mem_sdiff.mp hxB).1 hzx⟩
            rw [← hpart_U, mem_biUnion] at hzU
            obtain ⟨az, hazAs, hz_az⟩ := hzU
            have haz_cases : az = a₁ ∨ az = a₂ ∨ az = ap ∨ az = aq := by
              by_cases h : az ∈ ({a₁, a₂, ap} : Space)
              · simp only [mem_insert, mem_singleton] at h; tauto
              · have : az ∈ As \ {a₁, a₂, ap} := mem_sdiff.mpr ⟨hazAs, h⟩
                rw [haq_eq, mem_singleton] at this; exact Or.inr (Or.inr (Or.inr this))
            rcases haz_cases with haz | haz | haz | haz
            · rw [haz] at hz_az
              exact disjoint_left.mp ((hmiss_iff x hxB a₁ ha₁As).mpr (mem_filter.mp hxF).2.symm)
                (mem_of_mem_erase hz_az) hzx
            · rw [haz] at hz_az
              exact disjoint_left.mp ((hmiss_iff y hyB a₂ ha₂As).mpr (mem_filter.mp hyF).2.symm)
                (mem_of_mem_erase hz_az) hzy
            · rw [haz] at hz_az
              have hzp : z = p := by
                by_contra hne
                exact hAB_ne ap hapAs x hxB (pair_eq_block_of_card_le_one hinter hne (hAs_sub hapAs)
                  (mem_sdiff.mp hxB).1 (mem_of_mem_erase hz_az) (mem_of_mem_erase hp_ap) hzx hpx)
              exact hnotp y hyF (hzp ▸ hzy)
            · rw [haz] at hz_az
              have hzwx : z = wx := by
                by_contra hne
                exact hAB_ne aq haqAs x hxB (pair_eq_block_of_card_le_one hinter hne (hAs_sub haqAs)
                  (mem_sdiff.mp hxB).1 (mem_of_mem_erase hz_az) (mem_of_mem_erase hwxq) hzx hwxx)
              have hzwy : z = wy := by
                by_contra hne
                exact hAB_ne aq haqAs y hyB (pair_eq_block_of_card_le_one hinter hne (hAs_sub haqAs)
                  (mem_sdiff.mp hyB).1 (mem_of_mem_erase hz_az) (mem_of_mem_erase hwyq) hzy hwyy)
              exact hwne (hzwx.symm.trans hzwy)
          obtain ⟨w₃, hw₃q, hw₃b3⟩ := hhit_aq b₃ hb_Bs.2.2.1
          have hw₃_c : w₃ = w₁ ∨ w₃ = w₂ := by
            have := hw₃q; rw [haq_eq2, mem_insert, mem_singleton] at this; exact this
          rcases hw₃_c with hw3 | hw3
          · exact hcross.2.2.1 (hdisj_check b₂ w₂ hb₂F hp.2 hw₂q hw₂b2 b₃ w₃ hb₃F hw₃q hw₃b3 (hw3 ▸ hw12.symm))
          · exact hcross.1 (hdisj_check b₁ w₁ hb₁F hp.1 hw₁q hw₁b1 b₃ w₃ hb₃F hw₃q hw₃b3 (hw3 ▸ hw12))

        have hcard5 : ({a₁, b₁, b₂, a₂, b₃} : Space).card = 5 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
            card_insert_of_notMem, card_singleton]
          all_goals simp only [mem_insert, mem_singleton, not_or]
          · exact hAB_ne a₂ ha₂As b₃ hb_Bs.2.2.1
          · exact ⟨(hAB_ne a₂ ha₂As b₂ hb_Bs.2.1).symm, hF12_ne b₂ hb₂F b₃ hb₃F⟩
          · exact ⟨hb12, (hAB_ne a₂ ha₂As b₁ hb_Bs.1).symm, hF12_ne b₁ hb₁F b₃ hb₃F⟩
          · exact ⟨hAB_ne a₁ ha₁As b₁ hb_Bs.1, hAB_ne a₁ ha₁As b₂ hb_Bs.2.1, ha12, hAB_ne a₁ ha₁As b₃ hb_Bs.2.2.1⟩
        exact colorable_five_of_triple_and_pair hT8 (hAs_sub ha₁As) (mem_sdiff.mp hb_Bs.1).1
          (mem_sdiff.mp hb_Bs.2.1).1 (hAs_sub ha₂As) (mem_sdiff.mp hb_Bs.2.2.1).1
          ⟨hd_a1.1, hd_a1.2, hdisj_b12⟩ hd_a2.1 hcard5
  ·
    push Not at hmax4
    have hdeg3 : ∀ u ∈ U, deg T u = 2 ∨ deg T u = 3 := fun u hu => by
      have h1 := hdeg u hu; have h2 := hmax4 u hu; omega
    set U₂ := U.filter (fun u => deg T u = 2)
    have hsum_deg : ∑ u ∈ U, deg T u = 24 := by
      trans ∑ u ∈ U, ∑ a ∈ T, (if u ∈ a then 1 else 0)
      · refine sum_congr rfl fun u _ => ?_
        rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      · rw [sum_comm]
        have hpt : ∀ a ∈ T, ∑ u ∈ U, (if u ∈ a then 1 else 0) = 3 := fun a ha => by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
          have : U.filter (fun u => u ∈ a) = a := by
            ext x; simp only [mem_filter]; exact ⟨And.right, fun hx => ⟨hsubU a ha hx, hx⟩⟩
          rw [this, h3 a ha]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hT8]
    have hU₂3 : U₂.card = 3 := by
      have hpt : ∀ u ∈ U, deg T u + (if deg T u = 2 then 1 else 0) = 3 := fun u hu => by
        rcases hdeg3 u hu with h | h <;> simp [h]
      have h27 : ∑ u ∈ U, (deg T u + if deg T u = 2 then 1 else 0) = 27 := by
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hU9]
      rw [sum_add_distrib, hsum_deg, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at h27
      dsimp only [U₂]; omega

    let DN : Block → Space := fun a => T.filter (fun b => Disjoint a b)
    have hDN_card : ∀ a ∈ T, (DN a).card = 1 + (a ∩ U₂).card := by
      intro a ha
      have hbd := bdeg_eq_sum_deg_sub_one hinter ha
      have hsum_a : ∑ u ∈ a, (deg T u - 1) = 6 - (a ∩ U₂).card := by
        have hpt : ∀ u ∈ a, (deg T u - 1) + (if u ∈ U₂ then 1 else 0) = 2 := fun u hu => by
          have huU := hsubU a ha hu
          rcases hdeg3 u huU with h2 | h3'
          · have : u ∈ U₂ := mem_filter.mpr ⟨huU, h2⟩; simp [h2, this]
          · have : u ∉ U₂ := fun h => by have := (mem_filter.mp h).2; omega
            simp [h3', this]
        have h6 : ∑ u ∈ a, ((deg T u - 1) + if u ∈ U₂ then 1 else 0) = 6 := by
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul, h3 a ha]
        rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at h6
        have hfeq : a.filter (fun u => u ∈ U₂) = a ∩ U₂ := by ext x; simp [mem_filter, mem_inter]
        rw [hfeq] at h6; omega
      have hpart : (DN a).card + bdeg T a = 7 := by
        have hsplit := card_filter_add_card_filter_not (s := T.erase a) (p := fun b => (a ∩ b).Nonempty)
        have hDNeq : DN a = (T.erase a).filter (fun b => ¬ (a ∩ b).Nonempty) := by
          ext b; simp only [DN, mem_filter, mem_erase, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]
          constructor
          · rintro ⟨hbT, hd⟩
            refine ⟨⟨fun hba => ?_, hbT⟩, hd⟩
            have hd' : Disjoint a a := hba ▸ hd
            have h3a := h3 a ha
            rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3a; omega
          · rintro ⟨⟨_, hbT⟩, hd⟩; exact ⟨hbT, hd⟩
        rw [← hDNeq, card_erase_of_mem ha, hT8] at hsplit
        rw [bdeg]; omega
      have hle3 : (a ∩ U₂).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (h3 a ha)
      omega
    have hDN_sum : ∑ a ∈ T, (DN a).card = 14 := by
      have hpt : ∀ a ∈ T, (DN a).card = 1 + (a ∩ U₂).card := hDN_card
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hT8]
      have h6 : ∑ a ∈ T, (a ∩ U₂).card = 6 := by
        trans ∑ a ∈ T, ∑ u ∈ U₂, (if u ∈ a then 1 else 0)
        · refine sum_congr rfl fun a _ => ?_
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
          congr 1; ext x; simp [and_comm]
        · rw [sum_comm]
          have hu2 : ∀ u ∈ U₂, ∑ a ∈ T, (if u ∈ a then 1 else 0) = 2 := fun u hu => by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
            exact (mem_filter.mp hu).2
          rw [sum_congr rfl hu2, sum_const, smul_eq_mul, hU₂3]
      omega
    by_cases hU2_blk : ∃ T₀ ∈ T, U₂ ⊆ T₀
    ·

      obtain ⟨T₀, hT₀T, hU₂T₀⟩ := hU2_blk
      have hT₀eq : T₀ = U₂ := (eq_of_subset_of_card_le hU₂T₀ (by rw [h3 T₀ hT₀T, hU₂3])).symm
      have hDNT₀_card : (DN T₀).card = 4 := by
        rw [hDN_card T₀ hT₀T, inter_eq_left.mpr (hT₀eq ▸ Subset.rfl), h3 T₀ hT₀T]
      have hT₀_not_DN : T₀ ∉ DN T₀ := fun h => by
        have hd := (mem_filter.mp h).2
        have he : T₀ = ∅ := disjoint_self.mp hd
        have := h3 T₀ hT₀T; rw [he, card_empty] at this; omega
      set S₃ := (T.erase T₀) \ DN T₀
      have hDNT₀_sub : DN T₀ ⊆ T.erase T₀ := fun b hb =>
        mem_erase.mpr ⟨fun h => hT₀_not_DN (h ▸ hb), (mem_filter.mp hb).1⟩
      have hS₃card : S₃.card = 3 := by
        rw [card_sdiff, inter_eq_left.mpr hDNT₀_sub, card_erase_of_mem hT₀T, hT8, hDNT₀_card]

      have hDN_of_DN : ∀ b ∈ DN T₀, DN b = {T₀} := fun b hb => by
        have hbT := (mem_filter.mp hb).1
        have hdb := (mem_filter.mp hb).2
        have h1 : (DN b).card = 1 := by
          rw [hDN_card b hbT, ← hT₀eq, inter_comm, disjoint_iff_inter_eq_empty.mp hdb, card_empty]
        have hT₀in : T₀ ∈ DN b := mem_filter.mpr ⟨hT₀T, hdb.symm⟩
        obtain ⟨u, hu⟩ := card_eq_one.mp h1
        have : T₀ ∈ ({u} : Space) := hu ▸ hT₀in
        rw [mem_singleton] at this; rw [hu, this]

      have hS₃_disj : ∀ s₁ ∈ S₃, ∀ s₂ ∈ S₃, s₁ ≠ s₂ → Disjoint s₁ s₂ := by
        intro s₁ hs₁ s₂ hs₂ hne
        have hs₁T : s₁ ∈ T := mem_of_mem_erase (mem_sdiff.mp hs₁).1
        have hs₁ne : s₁ ≠ T₀ := ne_of_mem_erase (mem_sdiff.mp hs₁).1
        have hs₁notDN : s₁ ∉ DN T₀ := (mem_sdiff.mp hs₁).2
        have hhit1 : (s₁ ∩ U₂).card = 1 := by
          rw [← hT₀eq]
          have hle := hinter s₁ hs₁T T₀ hT₀T hs₁ne
          have hne_emp : (s₁ ∩ T₀).Nonempty := nonempty_iff_ne_empty.mpr (fun he =>
            hs₁notDN (mem_filter.mpr ⟨hs₁T, (disjoint_iff_inter_eq_empty.mpr he).symm⟩))
          have := card_pos.mpr hne_emp; omega
        have hDNs1 : (DN s₁).card = 2 := by rw [hDN_card s₁ hs₁T, hhit1]
        have hsub_s1 : DN s₁ ⊆ S₃.erase s₁ := by
          intro b hb
          have hbT := (mem_filter.mp hb).1
          have hdb := (mem_filter.mp hb).2
          have hbs1 : b ≠ s₁ := fun h => by
            have hd' : Disjoint b b := h ▸ hdb
            have h3b := h3 b hbT; rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3b; omega
          have hbT0 : b ≠ T₀ := fun h => hs₁notDN (mem_filter.mpr ⟨hs₁T, h ▸ hdb.symm⟩)
          have hbnotDN : b ∉ DN T₀ := fun hbDN => by
            have hs_in : s₁ ∈ DN b := mem_filter.mpr ⟨hs₁T, hdb.symm⟩
            rw [hDN_of_DN b hbDN, mem_singleton] at hs_in
            exact hs₁ne hs_in
          exact mem_erase.mpr ⟨hbs1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbT0, hbT⟩, hbnotDN⟩⟩
        have heq_s1 : DN s₁ = S₃.erase s₁ :=
          eq_of_subset_of_card_le hsub_s1 (by rw [card_erase_of_mem hs₁, hS₃card, hDNs1])
        have : s₂ ∈ DN s₁ := heq_s1.symm ▸ mem_erase.mpr ⟨hne.symm, hs₂⟩
        exact (mem_filter.mp this).2
      obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hS₃eq⟩ := card_eq_three.mp hS₃card
      obtain ⟨T₄, hT₄DN⟩ := card_pos.mp (by omega : 0 < (DN T₀).card)
      have hx_in : x₁ ∈ S₃ ∧ x₂ ∈ S₃ ∧ x₃ ∈ S₃ :=
        ⟨hS₃eq.symm ▸ by simp, hS₃eq.symm ▸ by simp, hS₃eq.symm ▸ by simp⟩
      have hcard5 : ({x₁, x₂, x₃, T₀, T₄} : Space).card = 5 := by
        have hne_T0 : ∀ x ∈ S₃, x ≠ T₀ := fun x hx => ne_of_mem_erase (mem_sdiff.mp hx).1
        have hne_T4 : ∀ x ∈ S₃, x ≠ T₄ := fun x hx h => (mem_sdiff.mp hx).2 (h ▸ hT₄DN)
        have hT0T4 : T₀ ≠ T₄ := fun h => hT₀_not_DN (h ▸ hT₄DN)
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_singleton]
        all_goals simp only [mem_insert, mem_singleton, not_or]
        · exact hT0T4
        · exact ⟨hne_T0 x₃ hx_in.2.2, hne_T4 x₃ hx_in.2.2⟩
        · exact ⟨hx23, hne_T0 x₂ hx_in.2.1, hne_T4 x₂ hx_in.2.1⟩
        · exact ⟨hx12, hx13, hne_T0 x₁ hx_in.1, hne_T4 x₁ hx_in.1⟩
      exact colorable_five_of_triple_and_pair hT8
        (mem_of_mem_erase (mem_sdiff.mp hx_in.1).1)
        (mem_of_mem_erase (mem_sdiff.mp hx_in.2.1).1)
        (mem_of_mem_erase (mem_sdiff.mp hx_in.2.2).1)
        hT₀T (mem_filter.mp hT₄DN).1
        ⟨hS₃_disj x₁ hx_in.1 x₂ hx_in.2.1 hx12, hS₃_disj x₁ hx_in.1 x₃ hx_in.2.2 hx13,
         hS₃_disj x₂ hx_in.2.1 x₃ hx_in.2.2 hx23⟩
        (mem_filter.mp hT₄DN).2 hcard5
    ·

      push Not at hU2_blk
      have hDN_bounds : ∀ a ∈ T, 1 ≤ (DN a).card ∧ (DN a).card ≤ 3 := fun a ha => by
        rw [hDN_card a ha]
        have hlt3 : (a ∩ U₂).card ≤ 2 := by
          by_contra hge3
          have heq3 : (a ∩ U₂).card = 3 := by
            have := (card_le_card (inter_subset_right (s₁ := a) (s₂ := U₂))).trans_eq hU₂3; omega
          have hsub : U₂ ⊆ a := (eq_of_subset_of_card_le (inter_subset_right (s₁ := a) (s₂ := U₂)) (by omega)).symm ▸ inter_subset_left
          exact hU2_blk a ha hsub
        omega

      by_contra hnotcol

      have hno3 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : Block,
          a₁ ∈ T → b₁ ∈ T → a₂ ∈ T → b₂ ∈ T → a₃ ∈ T → b₃ ∈ T →
          ({a₁, b₁, a₂, b₂, a₃, b₃} : Space).card = 6 →
          Disjoint a₁ b₁ → Disjoint a₂ b₂ → Disjoint a₃ b₃ → False :=
        fun a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ h6 hd₁ hd₂ hd₃ =>
          hnotcol (colorable_five_of_three_pairs hT8 ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ h6 hd₁ hd₂ hd₃)

      have hex1 : ∃ a₁ ∈ T, ∃ b₁ ∈ T, a₁ ≠ b₁ ∧ Disjoint a₁ b₁ := by
        obtain ⟨a₁, ha₁⟩ := card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b₁, hb₁⟩ := card_pos.mp (by have := (hDN_bounds a₁ ha₁).1; omega : 0 < (DN a₁).card)
        have hb₁T := (mem_filter.mp hb₁).1
        have hd1 := (mem_filter.mp hb₁).2
        have hne1 : a₁ ≠ b₁ := fun h => by
          have hd' : Disjoint a₁ a₁ := h ▸ hd1
          have h3a := h3 a₁ ha₁; rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3a; omega
        exact ⟨a₁, ha₁, b₁, hb₁T, hne1, hd1⟩
      have hex2 : ∃ a₁ b₁ a₂ b₂ : Block, a₁ ∈ T ∧ b₁ ∈ T ∧ a₂ ∈ T ∧ b₂ ∈ T ∧
          ({a₁, b₁, a₂, b₂} : Space).card = 4 ∧ Disjoint a₁ b₁ ∧ Disjoint a₂ b₂ := by
        obtain ⟨a₁, ha₁, b₁, hb₁, hne1, hd1⟩ := hex1
        set I6 := T \ {a₁, b₁}
        have hI6card : I6.card = 6 := by
          have hsub : ({a₁, b₁} : Space) ⊆ T := by intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          rw [card_sdiff, inter_eq_left.mpr hsub, hT8, card_pair hne1]
        by_cases hI6_edge : ∃ a₂ ∈ I6, ∃ b₂ ∈ I6, Disjoint a₂ b₂
        · obtain ⟨a₂, ha₂, b₂, hb₂, hd2⟩ := hI6_edge
          have ha₂T := (mem_sdiff.mp ha₂).1
          have hb₂T := (mem_sdiff.mp hb₂).1
          have hne2 : a₂ ≠ b₂ := fun h => by
            have hd' : Disjoint a₂ a₂ := h ▸ hd2
            have h3a := h3 a₂ ha₂T; rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3a; omega
          have hnot1 : a₂ ≠ a₁ ∧ a₂ ≠ b₁ ∧ b₂ ≠ a₁ ∧ b₂ ≠ b₁ := by
            have h1 := (mem_sdiff.mp ha₂).2; have h2 := (mem_sdiff.mp hb₂).2
            simp only [mem_insert, mem_singleton] at h1 h2; tauto
          have hc4 : ({a₁, b₁, a₂, b₂} : Space).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            all_goals simp only [mem_insert, mem_singleton, not_or]
            · exact hne2
            · exact ⟨hnot1.2.1.symm, hnot1.2.2.2.symm⟩
            · exact ⟨hne1, hnot1.1.symm, hnot1.2.2.1.symm⟩
          exact ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂T, hb₂T, hc4, hd1, hd2⟩
        · push Not at hI6_edge

          have hsub6 : I6 ⊆ (DN a₁).erase b₁ ∪ (DN b₁).erase a₁ := by
            intro w hw
            have hwT := (mem_sdiff.mp hw).1
            obtain ⟨z, hz⟩ := card_pos.mp (by have := (hDN_bounds w hwT).1; omega : 0 < (DN w).card)
            have hzT := (mem_filter.mp hz).1
            have hdz := (mem_filter.mp hz).2
            have hz_not_I6 : z ∉ I6 := fun hzI => hI6_edge w hw z hzI hdz
            have hz_in : z ∈ ({a₁, b₁} : Space) := by
              by_contra hnot; exact hz_not_I6 (mem_sdiff.mpr ⟨hzT, hnot⟩)
            have hwne : w ≠ a₁ ∧ w ≠ b₁ := by
              have h := (mem_sdiff.mp hw).2; simp only [mem_insert, mem_singleton] at h; tauto
            rw [mem_insert, mem_singleton] at hz_in
            rcases hz_in with rfl | rfl
            · exact mem_union_left _ (mem_erase.mpr ⟨hwne.2, mem_filter.mpr ⟨hwT, hdz.symm⟩⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨hwne.1, mem_filter.mpr ⟨hwT, hdz.symm⟩⟩)
          have hle4 : I6.card ≤ 4 := by
            have h1 := (card_le_card hsub6).trans (card_union_le _ _)
            have hb1in : b₁ ∈ DN a₁ := mem_filter.mpr ⟨hb₁, hd1⟩
            have ha1in : a₁ ∈ DN b₁ := mem_filter.mpr ⟨ha₁, hd1.symm⟩
            rw [card_erase_of_mem hb1in, card_erase_of_mem ha1in] at h1
            have := (hDN_bounds a₁ ha₁).2; have := (hDN_bounds b₁ hb₁).2; omega
          omega
      obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hc4, hd1, hd2⟩ := hex2
      set M4 : Space := {a₁, b₁, a₂, b₂}
      set I4 : Space := T \ M4
      have hM4sub : M4 ⊆ T := by
        intro x hx; simp only [M4, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hI4card : I4.card = 4 := by rw [card_sdiff, inter_eq_left.mpr hM4sub, hT8, hc4]

      have hM4_ne : a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
        · have : M4.card ≤ 3 := (card_le_card (show M4 ⊆ {a₁, a₂, b₂} from by intro x hx; simp [M4] at hx ⊢; tauto)).trans (card_insert_le3 _ _ _); omega
        · have : M4.card ≤ 3 := (card_le_card (show M4 ⊆ {a₁, b₁, b₂} from by intro x hx; simp [M4] at hx ⊢; tauto)).trans (card_insert_le3 _ _ _); omega
        · have : M4.card ≤ 3 := (card_le_card (show M4 ⊆ {a₁, b₁, a₂} from by intro x hx; simp [M4] at hx ⊢; tauto)).trans (card_insert_le3 _ _ _); omega
        · have : M4.card ≤ 3 := (card_le_card (show M4 ⊆ {a₁, b₁, b₂} from by intro x hx; simp [M4] at hx ⊢; tauto)).trans (card_insert_le3 _ _ _); omega
        · have : M4.card ≤ 3 := (card_le_card (show M4 ⊆ {a₁, b₁, a₂} from by intro x hx; simp [M4] at hx ⊢; tauto)).trans (card_insert_le3 _ _ _); omega
        · have : M4.card ≤ 3 := (card_le_card (show M4 ⊆ {a₁, b₁, a₂} from by intro x hx; simp [M4] at hx ⊢; tauto)).trans (card_insert_le3 _ _ _); omega

      have hcard6_of_I4 : ∀ w₁ ∈ I4, ∀ w₂ ∈ I4, w₁ ≠ w₂ → ({a₁, b₁, a₂, b₂, w₁, w₂} : Space).card = 6 := by
        intro w₁ hw₁ w₂ hw₂ hwne
        have h1 := (mem_sdiff.mp hw₁).2; have h2 := (mem_sdiff.mp hw₂).2
        simp only [M4, mem_insert, mem_singleton, not_or] at h1 h2
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        all_goals simp only [mem_insert, mem_singleton, not_or]
        · exact hwne
        · exact ⟨Ne.symm h1.2.2.2, Ne.symm h2.2.2.2⟩
        · exact ⟨hM4_ne.2.2.2.2.2, Ne.symm h1.2.2.1, Ne.symm h2.2.2.1⟩
        · exact ⟨hM4_ne.2.2.2.1, hM4_ne.2.2.2.2.1, Ne.symm h1.2.1, Ne.symm h2.2.1⟩
        · exact ⟨hM4_ne.1, hM4_ne.2.1, hM4_ne.2.2.1, Ne.symm h1.1, Ne.symm h2.1⟩

      have hI4_indep : ∀ w₁ ∈ I4, ∀ w₂ ∈ I4, ¬ Disjoint w₁ w₂ := by
        intro w₁ hw₁ w₂ hw₂ hd
        have hw₁T := (mem_sdiff.mp hw₁).1; have hw₂T := (mem_sdiff.mp hw₂).1
        have hwne : w₁ ≠ w₂ := fun h => by
          have hd' : Disjoint w₁ w₁ := h ▸ hd
          have h3w := h3 w₁ hw₁T; rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3w; omega
        exact hno3 a₁ b₁ a₂ b₂ w₁ w₂ ha₁ hb₁ ha₂ hb₂ hw₁T hw₂T (hcard6_of_I4 w₁ hw₁ w₂ hw₂ hwne) hd1 hd2 hd

      have hpair_I4 : ∀ (u v x y : Block),
          u ∈ T → v ∈ T → x ∈ T → y ∈ T →
          ({u, v, x, y} : Space) = M4 → Disjoint x y →
          ((DN u ∪ DN v) ∩ I4).card ≤ 2 ∧
          (((DN u ∪ DN v) ∩ I4).card = 2 →
            ((DN u ∩ I4).card = 2 ∧ DN v ∩ I4 = ∅) ∨ ((DN v ∩ I4).card = 2 ∧ DN u ∩ I4 = ∅)) := by
        intro u v x y hu hv hx hy hMeq hdxy

        have hno_aug : ∀ w₁ ∈ DN u ∩ I4, ∀ w₂ ∈ DN v ∩ I4, w₁ = w₂ := by
          intro w₁ hw₁ w₂ hw₂
          by_contra hwne
          have h6 : ({u, w₁, v, w₂, x, y} : Space).card = 6 := by
            have h1 : ({u, w₁, v, w₂, x, y} : Space) = ({u, v, x, y} : Space) ∪ {w₁, w₂} := by
              ext z; simp only [mem_union, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
                     fun h => by rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
            have h2 : ({a₁, b₁, a₂, b₂, w₁, w₂} : Space) = M4 ∪ {w₁, w₂} := by
              ext z; simp only [M4, mem_union, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
                     fun h => by rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
            rw [h1, hMeq, ← h2]; exact hcard6_of_I4 w₁ (mem_inter.mp hw₁).2 w₂ (mem_inter.mp hw₂).2 hwne
          exact hno3 u w₁ v w₂ x y hu (mem_sdiff.mp (mem_inter.mp hw₁).2).1
            hv (mem_sdiff.mp (mem_inter.mp hw₂).2).1 hx hy h6
            (mem_filter.mp (mem_inter.mp hw₁).1).2 (mem_filter.mp (mem_inter.mp hw₂).1).2 hdxy

        have hu_le2 : (DN u ∩ I4).card ≤ 2 := by

          have hexM : ∃ z ∈ M4, z ∈ DN u := by
            have huM : u ∈ M4 := hMeq ▸ mem_insert_self u _
            simp only [M4, mem_insert, mem_singleton] at huM
            rcases huM with rfl | rfl | rfl | rfl
            · exact ⟨b₁, by simp [M4], mem_filter.mpr ⟨hb₁, hd1⟩⟩
            · exact ⟨a₁, by simp [M4], mem_filter.mpr ⟨ha₁, hd1.symm⟩⟩
            · exact ⟨b₂, by simp [M4], mem_filter.mpr ⟨hb₂, hd2⟩⟩
            · exact ⟨a₂, by simp [M4], mem_filter.mpr ⟨ha₂, hd2.symm⟩⟩
          obtain ⟨z, hzM, hzDN⟩ := hexM
          have hsub : DN u ∩ I4 ⊆ (DN u).erase z := fun w hw =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (h ▸ hzM), (mem_inter.mp hw).1⟩
          have h1 := (card_le_card hsub).trans_eq (card_erase_of_mem hzDN)
          have := (hDN_bounds u hu).2; omega
        have hv_le2 : (DN v ∩ I4).card ≤ 2 := by
          have hexM : ∃ z ∈ M4, z ∈ DN v := by
            have hvM : v ∈ M4 := hMeq ▸ mem_insert_of_mem (mem_insert_self v _)
            simp only [M4, mem_insert, mem_singleton] at hvM
            rcases hvM with rfl | rfl | rfl | rfl
            · exact ⟨b₁, by simp [M4], mem_filter.mpr ⟨hb₁, hd1⟩⟩
            · exact ⟨a₁, by simp [M4], mem_filter.mpr ⟨ha₁, hd1.symm⟩⟩
            · exact ⟨b₂, by simp [M4], mem_filter.mpr ⟨hb₂, hd2⟩⟩
            · exact ⟨a₂, by simp [M4], mem_filter.mpr ⟨ha₂, hd2.symm⟩⟩
          obtain ⟨z, hzM, hzDN⟩ := hexM
          have hsub : DN v ∩ I4 ⊆ (DN v).erase z := fun w hw =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp hw).2).2 (h ▸ hzM), (mem_inter.mp hw).1⟩
          have h1 := (card_le_card hsub).trans_eq (card_erase_of_mem hzDN)
          have := (hDN_bounds v hv).2; omega
        have hunion : (DN u ∪ DN v) ∩ I4 = (DN u ∩ I4) ∪ (DN v ∩ I4) := union_inter_distrib_right _ _ _
        by_cases hu0 : DN u ∩ I4 = ∅
        · rw [hunion, hu0, empty_union]
          exact ⟨hv_le2, fun h2 => Or.inr ⟨h2, rfl⟩⟩
        · by_cases hv0 : DN v ∩ I4 = ∅
          · rw [hunion, hv0, union_empty]
            exact ⟨hu_le2, fun h2 => Or.inl ⟨h2, rfl⟩⟩
          · obtain ⟨w₁, hw₁⟩ := nonempty_iff_ne_empty.mpr hu0
            obtain ⟨w₂, hw₂⟩ := nonempty_iff_ne_empty.mpr hv0
            have hsub1 : (DN u ∪ DN v) ∩ I4 ⊆ {w₁} := by
              intro w hw; rw [hunion, mem_union] at hw
              rw [mem_singleton]
              rcases hw with h | h
              · exact (hno_aug w h w₂ hw₂).trans (hno_aug w₁ hw₁ w₂ hw₂).symm
              · exact (hno_aug w₁ hw₁ w h).symm
            have hle1 : ((DN u ∪ DN v) ∩ I4).card ≤ 1 := (card_le_card hsub1).trans_eq (card_singleton w₁)
            exact ⟨by omega, fun h2 => by omega⟩

      have hI4_cov : I4 = ((DN a₁ ∪ DN b₁) ∩ I4) ∪ ((DN a₂ ∪ DN b₂) ∩ I4) := by
        apply Subset.antisymm
        · intro w hw
          have hwT := (mem_sdiff.mp hw).1
          obtain ⟨z, hz⟩ := card_pos.mp (by have := (hDN_bounds w hwT).1; omega : 0 < (DN w).card)
          have hzT := (mem_filter.mp hz).1
          have hdz := (mem_filter.mp hz).2
          have hzM : z ∈ M4 := by
            by_contra hnot; exact hI4_indep w hw z (mem_sdiff.mpr ⟨hzT, hnot⟩) hdz
          simp only [M4, mem_insert, mem_singleton] at hzM
          rcases hzM with rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hwT, hdz.symm⟩), hw⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hwT, hdz.symm⟩), hw⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hwT, hdz.symm⟩), hw⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hwT, hdz.symm⟩), hw⟩)
        · exact union_subset inter_subset_right inter_subset_right
      have hp1 := hpair_I4 a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ rfl hd2
      have hp2 := hpair_I4 a₂ b₂ a₁ b₁ ha₂ hb₂ ha₁ hb₁ (by
        ext z; simp only [M4, mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩) hd1
      have hsum4 : ((DN a₁ ∪ DN b₁) ∩ I4).card + ((DN a₂ ∪ DN b₂) ∩ I4).card ≥ 4 := by
        have := card_union_le ((DN a₁ ∪ DN b₁) ∩ I4) ((DN a₂ ∪ DN b₂) ∩ I4)
        rw [← hI4_cov, hI4card] at this; omega
      have h1eq2 : ((DN a₁ ∪ DN b₁) ∩ I4).card = 2 := by omega
      have h2eq2 : ((DN a₂ ∪ DN b₂) ∩ I4).card = 2 := by omega

      have hfinish : ∀ (u₁ v₁ u₂ v₂ : Block),
          u₁ ∈ T → v₁ ∈ T → u₂ ∈ T → v₂ ∈ T →
          ({u₁, v₁, u₂, v₂} : Space) = M4 →
          Disjoint u₁ v₁ → Disjoint u₂ v₂ →
          (DN u₁ ∩ I4).card = 2 → DN v₁ ∩ I4 = ∅ →
          (DN u₂ ∩ I4).card = 2 → DN v₂ ∩ I4 = ∅ → False := by
        intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hMeq hduv1 hduv2 hu1I hv1I hu2I hv2I

        have hM4_disj_I4 : Disjoint M4 I4 := disjoint_sdiff
        have hv1M : v₁ ∈ M4 := hMeq ▸ by simp
        have hv2M : v₂ ∈ M4 := hMeq ▸ by simp
        have hu1M : u₁ ∈ M4 := hMeq ▸ by simp
        have hu2M : u₂ ∈ M4 := hMeq ▸ by simp
        have hDN_u1 : DN u₁ = insert v₁ (DN u₁ ∩ I4) := by
          symm; apply eq_of_subset_of_card_le
          · intro z hz; rw [mem_insert] at hz
            rcases hz with rfl | hz
            · exact mem_filter.mpr ⟨hv₁, hduv1⟩
            · exact (mem_inter.mp hz).1
          · rw [card_insert_of_notMem (fun h => disjoint_left.mp hM4_disj_I4 hv1M (mem_inter.mp h).2), hu1I]
            exact (hDN_bounds u₁ hu₁).2
        have hDN_u2 : DN u₂ = insert v₂ (DN u₂ ∩ I4) := by
          symm; apply eq_of_subset_of_card_le
          · intro z hz; rw [mem_insert] at hz
            rcases hz with rfl | hz
            · exact mem_filter.mpr ⟨hv₂, hduv2⟩
            · exact (mem_inter.mp hz).1
          · rw [card_insert_of_notMem (fun h => disjoint_left.mp hM4_disj_I4 hv2M (mem_inter.mp h).2), hu2I]
            exact (hDN_bounds u₂ hu₂).2
        have hI4_disj12 : Disjoint (DN u₁ ∩ I4) (DN u₂ ∩ I4) := by
          have hun : (DN u₁ ∩ I4) ∪ (DN u₂ ∩ I4) = I4 := by
            have h1 : (DN a₁ ∪ DN b₁) ∩ I4 ∪ (DN a₂ ∪ DN b₂) ∩ I4 = I4 := hI4_cov.symm

            apply Subset.antisymm (union_subset inter_subset_right inter_subset_right)
            intro w hw
            have hwT := (mem_sdiff.mp hw).1
            obtain ⟨z, hz⟩ := card_pos.mp (by have := (hDN_bounds w hwT).1; omega : 0 < (DN w).card)
            have hzT := (mem_filter.mp hz).1; have hdz := (mem_filter.mp hz).2
            have hzM : z ∈ M4 := by by_contra h; exact hI4_indep w hw z (mem_sdiff.mpr ⟨hzT, h⟩) hdz
            rw [← hMeq] at hzM; simp only [mem_insert, mem_singleton] at hzM
            rcases hzM with rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, hdz.symm⟩, hw⟩)
            · exact (notMem_empty w (hv1I ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, hdz.symm⟩, hw⟩)).elim
            · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, hdz.symm⟩, hw⟩)
            · exact (notMem_empty w (hv2I ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, hdz.symm⟩, hw⟩)).elim
          have hc := card_union_add_card_inter (DN u₁ ∩ I4) (DN u₂ ∩ I4)
          rw [hun, hI4card, hu1I, hu2I] at hc
          exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

        have huv_ne : u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₂ ≠ v₂ :=
          pairwise_ne_of_card_four (hMeq ▸ hc4)

        have hI4_deg1 : ∀ w ∈ I4, (DN w).card = 1 := by
          intro w hw
          have hwT := (mem_sdiff.mp hw).1
          have hsub : DN w ⊆ {u₁, u₂} := by
            intro z hz
            have hzT := (mem_filter.mp hz).1; have hdz := (mem_filter.mp hz).2
            have hzM : z ∈ M4 := by by_contra h; exact hI4_indep w hw z (mem_sdiff.mpr ⟨hzT, h⟩) hdz
            rw [← hMeq] at hzM; simp only [mem_insert, mem_singleton] at hzM
            rcases hzM with rfl | rfl | rfl | rfl
            · exact mem_insert_self z {u₂}
            · exact (notMem_empty w (hv1I ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, hdz.symm⟩, hw⟩)).elim
            · exact mem_insert_of_mem (mem_singleton_self z)
            · exact (notMem_empty w (hv2I ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, hdz.symm⟩, hw⟩)).elim
          have hnotboth : ¬ (u₁ ∈ DN w ∧ u₂ ∈ DN w) := by
            rintro ⟨h1, h2⟩
            exact disjoint_left.mp hI4_disj12
              (mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, (mem_filter.mp h1).2.symm⟩, hw⟩)
              (mem_inter.mpr ⟨mem_filter.mpr ⟨hwT, (mem_filter.mp h2).2.symm⟩, hw⟩)
          have hle1 : (DN w).card ≤ 1 := by
            by_cases h1 : u₁ ∈ DN w
            · have hsub1 : DN w ⊆ {u₁} := fun z hz => by
                have := hsub hz; rw [mem_insert, mem_singleton] at this
                rcases this with rfl | rfl
                · exact mem_singleton_self z
                · exact (hnotboth ⟨h1, hz⟩).elim
              exact (card_le_card hsub1).trans_eq (card_singleton u₁)
            · have hsub1 : DN w ⊆ {u₂} := fun z hz => by
                have := hsub hz; rw [mem_insert, mem_singleton] at this
                rcases this with rfl | rfl
                · exact (h1 hz).elim
                · exact mem_singleton_self z
              exact (card_le_card hsub1).trans_eq (card_singleton u₂)
          have := (hDN_bounds w hwT).1; omega

        have hdv1v2 : Disjoint v₁ v₂ := by
          by_contra hnd

          have hv1_le1 : (DN v₁).card ≤ 1 := by
            have hsub : DN v₁ ⊆ {u₁} := by
              intro z hz
              have hzT := (mem_filter.mp hz).1; have hdz := (mem_filter.mp hz).2
              have hzM : z ∈ M4 := by
                by_contra h; exact notMem_empty z (hv1I ▸ mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzT, h⟩⟩)
              rw [← hMeq] at hzM; simp only [mem_insert, mem_singleton] at hzM
              rcases hzM with rfl | rfl | rfl | rfl
              · exact mem_singleton_self z
              · have h3v := h3 z hv₁; rw [disjoint_self.mp hdz, bot_eq_empty, card_empty] at h3v; omega
              · have : v₁ ∈ DN z := mem_filter.mpr ⟨hv₁, hdz.symm⟩
                rw [hDN_u2, mem_insert] at this
                rcases this with h | h
                · exact (huv_ne.2.2.2.2.1 h).elim
                · exact (disjoint_left.mp hM4_disj_I4 hv1M (mem_inter.mp h).2).elim
              · exact (hnd hdz).elim
            exact (card_le_card hsub).trans_eq (card_singleton u₁)
          have hv2_le1 : (DN v₂).card ≤ 1 := by
            have hsub : DN v₂ ⊆ {u₂} := by
              intro z hz
              have hzT := (mem_filter.mp hz).1; have hdz := (mem_filter.mp hz).2
              have hzM : z ∈ M4 := by
                by_contra h; exact notMem_empty z (hv2I ▸ mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzT, h⟩⟩)
              rw [← hMeq] at hzM; simp only [mem_insert, mem_singleton] at hzM
              rcases hzM with rfl | rfl | rfl | rfl
              · have : v₂ ∈ DN z := mem_filter.mpr ⟨hv₂, hdz.symm⟩
                rw [hDN_u1, mem_insert] at this
                rcases this with h | h
                · exact (huv_ne.2.2.2.2.1 h.symm).elim
                · exact (disjoint_left.mp hM4_disj_I4 hv2M (mem_inter.mp h).2).elim
              · exact (hnd hdz.symm).elim
              · exact mem_singleton_self z
              · have h3v := h3 z hv₂; rw [disjoint_self.mp hdz, bot_eq_empty, card_empty] at h3v; omega
            exact (card_le_card hsub).trans_eq (card_singleton u₂)
          have hT_split : T = M4 ∪ I4 := (union_sdiff_of_subset hM4sub).symm
          have hsum_le12 : ∑ a ∈ T, (DN a).card ≤ 12 := by
            rw [hT_split, sum_union hM4_disj_I4]
            have hI4_4 : ∑ a ∈ I4, (DN a).card = 4 := by
              rw [sum_congr rfl hI4_deg1, sum_const, smul_eq_mul, mul_one, hI4card]
            have hM4_8 : ∑ a ∈ M4, (DN a).card ≤ 8 := by
              rw [← hMeq, sum_insert, sum_insert, sum_insert, sum_singleton]
              · have := (hDN_bounds u₁ hu₁).2; have := (hDN_bounds u₂ hu₂).2; omega
              · simp only [mem_singleton]; exact huv_ne.2.2.2.2.2
              · simp only [mem_insert, mem_singleton, not_or]; exact ⟨huv_ne.2.2.2.1, huv_ne.2.2.2.2.1⟩
              · simp only [mem_insert, mem_singleton, not_or]; exact ⟨huv_ne.1, huv_ne.2.1, huv_ne.2.2.1⟩
            omega
          omega

        obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < (DN u₁ ∩ I4).card)
        obtain ⟨w₂, hw₂⟩ := card_pos.mp (by omega : 0 < (DN u₂ ∩ I4).card)
        have hwne : w₁ ≠ w₂ := fun h => disjoint_left.mp hI4_disj12 hw₁ (h ▸ hw₂)
        have h6 : ({u₁, w₁, v₁, v₂, u₂, w₂} : Space).card = 6 := by
          have h1 : ({u₁, w₁, v₁, v₂, u₂, w₂} : Space) = ({u₁, v₁, u₂, v₂} : Space) ∪ {w₁, w₂} := by
            ext z; simp only [mem_union, mem_insert, mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
          have h2 : ({a₁, b₁, a₂, b₂, w₁, w₂} : Space) = M4 ∪ {w₁, w₂} := by
            ext z; simp only [M4, mem_union, mem_insert, mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
          rw [h1, hMeq, ← h2]; exact hcard6_of_I4 w₁ (mem_inter.mp hw₁).2 w₂ (mem_inter.mp hw₂).2 hwne
        exact hno3 u₁ w₁ v₁ v₂ u₂ w₂ hu₁ (mem_sdiff.mp (mem_inter.mp hw₁).2).1
          hv₁ hv₂ hu₂ (mem_sdiff.mp (mem_inter.mp hw₂).2).1 h6
          (mem_filter.mp (mem_inter.mp hw₁).1).2 hdv1v2 (mem_filter.mp (mem_inter.mp hw₂).1).2
      have hswap4 : ∀ x y z w : Block, ({x, y, z, w} : Space) = {y, x, z, w} ∧ ({x, y, z, w} : Space) = {x, y, w, z} := by
        intro x y z w; constructor
        · ext u; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩
        · ext u; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩
      rcases hp1.2 h1eq2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hp2.2 h2eq2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact hfinish a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ rfl hd1 hd2 h1a h1b h2a h2b
      · exact hfinish a₁ b₁ b₂ a₂ ha₁ hb₁ hb₂ ha₂ (hswap4 a₁ b₁ a₂ b₂).2.symm hd1 hd2.symm h1a h1b h2a h2b
      · exact hfinish b₁ a₁ a₂ b₂ hb₁ ha₁ ha₂ hb₂ (hswap4 a₁ b₁ a₂ b₂).1.symm hd1.symm hd2 h1a h1b h2a h2b
      · exact hfinish b₁ a₁ b₂ a₂ hb₁ ha₁ hb₂ ha₂ ((hswap4 a₁ b₁ a₂ b₂).1.trans (hswap4 b₁ a₁ a₂ b₂).2).symm hd1.symm hd2.symm h1a h1b h2a h2b

lemma case_H9_eq_4 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hH9_4 : ((univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)).card = 4) : False := by
  have hstruct := kempe_core_structure hL hmax hL3 hS'L hnot hmin
  set G' := S'.filter (fun b => b.card = 2)
  set H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
  obtain ⟨_, ⟨_, hG'le18⟩, hdeg_bal, hH9_deg, hedge, _⟩ := hstruct
  set U := univ \ H9
  have hU9 : U.card = 9 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hH9_4]
  set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
  set B_sp := G' \ G_in

  have hG'_hit : ∀ e ∈ G', 1 ≤ (e ∩ H9).card ∧ (e ∩ H9).card ≤ 2 := by
    intro e he
    have he2 : e.card = 2 := (mem_filter.mp he).2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    refine ⟨?_, (card_le_card inter_subset_left).trans_eq (card_pair huv)⟩
    rcases (hedge u v huv he).1 with hu | hv
    · exact card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_insert_self u {v}, hu⟩⟩
    · exact card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self v), hv⟩⟩
  have hsum_degG : ∑ h ∈ H9, deg G' h = G'.card + G_in.card := by
    have h1 : ∑ h ∈ H9, deg G' h = ∑ e ∈ G', (e ∩ H9).card := by
      trans ∑ h ∈ H9, ∑ e ∈ G', (if h ∈ e then 1 else 0)
      · refine sum_congr rfl fun h _ => ?_
        rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      · rw [sum_comm]; refine sum_congr rfl fun e _ => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
        congr 1; ext h; simp [and_comm]
    rw [h1]
    have hpt : ∀ e ∈ G', (e ∩ H9).card = 1 + if (e ∩ H9).card = 2 then 1 else 0 := fun e he => by
      have := hG'_hit e he; split_ifs <;> omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite,
      sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
  have hGin_le6 : G_in.card ≤ 6 := by
    have hp := sum_pairs_in_subset (S := G_in)
      (fun a ha b hb hne => hL.hinter a (hS'L (mem_filter.mp (mem_filter.mp ha).1).1)
        b (hS'L (mem_filter.mp (mem_filter.mp hb).1).1) hne) H9
    have hpt : ∀ e ∈ G_in, (e ∩ H9).card * ((e ∩ H9).card - 1) = 2 := fun e he => by rw [(mem_filter.mp he).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm, hH9_4] at hp; omega
  have hlb24 : 24 ≤ ∑ h ∈ H9, deg G' h := by
    calc 24 = ∑ _h ∈ H9, 6 := by rw [sum_const, smul_eq_mul, hH9_4]
      _ ≤ ∑ h ∈ H9, deg G' h := sum_le_sum fun h hh => (hH9_deg h hh).1
  have hG'18 : G'.card = 18 := by omega
  have hGin6 : G_in.card = 6 := by omega
  have hB12 : B_sp.card = 12 := by rw [card_sdiff, inter_eq_left.mpr (filter_subset _ G'), hG'18, hGin6]
  have hdegG_eq6 : ∀ h ∈ H9, deg G' h = 6 := by
    intro h hh
    by_contra hne6
    have hge7 : 7 ≤ deg G' h := by have := (hH9_deg h hh).1; omega
    have hgt24 : 25 ≤ ∑ x ∈ H9, deg G' x := by
      have hs := add_sum_erase H9 (fun x => deg G' x) hh
      have her : 18 ≤ ∑ x ∈ H9.erase h, deg G' x := by
        calc 18 = ∑ _x ∈ H9.erase h, 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hh, hH9_4]
          _ ≤ ∑ x ∈ H9.erase h, deg G' x := sum_le_sum fun x hx => (hH9_deg x (mem_of_mem_erase hx)).1
      omega
    omega

  have hbud := pair_budget_le_five hL hmax
  have hG'subE2 : G' ⊆ E2 L := fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hE2ge18 : 18 ≤ (E2 L).card := hG'18 ▸ card_le_card hG'subE2
  have hL3_20 : (L3 L).card = 20 := by omega
  have hE2_18 : (E2 L).card = 18 := by omega
  have hG'eqE2 : G' = E2 L := eq_of_subset_of_card_le hG'subE2 (by omega)
  have hall3 : ∀ a ∈ L3 L, a.card = 3 := by
    intro a ha
    have haL := (mem_filter.mp ha).1
    have h3 := (mem_filter.mp ha).2
    have h5 := hmax a haL
    by_contra hne3
    by_cases h4 : a.card = 4
    · have : 0 < (L.filter (fun b => b.card = 4)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨haL, h4⟩⟩; omega
    · have : 0 < (L.filter (fun b => b.card = 5)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨haL, by omega⟩⟩; omega

  have hGin_all : ∀ h₁ ∈ H9, ∀ h₂ ∈ H9, h₁ ≠ h₂ → ({h₁, h₂} : Block) ∈ G_in := by

    have hsub : G_in ⊆ H9.powersetCard 2 := by
      intro e he
      rw [mem_powersetCard]
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
      have hint2 : (e ∩ H9).card = 2 := (mem_filter.mp he).2
      exact ⟨(eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9)) (by omega)).symm ▸ inter_subset_right, he2⟩
    have heq : G_in = H9.powersetCard 2 :=
      eq_of_subset_of_card_le hsub (by rw [card_powersetCard, hH9_4, hGin6]; decide)
    intro h₁ h1 h₂ h2 hne
    rw [heq, mem_powersetCard]
    exact ⟨by intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption, card_pair hne⟩

  have hdegH9 : ∀ h ∈ H9, deg G_in h = 3 ∧ deg B_sp h = 3 ∧ deg (L3 L) h = 3 := by
    intro h hh
    have hGin_h : deg G_in h = 3 := by
      have heq : inc G_in h = (H9.erase h).image (fun h' => ({h, h'} : Block)) := by
        ext e; simp only [inc, mem_filter, mem_image, mem_erase]
        constructor
        · rintro ⟨heIn, hhe⟩
          have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp heIn).1).2
          have hint2 : (e ∩ H9).card = 2 := (mem_filter.mp heIn).2
          have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9)) (by omega)).symm ▸ inter_subset_right
          obtain ⟨h', hh'e⟩ := card_pos.mp (by rw [card_erase_of_mem hhe, he2]; norm_num : 0 < (e.erase h).card)
          refine ⟨h', ⟨(mem_erase.mp hh'e).1, heH (mem_of_mem_erase hh'e)⟩, ?_⟩
          apply eq_of_subset_of_card_le
          · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
            · exact hhe
            · exact mem_of_mem_erase hh'e
          · rw [card_pair (mem_erase.mp hh'e).1.symm, he2]
        · rintro ⟨h', ⟨hne, hh'H⟩, rfl⟩
          exact ⟨hGin_all h hh h' hh'H hne.symm, mem_insert_self h {h'}⟩
      have hinj : Set.InjOn (fun h' => ({h, h'} : Block)) ((H9.erase h : Finset (Fin 13)) : Set (Fin 13)) := by
        intro x hx y hy heq
        dsimp only at heq
        have hxne : x ≠ h := (mem_erase.mp (mem_coe.mp hx)).1
        have hxin : x ∈ ({h, y} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
        rw [mem_insert, mem_singleton] at hxin
        exact hxin.resolve_left hxne
      rw [deg, heq, card_image_of_injOn hinj, card_erase_of_mem hh, hH9_4]
    have hB_h : deg B_sp h = 3 := by
      have hdisj : Disjoint (inc G_in h) (inc B_sp h) := by
        rw [disjoint_left]; intro e h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hun : inc G_in h ∪ inc B_sp h = inc G' h := by
        ext e; simp only [inc, B_sp, mem_union, mem_filter, mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
          · exact ⟨(mem_filter.mp h1).1, h2⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hin : e ∈ G_in
          · exact Or.inl ⟨hin, h2⟩
          · exact Or.inr ⟨⟨h1, hin⟩, h2⟩
      have hc := card_union_of_disjoint hdisj
      rw [hun] at hc
      have h6 := hdegG_eq6 h hh
      rw [deg] at hGin_h h6 ⊢; omega
    have hL3_h : deg (L3 L) h = 3 := by
      have h12 := sum_inc_card_sub_one_eq_12 hL h
      have hsplit : inc L h = inc (L3 L) h ∪ inc G' h := by
        ext e; simp only [inc, mem_union, mem_filter, hG'eqE2, L3, E2]
        constructor
        · rintro ⟨heL, hhe⟩
          have h2 := hL.hcard e heL
          by_cases h3 : 3 ≤ e.card
          · exact Or.inl ⟨⟨heL, h3⟩, hhe⟩
          · exact Or.inr ⟨⟨heL, by omega⟩, hhe⟩
        · rintro (⟨⟨heL, _⟩, hhe⟩ | ⟨⟨heL, _⟩, hhe⟩) <;> exact ⟨heL, hhe⟩
      have hdisj : Disjoint (inc (L3 L) h) (inc G' h) := by
        rw [disjoint_left]; intro e h1 h2
        have := (mem_filter.mp (mem_filter.mp h1).1).2
        have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      rw [hsplit, sum_union hdisj] at h12
      have hs1 : ∑ b ∈ inc (L3 L) h, (b.card - 1) = 2 * deg (L3 L) h := by
        have hpt : ∀ b ∈ inc (L3 L) h, b.card - 1 = 2 := fun b hb => by rw [hall3 b (mem_filter.mp hb).1]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]; rfl
      have hs2 : ∑ b ∈ inc G' h, (b.card - 1) = deg G' h := by
        have hpt : ∀ b ∈ inc G' h, b.card - 1 = 1 := fun b hb => by rw [(mem_filter.mp (mem_filter.mp hb).1).2]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]; rfl
      have h6 := hdegG_eq6 h hh
      omega
    exact ⟨hGin_h, hB_h, hL3_h⟩

  set T_hit := (L3 L).filter (fun b => (b ∩ H9).Nonempty)
  set T_out := (L3 L).filter (fun b => b ⊆ U)
  have hThit_one : ∀ b ∈ T_hit, (b ∩ H9).card = 1 ∧ (b ∩ U).card = 2 := by
    intro b hb
    have hbL3 := (mem_filter.mp hb).1
    have hbL := (mem_filter.mp hbL3).1
    have hb3 := hall3 b hbL3
    have hpos : 1 ≤ (b ∩ H9).card := card_pos.mpr (mem_filter.mp hb).2
    have hle1 : (b ∩ H9).card ≤ 1 := by
      by_contra h2
      obtain ⟨S2, hS2, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (b ∩ H9).card)
      obtain ⟨h₁, h₂, hne, hS2eq⟩ := card_eq_two.mp hS2c
      have hh₁ := mem_inter.mp (hS2 (hS2eq.symm ▸ mem_insert_self _ _))
      have hh₂ := mem_inter.mp (hS2 (hS2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
      have heIn := hGin_all h₁ hh₁.2 h₂ hh₂.2 hne
      have heq := unique_block_of_pair hL hne hbL (hS'L (mem_filter.mp (mem_filter.mp heIn).1).1)
        hh₁.1 hh₂.1 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      have := (mem_filter.mp (mem_filter.mp heIn).1).2
      rw [← heq, hb3] at this; omega
    have hpart : b.card = (b ∩ H9).card + (b ∩ U).card := by
      have hu : (b ∩ H9) ∪ (b ∩ U) = b := by ext x; simp [U]; tauto
      have hd : Disjoint (b ∩ H9) (b ∩ U) := by rw [disjoint_left]; intro x h1 h2; simp [U] at h1 h2; exact h2.2 h1.2
      rw [← card_union_of_disjoint hd, hu]
    omega
  have hL3_split : T_hit ∪ T_out = L3 L ∧ Disjoint T_hit T_out := by
    refine ⟨?_, ?_⟩
    · ext b; simp only [T_hit, T_out, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hb
        by_cases h : (b ∩ H9).Nonempty
        · exact Or.inl ⟨hb, h⟩
        · refine Or.inr ⟨hb, fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxH => h ⟨x, mem_inter.mpr ⟨hx, hxH⟩⟩⟩⟩
    · rw [disjoint_left]; intro b h1 h2
      obtain ⟨x, hx⟩ := (mem_filter.mp h1).2
      rw [mem_inter] at hx
      exact (mem_sdiff.mp ((mem_filter.mp h2).2 hx.1)).2 hx.2
  have hThit12 : T_hit.card = 12 := by
    have hsum : ∑ h ∈ H9, deg (L3 L) h = T_hit.card := by
      trans ∑ h ∈ H9, ∑ b ∈ T_hit, (if h ∈ b then 1 else 0)
      · refine sum_congr rfl fun h hh => ?_
        rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
        congr 1; ext b; simp only [T_hit, mem_filter]
        exact ⟨fun ⟨hb, hhb⟩ => ⟨⟨hb, ⟨h, mem_inter.mpr ⟨hhb, hh⟩⟩⟩, hhb⟩, fun ⟨⟨hb, _⟩, hhb⟩ => ⟨hb, hhb⟩⟩
      · rw [sum_comm]
        have hpt : ∀ b ∈ T_hit, ∑ h ∈ H9, (if h ∈ b then 1 else 0) = 1 := fun b hb => by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
          have : H9.filter (fun h => h ∈ b) = b ∩ H9 := by ext x; simp [and_comm]
          rw [this, (hThit_one b hb).1]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
    have h12 : ∑ h ∈ H9, deg (L3 L) h = 12 := by
      rw [sum_congr rfl fun h hh => (hdegH9 h hh).2.2, sum_const, smul_eq_mul, hH9_4]
    omega
  have hTout8 : T_out.card = 8 := by
    have := card_union_of_disjoint hL3_split.2
    rw [hL3_split.1, hL3_20, hThit12] at this; omega

  have hU_degs : ∀ u ∈ U, deg B_sp u + deg T_hit u = 4 ∧ 2 * deg T_out u = 4 + deg B_sp u := by
    intro u hu
    have hu_not_H9 : u ∉ H9 := (mem_sdiff.mp hu).2

    have hbi : H9 = (inc B_sp u ∪ inc T_hit u).biUnion (fun b => b ∩ H9) := by
      ext h; simp only [mem_biUnion, mem_union, inc, mem_filter, mem_inter]
      constructor
      · intro hh
        have huh : u ≠ h := fun heq => hu_not_H9 (heq ▸ hh)
        obtain ⟨e, heL, hue, hhe⟩ := hL.hcover u h huh
        have h2 := hL.hcard e heL
        by_cases h3 : 3 ≤ e.card
        · exact ⟨e, Or.inr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heL, h3⟩, ⟨h, mem_inter.mpr ⟨hhe, hh⟩⟩⟩, hue⟩, hhe, hh⟩
        · have heG' : e ∈ G' := hG'eqE2.symm ▸ mem_filter.mpr ⟨heL, by omega⟩
          have heNotIn : e ∉ G_in := fun hIn => by
            have he2 : e.card = 2 := (mem_filter.mp heG').2
            have hint2 : (e ∩ H9).card = 2 := (mem_filter.mp hIn).2
            have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9)) (by omega)).symm ▸ inter_subset_right
            exact hu_not_H9 (heH hue)
          exact ⟨e, Or.inl ⟨mem_sdiff.mpr ⟨heG', heNotIn⟩, hue⟩, hhe, hh⟩
      · rintro ⟨_, _, _, hh⟩; exact hh
    have hdisj_BT : Disjoint (inc B_sp u) (inc T_hit u) := by
      rw [disjoint_left]; intro e h1 h2
      have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2
      have := hall3 e (mem_filter.mp (mem_filter.mp h2).1).1; omega
    have hdisj_bi : Set.PairwiseDisjoint ((inc B_sp u ∪ inc T_hit u : Space) : Set Block) (fun b => b ∩ H9) := by
      intro a ha b hb hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro h hha hhb
      rw [mem_inter] at hha hhb
      have huh : u ≠ h := fun heq => hu_not_H9 (heq ▸ hha.2)
      have haL : a ∈ L ∧ u ∈ a := by
        rcases mem_union.mp (mem_coe.mp ha) with h1 | h2
        · exact ⟨hS'L (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1, (mem_filter.mp h1).2⟩
        · exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1, (mem_filter.mp h2).2⟩
      have hbL : b ∈ L ∧ u ∈ b := by
        rcases mem_union.mp (mem_coe.mp hb) with h1 | h2
        · exact ⟨hS'L (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1, (mem_filter.mp h1).2⟩
        · exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1, (mem_filter.mp h2).2⟩
      exact hne (unique_block_of_pair hL huh haL.1 hbL.1 haL.2 hha.1 hbL.2 hhb.1)
    have hB_one : ∀ e ∈ B_sp, (e ∩ H9).card = 1 := fun e he => by
      have h12 := hG'_hit e (mem_sdiff.mp he).1
      have hne2 : (e ∩ H9).card ≠ 2 := fun h2 => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1, h2⟩)
      omega
    have hcard4 : deg B_sp u + deg T_hit u = 4 := by
      have hc := card_biUnion hdisj_bi
      rw [← hbi, hH9_4] at hc
      have hpt : ∀ b ∈ inc B_sp u ∪ inc T_hit u, (b ∩ H9).card = 1 := fun b hb => by
        rcases mem_union.mp hb with h1 | h2
        · exact hB_one b (mem_filter.mp h1).1
        · exact (hThit_one b (mem_filter.mp h2).1).1
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one, card_union_of_disjoint hdisj_BT] at hc
      exact hc.symm

    have h12 := sum_inc_card_sub_one_eq_12 hL u
    have hinc_u : inc L u = inc B_sp u ∪ (inc T_hit u ∪ inc T_out u) := by
      ext e; simp only [inc, mem_union, mem_filter]
      constructor
      · rintro ⟨heL, hue⟩
        have h2 := hL.hcard e heL
        by_cases h3 : 3 ≤ e.card
        · have heL3 : e ∈ L3 L := mem_filter.mpr ⟨heL, h3⟩
          rw [← hL3_split.1, mem_union] at heL3
          rcases heL3 with h1 | h2
          · exact Or.inr (Or.inl ⟨h1, hue⟩)
          · exact Or.inr (Or.inr ⟨h2, hue⟩)
        · have heG' : e ∈ G' := hG'eqE2.symm ▸ mem_filter.mpr ⟨heL, by omega⟩
          have heNotIn : e ∉ G_in := fun hIn => by
            have he2 : e.card = 2 := (mem_filter.mp heG').2
            have hint2 : (e ∩ H9).card = 2 := (mem_filter.mp hIn).2
            have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9)) (by omega)).symm ▸ inter_subset_right
            exact hu_not_H9 (heH hue)
          exact Or.inl ⟨mem_sdiff.mpr ⟨heG', heNotIn⟩, hue⟩
      · rintro (⟨h1, hue⟩ | ⟨h1, hue⟩ | ⟨h1, hue⟩)
        · exact ⟨hS'L (mem_filter.mp (mem_sdiff.mp h1).1).1, hue⟩
        · exact ⟨(mem_filter.mp (mem_filter.mp h1).1).1, hue⟩
        · exact ⟨(mem_filter.mp (mem_filter.mp h1).1).1, hue⟩
    have hdisj_ht : Disjoint (inc T_hit u) (inc T_out u) := by
      rw [disjoint_left]; intro e h1 h2; exact disjoint_left.mp hL3_split.2 (mem_filter.mp h1).1 (mem_filter.mp h2).1
    have hdisj_B_ht : Disjoint (inc B_sp u) (inc T_hit u ∪ inc T_out u) := by
      rw [disjoint_union_right]; refine ⟨hdisj_BT, ?_⟩
      rw [disjoint_left]; intro e h1 h2
      have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2
      have := hall3 e (mem_filter.mp (mem_filter.mp h2).1).1; omega
    rw [hinc_u, sum_union hdisj_B_ht, sum_union hdisj_ht] at h12
    have hsB : ∑ b ∈ inc B_sp u, (b.card - 1) = deg B_sp u := by
      have hpt : ∀ b ∈ inc B_sp u, b.card - 1 = 1 := fun b hb => by
        rw [(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).2]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]; rfl
    have hsH : ∑ b ∈ inc T_hit u, (b.card - 1) = 2 * deg T_hit u := by
      have hpt : ∀ b ∈ inc T_hit u, b.card - 1 = 2 := fun b hb => by
        rw [hall3 b (mem_filter.mp (mem_filter.mp hb).1).1]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]; rfl
    have hsO : ∑ b ∈ inc T_out u, (b.card - 1) = 2 * deg T_out u := by
      have hpt : ∀ b ∈ inc T_out u, b.card - 1 = 2 := fun b hb => by
        rw [hall3 b (mem_filter.mp (mem_filter.mp hb).1).1]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]; rfl
    rw [hsB, hsH, hsO] at h12
    exact ⟨hcard4, by omega⟩

  set U4 := U.filter (fun u => deg B_sp u = 4)
  have hU4_le2 : U4.card ≤ 2 := by
    by_contra hgt2
    obtain ⟨S3, hS3U4, hS3card⟩ := exists_subset_card_eq (by omega : 3 ≤ U4.card)
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hS3eq⟩ := card_eq_three.mp hS3card
    have hu_in : u₁ ∈ U4 ∧ u₂ ∈ U4 ∧ u₃ ∈ U4 :=
      ⟨hS3U4 (hS3eq.symm ▸ by simp), hS3U4 (hS3eq.symm ▸ by simp), hS3U4 (hS3eq.symm ▸ by simp)⟩
    have hd4 : deg T_out u₁ = 4 ∧ deg T_out u₂ = 4 ∧ deg T_out u₃ = 4 := by
      refine ⟨?_, ?_, ?_⟩
      · have := (hU_degs u₁ (mem_filter.mp hu_in.1).1).2; have := (mem_filter.mp hu_in.1).2; omega
      · have := (hU_degs u₂ (mem_filter.mp hu_in.2.1).1).2; have := (mem_filter.mp hu_in.2.1).2; omega
      · have := (hU_degs u₃ (mem_filter.mp hu_in.2.2).1).2; have := (mem_filter.mp hu_in.2.2).2; omega
    have hinter_le1 : ∀ x y : Fin 13, x ≠ y → (inc T_out x ∩ inc T_out y).card ≤ 1 := by
      intro x y hxy
      refine card_le_one.mpr fun a ha b hb => ?_
      have ha1 := mem_filter.mp (mem_inter.mp ha).1
      have ha2 := mem_filter.mp (mem_inter.mp ha).2
      have hb1 := mem_filter.mp (mem_inter.mp hb).1
      have hb2 := mem_filter.mp (mem_inter.mp hb).2
      exact unique_block_of_pair hL hxy (mem_filter.mp (mem_filter.mp ha1.1).1).1
        (mem_filter.mp (mem_filter.mp hb1.1).1).1 ha1.2 ha2.2 hb1.2 hb2.2
    have hsub : inc T_out u₁ ∪ (inc T_out u₂ ∪ inc T_out u₃) ⊆ T_out :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    have h9 : 9 ≤ (inc T_out u₁ ∪ (inc T_out u₂ ∪ inc T_out u₃)).card := by
      have hc1 := card_union_add_card_inter (inc T_out u₁) (inc T_out u₂ ∪ inc T_out u₃)
      have hc2 := card_union_add_card_inter (inc T_out u₂) (inc T_out u₃)
      have hi1 : (inc T_out u₁ ∩ (inc T_out u₂ ∪ inc T_out u₃)).card ≤ 2 := by
        rw [inter_union_distrib_left]
        exact (card_union_le _ _).trans (Nat.add_le_add (hinter_le1 u₁ u₂ h12) (hinter_le1 u₁ u₃ h13))
      have hi2 := hinter_le1 u₂ u₃ h23
      have hd1' : (inc T_out u₁).card = 4 := hd4.1
      have hd2' : (inc T_out u₂).card = 4 := hd4.2.1
      have hd3' : (inc T_out u₃).card = 4 := hd4.2.2
      omega
    have := card_le_card hsub; omega

  have hcol_Tout : Colorable T_out 5 := by
    apply colorable_T_out hU9 hTout8 (fun a ha => (mem_filter.mp ha).2)
      (fun a ha => hall3 a (mem_filter.mp ha).1)
      (fun a ha b hb hne => hL.hinter a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    intro u hu
    have h1 := (hU_degs u hu).1; have h2 := (hU_degs u hu).2; omega
  obtain ⟨cTout, hcTout⟩ := hcol_Tout

  have hcol_Gin : Colorable G_in 3 := by
    have hH9_decomp : ∃ h0 h1 h2 h3' : Fin 13,
        h0 ≠ h1 ∧ h0 ≠ h2 ∧ h0 ≠ h3' ∧ h1 ≠ h2 ∧ h1 ≠ h3' ∧ h2 ≠ h3' ∧ H9 = {h0, h1, h2, h3'} := by
      obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < H9.card)
      have h3c : (H9.erase h0).card = 3 := by rw [card_erase_of_mem hh0, hH9_4]
      obtain ⟨h1, h2, h3', h12, h13, h23, heq3⟩ := card_eq_three.mp h3c
      have h01 : h0 ≠ h1 := (mem_erase.mp (heq3.symm ▸ mem_insert_self h1 {h2, h3'})).1.symm
      have h02 : h0 ≠ h2 := (mem_erase.mp (heq3.symm ▸ mem_insert_of_mem (mem_insert_self h2 {h3'}))).1.symm
      have h03 : h0 ≠ h3' := (mem_erase.mp (heq3.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self h3')))).1.symm
      exact ⟨h0, h1, h2, h3', h01, h02, h03, h12, h13, h23, by rw [← insert_erase hh0, heq3]⟩
    obtain ⟨h0, h1, h2, h3', h01, h02, h03, h12, h13, h23, hH9eq⟩ := hH9_decomp
    let cK4 : Block → Fin 3 := fun e =>
      if e = {h0, h1} ∨ e = {h2, h3'} then 0
      else if e = {h0, h2} ∨ e = {h1, h3'} then 1 else 2
    refine ⟨cK4, ?_⟩
    have hG_cases : ∀ e ∈ G_in,
        e = {h0, h1} ∨ e = {h2, h3'} ∨ e = {h0, h2} ∨ e = {h1, h3'} ∨ e = {h0, h3'} ∨ e = {h1, h2} := by
      intro e he
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
      have hint2 : (e ∩ H9).card = 2 := (mem_filter.mp he).2
      have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9)) (by omega)).symm ▸ inter_subset_right
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      have hx : x ∈ ({h0, h1, h2, h3'} : Block) := hH9eq ▸ heH (mem_insert_self x {y})
      have hy : y ∈ ({h0, h1, h2, h3'} : Block) := hH9eq ▸ heH (mem_insert_of_mem (mem_singleton_self y))
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [pair_comm]; exact Or.inl rfl
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [pair_comm]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [pair_comm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inl rfl)
      · rw [pair_comm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [pair_comm]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [pair_comm]; exact Or.inr (Or.inl rfl)
      · exact (hxy rfl).elim
    have hpair_disj : ∀ a b c d : Fin 13, a ≠ c → a ≠ d → b ≠ c → b ≠ d → ¬ (({a, b} : Block) ∩ {c, d}).Nonempty := by
      intro a b c d h1' h2' h3'' h4' ⟨z, hz⟩
      simp only [mem_inter, mem_insert, mem_singleton] at hz
      rcases hz.1 with rfl | rfl <;> rcases hz.2 with rfl | rfl <;> contradiction
    have hpair_ne : ∀ a b c d : Fin 13, a ≠ c → a ≠ d → ({a, b} : Block) ≠ {c, d} := fun a b c d h1' h2' heq => by
      have : a ∈ ({c, d} : Block) := heq ▸ mem_insert_self a {b}
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1' rfl; exact h2' rfl]

    have hv01 : cK4 {h0, h1} = 0 := by simp [cK4]
    have hv23 : cK4 {h2, h3'} = 0 := by simp [cK4]
    have hv02 : cK4 {h0, h2} = 1 := by
      dsimp only [cK4]; rw [if_neg, if_pos (Or.inl rfl)]
      rintro (h | h); · exact hpair_ne h2 h0 h0 h1 h02.symm h12.symm (pair_comm h0 h2 ▸ h)
      · exact hpair_ne h0 h2 h2 h3' h02 h03 h
    have hv13 : cK4 {h1, h3'} = 1 := by
      dsimp only [cK4]; rw [if_neg, if_pos (Or.inr rfl)]
      rintro (h | h); · exact hpair_ne h3' h1 h0 h1 h03.symm h13.symm (pair_comm h1 h3' ▸ h)
      · exact hpair_ne h1 h3' h2 h3' h12 h13 h
    have hv03 : cK4 {h0, h3'} = 2 := by
      dsimp only [cK4]; rw [if_neg, if_neg]
      · rintro (h | h)
        · exact hpair_ne h3' h0 h0 h2 h03.symm h23.symm (pair_comm h0 h3' ▸ h)
        · exact hpair_ne h0 h3' h1 h3' h01 h03 h
      · rintro (h | h)
        · exact hpair_ne h3' h0 h0 h1 h03.symm h13.symm (pair_comm h0 h3' ▸ h)
        · exact hpair_ne h0 h3' h2 h3' h02 h03 h
    have hv12 : cK4 {h1, h2} = 2 := by
      dsimp only [cK4]; rw [if_neg, if_neg]
      · rintro (h | h)
        · exact hpair_ne h1 h2 h0 h2 h01.symm h12 h
        · exact hpair_ne h2 h1 h1 h3' h12.symm h23 (pair_comm h1 h2 ▸ h)
      · rintro (h | h)
        · exact hpair_ne h2 h1 h0 h1 h02.symm h12.symm (pair_comm h1 h2 ▸ h)
        · exact hpair_ne h1 h2 h2 h3' h12 h13 h
    intro e₁ he₁ e₂ he₂ hne hint
    rcases hG_cases e₁ he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hG_cases e₂ he₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hne rfl).elim
      | exact (hpair_disj _ _ _ _
          (by first | assumption | (symm; assumption))
          (by first | assumption | (symm; assumption))
          (by first | assumption | (symm; assumption))
          (by first | assumption | (symm; assumption)) hint).elim
      | (simp only [hv01, hv23, hv02, hv13, hv03, hv12]; decide)
  obtain ⟨cGin, hcGin⟩ := hcol_Gin

  have hcol_Thit : Colorable T_hit 8 := by
    have hinterH : ∀ a ∈ T_hit, ∀ b ∈ T_hit, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb hne => hL.hinter a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne
    have hdeg_Thit : ∀ x : Fin 13, deg T_hit x ≤ if x ∈ H9 then 3 else 4 := by
      intro x
      by_cases hxH : x ∈ H9
      · rw [if_pos hxH]
        have hsub : inc T_hit x ⊆ inc (L3 L) x := filter_subset_filter _ (filter_subset _ _)
        exact (card_le_card hsub).trans_eq (hdegH9 x hxH).2.2
      · rw [if_neg hxH]
        have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ x, hxH⟩
        have := (hU_degs x hxU).1; omega
    apply colorable_by_singleton_swap (by norm_num)
    intro M c hMH hc B hB hhit _
    have hBH : B ∈ T_hit := (mem_sdiff.mp hB).1
    have hBM : B ∉ M := (mem_sdiff.mp hB).2
    have hB3 : B.card = 3 := hall3 B (mem_filter.mp hBH).1
    set N := M.filter (fun a => (a ∩ B).Nonempty)
    set S1 := (univ : Finset (Fin 8)).filter (fun γ => (N.filter (fun a => c a = γ)).card = 1)

    have hN8 : N.card ≤ 8 := by
      have hsub : N ⊆ (T_hit.erase B).filter (fun a => (B ∩ a).Nonempty) := fun a ha => by
        rw [mem_filter] at ha
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hBM (h ▸ ha.1), hMH ha.1⟩, inter_comm a B ▸ ha.2⟩
      have hbd := bdeg_le_sum_deg_sub_one B hBH
      have hsum8 : ∑ x ∈ B, (deg T_hit x - 1) ≤ 8 := by
        have hpt : ∀ x ∈ B, deg T_hit x - 1 ≤ 3 - if x ∈ H9 then 1 else 0 := fun x _ => by
          have := hdeg_Thit x; split_ifs at this ⊢ <;> omega
        calc ∑ x ∈ B, (deg T_hit x - 1)
            ≤ ∑ x ∈ B, (3 - if x ∈ H9 then 1 else 0) := sum_le_sum hpt
          _ = 8 := by
              have hadd : ∑ x ∈ B, ((3 - if x ∈ H9 then 1 else 0) + if x ∈ H9 then 1 else 0) = 9 := by
                have hpt3 : ∀ x ∈ B, (3 - if x ∈ H9 then 1 else 0) + (if x ∈ H9 then 1 else 0) = 3 :=
                  fun _ _ => by split_ifs <;> omega
                rw [sum_congr rfl hpt3, sum_const, smul_eq_mul, hB3]
              rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at hadd
              have : B.filter (fun x => x ∈ H9) = B ∩ H9 := by ext x; simp [mem_filter, mem_inter]
              rw [this, (hThit_one B hBH).1] at hadd; omega
      exact ((card_le_card hsub).trans hbd).trans hsum8

    have hS1_eq8 : S1.card = 8 := by
      have hpart : N.card = ∑ γ : Fin 8, (N.filter (fun a => c a = γ)).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      have h2 : ∑ γ : Fin 8, (if γ ∈ S1 then 1 else 2) ≤ ∑ γ : Fin 8, (N.filter (fun a => c a = γ)).card := by
        refine sum_le_sum fun γ _ => ?_
        have hpos : 1 ≤ (N.filter (fun a => c a = γ)).card := by
          obtain ⟨a, haM, hca, hint⟩ := hhit γ
          exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨haM, hint⟩, hca⟩⟩
        by_cases hγ : γ ∈ S1
        · rw [if_pos hγ]; exact hpos
        · rw [if_neg hγ]
          have hne1 : (N.filter (fun a => c a = γ)).card ≠ 1 := fun h1 => hγ (mem_filter.mpr ⟨mem_univ γ, h1⟩)
          omega
      have hsum_ite : ∑ γ : Fin 8, (if γ ∈ S1 then 1 else 2) + S1.card = 16 := by
        calc ∑ γ : Fin 8, (if γ ∈ S1 then 1 else 2) + S1.card
            = ∑ γ : Fin 8, ((if γ ∈ S1 then 1 else 2) + if γ ∈ S1 then 1 else 0) := by
              rw [sum_add_distrib]; congr 1
              rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one,
                filter_mem_eq_inter, univ_inter]
          _ = ∑ _γ : Fin 8, 2 := sum_congr rfl fun _ _ => by split_ifs <;> omega
          _ = 16 := by simp
      have hle8 : S1.card ≤ 8 := (card_le_univ S1).trans_eq (Fintype.card_fin 8)
      omega
    have hS1_univ : S1 = univ := eq_of_subset_of_card_le (subset_univ S1) (by rw [card_univ, Fintype.card_fin, hS1_eq8])
    let A_of : Fin 8 → Block := fun γ => Classical.choose (hhit γ)
    have hA_spec : ∀ γ : Fin 8, A_of γ ∈ M ∧ c (A_of γ) = γ ∧ (A_of γ ∩ B).Nonempty := fun γ =>
      Classical.choose_spec (hhit γ)
    have hA_uniq : ∀ γ : Fin 8, M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty) = {A_of γ} := by
      intro γ
      have hγS1 : γ ∈ S1 := hS1_univ.symm ▸ mem_univ γ
      have h1 : (N.filter (fun a => c a = γ)).card = 1 := (mem_filter.mp hγS1).2
      have heq : M.filter (fun a => c a = γ ∧ (a ∩ B).Nonempty) = N.filter (fun a => c a = γ) := by
        ext a; simp only [N, mem_filter]; tauto
      rw [heq]; obtain ⟨u, hu⟩ := card_eq_one.mp h1
      have hA_in : A_of γ ∈ ({u} : Space) := hu ▸ mem_filter.mpr
        ⟨mem_filter.mpr ⟨(hA_spec γ).1, (hA_spec γ).2.2⟩, (hA_spec γ).2.1⟩
      rw [mem_singleton] at hA_in; rw [hu, hA_in]
    have hA_inj : Function.Injective A_of := fun γ₁ γ₂ heq =>
      (hA_spec γ₁).2.1.symm.trans ((congrArg c heq).trans (hA_spec γ₂).2.1)

    set G1 := (univ : Finset (Fin 8)).filter (fun γ => (M.filter (fun a => c a = γ)).card = 1)
    have hG1_pos : 0 < G1.card := by
      have hdiff_le : (univ \ G1).card ≤ (M \ N).card := by
        have hex : ∀ γ ∈ univ \ G1, ∃ a ∈ M \ N, c a = γ := by
          intro γ hγ
          have hne1 : (M.filter (fun a => c a = γ)).card ≠ 1 := fun h1 =>
            (mem_sdiff.mp hγ).2 (mem_filter.mpr ⟨mem_univ γ, h1⟩)
          have hA_in : A_of γ ∈ M.filter (fun a => c a = γ) :=
            mem_filter.mpr ⟨(hA_spec γ).1, (hA_spec γ).2.1⟩
          have hgt1 : 1 < (M.filter (fun a => c a = γ)).card := by have := card_pos.mpr ⟨A_of γ, hA_in⟩; omega
          obtain ⟨a, ha_in, hane⟩ := exists_mem_ne hgt1 (A_of γ)
          rw [mem_filter] at ha_in
          refine ⟨a, mem_sdiff.mpr ⟨ha_in.1, fun haN => ?_⟩, ha_in.2⟩
          have ha_f : a ∈ M.filter (fun x => c x = γ ∧ (x ∩ B).Nonempty) :=
            mem_filter.mpr ⟨ha_in.1, ha_in.2, (mem_filter.mp haN).2⟩
          rw [hA_uniq γ, mem_singleton] at ha_f; exact hane ha_f
        let g : Fin 8 → Block := fun γ => if h : γ ∈ univ \ G1 then Classical.choose (hex γ h) else ∅
        have hg_mem : ∀ γ ∈ univ \ G1, g γ ∈ M \ N := fun γ hγ => by
          dsimp only [g]; rw [dif_pos hγ]; exact (Classical.choose_spec (hex γ hγ)).1
        have hg_inj : Set.InjOn g ((univ \ G1 : Finset (Fin 8)) : Set (Fin 8)) := by
          intro γ₁ h₁ γ₂ h₂ heq
          have h₁' := mem_coe.mp h₁; have h₂' := mem_coe.mp h₂
          have h1' : c (g γ₁) = γ₁ := by dsimp only [g]; rw [dif_pos h₁']; exact (Classical.choose_spec (hex γ₁ h₁')).2
          have h2' : c (g γ₂) = γ₂ := by dsimp only [g]; rw [dif_pos h₂']; exact (Classical.choose_spec (hex γ₂ h₂')).2
          exact h1'.symm.trans ((congrArg c heq).trans h2')
        exact (card_image_of_injOn hg_inj).symm.trans_le (card_le_card (image_subset_iff.mpr hg_mem))
      have hM_le11 : M.card ≤ 11 := by
        have hsub : M ⊆ T_hit.erase B := fun a ha => mem_erase.mpr ⟨fun h => hBM (h ▸ ha), hMH ha⟩
        exact (card_le_card hsub).trans_eq (by rw [card_erase_of_mem hBH, hThit12])
      have hN_ge8 : 8 ≤ N.card := by
        have himg : univ.image A_of ⊆ N := by
          intro a ha; rw [mem_image] at ha; obtain ⟨γ, _, rfl⟩ := ha
          exact mem_filter.mpr ⟨(hA_spec γ).1, (hA_spec γ).2.2⟩
        have := (card_image_of_injective univ hA_inj).symm.trans_le (card_le_card himg)
        rw [card_univ, Fintype.card_fin] at this; exact this
      have hMN : (M \ N).card = M.card - N.card := by rw [card_sdiff, inter_eq_left.mpr (filter_subset _ M)]
      have hUG : (univ \ G1).card = 8 - G1.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      have hG8 : G1.card ≤ 8 := (card_le_univ G1).trans_eq (Fintype.card_fin 8)
      omega
    obtain ⟨γ₀, hγ₀G1⟩ := card_pos.mp hG1_pos
    have hMγ₀ : M.filter (fun a => c a = γ₀) = {A_of γ₀} := by
      obtain ⟨u, hu⟩ := card_eq_one.mp (mem_filter.mp hγ₀G1).2
      have h1 : A_of γ₀ ∈ ({u} : Space) := hu ▸ mem_filter.mpr ⟨(hA_spec γ₀).1, (hA_spec γ₀).2.1⟩
      rw [mem_singleton] at h1; rw [hu, h1]

    have hbad_le6 : ((univ.erase γ₀).filter (fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)).card ≤ 6 := by
      have hsub : ((univ.erase γ₀).filter (fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)).image A_of ⊆
          (N.erase (A_of γ₀)).filter (fun a => (a ∩ A_of γ₀).Nonempty) := by
        intro a ha; rw [mem_image] at ha; obtain ⟨γ₁, hγ₁, rfl⟩ := ha
        rw [mem_filter, mem_erase] at hγ₁
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun heq => hγ₁.1.1 (hA_inj heq),
          mem_filter.mpr ⟨(hA_spec γ₁).1, (hA_spec γ₁).2.2⟩⟩, hγ₁.2⟩
      have hcnt := count_inter_in_N_le (D := 4) hMH hinterH (hA_spec γ₀).1 hBH hBM
        (hall3 (A_of γ₀) (mem_filter.mp (hMH (hA_spec γ₀).1)).1) hB3 (hA_spec γ₀).2.2
        (fun x _ => by have := hdeg_Thit x; split_ifs at this <;> omega)
      exact ((card_image_of_injective _ hA_inj).symm.trans_le (card_le_card hsub)).trans hcnt
    have hgood_pos : 0 < ((univ.erase γ₀).filter (fun γ₁ => ¬ (A_of γ₁ ∩ A_of γ₀).Nonempty)).card := by
      have h1 := card_filter_add_card_filter_not (s := univ.erase γ₀)
        (p := fun γ₁ => (A_of γ₁ ∩ A_of γ₀).Nonempty)
      rw [card_erase_of_mem (mem_univ γ₀), card_univ, Fintype.card_fin] at h1; omega
    obtain ⟨γ₁, hγ₁⟩ := card_pos.mp hgood_pos
    rw [mem_filter, mem_erase] at hγ₁
    refine ⟨γ₀, A_of γ₀, (hA_spec γ₀).1, hMγ₀, (hA_spec γ₀).2.2, γ₁, A_of γ₁, (hA_spec γ₁).1,
      hγ₁.1.1, hA_uniq γ₁, ?_⟩
    rw [disjoint_iff_inter_eq_empty, inter_comm]
    exact not_nonempty_iff_eq_empty.mp hγ₁.2
  obtain ⟨cThit, hcThit⟩ := hcol_Thit

  set E_B : Finset (Fin 13 × Fin 13) := (H9 ×ˢ U).filter (fun p => ({p.1, p.2} : Block) ∈ B_sp)

  let F8 : Fin 13 → Finset (Fin 8) := fun v => univ \ (inc T_hit v).image cThit
  have hF8_card : ∀ v : Fin 13, (F8 v).card = 8 - deg T_hit v := by
    intro v
    have hinj : Set.InjOn cThit (inc T_hit v : Set Block) := by
      intro a ha b hb heq; by_contra hne
      have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
      exact hcThit a ha'.1 b hb'.1 hne ⟨v, mem_inter.mpr ⟨ha'.2, hb'.2⟩⟩ heq
    have himg : ((inc T_hit v).image cThit).card = deg T_hit v := card_image_of_injOn hinj
    dsimp only [F8]; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, himg]

  have hEB_degL : ∀ h : Fin 13, (E_B.filter (fun p => p.1 = h)).card = if h ∈ H9 then 3 else 0 := by
    intro h
    by_cases hh : h ∈ H9
    · rw [if_pos hh, ← (hdegH9 h hh).2.1, deg]

      have heq : (E_B.filter (fun p => p.1 = h)).image (fun p => ({p.1, p.2} : Block)) = inc B_sp h := by
        ext e; simp only [mem_image, mem_filter, E_B, mem_product, inc]
        constructor
        · rintro ⟨⟨h', u⟩, ⟨⟨⟨_, _⟩, heB⟩, rfl⟩, rfl⟩; exact ⟨heB, mem_insert_self _ _⟩
        · rintro ⟨heB, hhe⟩
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heB).1).2
          obtain ⟨u, hue⟩ := card_pos.mp (by rw [card_erase_of_mem hhe, he2]; norm_num : 0 < (e.erase h).card)
          have hhu : h ≠ u := (mem_erase.mp hue).1.symm
          have he_eq : e = {h, u} := by
            symm; apply eq_of_subset_of_card_le
            · intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
              · exact hhe
              · exact mem_of_mem_erase hue
            · rw [card_pair hhu, he2]
          have huU : u ∈ U := by
            refine mem_sdiff.mpr ⟨mem_univ u, fun huH => (mem_sdiff.mp heB).2 ?_⟩
            exact hGin_all h hh u huH hhu |> fun hIn => he_eq.symm ▸ hIn
          exact ⟨(h, u), ⟨⟨⟨hh, huU⟩, he_eq ▸ heB⟩, rfl⟩, he_eq.symm⟩
      have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Block))
          ((E_B.filter (fun p => p.1 = h) : Finset (Fin 13 × Fin 13)) : Set (Fin 13 × Fin 13)) := by
        intro p₁ h1 p₂ h2 heq
        have h1' := mem_filter.mp (mem_coe.mp h1); have h2' := mem_filter.mp (mem_coe.mp h2)
        have hp1 : p₁.1 = h := h1'.2; have hp2 : p₂.1 = h := h2'.2
        have hne1 : p₁.2 ≠ h := fun he => (mem_sdiff.mp (mem_product.mp (mem_filter.mp h1'.1).1).2).2 (he ▸ hh)
        dsimp only at heq
        have hm : p₁.2 ∈ ({p₂.1, p₂.2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_insert, mem_singleton, hp2] at hm
        exact Prod.ext (hp1.trans hp2.symm) (hm.resolve_left hne1)
      rw [← heq, card_image_of_injOn hinj]
    · rw [if_neg hh, card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp; dsimp only [E_B] at hp; rw [mem_filter, mem_filter, mem_product] at hp
      exact hh (hp.2 ▸ hp.1.1.1)
  have hEB_degR : ∀ u : Fin 13, (E_B.filter (fun p => p.2 = u)).card = if u ∈ U then deg B_sp u else 0 := by
    intro u
    by_cases hu : u ∈ U
    · rw [if_pos hu, deg]
      have heq : (E_B.filter (fun p => p.2 = u)).image (fun p => ({p.1, p.2} : Block)) = inc B_sp u := by
        ext e; simp only [mem_image, mem_filter, E_B, mem_product, inc]
        constructor
        · rintro ⟨⟨h, u'⟩, ⟨⟨⟨_, _⟩, heB⟩, rfl⟩, rfl⟩; exact ⟨heB, mem_insert_of_mem (mem_singleton_self _)⟩
        · rintro ⟨heB, hue⟩
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heB).1).2
          obtain ⟨h, hhe⟩ := card_pos.mp (by rw [card_erase_of_mem hue, he2]; norm_num : 0 < (e.erase u).card)
          have hhu : h ≠ u := (mem_erase.mp hhe).1
          have he_eq : e = {h, u} := by
            symm; apply eq_of_subset_of_card_le
            · intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
              · exact mem_of_mem_erase hhe
              · exact hue
            · rw [card_pair hhu, he2]
          have hhH : h ∈ H9 := by
            rcases (hedge h u hhu (he_eq ▸ (mem_sdiff.mp heB).1)).1 with h1 | h2
            · exact h1
            · exact ((mem_sdiff.mp hu).2 h2).elim
          exact ⟨(h, u), ⟨⟨⟨hhH, hu⟩, he_eq ▸ heB⟩, rfl⟩, he_eq.symm⟩
      have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Block))
          ((E_B.filter (fun p => p.2 = u) : Finset (Fin 13 × Fin 13)) : Set (Fin 13 × Fin 13)) := by
        intro p₁ h1 p₂ h2 heq
        have h1' := mem_filter.mp (mem_coe.mp h1); have h2' := mem_filter.mp (mem_coe.mp h2)
        have hp1 : p₁.2 = u := h1'.2; have hp2 : p₂.2 = u := h2'.2
        have hne1 : p₁.1 ≠ u := fun he => (mem_sdiff.mp hu).2 (he ▸ (mem_product.mp (mem_filter.mp h1'.1).1).1)
        dsimp only at heq
        have hm : p₁.1 ∈ ({p₂.1, p₂.2} : Block) := heq ▸ mem_insert_self _ _
        rw [mem_insert, mem_singleton, hp2] at hm
        exact Prod.ext (hm.resolve_right hne1) (hp1.trans hp2.symm)
      rw [← heq, card_image_of_injOn hinj]
    · rw [if_neg hu, card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp; dsimp only [E_B] at hp; rw [mem_filter, mem_filter, mem_product] at hp
      exact hu (hp.2 ▸ hp.1.1.2)

  have hList_card : ∀ p ∈ E_B, (F8 p.1 ∩ F8 p.2).card ≥ if p.2 ∈ U4 then 5 else 3 := by
    intro p hp
    have hh : p.1 ∈ H9 := (mem_product.mp (mem_filter.mp hp).1).1
    have hu : p.2 ∈ U := (mem_product.mp (mem_filter.mp hp).1).2
    have hF1 : (F8 p.1).card = 5 := by
      rw [hF8_card p.1]
      have h3 : deg T_hit p.1 = 3 := by
        have heq : inc T_hit p.1 = inc (L3 L) p.1 := by
          ext b; simp only [inc, T_hit, mem_filter]
          exact ⟨fun ⟨⟨hb, _⟩, h1⟩ => ⟨hb, h1⟩, fun ⟨hb, h1⟩ => ⟨⟨hb, ⟨p.1, mem_inter.mpr ⟨h1, hh⟩⟩⟩, h1⟩⟩
        rw [deg, heq, ← deg, (hdegH9 p.1 hh).2.2]
      omega
    have hdu := hU_degs p.2 hu
    have hF2 : (F8 p.2).card = 4 + deg B_sp p.2 := by rw [hF8_card p.2]; omega
    have hBpos : 1 ≤ deg B_sp p.2 := by
      have : ({p.1, p.2} : Block) ∈ inc B_sp p.2 :=
        mem_filter.mpr ⟨(mem_filter.mp hp).2, mem_insert_of_mem (mem_singleton_self _)⟩
      exact card_pos.mpr ⟨_, this⟩
    have hBeven : deg B_sp p.2 = 2 ∨ deg B_sp p.2 = 4 := by omega
    have hun8 : (F8 p.1 ∪ F8 p.2).card ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
    have hci := card_union_add_card_inter (F8 p.1) (F8 p.2)
    by_cases h4 : p.2 ∈ U4
    · rw [if_pos h4]; have := (mem_filter.mp h4).2; omega
    · rw [if_neg h4]
      have : deg B_sp p.2 = 2 := hBeven.resolve_right fun h => h4 (mem_filter.mpr ⟨hu, h⟩)
      omega

  have hex_cB : ∃ cB : Fin 13 × Fin 13 → Fin 8,
      (∀ p ∈ E_B, cB p ∈ F8 p.1 ∩ F8 p.2) ∧
      (∀ p₁ ∈ E_B, ∀ p₂ ∈ E_B, p₁ ≠ p₂ → (p₁.1 = p₂.1 ∨ p₁.2 = p₂.2) → cB p₁ ≠ cB p₂) := by
    interval_cases hU4c : U4.card
    ·
      apply galvin_list_edge_coloring E_B 3 (by norm_num)
      · intro h; rw [hEB_degL h]; split_ifs <;> omega
      · intro u; rw [hEB_degR u]; split_ifs with hu
        · have hu4 : u ∉ U4 := fun h => by have := card_pos.mpr ⟨u, h⟩; omega
          have h1 := (hU_degs u hu).1; have h2 := (hU_degs u hu).2
          have hne4 : deg B_sp u ≠ 4 := fun h => hu4 (mem_filter.mpr ⟨hu, h⟩)
          omega
        · omega
      · intro p hp; have := hList_card p hp; split_ifs at this <;> omega
    ·
      obtain ⟨z, hz_eq⟩ := card_eq_one.mp hU4c
      have hzU4 : z ∈ U4 := hz_eq.symm ▸ mem_singleton_self z
      have hzU : z ∈ U := (mem_filter.mp hzU4).1
      set Ez := E_B.filter (fun p => p.2 = z)
      set E2' := E_B \ Ez

      obtain ⟨cz, hcz_mem, hcz_prop⟩ := galvin_list_edge_coloring Ez 4 (by norm_num)
        (fun h => (card_le_card (filter_subset_filter _ (filter_subset _ E_B))).trans (by rw [hEB_degL h]; split_ifs <;> omega))
        (fun u => (card_le_card (filter_subset_filter _ (filter_subset _ E_B))).trans (by
          rw [hEB_degR u]
          split_ifs with hu
          · have := (hU_degs u hu).1; omega
          · omega))
        (fun p => F8 p.1 ∩ F8 p.2)
        (fun p hp => by
          have hpEB := (mem_filter.mp hp).1; have hpz := (mem_filter.mp hp).2
          have := hList_card p hpEB; rw [hpz] at this ⊢; rw [if_pos hzU4] at this; omega)

      have hhz_in : ∀ h ∈ H9, (h, z) ∈ Ez := by
        have hsub : Ez ⊆ H9 ×ˢ {z} := fun p hp =>
          mem_product.mpr ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, mem_singleton.mpr (mem_filter.mp hp).2⟩
        have hEz4 : Ez.card = 4 := by rw [hEB_degR z, if_pos hzU, (mem_filter.mp hzU4).2]
        have heq : Ez = H9 ×ˢ {z} := eq_of_subset_of_card_le hsub (by rw [card_product, hH9_4, card_singleton, hEz4])
        intro h hh; rw [heq]; exact mem_product.mpr ⟨hh, mem_singleton_self z⟩

      let Ls2 : Fin 13 × Fin 13 → Finset (Fin 8) := fun p => (F8 p.1 ∩ F8 p.2).erase (cz (p.1, z))
      obtain ⟨c2, hc2_mem, hc2_prop⟩ := galvin_list_edge_coloring E2' 2 (by norm_num)
        (fun h => by
          by_cases hh : h ∈ H9
          · have hsub : E2'.filter (fun p => p.1 = h) ⊆ (E_B.filter (fun p => p.1 = h)).erase (h, z) := by
              intro p hp; rw [mem_filter, mem_sdiff] at hp
              exact mem_erase.mpr ⟨fun heq => hp.1.2 (heq ▸ hhz_in h hh), mem_filter.mpr ⟨hp.1.1, hp.2⟩⟩
            have h1 := (card_le_card hsub).trans_eq (card_erase_of_mem (mem_filter.mpr ⟨(mem_filter.mp (hhz_in h hh)).1, rfl⟩))
            rw [hEB_degL h, if_pos hh] at h1; exact h1
          · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by rw [hEB_degL h, if_neg hh]; omega))
        (fun u => by
          by_cases huz : u = z
          · subst huz
            have : E2'.filter (fun p => p.2 = u) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_sdiff] at hp
              exact hp.1.2 (mem_filter.mpr ⟨hp.1.1, hp.2⟩)
            rw [this, card_empty]; omega
          · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by
              rw [hEB_degR u]; split_ifs with hu
              · have hu4 : u ∉ U4 := fun h => huz (mem_singleton.mp (hz_eq ▸ h))
                have h1 := (hU_degs u hu).1; have h2 := (hU_degs u hu).2
                have hne4 : deg B_sp u ≠ 4 := fun h => hu4 (mem_filter.mpr ⟨hu, h⟩)
                omega
              · omega))
        Ls2
        (fun p hp => by
          have hpEB := (mem_sdiff.mp hp).1
          have h3 := hList_card p hpEB
          have hle : 3 ≤ (F8 p.1 ∩ F8 p.2).card := by split_ifs at h3 <;> omega
          have := pred_card_le_card_erase (s := F8 p.1 ∩ F8 p.2) (a := cz (p.1, z))
          dsimp only [Ls2]; omega)
      refine ⟨fun p => if p ∈ Ez then cz p else c2 p, ?_, ?_⟩
      · intro p hp; dsimp only
        by_cases hpz : p ∈ Ez
        · rw [if_pos hpz]; exact hcz_mem p hpz
        · rw [if_neg hpz]; exact mem_of_mem_erase (hc2_mem p (mem_sdiff.mpr ⟨hp, hpz⟩))
      · intro p₁ h1 p₂ h2 hne hsh
        by_cases h1z : p₁ ∈ Ez <;> by_cases h2z : p₂ ∈ Ez
        · simp only [h1z, h2z, ↓reduceIte]; exact hcz_prop p₁ h1z p₂ h2z hne hsh
        · simp only [h1z, h2z, ↓reduceIte]
          rcases hsh with hL' | hR'
          · have hp1eq : p₁ = (p₂.1, z) := Prod.ext hL' (mem_filter.mp h1z).2
            rw [hp1eq]; intro heq
            have hmem : c2 p₂ ∈ (F8 p₂.1 ∩ F8 p₂.2).erase (cz (p₂.1, z)) := hc2_mem p₂ (mem_sdiff.mpr ⟨h2, h2z⟩)
            exact notMem_erase (cz (p₂.1, z)) (F8 p₂.1 ∩ F8 p₂.2) (heq ▸ hmem)
          · exact (h2z (mem_filter.mpr ⟨h2, hR'.symm.trans (mem_filter.mp h1z).2⟩)).elim
        · simp only [h1z, h2z, ↓reduceIte]
          rcases hsh with hL' | hR'
          · have hp2eq : p₂ = (p₁.1, z) := Prod.ext hL'.symm (mem_filter.mp h2z).2
            rw [hp2eq]; intro heq
            have hmem : c2 p₁ ∈ (F8 p₁.1 ∩ F8 p₁.2).erase (cz (p₁.1, z)) := hc2_mem p₁ (mem_sdiff.mpr ⟨h1, h1z⟩)
            exact notMem_erase (cz (p₁.1, z)) (F8 p₁.1 ∩ F8 p₁.2) (heq.symm ▸ hmem)
          · exact (h1z (mem_filter.mpr ⟨h1, hR'.trans (mem_filter.mp h2z).2⟩)).elim
        · simp only [h1z, h2z, ↓reduceIte]
          exact hc2_prop p₁ (mem_sdiff.mpr ⟨h1, h1z⟩) p₂ (mem_sdiff.mpr ⟨h2, h2z⟩) hne hsh
    ·

      set E4 := E_B.filter (fun p => p.2 ∈ U4)
      set E2' := E_B \ E4

      have hE4_eq : E4 = H9 ×ˢ U4 := by
        apply eq_of_subset_of_card_le
        · intro p hp; rw [mem_filter] at hp
          exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp.1).1).1, hp.2⟩
        · have hcard8 : E4.card = 8 := by
            have hfib : E4.card = ∑ u ∈ U4, (E_B.filter (fun p => p.2 = u)).card := by
              rw [card_eq_sum_card_fiberwise (s := E4) (f := Prod.snd) (t := U4) (fun p hp => (mem_filter.mp hp).2)]
              refine sum_congr rfl fun u hu => ?_
              congr 1; ext p; simp only [E4, mem_filter]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hu⟩, h2⟩⟩
            have hpt : ∀ u ∈ U4, (E_B.filter (fun p => p.2 = u)).card = 4 := fun u hu => by
              rw [hEB_degR u, if_pos (mem_filter.mp hu).1, (mem_filter.mp hu).2]
            rw [hfib, sum_congr rfl hpt, sum_const, smul_eq_mul, hU4c]
          rw [card_product, hH9_4, hU4c, hcard8]

      have hE2'_degL : ∀ h : Fin 13, (E2'.filter (fun p => p.1 = h)).card ≤ 1 := by
        intro h
        by_cases hh : h ∈ H9
        · have hdisj : Disjoint (E2'.filter (fun p => p.1 = h)) (E4.filter (fun p => p.1 = h)) := by
            rw [disjoint_left]; intro p h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
          have hun : E2'.filter (fun p => p.1 = h) ∪ E4.filter (fun p => p.1 = h) = E_B.filter (fun p => p.1 = h) := by
            ext p; simp only [E2', mem_union, mem_filter, mem_sdiff]
            constructor
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨(mem_filter.mp h1).1, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases h4 : p ∈ E4
              · exact Or.inr ⟨h4, h2⟩
              · exact Or.inl ⟨⟨h1, h4⟩, h2⟩
          have hE4h : (E4.filter (fun p => p.1 = h)).card = 2 := by
            have heq : E4.filter (fun p => p.1 = h) = ({h} : Finset (Fin 13)) ×ˢ U4 := by
              ext p; simp only [hE4_eq, mem_filter, mem_product, mem_singleton]
              exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hh, h2⟩, h1⟩⟩
            rw [heq, card_product, card_singleton, hU4c]
          have hc := card_union_of_disjoint hdisj
          rw [hun, hEB_degL h, if_pos hh, hE4h] at hc; omega
        · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by rw [hEB_degL h, if_neg hh]; omega)
      obtain ⟨c2, hc2_mem, hc2_prop⟩ := galvin_list_edge_coloring E2' 2 (by norm_num)
        (fun h => (hE2'_degL h).trans (by norm_num))
        (fun u => by
          by_cases hu4 : u ∈ U4
          · have : E2'.filter (fun p => p.2 = u) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_sdiff] at hp
              exact hp.1.2 (mem_filter.mpr ⟨hp.1.1, hp.2 ▸ hu4⟩)
            rw [this, card_empty]; omega
          · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by
              rw [hEB_degR u]; split_ifs with hu
              · have h1 := (hU_degs u hu).1; have h2 := (hU_degs u hu).2
                have hne4 : deg B_sp u ≠ 4 := fun h => hu4 (mem_filter.mpr ⟨hu, h⟩)
                omega
              · omega))
        (fun p => F8 p.1 ∩ F8 p.2)
        (fun p hp => by
          have h3 := hList_card p (mem_sdiff.mp hp).1; split_ifs at h3 <;> omega)

      let used2 : Fin 13 → Finset (Fin 8) := fun h => (E2'.filter (fun p => p.1 = h)).image c2
      have hused2_le1 : ∀ h : Fin 13, (used2 h).card ≤ 1 := fun h =>
        card_image_le.trans (hE2'_degL h)
      let Ls4 : Fin 13 × Fin 13 → Finset (Fin 8) := fun p => (F8 p.1 ∩ F8 p.2) \ used2 p.1
      obtain ⟨c4, hc4_mem, hc4_prop⟩ := galvin_list_edge_coloring E4 4 (by norm_num)
        (fun h => (card_le_card (filter_subset_filter _ (filter_subset _ E_B))).trans (by
          rw [hEB_degL h]; split_ifs <;> omega))
        (fun u => (card_le_card (filter_subset_filter _ (filter_subset _ E_B))).trans (by
          rw [hEB_degR u]
          split_ifs with hu
          · have := (hU_degs u hu).1; omega
          · omega))
        Ls4
        (fun p hp => by
          have hpEB := (mem_filter.mp hp).1; have hp4 := (mem_filter.mp hp).2
          have h5 := hList_card p hpEB; rw [if_pos hp4] at h5
          dsimp only [Ls4]; rw [card_sdiff]
          have h1 : (used2 p.1 ∩ (F8 p.1 ∩ F8 p.2)).card ≤ 1 :=
            (card_le_card inter_subset_left).trans (hused2_le1 p.1)
          omega)
      refine ⟨fun p => if p ∈ E4 then c4 p else c2 p, ?_, ?_⟩
      · intro p hp; dsimp only
        by_cases hp4 : p ∈ E4
        · rw [if_pos hp4]; exact (mem_sdiff.mp (hc4_mem p hp4)).1
        · rw [if_neg hp4]; exact hc2_mem p (mem_sdiff.mpr ⟨hp, hp4⟩)
      · intro p₁ h1 p₂ h2 hne hsh
        by_cases h14 : p₁ ∈ E4 <;> by_cases h24 : p₂ ∈ E4
        · simp only [h14, h24, ↓reduceIte]; exact hc4_prop p₁ h14 p₂ h24 hne hsh
        · simp only [h14, h24, ↓reduceIte]
          rcases hsh with hL' | hR'
          · intro heq
            have hmem := (mem_sdiff.mp (hc4_mem p₁ h14)).2
            exact hmem (mem_image.mpr ⟨p₂, mem_filter.mpr ⟨mem_sdiff.mpr ⟨h2, h24⟩, hL'.symm⟩, heq.symm⟩)
          · exact (h24 (mem_filter.mpr ⟨h2, hR'.symm ▸ (mem_filter.mp h14).2⟩)).elim
        · simp only [h14, h24, ↓reduceIte]
          rcases hsh with hL' | hR'
          · intro heq
            have hmem := (mem_sdiff.mp (hc4_mem p₂ h24)).2
            exact hmem (mem_image.mpr ⟨p₁, mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1, h14⟩, hL'⟩, heq⟩)
          · exact (h14 (mem_filter.mpr ⟨h1, hR' ▸ (mem_filter.mp h24).2⟩)).elim
        · simp only [h14, h24, ↓reduceIte]
          exact hc2_prop p₁ (mem_sdiff.mpr ⟨h1, h14⟩) p₂ (mem_sdiff.mpr ⟨h2, h24⟩) hne hsh
  obtain ⟨cB, hcB_mem, hcB_prop⟩ := hex_cB

  have hB_to_EB : ∀ e ∈ B_sp, ∃ p ∈ E_B, e = {p.1, p.2} := by
    intro e he
    have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
    rcases (hedge x y hxy (mem_sdiff.mp he).1).1 with hxH | hyH
    · have hyU : y ∈ U := mem_sdiff.mpr ⟨mem_univ y, fun hyH => (mem_sdiff.mp he).2 (hGin_all x hxH y hyH hxy)⟩
      exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxH, hyU⟩, he⟩, rfl⟩
    · have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ x, fun hxH => (mem_sdiff.mp he).2 (hGin_all x hxH y hyH hxy)⟩
      exact ⟨(y, x), mem_filter.mpr ⟨mem_product.mpr ⟨hyH, hxU⟩, by rw [pair_comm]; exact he⟩, pair_comm x y⟩
  let toEB : Block → Fin 13 × Fin 13 := fun e => if h : e ∈ B_sp then Classical.choose (hB_to_EB e h) else (0, 0)
  let cAll : Block → Fin 13 := fun b =>
    if b ∈ T_hit then ⟨(cThit b).val, by omega⟩
    else if b ∈ B_sp then ⟨(cB (toEB b)).val, by omega⟩
    else if b ∈ G_in then ⟨8 + (cGin b).val, by omega⟩
    else ⟨8 + (cTout b).val, by omega⟩
  apply hnot
  apply colorable_mono (T := L) hS'L
  refine ⟨cAll, ?_⟩

  have hclass : ∀ b ∈ L, b ∈ T_hit ∨ b ∈ B_sp ∨ b ∈ G_in ∨ b ∈ T_out := by
    intro b hb
    have h2 := hL.hcard b hb
    by_cases h3 : 3 ≤ b.card
    · have hbL3 : b ∈ L3 L := mem_filter.mpr ⟨hb, h3⟩
      rw [← hL3_split.1, mem_union] at hbL3
      rcases hbL3 with h | h <;> tauto
    · have hbG' : b ∈ G' := hG'eqE2.symm ▸ mem_filter.mpr ⟨hb, by omega⟩
      by_cases hIn : b ∈ G_in
      · exact Or.inr (Or.inr (Or.inl hIn))
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hbG', hIn⟩))

  have hnot_TB : ∀ b, b ∈ T_hit → b ∉ B_sp := fun b h1 h2 => by
    have := hall3 b (mem_filter.mp h1).1; have := (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
  have hnot_TG : ∀ b, b ∈ T_hit → b ∉ G_in := fun b h1 h2 => by
    have := hall3 b (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
  have hnot_BG : ∀ b, b ∈ B_sp → b ∉ G_in := fun b h1 => (mem_sdiff.mp h1).2
  have hnot_OT : ∀ b, b ∈ T_out → b ∉ T_hit := fun b h1 h2 => disjoint_left.mp hL3_split.2 h2 h1
  have hnot_OB : ∀ b, b ∈ T_out → b ∉ B_sp := fun b h1 h2 => by
    have := hall3 b (mem_filter.mp h1).1; have := (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
  have hnot_OG : ∀ b, b ∈ T_out → b ∉ G_in := fun b h1 h2 => by
    have := hall3 b (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega

  have hTB_ok : ∀ a ∈ T_hit, ∀ b ∈ B_sp, (a ∩ b).Nonempty → cThit a ≠ cB (toEB b) := by
    intro a ha b hb ⟨w, hw⟩
    rw [mem_inter] at hw
    have hp_spec : toEB b ∈ E_B ∧ b = {(toEB b).1, (toEB b).2} := by
      dsimp only [toEB]; rw [dif_pos hb]; exact Classical.choose_spec (hB_to_EB b hb)
    have hmem_F8 := hcB_mem (toEB b) hp_spec.1
    rw [hp_spec.2, mem_insert, mem_singleton] at hw
    rcases hw.2 with rfl | rfl
    · intro heq
      have h1 := (mem_sdiff.mp (mem_inter.mp hmem_F8).1).2
      exact h1 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hw.1⟩, heq⟩)
    · intro heq
      have h2 := (mem_sdiff.mp (mem_inter.mp hmem_F8).2).2
      exact h2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hw.1⟩, heq⟩)
  intro a ha b hb hne hint
  rcases hclass a ha with ha1 | ha2 | ha3 | ha4 <;> rcases hclass b hb with hb1 | hb2 | hb3 | hb4
  ·
    simp only [cAll, if_pos ha1, if_pos hb1]
    intro heq; have hval : (cThit a).val = (cThit b).val := congrArg (Fin.val : Fin 13 → ℕ) heq
    exact hcThit a ha1 b hb1 hne hint (Fin.ext hval)
  ·
    simp only [cAll, if_pos ha1, if_neg (fun h => hnot_TB b h hb2), if_pos hb2]
    intro heq; have hval : (cThit a).val = (cB (toEB b)).val := congrArg (Fin.val : Fin 13 → ℕ) heq
    exact hTB_ok a ha1 b hb2 hint (Fin.ext hval)
  ·
    simp only [cAll, if_pos ha1, if_neg (fun h => hnot_TG b h hb3), if_neg (fun h => hnot_BG b h hb3), if_pos hb3]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_pos ha1, if_neg (hnot_OT b hb4), if_neg (hnot_OB b hb4), if_neg (hnot_OG b hb4)]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_pos hb1, if_neg (fun h => hnot_TB a h ha2), if_pos ha2]
    intro heq; have hval : (cB (toEB a)).val = (cThit b).val := congrArg (Fin.val : Fin 13 → ℕ) heq
    exact hTB_ok b hb1 a ha2 (inter_comm a b ▸ hint) (Fin.ext hval.symm)
  ·
    simp only [cAll, if_neg (fun h => hnot_TB a h ha2), if_pos ha2, if_neg (fun h => hnot_TB b h hb2), if_pos hb2]
    intro heq
    have hpa : toEB a ∈ E_B ∧ a = {(toEB a).1, (toEB a).2} := by
      dsimp only [toEB]; rw [dif_pos ha2]; exact Classical.choose_spec (hB_to_EB a ha2)
    have hpb : toEB b ∈ E_B ∧ b = {(toEB b).1, (toEB b).2} := by
      dsimp only [toEB]; rw [dif_pos hb2]; exact Classical.choose_spec (hB_to_EB b hb2)
    have hpne : toEB a ≠ toEB b := fun h => hne (hpa.2.trans ((congrArg (fun p => ({p.1, p.2} : Block)) h).trans hpb.2.symm))
    have hsh : (toEB a).1 = (toEB b).1 ∨ (toEB a).2 = (toEB b).2 := by
      obtain ⟨w, hw⟩ := hint; rw [mem_inter, hpa.2, hpb.2, mem_insert, mem_singleton, mem_insert, mem_singleton] at hw
      have haH : (toEB a).1 ∈ H9 := (mem_product.mp (mem_filter.mp hpa.1).1).1
      have haU : (toEB a).2 ∈ U := (mem_product.mp (mem_filter.mp hpa.1).1).2
      have hbH : (toEB b).1 ∈ H9 := (mem_product.mp (mem_filter.mp hpb.1).1).1
      have hbU : (toEB b).2 ∈ U := (mem_product.mp (mem_filter.mp hpb.1).1).2
      rcases hw.1 with rfl | rfl <;> rcases hw.2 with h | h
      · exact Or.inl h
      · exact ((mem_sdiff.mp hbU).2 (h ▸ haH)).elim
      · exact ((mem_sdiff.mp haU).2 (h.symm ▸ hbH)).elim
      · exact Or.inr h
    have hval : (cB (toEB a)).val = (cB (toEB b)).val := congrArg (Fin.val : Fin 13 → ℕ) heq
    exact hcB_prop (toEB a) hpa.1 (toEB b) hpb.1 hpne hsh (Fin.ext hval)
  ·
    simp only [cAll, if_neg (fun h => hnot_TB a h ha2), if_pos ha2, if_neg (fun h => hnot_TG b h hb3),
      if_neg (fun h => hnot_BG b h hb3), if_pos hb3]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_neg (fun h => hnot_TB a h ha2), if_pos ha2, if_neg (hnot_OT b hb4),
      if_neg (hnot_OB b hb4), if_neg (hnot_OG b hb4)]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_pos hb1, if_neg (fun h => hnot_TG a h ha3), if_neg (fun h => hnot_BG a h ha3), if_pos ha3]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_neg (fun h => hnot_TG a h ha3), if_neg (fun h => hnot_BG a h ha3), if_pos ha3,
      if_neg (fun h => hnot_TB b h hb2), if_pos hb2]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_neg (fun h => hnot_TG a h ha3), if_neg (fun h => hnot_BG a h ha3), if_pos ha3,
      if_neg (fun h => hnot_TG b h hb3), if_neg (fun h => hnot_BG b h hb3), if_pos hb3]
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval
    exact hcGin a ha3 b hb3 hne hint (Fin.ext (by omega))
  ·
    exfalso; obtain ⟨w, hw⟩ := hint; rw [mem_inter] at hw
    have ha2' : a.card = 2 := (mem_filter.mp (mem_filter.mp ha3).1).2
    have haH : a ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := a) (s₂ := H9)) (by rw [(mem_filter.mp ha3).2, ha2'])).symm ▸ inter_subset_right
    exact (mem_sdiff.mp ((mem_filter.mp hb4).2 hw.2)).2 (haH hw.1)
  ·
    simp only [cAll, if_pos hb1, if_neg (hnot_OT a ha4), if_neg (hnot_OB a ha4), if_neg (hnot_OG a ha4)]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    simp only [cAll, if_neg (hnot_OT a ha4), if_neg (hnot_OB a ha4), if_neg (hnot_OG a ha4),
      if_neg (fun h => hnot_TB b h hb2), if_pos hb2]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  ·
    exfalso; obtain ⟨w, hw⟩ := hint; rw [mem_inter] at hw
    have hb2' : b.card = 2 := (mem_filter.mp (mem_filter.mp hb3).1).2
    have hbH : b ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := b) (s₂ := H9)) (by rw [(mem_filter.mp hb3).2, hb2'])).symm ▸ inter_subset_right
    exact (mem_sdiff.mp ((mem_filter.mp ha4).2 hw.1)).2 (hbH hw.2)
  ·
    simp only [cAll, if_neg (hnot_OT a ha4), if_neg (hnot_OB a ha4), if_neg (hnot_OG a ha4),
      if_neg (hnot_OT b hb4), if_neg (hnot_OB b hb4), if_neg (hnot_OG b hb4)]
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval
    exact hcTout a ha4 b hb4 hne hint (Fin.ext (by omega))

def IsBounded6 (L : Space) (c : Block → Fin 13) : Prop :=
  IsProper (L3 L) 13 c ∧
  (∀ γ : Fin 13, ((L3 L).filter (fun b => c b = γ)).card ≤ 2) ∧
  (∀ b ∈ L3 L, 4 ≤ b.card → ((L3 L).filter (fun a => c a = c b)).card = 1)

def U3 (L : Space) (c : Block → Fin 13) (v : Fin 13) : Finset (Fin 13) :=
  (inc (L3 L) v).image c

def F13 (L : Space) (c : Block → Fin 13) (v : Fin 13) : Finset (Fin 13) :=
  univ \ U3 L c v

lemma card_U3_eq {L : Space} {c : Block → Fin 13} (hc : IsProper (L3 L) 13 c) (v : Fin 13) :
    (U3 L c v).card = deg (L3 L) v := by
  apply card_image_of_injOn
  intro a ha b hb heq; by_contra hne
  have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
  exact hc a ha'.1 b hb'.1 hne ⟨v, mem_inter.mpr ⟨ha'.2, hb'.2⟩⟩ heq

lemma card_F13_eq {L : Space} {c : Block → Fin 13} (hc : IsProper (L3 L) 13 c) (v : Fin 13) :
    (F13 L c v).card = 13 - deg (L3 L) v := by
  rw [F13, card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_U3_eq hc v]

lemma bounded6_coloring_L3 {L : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hE2 : 8 ≤ (E2 L).card) :
    ∃ c : Block → Fin 13, IsBounded6 L c := by
  set H3 := L.filter (fun b => b.card = 3)
  set H45 := L.filter (fun b => 4 ≤ b.card)
  have hsplit : H3 ∪ H45 = L3 L ∧ Disjoint H3 H45 := by
    refine ⟨?_, ?_⟩
    · ext b; simp only [H3, H45, L3, mem_union, mem_filter]; constructor
      · rintro (⟨h, h3⟩ | ⟨h, h4⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h3⟩
        by_cases h4 : 4 ≤ b.card
        · exact Or.inr ⟨h, h4⟩
        · exact Or.inl ⟨h, by omega⟩
    · rw [disjoint_left]; intro b h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hcard_split : H3.card + H45.card = (L3 L).card := by
    rw [← card_union_of_disjoint hsplit.2, hsplit.1]
  have hbud := pair_budget_le_five hL hmax
  have hH45_eq : H45.card = (L.filter (fun b => b.card = 4)).card + (L.filter (fun b => b.card = 5)).card := by
    have hun : L.filter (fun b => b.card = 4) ∪ L.filter (fun b => b.card = 5) = H45 := by
      ext b; simp only [H45, mem_union, mem_filter]; constructor
      · rintro (⟨h, h4⟩ | ⟨h, h5⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h4⟩
        have := hmax b h
        by_cases h5 : b.card = 5
        · exact Or.inr ⟨h, h5⟩
        · exact Or.inl ⟨h, by omega⟩
    have hd : Disjoint (L.filter (fun b => b.card = 4)) (L.filter (fun b => b.card = 5)) := by
      rw [disjoint_left]; intro b h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hd, hun]
  have hsum23 : H3.card + 2 * H45.card ≤ 23 := by omega
  have hH45_le3 : H45.card ≤ 3 := by omega

  set Pairs : Finset Space := (H3.powersetCard 2).filter (fun P => ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b)
  set Matchings : Finset (Finset Space) := Pairs.powerset.filter (fun M => Set.PairwiseDisjoint (M : Set Space) id)
  have hemp : (∅ : Finset Space) ∈ Matchings :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨M, hM_in, hM_max⟩ := exists_max_image Matchings Finset.card ⟨∅, hemp⟩
  have hM_sub : M ⊆ Pairs := mem_powerset.mp (mem_filter.mp hM_in).1
  have hM_pd : Set.PairwiseDisjoint (M : Set Space) id := (mem_filter.mp hM_in).2
  set V : Space := M.biUnion id
  set U : Space := H3 \ V
  have hP_spec : ∀ P ∈ M, P ⊆ H3 ∧ P.card = 2 ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b := fun P hP => by
    have h1 := mem_filter.mp (hM_sub hP); have h2 := mem_powersetCard.mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  have hV_sub : V ⊆ H3 := biUnion_subset.mpr fun P hP => (hP_spec P hP).1
  have hV_card : V.card = 2 * M.card := by
    rw [card_biUnion hM_pd]
    simp only [id_eq]
    rw [sum_congr rfl fun P hP => (hP_spec P hP).2.1, sum_const, smul_eq_mul, mul_comm]
  have hUV : U.card + 2 * M.card = H3.card := by
    have h1 : U.card = H3.card - V.card := by rw [card_sdiff, inter_eq_left.mpr hV_sub]
    have h2 := card_le_card hV_sub; omega

  have hbound13 : H45.card + M.card + U.card ≤ 13 := by
    by_contra hbig
    have hU5 : 5 ≤ U.card := by omega
    have hH3_card3 : ∀ a ∈ H3, a.card = 3 := fun a ha => (mem_filter.mp ha).2
    have hU_sub_H3 : U ⊆ H3 := sdiff_subset
    have hU_sub_L : U ⊆ L := fun a ha => (mem_filter.mp (hU_sub_H3 ha)).1
    have hH3_inter : ∀ a ∈ H3, ∀ b ∈ H3, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb hne => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
    have hU_inter : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb hne => hH3_inter a (hU_sub_H3 ha) b (hU_sub_H3 hb) hne

    have hmkPair : ∀ a ∈ H3, ∀ b ∈ H3, Disjoint a b → ({a, b} : Space) ∈ Pairs := fun a ha b hb hd => by
      have hne : a ≠ b := fun h => by
        have hd' : Disjoint a a := h ▸ hd
        have h3 := hH3_card3 a ha; rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3; omega
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, ?_⟩
      · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · intro x hx y hy hxy; rw [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hxy rfl).elim

    have hU_hit : ∀ a ∈ U, ∀ b ∈ U, ¬ Disjoint a b := by
      intro a ha b hb hd
      have hPin : ({a, b} : Space) ∈ Pairs := hmkPair a (hU_sub_H3 ha) b (hU_sub_H3 hb) hd
      have hdisjM : ∀ P ∈ M, Disjoint ({a, b} : Space) P := fun P hP => by
        rw [disjoint_left]; intro x hx hxP
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨P, hP, hxP⟩)
        · exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨P, hP, hxP⟩)
      have hnotM : ({a, b} : Space) ∉ M := fun h => by
        have h1 : ({a, b} : Space) = ∅ := disjoint_self.mp (hdisjM _ h)
        exact notMem_empty a (h1 ▸ mem_insert_self a {b})
      have hM' : insert ({a, b} : Space) M ∈ Matchings := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hPin hM_sub), ?_⟩
        intro P hP Q hQ hPQ
        rw [mem_coe, mem_insert] at hP hQ
        rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
        · exact (hPQ rfl).elim
        · exact hdisjM Q hQ
        · exact (hdisjM P hP).symm
        · exact hM_pd hP hQ hPQ
      have hle := hM_max _ hM'
      rw [card_insert_of_notMem hnotM] at hle; omega

    set Hit4 := (H3 \ U).filter (fun y => U.card - 1 ≤ (U.filter (fun a => ¬ Disjoint y a)).card)
    have hM_le_Hit4 : M.card ≤ Hit4.card := by
      have hex_hit : ∀ P ∈ M, ∃ y ∈ P, y ∈ Hit4 := by
        intro P hP
        obtain ⟨y, z, hyz, hPeq⟩ := card_eq_two.mp (hP_spec P hP).2.1
        have hyP : y ∈ P := hPeq.symm ▸ mem_insert_self y {z}
        have hzP : z ∈ P := hPeq.symm ▸ mem_insert_of_mem (mem_singleton_self z)
        have hyV : y ∈ V := mem_biUnion.mpr ⟨P, hP, hyP⟩
        have hzV : z ∈ V := mem_biUnion.mpr ⟨P, hP, hzP⟩
        have hyHU : y ∈ H3 \ U := mem_sdiff.mpr ⟨(hP_spec P hP).1 hyP, fun h => (mem_sdiff.mp h).2 hyV⟩
        have hzHU : z ∈ H3 \ U := mem_sdiff.mpr ⟨(hP_spec P hP).1 hzP, fun h => (mem_sdiff.mp h).2 hzV⟩
        by_contra hnone; push Not at hnone
        have hy_lt : (U.filter (fun a => ¬ Disjoint y a)).card < U.card - 1 := by
          have := hnone y hyP; dsimp only [Hit4] at this; rw [mem_filter] at this; push Not at this; exact this hyHU
        have hz_lt : (U.filter (fun a => ¬ Disjoint z a)).card < U.card - 1 := by
          have := hnone z hzP; dsimp only [Hit4] at this; rw [mem_filter] at this; push Not at this; exact this hzHU
        have hDy2 : 2 ≤ (U.filter (fun a => Disjoint y a)).card := by
          have := card_filter_add_card_filter_not (s := U) (p := fun a => Disjoint y a); omega
        have hDz2 : 2 ≤ (U.filter (fun a => Disjoint z a)).card := by
          have := card_filter_add_card_filter_not (s := U) (p := fun a => Disjoint z a); omega
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (U.filter (fun a => Disjoint y a)).card)
        obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < (U.filter (fun a => Disjoint z a)).card) a
        rw [mem_filter] at ha hb

        set M0 := M.erase P
        have hPya : ({y, a} : Space) ∈ Pairs := hmkPair y ((hP_spec P hP).1 hyP) a (hU_sub_H3 ha.1) ha.2
        have hPzb : ({z, b} : Space) ∈ Pairs := hmkPair z ((hP_spec P hP).1 hzP) b (hU_sub_H3 hb.1) hb.2
        have hdisj_ab : Disjoint ({y, a} : Space) ({z, b} : Space) := by
          rw [disjoint_left]; intro w hw1 hw2; rw [mem_insert, mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact hyz h
          · exact (mem_sdiff.mp hb.1).2 (h ▸ hyV)
          · exact (mem_sdiff.mp ha.1).2 (h.symm ▸ hzV)
          · exact hba h.symm
        have hdisj_M0 : ∀ Q ∈ M0, Disjoint ({y, a} : Space) Q ∧ Disjoint ({z, b} : Space) Q := fun Q hQ => by
          have hQne := ne_of_mem_erase hQ; have hQM := mem_of_mem_erase hQ
          have hPQ := hM_pd hP hQM hQne.symm
          constructor <;> rw [disjoint_left] <;> intro w hw1 hwQ <;> rw [mem_insert, mem_singleton] at hw1
          · rcases hw1 with rfl | rfl
            · exact disjoint_left.mp hPQ hyP hwQ
            · exact (mem_sdiff.mp ha.1).2 (mem_biUnion.mpr ⟨Q, hQM, hwQ⟩)
          · rcases hw1 with rfl | rfl
            · exact disjoint_left.mp hPQ hzP hwQ
            · exact (mem_sdiff.mp hb.1).2 (mem_biUnion.mpr ⟨Q, hQM, hwQ⟩)
        have hya_not : ({y, a} : Space) ∉ insert ({z, b} : Space) M0 := by
          rw [mem_insert]; rintro (h | h)
          · exact disjoint_left.mp hdisj_ab (mem_insert_self y {a}) (h ▸ mem_insert_self y {a})
          · exact disjoint_left.mp (hdisj_M0 _ h).1 (mem_insert_self y {a}) (mem_insert_self y {a})
        have hzb_not : ({z, b} : Space) ∉ M0 := fun h =>
          disjoint_left.mp (hdisj_M0 _ h).2 (mem_insert_self z {b}) (mem_insert_self z {b})
        have hM' : insert ({y, a} : Space) (insert ({z, b} : Space) M0) ∈ Matchings := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hPya (insert_subset hPzb ((erase_subset P M).trans hM_sub))), ?_⟩
          intro Q₁ h1 Q₂ h2 hne12
          rw [mem_coe, mem_insert, mem_insert] at h1 h2
          rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
          · exact (hne12 rfl).elim
          · exact hdisj_ab
          · exact (hdisj_M0 Q₂ h2).1
          · exact hdisj_ab.symm
          · exact (hne12 rfl).elim
          · exact (hdisj_M0 Q₂ h2).2
          · exact (hdisj_M0 Q₁ h1).1.symm
          · exact (hdisj_M0 Q₁ h1).2.symm
          · exact hM_pd (mem_of_mem_erase h1) (mem_of_mem_erase h2) hne12
        have hle := hM_max _ hM'
        rw [card_insert_of_notMem hya_not, card_insert_of_notMem hzb_not, card_erase_of_mem hP] at hle
        have hMpos : 1 ≤ M.card := card_pos.mpr ⟨P, hP⟩
        omega
      let pick : Space → Block := fun P => if h : P ∈ M then Classical.choose (hex_hit P h) else ∅
      have hpick_mem : ∀ P ∈ M, pick P ∈ Hit4 := fun P hP => by
        dsimp only [pick]; rw [dif_pos hP]; exact (Classical.choose_spec (hex_hit P hP)).2
      have hpick_inj : Set.InjOn pick (M : Set Space) := fun P₁ h1 P₂ h2 heq => by
        by_contra hne
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        have hp1 : pick P₁ ∈ P₁ := by dsimp only [pick]; rw [dif_pos h1']; exact (Classical.choose_spec (hex_hit P₁ h1')).1
        have hp2 : pick P₂ ∈ P₂ := by dsimp only [pick]; rw [dif_pos h2']; exact (Classical.choose_spec (hex_hit P₂ h2')).1
        exact disjoint_left.mp (hM_pd h1 h2 hne) hp1 (heq ▸ hp2)
      exact (card_image_of_injOn hpick_inj).symm.trans_le (card_le_card (image_subset_iff.mpr hpick_mem))

    by_cases hstar : ∃ p : Fin 13, ∀ a ∈ U, p ∈ a
    · obtain ⟨p, hp⟩ := hstar

      have hHit4_p : ∀ y ∈ Hit4, p ∈ y := by
        intro y hy
        by_contra hpy
        have hsub : U.filter (fun a => ¬ Disjoint y a) ⊆ y.biUnion (fun w => inc U w) := by
          intro a ha; rw [mem_filter] at ha
          obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
          rw [mem_inter] at hw; exact mem_biUnion.mpr ⟨w, hw.1, mem_filter.mpr ⟨ha.1, hw.2⟩⟩
        have hdeg_le1 : ∀ w ∈ y, (inc U w).card ≤ 1 := fun w hw => by
          have hwp : w ≠ p := fun h => hpy (h ▸ hw)
          by_contra hgt1
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (inc U w).card)
          obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < (inc U w).card) a
          rw [inc, mem_filter] at ha hb
          exact hba (pair_eq_block_of_card_le_one hU_inter hwp hb.1 ha.1 hb.2 (hp b hb.1) ha.2 (hp a ha.1))
        have hle3 : (U.filter (fun a => ¬ Disjoint y a)).card ≤ 3 := by
          calc (U.filter (fun a => ¬ Disjoint y a)).card
              ≤ ∑ w ∈ y, (inc U w).card := (card_le_card hsub).trans card_biUnion_le
            _ ≤ ∑ _w ∈ y, 1 := sum_le_sum hdeg_le1
            _ = y.card := by simp
            _ = 3 := hH3_card3 y (mem_sdiff.mp (mem_filter.mp hy).1).1
        have := (mem_filter.mp hy).2; omega

      have hsub_inc : Hit4 ∪ U ⊆ inc H3 p := by
        intro a ha; rw [mem_union] at ha
        rcases ha with ha | ha
        · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ha).1).1, hHit4_p a ha⟩
        · exact mem_filter.mpr ⟨hU_sub_H3 ha, hp a ha⟩
      have hdisj_HU : Disjoint Hit4 U := by
        rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).1).2 h2
      have hdeg6 : (inc H3 p).card ≤ 6 := by
        have h12 := sum_inc_card_sub_one_le_12 (S := H3) hH3_inter p
        have h2 : ∑ a ∈ inc H3 p, (a.card - 1) = 2 * (inc H3 p).card := by
          have hpt : ∀ a ∈ inc H3 p, a.card - 1 = 2 := fun a ha => by have := hH3_card3 a (mem_filter.mp ha).1; omega
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
        omega
      have hle6 := (card_union_of_disjoint hdisj_HU).symm.trans_le ((card_le_card hsub_inc).trans hdeg6)
      omega
    ·
      push Not at hstar
      have hdegU_le3 : ∀ x : Fin 13, deg U x ≤ 3 := by
        intro x
        obtain ⟨a₀, ha₀U, hxa₀⟩ := hstar x
        have hhit_pt : ∀ b ∈ inc U x, ∃ w ∈ a₀, w ∈ b := fun b hb => by
          have hbU := (mem_filter.mp hb).1
          obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit a₀ ha₀U b hbU (disjoint_iff_inter_eq_empty.mpr he))
          rw [mem_inter] at hw; exact ⟨w, hw.1, hw.2⟩
        let f : Block → Fin 13 := fun b => if h : b ∈ inc U x then Classical.choose (hhit_pt b h) else 0
        have hf_mem : ∀ b ∈ inc U x, f b ∈ a₀ := fun b hb => by
          dsimp only [f]; rw [dif_pos hb]; exact (Classical.choose_spec (hhit_pt b hb)).1
        have hf_inj : Set.InjOn f (inc U x : Set Block) := fun b₁ h1 b₂ h2 heq => by
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
          have hs1 : f b₁ ∈ a₀ ∧ f b₁ ∈ b₁ := by dsimp only [f]; rw [dif_pos h1']; exact Classical.choose_spec (hhit_pt b₁ h1')
          have hs2 : f b₂ ∈ a₀ ∧ f b₂ ∈ b₂ := by dsimp only [f]; rw [dif_pos h2']; exact Classical.choose_spec (hhit_pt b₂ h2')
          have hne : x ≠ f b₁ := fun h => hxa₀ (h ▸ hs1.1)
          exact pair_eq_block_of_card_le_one hU_inter hne (mem_filter.mp h1').1 (mem_filter.mp h2').1
            (mem_filter.mp h1').2 hs1.2 (mem_filter.mp h2').2 (heq ▸ hs2.2)
        exact (card_image_of_injOn hf_inj).symm.trans_le ((card_le_card (image_subset_iff.mpr hf_mem)).trans_eq (hH3_card3 a₀ (hU_sub_H3 ha₀U)))

      have hex_deg3 : ∃ x₀ : Fin 13, deg U x₀ = 3 := by
        obtain ⟨a₀, ha₀U⟩ := card_pos.mp (by omega : 0 < U.card)
        have hsub : U.erase a₀ ⊆ a₀.biUnion (fun x => (inc U x).erase a₀) := fun b hb => by
          have hne := ne_of_mem_erase hb; have hbU := mem_of_mem_erase hb
          obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit a₀ ha₀U b hbU (disjoint_iff_inter_eq_empty.mpr he))
          rw [mem_inter] at hw; exact mem_biUnion.mpr ⟨w, hw.1, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hbU, hw.2⟩⟩⟩
        have hge4 : 4 ≤ ∑ x ∈ a₀, (deg U x - 1) := by
          have h1 := (card_le_card hsub).trans card_biUnion_le
          rw [card_erase_of_mem ha₀U] at h1
          have heq : ∑ x ∈ a₀, ((inc U x).erase a₀).card = ∑ x ∈ a₀, (deg U x - 1) :=
            sum_congr rfl fun x hx => card_erase_of_mem (mem_filter.mpr ⟨ha₀U, hx⟩)
          rw [heq] at h1; omega
        by_contra hnone; push Not at hnone
        have hle3 : ∑ x ∈ a₀, (deg U x - 1) ≤ 3 := by
          calc ∑ x ∈ a₀, (deg U x - 1) ≤ ∑ _x ∈ a₀, 1 := sum_le_sum fun x _ => by
                  have := hdegU_le3 x; have := hnone x; omega
            _ = a₀.card := by simp
            _ = 3 := hH3_card3 a₀ (hU_sub_H3 ha₀U)
        omega
      obtain ⟨x₀, hx₀3⟩ := hex_deg3
      set S₀ := inc U x₀
      set F := insert x₀ (S₀.biUnion (fun a => a.erase x₀))
      have hS₀_pd : Set.PairwiseDisjoint (S₀ : Set Block) (fun a => a.erase x₀) :=
        pairwiseDisjoint_inc_erase hU_inter x₀
      have hF7 : F.card = 7 := by
        have hnot : x₀ ∉ S₀.biUnion (fun a => a.erase x₀) := by
          rw [mem_biUnion]; rintro ⟨a, _, hx⟩; exact (mem_erase.mp hx).1 rfl
        rw [card_insert_of_notMem hnot, card_biUnion hS₀_pd]
        have hpt : ∀ a ∈ S₀, (a.erase x₀).card = 2 := fun a ha => by
          rw [card_erase_of_mem (mem_filter.mp ha).2, hH3_card3 a (hU_sub_H3 (mem_filter.mp ha).1)]
        have hS₀3 : S₀.card = 3 := hx₀3
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hS₀3]

      have hU_sub_F : ∀ b ∈ U, b ⊆ F := by
        intro b hb
        by_cases hx₀b : x₀ ∈ b
        · intro w hw
          by_cases hwx : w = x₀
          · exact hwx ▸ mem_insert_self x₀ _
          · exact mem_insert_of_mem (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, hx₀b⟩, mem_erase.mpr ⟨hwx, hw⟩⟩)
        ·
          have hhitS₀ : ∀ a ∈ S₀, ∃ w ∈ a.erase x₀, w ∈ b := fun a ha => by
            obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit a (mem_filter.mp ha).1 b hb (disjoint_iff_inter_eq_empty.mpr he))
            rw [mem_inter] at hw; exact ⟨w, mem_erase.mpr ⟨fun h => hx₀b (h ▸ hw.2), hw.1⟩, hw.2⟩
          let g : Block → Fin 13 := fun a => if h : a ∈ S₀ then Classical.choose (hhitS₀ a h) else 0
          have hg_mem : ∀ a ∈ S₀, g a ∈ b ∩ F := fun a ha => by
            have hs : g a ∈ a.erase x₀ ∧ g a ∈ b := by dsimp only [g]; rw [dif_pos ha]; exact Classical.choose_spec (hhitS₀ a ha)
            exact mem_inter.mpr ⟨hs.2, mem_insert_of_mem (mem_biUnion.mpr ⟨a, ha, hs.1⟩)⟩
          have hg_inj : Set.InjOn g (S₀ : Set Block) := fun a₁ h1 a₂ h2 heq => by
            by_contra hne
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
            have hs1 : g a₁ ∈ a₁.erase x₀ := by dsimp only [g]; rw [dif_pos h1']; exact (Classical.choose_spec (hhitS₀ a₁ h1')).1
            have hs2 : g a₂ ∈ a₂.erase x₀ := by dsimp only [g]; rw [dif_pos h2']; exact (Classical.choose_spec (hhitS₀ a₂ h2')).1
            exact disjoint_left.mp (hS₀_pd h1 h2 hne) hs1 (heq ▸ hs2)
          have hge3 : 3 ≤ (b ∩ F).card := by
            have := (card_image_of_injOn hg_inj).symm.trans_le (card_le_card (image_subset_iff.mpr hg_mem))
            have hS₀3 : S₀.card = 3 := hx₀3
            rw [hS₀3] at this; exact this
          have heq : b ∩ F = b := eq_of_subset_of_card_le inter_subset_left (by rw [hH3_card3 b (hU_sub_H3 hb)]; omega)
          exact heq ▸ inter_subset_right

      have hHit4_ge2 : ∀ y ∈ Hit4, 2 ≤ (y ∩ F).card := by
        intro y hy
        by_contra hlt2
        have hle1 : (y ∩ F).card ≤ 1 := by omega
        have hhit_le3 : (U.filter (fun a => ¬ Disjoint y a)).card ≤ 3 := by
          rcases (by omega : (y ∩ F).card = 0 ∨ (y ∩ F).card = 1) with h0 | h1
          · have hemp : y ∩ F = ∅ := card_eq_zero.mp h0
            have : U.filter (fun a => ¬ Disjoint y a) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro a ha; rw [mem_filter] at ha
              obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
              rw [mem_inter] at hw; exact notMem_empty w (hemp ▸ mem_inter.mpr ⟨hw.1, hU_sub_F a ha.1 hw.2⟩)
            rw [this, card_empty]; omega
          · obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
            have hsub : U.filter (fun a => ¬ Disjoint y a) ⊆ inc U w := fun a ha => by
              rw [mem_filter] at ha
              obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
              rw [mem_inter] at hz
              have hzw : z = w := mem_singleton.mp (hw_eq ▸ mem_inter.mpr ⟨hz.1, hU_sub_F a ha.1 hz.2⟩)
              exact mem_filter.mpr ⟨ha.1, hzw ▸ hz.2⟩
            exact (card_le_card hsub).trans (hdegU_le3 w)
        have := (mem_filter.mp hy).2; omega
      have hdisj_UH : Disjoint U Hit4 := by
        rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
      have hpair_F := sum_pairs_in_subset (S := U ∪ Hit4) (fun a ha b hb hne => by
        have hsub : U ∪ Hit4 ⊆ H3 := union_subset hU_sub_H3 (fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1)
        exact hH3_inter a (hsub ha) b (hsub hb) hne) F
      rw [sum_union hdisj_UH, hF7] at hpair_F
      have hU_pairs : ∑ a ∈ U, (a ∩ F).card * ((a ∩ F).card - 1) = 6 * U.card := by
        have hpt : ∀ a ∈ U, (a ∩ F).card * ((a ∩ F).card - 1) = 6 := fun a ha => by
          rw [inter_eq_left.mpr (hU_sub_F a ha), hH3_card3 a (hU_sub_H3 ha)]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
      have hHit_pairs : 2 * Hit4.card ≤ ∑ y ∈ Hit4, (y ∩ F).card * ((y ∩ F).card - 1) := by
        calc 2 * Hit4.card = ∑ _y ∈ Hit4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ Hit4, (y ∩ F).card * ((y ∩ F).card - 1) := sum_le_sum fun y hy => by
              have h2 := hHit4_ge2 y hy
              exact Nat.mul_le_mul h2 (by omega : 1 ≤ (y ∩ F).card - 1)
      by_cases hU6 : 6 ≤ U.card
      ·
        omega
      ·
        have hU5eq : U.card = 5 := by omega

        have hnot_deg3 : ∀ z ∈ F, deg U z = 3 → ∀ y ∈ Hit4, z ∉ y := by
          intro z hzF hz3 y hy hzy
          have hFz : insert z ((inc U z).biUnion (fun a => a.erase z)) = F := by
            apply eq_of_subset_of_card_le
            · refine insert_subset hzF (biUnion_subset.mpr fun a ha => ?_)
              exact (erase_subset z a).trans (hU_sub_F a (mem_filter.mp ha).1)
            · have hnotz : z ∉ (inc U z).biUnion (fun a => a.erase z) := by
                rw [mem_biUnion]; rintro ⟨a, _, hw⟩; exact (mem_erase.mp hw).1 rfl
              rw [card_insert_of_notMem hnotz, card_biUnion (pairwiseDisjoint_inc_erase hU_inter z)]
              have hpt : ∀ a ∈ inc U z, (a.erase z).card = 2 := fun a ha => by
                rw [card_erase_of_mem (mem_filter.mp ha).2, hH3_card3 a (hU_sub_H3 (mem_filter.mp ha).1)]
              have hz3' : (inc U z).card = 3 := hz3
              rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hz3', hF7]
          obtain ⟨w, hw, hwz⟩ := exists_mem_ne (by have := hHit4_ge2 y hy; omega : 1 < (y ∩ F).card) z
          rw [mem_inter] at hw
          have hw_bi : w ∈ (inc U z).biUnion (fun a => a.erase z) := by
            have := hFz.symm ▸ hw.2; rw [mem_insert] at this; exact this.resolve_left hwz
          rw [mem_biUnion] at hw_bi; obtain ⟨a, ha, hwa⟩ := hw_bi
          have haU := (mem_filter.mp ha).1; have hyH3 := (mem_sdiff.mp (mem_filter.mp hy).1).1
          have heq : y = a := pair_eq_block_of_card_le_one hH3_inter hwz.symm hyH3 (hU_sub_H3 haU)
            hzy hw.1 (mem_filter.mp ha).2 (mem_of_mem_erase hwa)
          exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (heq ▸ haU)

        have hrem2 : (U \ S₀).card = 2 := by
          have hS₀sub : S₀ ⊆ U := filter_subset _ U
          have hS₀3 : S₀.card = 3 := hx₀3
          rw [card_sdiff, inter_eq_left.mpr hS₀sub, hU5eq, hS₀3]
        obtain ⟨b₁, b₂, hb12, hrem_eq⟩ := card_eq_two.mp hrem2
        have hb₁R : b₁ ∈ U \ S₀ := hrem_eq.symm ▸ mem_insert_self b₁ {b₂}
        have hb₂R : b₂ ∈ U \ S₀ := hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b₂)
        have hb₁U : b₁ ∈ U := (mem_sdiff.mp hb₁R).1; have hb₂U : b₂ ∈ U := (mem_sdiff.mp hb₂R).1
        have hx₀b1 : x₀ ∉ b₁ := fun h => (mem_sdiff.mp hb₁R).2 (mem_filter.mpr ⟨hb₁U, h⟩)
        have hx₀b2 : x₀ ∉ b₂ := fun h => (mem_sdiff.mp hb₂R).2 (mem_filter.mpr ⟨hb₂U, h⟩)

        obtain ⟨x₁, hx₁⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit b₁ hb₁U b₂ hb₂U (disjoint_iff_inter_eq_empty.mpr he))
        rw [mem_inter] at hx₁
        have hx₁0 : x₁ ≠ x₀ := fun h => hx₀b1 (h ▸ hx₁.1)
        have hx₁F : x₁ ∈ F := hU_sub_F b₁ hb₁U hx₁.1
        have hx₁_bi : x₁ ∈ S₀.biUnion (fun a => a.erase x₀) := (mem_insert.mp hx₁F).resolve_left hx₁0
        rw [mem_biUnion] at hx₁_bi; obtain ⟨a_s, hasS₀, hx₁as⟩ := hx₁_bi
        have hasU : a_s ∈ U := (mem_filter.mp hasS₀).1
        have hx₀as : x₀ ∈ a_s := (mem_filter.mp hasS₀).2
        have hx₁_deg3 : deg U x₁ = 3 := by
          have hsub3 : ({a_s, b₁, b₂} : Space) ⊆ inc U x₁ := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hasU, mem_of_mem_erase hx₁as⟩
            · exact mem_filter.mpr ⟨hb₁U, hx₁.1⟩
            · exact mem_filter.mpr ⟨hb₂U, hx₁.2⟩
          have ha_ne1 : a_s ≠ b₁ := fun h => hx₀b1 (h ▸ hx₀as)
          have ha_ne2 : a_s ≠ b₂ := fun h => hx₀b2 (h ▸ hx₀as)
          have hc3 : ({a_s, b₁, b₂} : Space).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp only [mem_singleton]; exact hb12
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha_ne1, ha_ne2⟩
          have hle3 : (inc U x₁).card ≤ 3 := hdegU_le3 x₁
          have hge3 := hc3 ▸ card_le_card hsub3; rw [deg]; omega

        have has_er2 : (a_s.erase x₀).card = 2 := by rw [card_erase_of_mem hx₀as, hH3_card3 a_s (hU_sub_H3 hasU)]
        obtain ⟨o, ho_er, hox1⟩ := exists_mem_ne (by omega : 1 < (a_s.erase x₀).card) x₁
        have hox0 : o ≠ x₀ := (mem_erase.mp ho_er).1
        have ho_as : o ∈ a_s := mem_of_mem_erase ho_er
        have hoF : o ∈ F := hU_sub_F a_s hasU ho_as
        have ho_deg1 : deg U o = 1 := by
          have hsub1 : inc U o ⊆ {a_s} := by
            intro a ha; rw [mem_singleton]; rw [inc, mem_filter] at ha
            by_cases haS : a ∈ S₀
            · exact pair_eq_block_of_card_le_one hU_inter hox0 ha.1 hasU ha.2 (mem_filter.mp haS).2 ho_as hx₀as
            · have haR : a ∈ U \ S₀ := mem_sdiff.mpr ⟨ha.1, haS⟩
              rw [hrem_eq, mem_insert, mem_singleton] at haR
              rcases haR with rfl | rfl
              · exact pair_eq_block_of_card_le_one hU_inter hox1 ha.1 hasU ha.2 hx₁.1 ho_as (mem_of_mem_erase hx₁as)
              · exact pair_eq_block_of_card_le_one hU_inter hox1 ha.1 hasU ha.2 hx₁.2 ho_as (mem_of_mem_erase hx₁as)
          have hge1 : 1 ≤ (inc U o).card := card_pos.mpr ⟨a_s, mem_filter.mpr ⟨hasU, ho_as⟩⟩
          have hle1 := (card_le_card hsub1).trans_eq (card_singleton a_s); rw [deg]; omega

        set F'' := F \ {x₀, x₁, o}
        have hF''4 : F''.card = 4 := by
          have hsub3 : ({x₀, x₁, o} : Block) ⊆ F := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact mem_insert_self w _
            · exact hx₁F
            · exact hoF
          have hc3 : ({x₀, x₁, o} : Block).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp only [mem_singleton]; exact hox1.symm
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hx₁0.symm, hox0.symm⟩
          rw [card_sdiff, inter_eq_left.mpr hsub3, hF7, hc3]

        have hU_er_in_F'' : ∀ a ∈ U.erase a_s, (a ∩ F'').card = 2 := by
          intro a ha
          have hane := ne_of_mem_erase ha; have haU := mem_of_mem_erase ha
          have ho_not : o ∉ a := fun hoa => hane (by
            have hsub1 : inc U o = {a_s} := by
              obtain ⟨u, hu⟩ := card_eq_one.mp ho_deg1
              have h1 : a_s ∈ ({u} : Space) := hu ▸ mem_filter.mpr ⟨hasU, ho_as⟩
              rw [mem_singleton] at h1; rw [hu, h1]
            exact mem_singleton.mp (hsub1 ▸ mem_filter.mpr ⟨haU, hoa⟩))
          by_cases haS : a ∈ S₀
          · have hx₁_not : x₁ ∉ a := fun h1 => hane (pair_eq_block_of_card_le_one hU_inter hx₁0 haU hasU
              h1 (mem_filter.mp haS).2 (mem_of_mem_erase hx₁as) hx₀as)
            have heq : a ∩ F'' = a.erase x₀ := by
              ext w; simp only [F'', mem_inter, mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
              constructor
              · rintro ⟨hwa, _, h1, _, _⟩; exact ⟨h1, hwa⟩
              · rintro ⟨hwx, hwa⟩; exact ⟨hwa, hU_sub_F a haU hwa, hwx, fun h => hx₁_not (h ▸ hwa), fun h => ho_not (h ▸ hwa)⟩
            rw [heq, card_erase_of_mem (mem_filter.mp haS).2, hH3_card3 a (hU_sub_H3 haU)]
          · have haR : a ∈ U \ S₀ := mem_sdiff.mpr ⟨haU, haS⟩
            rw [hrem_eq, mem_insert, mem_singleton] at haR
            have hx₀_not : x₀ ∉ a := fun h => haS (mem_filter.mpr ⟨haU, h⟩)
            have hx₁_in : x₁ ∈ a := by rcases haR with rfl | rfl; exact hx₁.1; exact hx₁.2
            have heq : a ∩ F'' = a.erase x₁ := by
              ext w; simp only [F'', mem_inter, mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
              constructor
              · rintro ⟨hwa, _, _, h2, _⟩; exact ⟨h2, hwa⟩
              · rintro ⟨hwx, hwa⟩; exact ⟨hwa, hU_sub_F a haU hwa, fun h => hx₀_not (h ▸ hwa), hwx, fun h => ho_not (h ▸ hwa)⟩
            rw [heq, card_erase_of_mem hx₁_in, hH3_card3 a (hU_sub_H3 haU)]

        have hHit4_F'' : ∀ y ∈ Hit4, 2 ≤ (y ∩ F'').card := by
          intro y hy
          have hx₀y : x₀ ∉ y := hnot_deg3 x₀ (mem_insert_self x₀ _) hx₀3 y hy
          have hx₁y : x₁ ∉ y := hnot_deg3 x₁ hx₁F hx₁_deg3 y hy
          have hsub : y ∩ F ⊆ insert o (y ∩ F'') := fun w hw => by
            rw [mem_inter] at hw; by_cases hwo : w = o
            · rw [hwo]; exact mem_insert_self o _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hw.1, mem_sdiff.mpr ⟨hw.2, by
                simp only [mem_insert, mem_singleton, not_or]
                exact ⟨fun h => hx₀y (h ▸ hw.1), fun h => hx₁y (h ▸ hw.1), hwo⟩⟩⟩)
          by_contra hlt2
          have hge2 := hHit4_ge2 y hy
          have h1 : (y ∩ F'').card = 1 := by
            have := (card_le_card hsub).trans (card_insert_le o (y ∩ F'')); omega
          obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1
          have hz_in : z ∈ y ∩ F'' := hz_eq.symm ▸ mem_singleton_self z
          rw [mem_inter] at hz_in
          have hzF : z ∈ F := (mem_sdiff.mp hz_in.2).1
          have hz_deg2 : deg U z ≤ 2 := by
            have hle3 := hdegU_le3 z
            have hne3 : deg U z ≠ 3 := fun h3 => hnot_deg3 z hzF h3 y hy hz_in.1
            omega

          have hsub_hit : U.filter (fun a => ¬ Disjoint y a) ⊆ inc U o ∪ inc U z := fun a ha => by
            rw [mem_filter] at ha
            obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
            rw [mem_inter] at hw
            have hw1 : w ∈ insert o (y ∩ F'') := hsub (mem_inter.mpr ⟨hw.1, hU_sub_F a ha.1 hw.2⟩)
            rw [hz_eq, mem_insert, mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact mem_union_left _ (mem_filter.mpr ⟨ha.1, hw.2⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨ha.1, hw.2⟩)
          have hle3 := (card_le_card hsub_hit).trans (card_union_le _ _)
          have hge4 := (mem_filter.mp hy).2
          rw [deg] at ho_deg1 hz_deg2; omega

        have hpair_F'' := sum_pairs_in_subset (S := U ∪ Hit4) (fun a ha b hb hne => by
          have hsub : U ∪ Hit4 ⊆ H3 := union_subset hU_sub_H3 (fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1)
          exact hH3_inter a (hsub ha) b (hsub hb) hne) F''
        rw [sum_union hdisj_UH, hF''4] at hpair_F''
        have hU_ge8 : 8 ≤ ∑ a ∈ U, (a ∩ F'').card * ((a ∩ F'').card - 1) := by
          have hsub := sum_le_sum_of_subset_of_nonneg (f := fun a => (a ∩ F'').card * ((a ∩ F'').card - 1))
            (erase_subset a_s U) (fun _ _ _ => Nat.zero_le _)
          have heq8 : ∑ a ∈ U.erase a_s, (a ∩ F'').card * ((a ∩ F'').card - 1) = 8 := by
            have hpt : ∀ a ∈ U.erase a_s, (a ∩ F'').card * ((a ∩ F'').card - 1) = 2 := fun a ha => by
              rw [hU_er_in_F'' a ha]
            rw [sum_congr rfl hpt, sum_const, smul_eq_mul, card_erase_of_mem hasU, hU5eq]
          exact heq8.symm.trans_le hsub
        have hHit_ge : 2 * Hit4.card ≤ ∑ y ∈ Hit4, (y ∩ F'').card * ((y ∩ F'').card - 1) := by
          calc 2 * Hit4.card = ∑ _y ∈ Hit4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ y ∈ Hit4, (y ∩ F'').card * ((y ∩ F'').card - 1) := sum_le_sum fun y hy => by
                have h2 := hHit4_F'' y hy
                exact Nat.mul_le_mul h2 (by omega : 1 ≤ (y ∩ F'').card - 1)
        omega

  set Parts : Finset Space := H45.image singleton ∪ (M ∪ U.image singleton)
  have hParts_le : Parts.card ≤ 13 := by
    have h1 := card_union_le (H45.image (singleton : Block → Space)) (M ∪ U.image (singleton : Block → Space))
    have h2 := card_union_le M (U.image (singleton : Block → Space))
    have h3 : (H45.image (singleton : Block → Space)).card ≤ H45.card := card_image_le
    have h4 : (U.image (singleton : Block → Space)).card ≤ U.card := card_image_le
    dsimp only [Parts]; omega
  have hParts_pd : Set.PairwiseDisjoint (Parts : Set Space) id := by
    have hdisj_MU : ∀ P ∈ M, ∀ a ∈ U, Disjoint P {a} := fun P hP a ha => by
      rw [disjoint_singleton_right]; exact fun h => (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨P, hP, h⟩)
    have hdisj_H45 : ∀ b ∈ H45, ∀ Q ∈ M ∪ U.image singleton, Disjoint ({b} : Space) Q := fun b hb Q hQ => by
      rw [disjoint_singleton_left]; intro hbQ
      have hbH3 : b ∈ H3 := by
        rw [mem_union] at hQ
        rcases hQ with hQM | hQU
        · exact (hP_spec Q hQM).1 hbQ
        · obtain ⟨u, huU, rfl⟩ := mem_image.mp hQU; exact (mem_singleton.mp hbQ) ▸ sdiff_subset huU
      exact disjoint_left.mp hsplit.2 hbH3 hb
    intro P hP Q hQ hPQ
    rw [mem_coe, mem_union] at hP hQ
    rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
    · obtain ⟨b₁, _, rfl⟩ := mem_image.mp hP1; obtain ⟨b₂, _, rfl⟩ := mem_image.mp hQ1
      exact disjoint_singleton.mpr fun h => hPQ (congrArg singleton h)
    · obtain ⟨b₁, hb1, rfl⟩ := mem_image.mp hP1; exact hdisj_H45 b₁ hb1 Q hQ2
    · obtain ⟨b₂, hb2, rfl⟩ := mem_image.mp hQ1; exact (hdisj_H45 b₂ hb2 P hP2).symm
    · rw [mem_union] at hP2 hQ2
      rcases hP2 with hPM | hPU <;> rcases hQ2 with hQM | hQU
      · exact hM_pd hPM hQM hPQ
      · obtain ⟨u, huU, rfl⟩ := mem_image.mp hQU; exact hdisj_MU P hPM u huU
      · obtain ⟨u, huU, rfl⟩ := mem_image.mp hPU; exact (hdisj_MU Q hQM u huU).symm
      · obtain ⟨u₁, _, rfl⟩ := mem_image.mp hPU; obtain ⟨u₂, _, rfl⟩ := mem_image.mp hQU
        exact disjoint_singleton.mpr fun h => hPQ (congrArg singleton h)

  let e := Parts.equivFin
  let idx : Space → Fin 13 := fun P => if h : P ∈ Parts then ⟨(e ⟨P, h⟩).val, by have := (e ⟨P, h⟩).isLt; omega⟩ else 0
  have hidx_inj : Set.InjOn idx (Parts : Set Space) := fun P hP Q hQ heq => by
    have hP' := mem_coe.mp hP; have hQ' := mem_coe.mp hQ
    dsimp only [idx] at heq; rw [dif_pos hP', dif_pos hQ'] at heq
    have hval : (e ⟨P, hP'⟩).val = (e ⟨Q, hQ'⟩).val := congrArg (Fin.val : Fin 13 → ℕ) heq
    exact congrArg Subtype.val (e.injective (Fin.ext hval))
  have hcov : ∀ b ∈ L3 L, ∃ P ∈ Parts, b ∈ P := fun b hb => by
    rw [← hsplit.1, mem_union] at hb
    rcases hb with hbH3 | hbH45
    · by_cases hbV : b ∈ V
      · obtain ⟨P, hPM, hbP⟩ := mem_biUnion.mp hbV
        exact ⟨P, mem_union_right _ (mem_union_left _ hPM), hbP⟩
      · exact ⟨{b}, mem_union_right _ (mem_union_right _ (mem_image_of_mem singleton (mem_sdiff.mpr ⟨hbH3, hbV⟩))),
          mem_singleton_self b⟩
    · exact ⟨{b}, mem_union_left _ (mem_image_of_mem singleton hbH45), mem_singleton_self b⟩
  let partOf : Block → Space := fun b => if h : b ∈ L3 L then Classical.choose (hcov b h) else ∅
  have hpart_spec : ∀ b ∈ L3 L, partOf b ∈ Parts ∧ b ∈ partOf b := fun b hb => by
    dsimp only [partOf]; rw [dif_pos hb]; exact Classical.choose_spec (hcov b hb)
  have hpart_uniq : ∀ b ∈ L3 L, ∀ P ∈ Parts, b ∈ P → partOf b = P := fun b hb P hP hbP => by
    by_contra hne
    exact disjoint_left.mp (hParts_pd (hpart_spec b hb).1 hP hne) (hpart_spec b hb).2 hbP
  let c : Block → Fin 13 := fun b => idx (partOf b)
  refine ⟨c, ?_, ?_, ?_⟩
  ·
    intro a ha b hb hne hint heq
    have hPeq : partOf a = partOf b := hidx_inj (hpart_spec a ha).1 (hpart_spec b hb).1 heq
    have hPa := (hpart_spec a ha).1; have haP := (hpart_spec a ha).2; have hbP := hPeq ▸ (hpart_spec b hb).2
    rw [mem_union] at hPa
    rcases hPa with h1 | h2
    · obtain ⟨u, _, hu⟩ := mem_image.mp h1; rw [← hu, mem_singleton] at haP hbP; exact hne (haP.trans hbP.symm)
    · rw [mem_union] at h2
      rcases h2 with hPM | hPU
      · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp ((hP_spec _ hPM).2.2 a haP b hbP hne)) hint
      · obtain ⟨u, _, hu⟩ := mem_image.mp hPU; rw [← hu, mem_singleton] at haP hbP; exact hne (haP.trans hbP.symm)
  ·
    intro γ
    by_cases hex : ∃ a ∈ L3 L, c a = γ
    · obtain ⟨a, ha, hca⟩ := hex
      have hsub : (L3 L).filter (fun b => c b = γ) ⊆ partOf a := fun b hb => by
        rw [mem_filter] at hb
        have hPeq : partOf b = partOf a := hidx_inj (hpart_spec b hb.1).1 (hpart_spec a ha).1 (hb.2.trans hca.symm)
        exact hPeq ▸ (hpart_spec b hb.1).2
      have hP2 : (partOf a).card ≤ 2 := by
        have hPa := (hpart_spec a ha).1; rw [mem_union] at hPa
        rcases hPa with h1 | h2
        · obtain ⟨u, _, hu⟩ := mem_image.mp h1; rw [← hu, card_singleton]; omega
        · rw [mem_union] at h2
          rcases h2 with hPM | hPU
          · exact (hP_spec _ hPM).2.1.le
          · obtain ⟨u, _, hu⟩ := mem_image.mp hPU; rw [← hu, card_singleton]; omega
      exact (card_le_card hsub).trans hP2
    · push Not at hex
      have hemp : (L3 L).filter (fun b => c b = γ) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro b hb; rw [mem_filter] at hb; exact hex b hb.1 hb.2
      rw [hemp, card_empty]; omega
  ·
    intro b hb hb4
    have hbH45 : b ∈ H45 := mem_filter.mpr ⟨(mem_filter.mp hb).1, hb4⟩
    have hPeq : partOf b = {b} := hpart_uniq b hb {b} (mem_union_left _ (mem_image_of_mem singleton hbH45)) (mem_singleton_self b)
    have hsub : (L3 L).filter (fun a => c a = c b) ⊆ {b} := fun a ha => by
      rw [mem_filter] at ha
      have : partOf a = partOf b := hidx_inj (hpart_spec a ha.1).1 (hpart_spec b hb).1 ha.2
      exact hPeq ▸ (this ▸ (hpart_spec a ha.1).2)
    have hge1 : 1 ≤ ((L3 L).filter (fun a => c a = c b)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
    have hle1 := (card_le_card hsub).trans_eq (card_singleton b); omega

def pair2Cost (s : ℕ) : ℕ :=
  if s ≤ 2 then 0 else if s = 3 then 2 else if s = 4 then 4 else if s = 5 then 8 else 12

lemma pair2Cost_mono {a b : ℕ} (h : a ≤ b) : pair2Cost a ≤ pair2Cost b := by
  unfold pair2Cost; split_ifs <;> omega

lemma bounded6_pair2Cost_bound {L : Space} {c : Block → Fin 13}
    (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c) (X : Block) :
    (∀ γ : Fin 13, (X.filter (fun u => γ ∈ U3 L c u)).card ≤ 6) ∧
    ∑ γ : Fin 13, pair2Cost (X.filter (fun u => γ ∈ U3 L c u)).card ≤ X.card * (X.card - 1) := by
  have hM_card : ∀ γ : Fin 13,
      (X.filter (fun u => γ ∈ U3 L c u)).card =
      ∑ b ∈ (L3 L).filter (fun a => c a = γ), (b ∩ X).card := by
    intro γ
    set Mγ := (L3 L).filter (fun a => c a = γ)
    have hbi : X.filter (fun u => γ ∈ U3 L c u) = Mγ.biUnion (fun b => b ∩ X) := by
      ext u; simp only [U3, inc, Mγ, mem_filter, mem_biUnion, mem_image, mem_inter]
      constructor
      · rintro ⟨huX, ⟨b, ⟨hbL3, hub⟩, hcb⟩⟩; exact ⟨b, ⟨hbL3, hcb⟩, hub, huX⟩
      · rintro ⟨b, ⟨hbL3, hcb⟩, hub, huX⟩; exact ⟨huX, b, ⟨hbL3, hub⟩, hcb⟩
    have hpd : Set.PairwiseDisjoint (Mγ : Set Block) (fun b => b ∩ X) := fun a ha b hb hne => by
      dsimp only [Function.onFun]; rw [disjoint_left]; intro u hua hub
      rw [mem_inter] at hua hub
      have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
      exact hb6.1 a ha'.1 b hb'.1 hne ⟨u, mem_inter.mpr ⟨hua.1, hub.1⟩⟩ (ha'.2.trans hb'.2.symm)
    rw [hbi, card_biUnion hpd]
  have hper_γ : ∀ γ : Fin 13,
      (X.filter (fun u => γ ∈ U3 L c u)).card ≤ 6 ∧
      pair2Cost (X.filter (fun u => γ ∈ U3 L c u)).card ≤
        ∑ b ∈ (L3 L).filter (fun a => c a = γ), (b ∩ X).card * ((b ∩ X).card - 1) := by
    intro γ
    rw [hM_card γ]
    set Mγ := (L3 L).filter (fun a => c a = γ)
    have hle2 : Mγ.card ≤ 2 := hb6.2.1 γ
    rcases (by omega : Mγ.card = 0 ∨ Mγ.card = 1 ∨ Mγ.card = 2) with h0 | h1 | h2
    · rw [card_eq_zero.mp h0, sum_empty, sum_empty]; exact ⟨by omega, by simp [pair2Cost]⟩
    · obtain ⟨b, hb_eq⟩ := card_eq_one.mp h1
      have hbL3 : b ∈ L3 L := (mem_filter.mp (hb_eq.symm ▸ mem_singleton_self b)).1
      have h5 : (b ∩ X).card ≤ 5 := (card_le_card inter_subset_left).trans (hmax b (mem_filter.mp hbL3).1)
      rw [hb_eq, sum_singleton, sum_singleton]
      refine ⟨by omega, ?_⟩
      have haux : ∀ s ≤ 5, pair2Cost s ≤ s * (s - 1) := by intro s hs; interval_cases s <;> decide
      exact haux _ h5
    · obtain ⟨b₁, b₂, hne, hM_eq⟩ := card_eq_two.mp h2
      have h1in : b₁ ∈ Mγ := hM_eq.symm ▸ mem_insert_self b₁ {b₂}
      have h2in : b₂ ∈ Mγ := hM_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b₂)
      have hb1L3 : b₁ ∈ L3 L := (mem_filter.mp h1in).1
      have hb2L3 : b₂ ∈ L3 L := (mem_filter.mp h2in).1
      have h1c3 : b₁.card = 3 := by
        have hge3 := (mem_filter.mp hb1L3).2
        by_contra hne3
        have h1eq := hb6.2.2 b₁ hb1L3 (by omega)
        have : Mγ.card = 1 := by rw [(mem_filter.mp h1in).2] at h1eq; exact h1eq
        omega
      have h2c3 : b₂.card = 3 := by
        have hge3 := (mem_filter.mp hb2L3).2
        by_contra hne3
        have h2eq := hb6.2.2 b₂ hb2L3 (by omega)
        have : Mγ.card = 1 := by rw [(mem_filter.mp h2in).2] at h2eq; exact h2eq
        omega
      have hs1 : (b₁ ∩ X).card ≤ 3 := (card_le_card inter_subset_left).trans_eq h1c3
      have hs2 : (b₂ ∩ X).card ≤ 3 := (card_le_card inter_subset_left).trans_eq h2c3
      rw [hM_eq, sum_pair hne, sum_pair hne]
      refine ⟨by omega, ?_⟩
      have haux : ∀ s₁ ≤ 3, ∀ s₂ ≤ 3, pair2Cost (s₁ + s₂) ≤ s₁ * (s₁ - 1) + s₂ * (s₂ - 1) := by
        intro s₁ hs₁ s₂ hs₂; interval_cases s₁ <;> interval_cases s₂ <;> decide
      exact haux _ hs1 _ hs2
  refine ⟨fun γ => (hper_γ γ).1, ?_⟩
  calc ∑ γ : Fin 13, pair2Cost (X.filter (fun u => γ ∈ U3 L c u)).card
      ≤ ∑ γ : Fin 13, ∑ b ∈ (L3 L).filter (fun a => c a = γ), (b ∩ X).card * ((b ∩ X).card - 1) :=
        sum_le_sum fun γ _ => (hper_γ γ).2
    _ = ∑ b ∈ L3 L, (b ∩ X).card * ((b ∩ X).card - 1) :=
        sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ ≤ X.card * (X.card - 1) := sum_pairs_in_subset
        (fun a ha b hb hne => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne) X

lemma hall_color_star (N : Block) (F : Finset (Fin 13)) (Blk : Fin 13 → Finset (Fin 13))
    (hHall : ∀ T ⊆ N, T.Nonempty → (F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)).card + T.card ≤ F.card) :
    ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧ ∀ u ∈ N, f u ∈ F ∧ f u ∉ Blk u := by
  let avail : {u // u ∈ N} → Finset (Fin 13) := fun u => F \ Blk u.val
  have hcond : ∀ s : Finset {u // u ∈ N}, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases hs : s.Nonempty
    · set T : Block := s.image Subtype.val
      have hTsub : T ⊆ N := image_subset_iff.mpr fun u _ => u.property
      have hTcard : T.card = s.card := card_image_of_injective s Subtype.val_injective
      have hTne : T.Nonempty := hs.image Subtype.val
      have hcompl : F \ (s.biUnion avail) ⊆ F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u) := by
        intro γ hγ; rw [mem_sdiff] at hγ
        refine mem_filter.mpr ⟨hγ.1, fun u huT => ?_⟩
        obtain ⟨x, hxs, rfl⟩ := mem_image.mp huT
        by_contra hnb
        exact hγ.2 (mem_biUnion.mpr ⟨x, hxs, mem_sdiff.mpr ⟨hγ.1, hnb⟩⟩)
      have hsubF : s.biUnion avail ⊆ F := biUnion_subset.mpr fun _ _ => sdiff_subset
      have hsd : (F \ s.biUnion avail).card = F.card - (s.biUnion avail).card := by
        rw [card_sdiff, inter_eq_left.mpr hsubF]
      have hleF := card_le_card hsubF
      have h1 := card_le_card hcompl
      have h2 := hHall T hTsub hTne
      omega
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]; exact Nat.zero_le _
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hcond
  refine ⟨fun u => if h : u ∈ N then g ⟨u, h⟩ else 0, ?_, ?_⟩
  · intro u hu v hv heq
    have hu' := mem_coe.mp hu; have hv' := mem_coe.mp hv
    dsimp only at heq; rw [dif_pos hu', dif_pos hv'] at heq
    exact congrArg Subtype.val (hginj heq)
  · intro u hu; dsimp only; rw [dif_pos hu]; exact mem_sdiff.mp (hgmem ⟨u, hu⟩)

lemma blockers_0prev_le {L : Space} {c : Block → Fin 13}
    (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
    {T : Block} (hTne : T.Nonempty) (hdeg5 : ∀ u ∈ T, deg (L3 L) u ≤ 5) :
    let K := (univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)
    (T.card ≤ 2 → K.card ≤ 5) ∧
    (T.card = 3 ∨ T.card = 4 → K.card ≤ 3) ∧
    (T.card = 5 ∨ T.card = 6 → K.card ≤ 2) ∧
    (7 ≤ T.card → K.card = 0) := by
  intro K
  have hpb := bounded6_pair2Cost_bound hL hmax hb6 T
  have hK_hit : ∀ γ ∈ K, (T.filter (fun u => γ ∈ U3 L c u)).card = T.card := fun γ hγ => by
    rw [filter_true_of_mem fun u hu => (mem_filter.mp hγ).2 u hu]
  have hcost : K.card * pair2Cost T.card ≤ T.card * (T.card - 1) := by
    calc K.card * pair2Cost T.card
        = ∑ _γ ∈ K, pair2Cost T.card := by rw [sum_const, smul_eq_mul]
      _ = ∑ γ ∈ K, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := sum_congr rfl fun γ hγ => by rw [hK_hit γ hγ]
      _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ K) (fun _ _ _ => Nat.zero_le _)
      _ ≤ T.card * (T.card - 1) := hpb.2
  refine ⟨fun _ => ?_, fun h34 => ?_, fun h56 => ?_, fun h7 => ?_⟩
  · obtain ⟨u, hu⟩ := hTne
    have hsub : K ⊆ U3 L c u := fun γ hγ => (mem_filter.mp hγ).2 u hu
    exact (card_le_card hsub).trans ((card_U3_eq hb6.1 u).le.trans (hdeg5 u hu))
  · rcases h34 with h3 | h4
    · rw [h3] at hcost; norm_num [pair2Cost] at hcost; omega
    · rw [h4] at hcost; norm_num [pair2Cost] at hcost; omega
  · rcases h56 with h5 | h6
    · rw [h5] at hcost; norm_num [pair2Cost] at hcost; omega
    · rw [h6] at hcost; norm_num [pair2Cost] at hcost; omega
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro γ hγ; have := hpb.1 γ; rw [hK_hit γ hγ] at this; omega

lemma hall_step1_pass {L : Space} {c : Block → Fin 13}
    (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
    (N : Block) (F : Finset (Fin 13)) (hdeg5 : ∀ u ∈ N, deg (L3 L) u ≤ 5)
    (hNF : N.card ≤ F.card) (hF : 8 ≤ F.card ∨ (7 ≤ F.card ∧ N.card ≤ 5)) :
    ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧ ∀ u ∈ N, f u ∈ F ∧ f u ∉ U3 L c u := by
  apply hall_color_star N F (U3 L c)
  intro T hTN hTne
  have hb := blockers_0prev_le hL hmax hb6 hTne (fun u hu => hdeg5 u (hTN hu))
  have hle : (F.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)).card ≤
      ((univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)).card :=
    card_le_card (filter_subset_filter _ (subset_univ F))
  have hTNc := card_le_card hTN
  by_cases h7 : 7 ≤ T.card
  · have h0 := hb.2.2.2 h7; omega
  · have h12 := hb.1; have h34 := hb.2.1; have h56 := hb.2.2.1; omega

lemma hall_step1_forbid1_pass {L : Space} {c : Block → Fin 13}
    (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
    (N : Block) (F : Finset (Fin 13)) (u₀ γ₀ : Fin 13)
    (hdeg5 : ∀ u ∈ N, deg (L3 L) u ≤ 5)
    (hreg : (7 ≤ F.card ∧ N.card ≤ 4) ∨ (8 ≤ F.card ∧ N.card ≤ 5) ∨ (9 ≤ F.card ∧ N.card ≤ 6)) :
    ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧
      ∀ u ∈ N, f u ∈ F ∧ f u ∉ (if u = u₀ then insert γ₀ (U3 L c u) else U3 L c u) := by
  let Blk : Fin 13 → Finset (Fin 13) := fun u => if u = u₀ then insert γ₀ (U3 L c u) else U3 L c u
  apply hall_color_star N F Blk
  intro T hTN hTne
  have hT6 : T.card ≤ 6 := (card_le_card hTN).trans (by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
  have hF7 : 7 ≤ F.card := by rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  set KF := F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)
  have hpb := bounded6_pair2Cost_bound hL hmax hb6 T

  have hKer_hit : ∀ γ ∈ KF.erase γ₀, (T.filter (fun u => γ ∈ U3 L c u)).card = T.card := fun γ hγ => by
    rw [filter_true_of_mem]; intro u hu
    have h1 := (mem_filter.mp (mem_of_mem_erase hγ)).2 u hu
    dsimp only [Blk] at h1; split_ifs at h1
    · exact (mem_insert.mp h1).resolve_left (ne_of_mem_erase hγ)
    · exact h1
  have hcost_ge4 : ∀ (t : ℕ), T.card = t → 4 ≤ t →
      (if γ₀ ∈ KF then pair2Cost (t - 1) + (KF.card - 1) * pair2Cost t else KF.card * pair2Cost t) ≤ t * (t - 1) := by
    intro t ht ht4
    by_cases hγ₀ : γ₀ ∈ KF
    · rw [if_pos hγ₀]
      have hγ0_ge : t - 1 ≤ (T.filter (fun u => γ₀ ∈ U3 L c u)).card := by
        have hsub : T.erase u₀ ⊆ T.filter (fun u => γ₀ ∈ U3 L c u) := fun u hu => by
          have h := (mem_filter.mp hγ₀).2 u (mem_of_mem_erase hu)
          dsimp only [Blk] at h; rw [if_neg (ne_of_mem_erase hu)] at h
          exact mem_filter.mpr ⟨mem_of_mem_erase hu, h⟩
        have h1 := card_le_card hsub; have h2 := pred_card_le_card_erase (s := T) (a := u₀); omega
      have hsum : pair2Cost (T.filter (fun u => γ₀ ∈ U3 L c u)).card +
          ∑ γ ∈ KF.erase γ₀, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card ≤ t * (t - 1) := by
        rw [add_sum_erase KF (fun γ => pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card) hγ₀]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ KF) (fun _ _ _ => Nat.zero_le _)).trans (ht ▸ hpb.2)
      have heq : ∑ γ ∈ KF.erase γ₀, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card = (KF.erase γ₀).card * pair2Cost t := by
        rw [sum_congr rfl fun γ hγ => by rw [hKer_hit γ hγ, ht], sum_const, smul_eq_mul]
      have hmono := pair2Cost_mono hγ0_ge
      rw [heq, card_erase_of_mem hγ₀] at hsum; omega
    · rw [if_neg hγ₀]
      have hK_hit : ∀ γ ∈ KF, (T.filter (fun u => γ ∈ U3 L c u)).card = t := fun γ hγ =>
        ht ▸ hKer_hit γ (mem_erase.mpr ⟨fun h => hγ₀ (h ▸ hγ), hγ⟩)
      calc KF.card * pair2Cost t
          = ∑ γ ∈ KF, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
            rw [sum_congr rfl fun γ hγ => by rw [hK_hit γ hγ], sum_const, smul_eq_mul]
        _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ ≤ t * (t - 1) := ht ▸ hpb.2
  have hTpos : 1 ≤ T.card := card_pos.mpr hTne
  have hTNc := card_le_card hTN
  rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6) with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨u, rfl⟩ := card_eq_one.mp h1
    have hsub : KF ⊆ insert γ₀ (U3 L c u) := fun γ hγ => by
      have h := (mem_filter.mp hγ).2 u (mem_singleton_self u); dsimp only [Blk] at h
      split_ifs at h
      · exact h
      · exact mem_insert_of_mem h
    have h6 := (card_le_card hsub).trans (card_insert_le _ _)
    have hU3 := card_U3_eq hb6.1 u; have hd5 := hdeg5 u (hTN (mem_singleton_self u))
    rw [card_singleton]; omega
  · obtain ⟨v, hvT, hvu⟩ := exists_mem_ne (by omega : 1 < T.card) u₀
    have hsub : KF ⊆ U3 L c v := fun γ hγ => by
      have h := (mem_filter.mp hγ).2 v hvT; dsimp only [Blk] at h; rw [if_neg hvu] at h; exact h
    have h5 := (card_le_card hsub).trans ((card_U3_eq hb6.1 v).le.trans (hdeg5 v (hTN hvT)))
    omega
  · have hcost : (KF.erase γ₀).card * 2 ≤ 6 := by
      calc (KF.erase γ₀).card * 2
          = ∑ γ ∈ KF.erase γ₀, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
            rw [sum_congr rfl fun γ hγ => by rw [hKer_hit γ hγ, h3], sum_const, smul_eq_mul]; rfl
        _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ ≤ 6 := by have := hpb.2; rw [h3] at this; exact this
    have hpred := pred_card_le_card_erase (s := KF) (a := γ₀); omega
  · have hc := hcost_ge4 4 h4 (by omega); norm_num [pair2Cost] at hc; split_ifs at hc <;> omega
  · have hc := hcost_ge4 5 h5 (by omega); norm_num [pair2Cost] at hc
    rcases hreg with ⟨_, hN4⟩ | ⟨hF8, _⟩ | ⟨hF9, _⟩
    · omega
    · split_ifs at hc <;> omega
    · split_ifs at hc <;> omega
  · have hc := hcost_ge4 6 h6 (by omega); norm_num [pair2Cost] at hc
    rcases hreg with ⟨_, hN4⟩ | ⟨_, hN5⟩ | ⟨hF9, _⟩
    · omega
    · omega
    · split_ifs at hc <;> omega

lemma blockers_1prev_le {L : Space} {c : Block → Fin 13}
    (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
    {M : Block} {prev : Fin 13 → Fin 13} (hpinj : Set.InjOn prev (M : Set (Fin 13)))
    {T : Block} (hTne : T.Nonempty) (hdeg5 : ∀ u ∈ T, deg (L3 L) u ≤ 5) :
    let Blk := fun u => if u ∈ M then insert (prev u) (U3 L c u) else U3 L c u
    let K := (univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)
    (T.card ≤ 2 → K.card ≤ 6) ∧
    (T.card = 3 → K.card ≤ 3 + min 3 (T ∩ M).card ∧ ((∃ z ∈ T, deg (L3 L) z ≤ 4) → K.card ≤ 5)) ∧
    (T.card = 4 → K.card ≤ 5 ∧ ((T ∩ M).card ≤ 3 → K.card ≤ 4)) ∧
    (T.card = 5 → K.card ≤ 5 ∧ ((T ∩ M).card ≤ 4 → K.card ≤ 4)) ∧
    (T.card = 6 ∨ T.card = 7 → K.card ≤ 3) ∧
    (8 ≤ T.card → K.card = 0) := by
  intro Blk K
  have hpb := bounded6_pair2Cost_bound hL hmax hb6 T
  set K0 := K.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)
  set K1 := K \ K0
  have hKsplit : K0.card + K1.card = K.card := by
    have hK0sub : K0 ⊆ K := filter_subset _ K
    have h1 : K1.card = K.card - K0.card := by rw [card_sdiff, inter_eq_left.mpr hK0sub]
    have h2 := card_le_card hK0sub
    omega

  have hK1_sub : K1 ⊆ (T ∩ M).image prev := by
    intro γ hγ; rw [mem_sdiff] at hγ
    have hnot : ¬ ∀ u ∈ T, γ ∈ U3 L c u := fun h => hγ.2 (mem_filter.mpr ⟨hγ.1, h⟩)
    push Not at hnot; obtain ⟨u, huT, huU3⟩ := hnot
    have hbu := (mem_filter.mp hγ.1).2 u huT
    dsimp only [Blk] at hbu
    by_cases huM : u ∈ M
    · rw [if_pos huM, mem_insert] at hbu
      exact mem_image.mpr ⟨u, mem_inter.mpr ⟨huT, huM⟩, (hbu.resolve_right huU3).symm⟩
    · rw [if_neg huM] at hbu; exact (huU3 hbu).elim
  have hK1_le : K1.card ≤ (T ∩ M).card := (card_le_card hK1_sub).trans card_image_le

  have hK0_hit : ∀ γ ∈ K0, (T.filter (fun u => γ ∈ U3 L c u)).card = T.card := fun γ hγ =>
    by rw [filter_true_of_mem fun u hu => (mem_filter.mp hγ).2 u hu]
  have hK1_hit : ∀ γ ∈ K1, T.card - 1 ≤ (T.filter (fun u => γ ∈ U3 L c u)).card := fun γ hγ => by
    obtain ⟨u₀, hu₀, hpu₀⟩ := mem_image.mp (hK1_sub hγ)
    have hsub : T.erase u₀ ⊆ T.filter (fun u => γ ∈ U3 L c u) := fun u hu => by
      have hbu := (mem_filter.mp (mem_sdiff.mp hγ).1).2 u (mem_of_mem_erase hu)
      dsimp only [Blk] at hbu; refine mem_filter.mpr ⟨mem_of_mem_erase hu, ?_⟩
      by_cases huM : u ∈ M
      · rw [if_pos huM, mem_insert] at hbu
        exact hbu.resolve_left fun heq => ne_of_mem_erase hu (hpinj huM (mem_inter.mp hu₀).2 (heq.symm.trans hpu₀.symm))
      · rw [if_neg huM] at hbu; exact hbu
    have h1 := card_le_card hsub
    have h2 := card_erase_of_mem (mem_inter.mp hu₀).1
    omega

  have hcost : K0.card * pair2Cost T.card + K1.card * pair2Cost (T.card - 1) ≤ T.card * (T.card - 1) := by
    have hdisj : Disjoint K0 K1 := disjoint_sdiff
    have hsum0 : K0.card * pair2Cost T.card = ∑ γ ∈ K0, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
      rw [sum_congr rfl fun γ hγ => by rw [hK0_hit γ hγ], sum_const, smul_eq_mul]
    have hsum1 : K1.card * pair2Cost (T.card - 1) ≤ ∑ γ ∈ K1, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
      calc K1.card * pair2Cost (T.card - 1) = ∑ _γ ∈ K1, pair2Cost (T.card - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ K1, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
            sum_le_sum fun γ hγ => pair2Cost_mono (hK1_hit γ hγ)
    have hsumU : ∑ γ ∈ K0 ∪ K1, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card ≤ T.card * (T.card - 1) :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hpb.2
    rw [sum_union hdisj] at hsumU; omega
  have hK_le_deg : ∀ z ∈ T, K.card ≤ deg (L3 L) z + 1 := fun z hz => by
    have hsub : K ⊆ Blk z := fun γ hγ => (mem_filter.mp hγ).2 z hz
    have h1 := card_le_card hsub
    dsimp only [Blk] at h1; split_ifs at h1
    · exact h1.trans ((card_insert_le _ _).trans_eq (by rw [card_U3_eq hb6.1 z]))
    · rw [card_U3_eq hb6.1 z] at h1; omega
  refine ⟨fun _ => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_, fun h67 => ?_, fun h8 => ?_⟩
  · obtain ⟨u, hu⟩ := hTne; have := hK_le_deg u hu; have := hdeg5 u hu; omega
  · rw [h3] at hcost; norm_num [pair2Cost] at hcost
    have hK1_3 : K1.card ≤ 3 := hK1_le.trans ((card_le_card inter_subset_left).trans_eq h3)
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hzT, hz4⟩; have := hK_le_deg z hzT; omega
  · rw [h4] at hcost; norm_num [pair2Cost] at hcost
    have hK1_4 : K1.card ≤ 4 := hK1_le.trans ((card_le_card inter_subset_left).trans_eq h4)
    exact ⟨by omega, fun hm3 => by omega⟩
  · rw [h5] at hcost; norm_num [pair2Cost] at hcost
    have hK1_5 : K1.card ≤ 5 := hK1_le.trans ((card_le_card inter_subset_left).trans_eq h5)
    exact ⟨by omega, fun hm4 => by omega⟩
  · rcases h67 with h6 | h7
    · rw [h6] at hcost; norm_num [pair2Cost] at hcost; omega
    · have hK0_0 : K0.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro γ hγ
        have := hpb.1 γ; rw [hK0_hit γ hγ, h7] at this; omega
      rw [h7, hK0_0] at hcost; norm_num [pair2Cost] at hcost; omega
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro γ hγ
    by_cases h0 : γ ∈ K0
    · have := hpb.1 γ; rw [hK0_hit γ h0] at this; omega
    · have := hpb.1 γ; have := hK1_hit γ (mem_sdiff.mpr ⟨hγ, h0⟩); omega

lemma hall_step2_pass {L : Space} {c : Block → Fin 13}
    (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
    (N M : Block) (F : Finset (Fin 13)) (prev : Fin 13 → Fin 13)
    (hpinj : Set.InjOn prev (M : Set (Fin 13))) (hdeg5 : ∀ u ∈ N, deg (L3 L) u ≤ 5)
    (hreg : (10 ≤ F.card ∧ N.card ≤ F.card) ∨
            (9 ≤ F.card ∧ N.card ≤ 6 ∧ (N ∩ M).card ≤ 4) ∨
            (8 ≤ F.card ∧ N.card ≤ 4 ∧ (N ∩ M).card ≤ 3 ∧
              ((N ∩ M).filter (fun u => 5 ≤ deg (L3 L) u)).card ≤ 2)) :
    ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧
      ∀ u ∈ N, f u ∈ F ∧ f u ∉ (if u ∈ M then insert (prev u) (U3 L c u) else U3 L c u) := by
  let Blk := fun u => if u ∈ M then insert (prev u) (U3 L c u) else U3 L c u
  apply hall_color_star N F Blk
  intro T hTN hTne
  have hb := blockers_1prev_le hL hmax hb6 hpinj hTne (fun u hu => hdeg5 u (hTN hu))
  have hle : (F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)).card ≤
      ((univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)).card :=
    card_le_card (filter_subset_filter _ (subset_univ F))
  dsimp only [Blk] at hb hle ⊢
  have hTNc := card_le_card hTN
  have hTM_le : (T ∩ M).card ≤ (N ∩ M).card := card_le_card (inter_subset_inter hTN Subset.rfl)
  by_cases h8 : 8 ≤ T.card
  · have h0 := hb.2.2.2.2.2 h8; rcases hreg with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · rcases hreg with ⟨hF10, hNF⟩ | ⟨hF9, hN6, hNM4⟩ | ⟨hF8, hN4, hNM3, hNM5⟩
    · have := hb.1; have := hb.2.1; have := hb.2.2.1; have := hb.2.2.2.1; have := hb.2.2.2.2.1; omega
    · have := hb.1; have := hb.2.1; have := hb.2.2.1; have := hb.2.2.2.1; have := hb.2.2.2.2.1; omega
    · by_cases h3 : T.card = 3
      · by_cases hex4 : ∃ z ∈ T, deg (L3 L) z ≤ 4
        · have := (hb.2.1 h3).2 hex4; omega
        · push Not at hex4
          have hsub5 : T ∩ M ⊆ (N ∩ M).filter (fun u => 5 ≤ deg (L3 L) u) := fun u hu => by
            rw [mem_inter] at hu
            have := hex4 u hu.1; exact mem_filter.mpr ⟨mem_inter.mpr ⟨hTN hu.1, hu.2⟩, by omega⟩
          have hTM2 : (T ∩ M).card ≤ 2 := (card_le_card hsub5).trans hNM5
          have := (hb.2.1 h3).1; omega
      · have := hb.1; have := hb.2.2.1; omega

lemma contradict_of_G'_coloring {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
    (hnot : ¬ Colorable S' 13) {c3 cG : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
    (hG_ok : ∀ e ∈ S'.filter (fun b => b.card = 2), ∀ u ∈ e, cG e ∉ U3 L c3 u)
    (hG_prop : IsProper (S'.filter (fun b => b.card = 2)) 13 cG) : False := by
  apply hnot
  refine ⟨fun b => if 3 ≤ b.card then c3 b else cG b, ?_⟩
  intro a ha b hb hne hint
  have ha2 := hL.hcard a (hS'L ha); have hb2 := hL.hcard b (hS'L hb)
  by_cases ha3 : 3 ≤ a.card <;> by_cases hb3 : 3 ≤ b.card
  · simp only [ha3, hb3, ↓reduceIte]
    exact hc3 a (mem_filter.mpr ⟨hS'L ha, ha3⟩) b (mem_filter.mpr ⟨hS'L hb, hb3⟩) hne hint
  · simp only [ha3, hb3, ↓reduceIte]
    obtain ⟨w, hw⟩ := hint; rw [mem_inter] at hw
    intro heq
    exact hG_ok b (mem_filter.mpr ⟨hb, by omega⟩) w hw.2
      (heq ▸ mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L ha, ha3⟩, hw.1⟩, rfl⟩)
  · simp only [ha3, hb3, ↓reduceIte]
    obtain ⟨w, hw⟩ := hint; rw [mem_inter] at hw
    intro heq
    exact hG_ok a (mem_filter.mpr ⟨ha, by omega⟩) w hw.1
      (heq.symm ▸ mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L hb, hb3⟩, hw.2⟩, rfl⟩)
  · simp only [ha3, hb3, ↓reduceIte]
    exact hG_prop a (mem_filter.mpr ⟨ha, by omega⟩) b (mem_filter.mpr ⟨hb, by omega⟩) hne hint

lemma pair_eq_of_mem_card2 {e : Block} {h : Fin 13} (he2 : e.card = 2) (hhe : h ∈ e) :
    ∃ u : Fin 13, u ≠ h ∧ e = {h, u} := by
  have h1 : (e.erase h).card = 1 := by rw [card_erase_of_mem hhe, he2]
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp h1
  have hu_er : u ∈ e.erase h := hu_eq.symm ▸ mem_singleton_self u
  refine ⟨u, (mem_erase.mp hu_er).1, ?_⟩
  rw [← insert_erase hhe, hu_eq]

lemma deg_S'_le {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L) (v : Fin 13) :
    deg S' v ≤ deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v := by
  have hsub : inc S' v ⊆ inc (L3 L) v ∪ inc (S'.filter (fun b => b.card = 2)) v := fun b hb => by
    rw [inc, mem_filter] at hb
    have h2 := hL.hcard b (hS'L hb.1)
    by_cases h3 : 3 ≤ b.card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L hb.1, h3⟩, hb.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1, by omega⟩, hb.2⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma case_H9_eq_1 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hH9_1 : ((univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)).card = 1) : False := by
  have hstruct := kempe_core_structure hL hmax hL3 hS'L hnot hmin
  set G' := S'.filter (fun b => b.card = 2)
  set H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
  obtain ⟨_, _, hdeg_bal, hH9_deg, hedge, _⟩ := hstruct
  obtain ⟨h₀, hH9_eq⟩ := card_eq_one.mp hH9_1
  have hh₀H : h₀ ∈ H9 := hH9_eq.symm ▸ mem_singleton_self h₀

  have hG'_h0 : ∀ e ∈ G', h₀ ∈ e := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases (hedge u v huv he).1 with huH | hvH
    · rw [hH9_eq, mem_singleton] at huH; exact huH ▸ mem_insert_self u {v}
    · rw [hH9_eq, mem_singleton] at hvH; exact hvH ▸ mem_insert_of_mem (mem_singleton_self v)
  set N₀ := (univ.erase h₀).filter (fun u => ({h₀, u} : Block) ∈ G')
  have hN₀_card : N₀.card = deg G' h₀ := by
    have himg : N₀.image (fun u => ({h₀, u} : Block)) = inc G' h₀ := by
      ext e; simp only [N₀, inc, mem_image, mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨u, ⟨_, he⟩, rfl⟩; exact ⟨he, mem_insert_self h₀ {u}⟩
      · rintro ⟨he, hh0e⟩
        obtain ⟨u, huh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hh0e
        exact ⟨u, ⟨huh, he⟩, rfl⟩
    have hinj : Set.InjOn (fun u => ({h₀, u} : Block)) (N₀ : Set (Fin 13)) := fun u₁ h1 u₂ h2 heq => by
      dsimp only at heq
      have hne1 : u₁ ≠ h₀ := (mem_erase.mp (mem_filter.mp (mem_coe.mp h1)).1).1
      have hm : u₁ ∈ ({h₀, u₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
      rw [mem_insert, mem_singleton] at hm; exact hm.resolve_left hne1
    rw [deg, ← himg, card_image_of_injOn hinj]

  have hN₀_degG : ∀ u ∈ N₀, deg G' u = 1 := fun u hu => by
    have h1 := mem_filter.mp hu
    have hsub : inc G' u ⊆ {{h₀, u}} := fun e he => by
      rw [mem_singleton]; rw [inc, mem_filter] at he
      obtain ⟨w, hwu, hwe⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
      have hh0e := hG'_h0 e he.1; rw [hwe, mem_insert, mem_singleton] at hh0e
      have hwh0 : w = h₀ := (hh0e.resolve_left (mem_erase.mp h1.1).1.symm).symm
      rw [hwe, hwh0, pair_comm]
    have hge1 : 1 ≤ (inc G' u).card := card_pos.mpr ⟨{h₀, u}, mem_filter.mpr ⟨h1.2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
    have hle1 := (card_le_card hsub).trans_eq (card_singleton _)
    rw [deg]; omega
  have hN₀_degL3 : ∀ u ∈ N₀, deg (L3 L) u ≤ 5 := fun u hu => by
    have := hdeg_bal u; have := hN₀_degG u hu; omega

  have hG'_ge8 : 8 ≤ deg G' h₀ := by
    have h6 := (hH9_deg h₀ hh₀H).1
    obtain ⟨u, huN₀⟩ := card_pos.mp (by omega : 0 < N₀.card)
    have huh0 : u ≠ h₀ := (mem_erase.mp (mem_filter.mp huN₀).1).1
    have heG' : ({u, h₀} : Block) ∈ G' := pair_comm h₀ u ▸ (mem_filter.mp huN₀).2
    have hdu6 : deg S' u ≤ 6 := by
      have h1 : deg S' u ≤ deg (L3 L) u + deg G' u := deg_S'_le hL hS'L u
      have := hN₀_degL3 u huN₀; have := hN₀_degG u huN₀; omega
    have hbd := min_core_bdeg_ge_13 hnot hmin (mem_filter.mp heG').1
    have hle := bdeg_le_sum_deg_sub_one ({u, h₀} : Block) (mem_filter.mp heG').1
    rw [sum_pair huh0] at hle
    have hS'h0_ge10 : 10 ≤ deg S' h₀ := by
      have hge9 := (mem_filter.mp hh₀H).2
      by_contra hlt10
      have h9 : deg S' h₀ = 9 := by omega
      have h6u : deg S' u = 6 := by omega
      exact (hedge u h₀ huh0 heG').2.1 ⟨h6u, h9⟩
    have h1 : deg S' h₀ ≤ deg (L3 L) h₀ + deg G' h₀ := deg_S'_le hL hS'L h₀
    have h2 := hdeg_bal h₀; omega
  have hE2_ge8 : 8 ≤ (E2 L).card := by
    have hsub : inc G' h₀ ⊆ E2 L := fun e he => by
      have := mem_filter.mp (mem_filter.mp he).1; exact mem_filter.mpr ⟨hS'L this.1, this.2⟩
    exact hG'_ge8.trans (card_le_card hsub)
  obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 hE2_ge8
  have hF0_card : (F13 L c3 h₀).card = 13 - deg (L3 L) h₀ := card_F13_eq hb6.1 h₀
  have hbal0 := hdeg_bal h₀
  obtain ⟨f₀, hf0_inj, hf0_spec⟩ := hall_step1_pass hL hmax hb6 N₀ (F13 L c3 h₀) hN₀_degL3
    (by omega) (Or.inl (by omega))

  let other : Block → Fin 13 := fun e => if h : e ∈ G' then Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp h).2 (hG'_h0 e h)) else 0
  have hother_spec : ∀ e ∈ G', other e ∈ N₀ ∧ e = {h₀, other e} := fun e he => by
    dsimp only [other]; rw [dif_pos he]
    have hs := Classical.choose_spec (pair_eq_of_mem_card2 (mem_filter.mp he).2 (hG'_h0 e he))
    exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hs.1, mem_univ _⟩, hs.2 ▸ he⟩, hs.2⟩
  apply contradict_of_G'_coloring hL hS'L hnot hb6.1 (cG := fun e => f₀ (other e))
  · intro e he u hu
    have hs := hother_spec e he; rw [hs.2, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (mem_sdiff.mp (hf0_spec (other e) hs.1).1).2
    · exact (hf0_spec (other e) hs.1).2
  · intro e₁ h1 e₂ h2 hne _ heq
    have hs1 := hother_spec e₁ h1; have hs2 := hother_spec e₂ h2
    exact hne (hs1.2.trans ((congrArg (fun u => ({h₀, u} : Block)) (hf0_inj hs1.1 hs2.1 heq)).trans hs2.2.symm))

lemma case_H9_eq_2 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hH9_2 : ((univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)).card = 2) : False := by
  have hstruct := kempe_core_structure hL hmax hL3 hS'L hnot hmin
  set G' := S'.filter (fun b => b.card = 2)
  set H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
  obtain ⟨_, _, hdeg_bal, hH9_deg, hedge, _⟩ := hstruct
  set U := univ \ H9

  have hcore : ∀ h₁ h₂ : Fin 13, h₁ ≠ h₂ → H9 = {h₁, h₂} → deg G' h₁ ≤ deg G' h₂ → False := by
    intro h₁ h₂ h12 hH9_eq hord
    have hh1H : h₁ ∈ H9 := hH9_eq.symm ▸ mem_insert_self h₁ {h₂}
    have hh2H : h₂ ∈ H9 := hH9_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h₂)
    have hG'_hit : ∀ e ∈ G', h₁ ∈ e ∨ h₂ ∈ e := fun e he => by
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
      rcases (hedge u v huv he).1 with hu | hv
      · rw [hH9_eq, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> simp
      · rw [hH9_eq, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp
    set N₁ := U.filter (fun u => ({h₁, u} : Block) ∈ G')
    set N₂ := U.filter (fun u => ({h₂, u} : Block) ∈ G')
    have hNi_card : ∀ (h : Fin 13), h ∈ H9 →
        (U.filter (fun u => ({h, u} : Block) ∈ G')).card + (if ({h₁, h₂} : Block) ∈ G' then 1 else 0) = deg G' h := by
      intro h hh
      set Ni := U.filter (fun u => ({h, u} : Block) ∈ G')
      have himg : Ni.image (fun u => ({h, u} : Block)) = (inc G' h).erase {h₁, h₂} := by
        ext e; simp only [Ni, inc, mem_image, mem_filter, mem_erase]
        constructor
        · rintro ⟨u, ⟨huU, he⟩, rfl⟩
          refine ⟨fun heq => (mem_sdiff.mp huU).2 (hH9_eq.symm ▸ (heq ▸ mem_insert_of_mem (mem_singleton_self u))), he, mem_insert_self h {u}⟩
        · rintro ⟨hne12, he, hhe⟩
          obtain ⟨u, huh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe
          have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, fun huH => by
            rw [hH9_eq, mem_insert, mem_singleton] at hh huH
            rcases hh with rfl | rfl <;> rcases huH with rfl | rfl
            · exact huh rfl
            · exact hne12 rfl
            · exact hne12 (pair_comm h u)
            · exact huh rfl⟩
          exact ⟨u, ⟨huU, he⟩, rfl⟩
      have hinj : Set.InjOn (fun u => ({h, u} : Block)) (Ni : Set (Fin 13)) := fun u₁ h1 u₂ h2 heq => by
        dsimp only at heq
        have hne1 : u₁ ≠ h := fun he => (mem_sdiff.mp (mem_filter.mp (mem_coe.mp h1)).1).2 (he ▸ hh)
        have hm : u₁ ∈ ({h, u₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
        rw [mem_insert, mem_singleton] at hm; exact hm.resolve_left hne1
      have hcard_img : Ni.card = ((inc G' h).erase {h₁, h₂}).card := by rw [← himg, card_image_of_injOn hinj]
      rw [hcard_img, deg]
      by_cases hin : ({h₁, h₂} : Block) ∈ G'
      · have hmem : ({h₁, h₂} : Block) ∈ inc G' h := by
          refine mem_filter.mpr ⟨hin, ?_⟩
          rw [hH9_eq, mem_insert, mem_singleton] at hh; rcases hh with rfl | rfl <;> simp
        rw [if_pos hin, card_erase_of_mem hmem]
        have := card_pos.mpr ⟨_, hmem⟩; omega
      · have hnmem : ({h₁, h₂} : Block) ∉ inc G' h := fun h' => hin (mem_filter.mp h').1
        rw [if_neg hin, erase_eq_of_notMem hnmem]; omega
    have hN1_card : N₁.card + (if ({h₁, h₂} : Block) ∈ G' then 1 else 0) = deg G' h₁ := hNi_card h₁ hh1H
    have hN2_card : N₂.card + (if ({h₁, h₂} : Block) ∈ G' then 1 else 0) = deg G' h₂ := hNi_card h₂ hh2H

    have hG'_union : inc G' h₁ ∪ inc G' h₂ = G' := by
      ext e; simp only [inc, mem_union, mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun he => by rcases hG'_hit e he with h | h <;> [exact Or.inl ⟨he, h⟩; exact Or.inr ⟨he, h⟩]⟩
    have hG'_inter : inc G' h₁ ∩ inc G' h₂ ⊆ {{h₁, h₂}} := fun e he => by
      rw [mem_singleton]; rw [mem_inter] at he
      have h1' := mem_filter.mp he.1; have h2' := mem_filter.mp he.2
      obtain ⟨u, hu1, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp h1'.1).2 h1'.2
      have h2 := h2'.2; rw [mem_insert, mem_singleton] at h2
      rw [h2.resolve_left h12.symm]
    have hG'_card_eq : G'.card + (inc G' h₁ ∩ inc G' h₂).card = deg G' h₁ + deg G' h₂ := by
      have := card_union_add_card_inter (inc G' h₁) (inc G' h₂); rw [hG'_union] at this; exact this
    have hG'_inter_le1 : (inc G' h₁ ∩ inc G' h₂).card ≤ 1 := (card_le_card hG'_inter).trans_eq (card_singleton _)
    have hG'_ge11 : 11 ≤ G'.card := by have := (hH9_deg h₁ hh1H).1; have := (hH9_deg h₂ hh2H).1; omega
    have hE2_ge8 : 8 ≤ (E2 L).card := (by omega : 8 ≤ G'.card).trans (card_le_card fun e he => by
      have := mem_filter.mp he; exact mem_filter.mpr ⟨hS'L this.1, this.2⟩)

    have hU_degG_le2 : ∀ u ∈ U, deg G' u ≤ 2 := fun u hu => by
      have hsub : inc G' u ⊆ {{h₁, u}, {h₂, u}} := fun e he => by
        rw [inc, mem_filter] at he
        obtain ⟨w, hwu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
        rcases hG'_hit {u, w} he.1 with h1 | h2
        · rw [mem_insert, mem_singleton] at h1
          have h1' : w = h₁ := (h1.resolve_left fun h => (mem_sdiff.mp hu).2 (h ▸ hh1H)).symm
          rw [h1', pair_comm u h₁]; exact mem_insert_self _ _
        · rw [mem_insert, mem_singleton] at h2
          have h2' : w = h₂ := (h2.resolve_left fun h => (mem_sdiff.mp hu).2 (h ▸ hh2H)).symm
          rw [h2', pair_comm u h₂]; exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
    have hdeg5_of_N : ∀ u ∈ U, ({h₁, u} : Block) ∈ G' ∨ ({h₂, u} : Block) ∈ G' → deg (L3 L) u ≤ 5 := fun u _ h => by
      have hpos : 1 ≤ deg G' u := by
        rcases h with h1 | h2
        · exact card_pos.mpr ⟨{h₁, u}, mem_filter.mpr ⟨h1, mem_insert_of_mem (mem_singleton_self u)⟩⟩
        · exact card_pos.mpr ⟨{h₂, u}, mem_filter.mpr ⟨h2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
      have := hdeg_bal u; omega

    have hh2_ge7 : 7 ≤ deg G' h₂ := by
      by_contra hlt7
      have h6_1 : deg G' h₁ = 6 := by have := (hH9_deg h₁ hh1H).1; omega
      have h6_2 : deg G' h₂ = 6 := by have := (hH9_deg h₂ hh2H).1; omega
      have hG'le12 : G'.card ≤ 12 := by omega
      have hS'h1_9 : deg S' h₁ = 9 := by
        have := (mem_filter.mp hh1H).2; have := (hH9_deg h₁ hh1H).2
        have : deg S' h₁ ≤ deg (L3 L) h₁ + deg G' h₁ := deg_S'_le hL hS'L h₁; omega
      obtain ⟨u, huN1⟩ := card_pos.mp (by split_ifs at hN1_card <;> omega : 0 < N₁.card)
      have huU := (mem_filter.mp huN1).1; have he1 := (mem_filter.mp huN1).2
      have huh1 : u ≠ h₁ := fun h => (mem_sdiff.mp huU).2 (h ▸ hh1H)
      have heG' : ({u, h₁} : Block) ∈ G' := pair_comm h₁ u ▸ he1
      have hdu7 : deg S' u ≤ 7 := by
        have : deg S' u ≤ deg (L3 L) u + deg G' u := deg_S'_le hL hS'L u
        have := hdeg5_of_N u huU (Or.inl he1); have := hU_degG_le2 u huU; omega
      have hbd := min_core_bdeg_ge_13 hnot hmin (mem_filter.mp heG').1
      have hle := bdeg_le_sum_deg_sub_one ({u, h₁} : Block) (mem_filter.mp heG').1
      rw [sum_pair huh1] at hle
      have hedge_u := hedge u h₁ huh1 heG'
      rcases (by omega : deg S' u = 6 ∨ deg S' u = 7) with h6 | h7
      · exact hedge_u.2.1 ⟨h6, hS'h1_9⟩
      · have := hedge_u.2.2 ⟨h7, hS'h1_9⟩; omega

    obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 hE2_ge8
    have hF1_card : (F13 L c3 h₁).card = 13 - deg (L3 L) h₁ := card_F13_eq hb6.1 h₁
    have hF2_card : (F13 L c3 h₂).card = 13 - deg (L3 L) h₂ := card_F13_eq hb6.1 h₂
    have hd3_1 : deg (L3 L) h₁ ≤ 3 := (hH9_deg h₁ hh1H).2
    have hd3_2 : deg (L3 L) h₂ ≤ 2 := by have := hdeg_bal h₂; omega

    have hF12_pos : 0 < (F13 L c3 h₁ ∩ F13 L c3 h₂).card := by
      have h1 := card_union_add_card_inter (F13 L c3 h₁) (F13 L c3 h₂)
      have h2 : (F13 L c3 h₁ ∪ F13 L c3 h₂).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
      omega
    obtain ⟨γ_in, hγ_in⟩ := card_pos.mp hF12_pos
    rw [mem_inter] at hγ_in
    set F₁' := if ({h₁, h₂} : Block) ∈ G' then (F13 L c3 h₁).erase γ_in else F13 L c3 h₁
    set F₂' := if ({h₁, h₂} : Block) ∈ G' then (F13 L c3 h₂).erase γ_in else F13 L c3 h₂
    have hF1'_card : F₁'.card = (F13 L c3 h₁).card - if ({h₁, h₂} : Block) ∈ G' then 1 else 0 := by
      dsimp only [F₁']; split_ifs <;> [exact card_erase_of_mem hγ_in.1; omega]
    have hF2'_card : F₂'.card = (F13 L c3 h₂).card - if ({h₁, h₂} : Block) ∈ G' then 1 else 0 := by
      dsimp only [F₂']; split_ifs <;> [exact card_erase_of_mem hγ_in.2; omega]
    have hbal1 := hdeg_bal h₁; have hbal2 := hdeg_bal h₂

    obtain ⟨f₁, hf1_inj, hf1_spec⟩ := hall_step1_pass hL hmax hb6 N₁ F₁'
      (fun u hu => hdeg5_of_N u (mem_filter.mp hu).1 (Or.inl (mem_filter.mp hu).2))
      (by split_ifs at hN1_card hF1'_card <;> omega)
      (Or.inl (by split_ifs at hF1'_card <;> omega))

    obtain ⟨f₂, hf2_inj, hf2_spec⟩ := hall_step2_pass hL hmax hb6 N₂ N₁ F₂' f₁ hf1_inj
      (fun u hu => hdeg5_of_N u (mem_filter.mp hu).1 (Or.inr (mem_filter.mp hu).2))
      (Or.inl ⟨by split_ifs at hF2'_card <;> omega, by split_ifs at hN2_card hF2'_card <;> omega⟩)

    let other1 : Block → Fin 13 := fun e => if h : e ∈ G' ∧ h₁ ∈ e then Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp h.1).2 h.2) else 0
    let other2 : Block → Fin 13 := fun e => if h : e ∈ G' ∧ h₂ ∈ e then Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp h.1).2 h.2) else 0
    have ho1 : ∀ e ∈ G', h₁ ∈ e → e ≠ {h₁, h₂} → other1 e ∈ N₁ ∧ e = {h₁, other1 e} := fun e he h1e hne12 => by
      dsimp only [other1]; rw [dif_pos ⟨he, h1e⟩]
      have hs := Classical.choose_spec (pair_eq_of_mem_card2 (mem_filter.mp he).2 h1e)
      have huU : Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp he).2 h1e) ∈ U :=
        mem_sdiff.mpr ⟨mem_univ _, fun hH => by
          rw [hH9_eq, mem_insert, mem_singleton] at hH
          rcases hH with h | h; exact hs.1 h; exact hne12 (hs.2.trans (by rw [h]))⟩
      exact ⟨mem_filter.mpr ⟨huU, hs.2 ▸ he⟩, hs.2⟩
    have ho2 : ∀ e ∈ G', h₂ ∈ e → e ≠ {h₁, h₂} → other2 e ∈ N₂ ∧ e = {h₂, other2 e} := fun e he h2e hne12 => by
      dsimp only [other2]; rw [dif_pos ⟨he, h2e⟩]
      have hs := Classical.choose_spec (pair_eq_of_mem_card2 (mem_filter.mp he).2 h2e)
      have huU : Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp he).2 h2e) ∈ U :=
        mem_sdiff.mpr ⟨mem_univ _, fun hH => by
          rw [hH9_eq, mem_insert, mem_singleton] at hH
          rcases hH with h | h; exact hne12 (hs.2.trans (by rw [h, pair_comm])); exact hs.1 h⟩
      exact ⟨mem_filter.mpr ⟨huU, hs.2 ▸ he⟩, hs.2⟩
    let cG : Block → Fin 13 := fun e =>
      if e = {h₁, h₂} then γ_in else if h₁ ∈ e then f₁ (other1 e) else f₂ (other2 e)
    have hF1'_sub : F₁' ⊆ F13 L c3 h₁ := by dsimp only [F₁']; split_ifs; exact erase_subset _ _; exact Subset.rfl
    have hF2'_sub : F₂' ⊆ F13 L c3 h₂ := by dsimp only [F₂']; split_ifs; exact erase_subset _ _; exact Subset.rfl
    have hF1'_ne : ({h₁, h₂} : Block) ∈ G' → ∀ γ ∈ F₁', γ ≠ γ_in := fun hin γ hγ => by
      dsimp only [F₁'] at hγ; rw [if_pos hin] at hγ; exact (mem_erase.mp hγ).1
    have hF2'_ne : ({h₁, h₂} : Block) ∈ G' → ∀ γ ∈ F₂', γ ≠ γ_in := fun hin γ hγ => by
      dsimp only [F₂'] at hγ; rw [if_pos hin] at hγ; exact (mem_erase.mp hγ).1
    apply contradict_of_G'_coloring hL hS'L hnot hb6.1 (cG := cG)
    · intro e he u hu; dsimp only [cG]
      by_cases he12 : e = {h₁, h₂}
      · rw [if_pos he12]; rw [he12, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (mem_sdiff.mp hγ_in.1).2
        · exact (mem_sdiff.mp hγ_in.2).2
      · rw [if_neg he12]
        by_cases h1e : h₁ ∈ e
        · rw [if_pos h1e]; have hs := ho1 e he h1e he12; rw [hs.2, mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact (mem_sdiff.mp (hF1'_sub (hf1_spec _ hs.1).1)).2
          · exact (hf1_spec _ hs.1).2
        · rw [if_neg h1e]
          have h2e : h₂ ∈ e := (hG'_hit e he).resolve_left h1e
          have hs := ho2 e he h2e he12; rw [hs.2, mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact (mem_sdiff.mp (hF2'_sub (hf2_spec _ hs.1).1)).2
          · have h2 := (hf2_spec _ hs.1).2; split_ifs at h2
            · exact fun hU => h2 (mem_insert_of_mem hU)
            · exact h2
    · intro e₁ h1 e₂ h2 hne hint; dsimp only [cG]
      by_cases he1 : e₁ = {h₁, h₂} <;> by_cases he2 : e₂ = {h₁, h₂}
      · exact (hne (he1.trans he2.symm)).elim
      · rw [if_pos he1, if_neg he2]; have hin : ({h₁, h₂} : Block) ∈ G' := he1 ▸ h1
        by_cases h1e2 : h₁ ∈ e₂
        · rw [if_pos h1e2]; exact (hF1'_ne hin _ (hf1_spec _ (ho1 e₂ h2 h1e2 he2).1).1).symm
        · rw [if_neg h1e2]; exact (hF2'_ne hin _ (hf2_spec _ (ho2 e₂ h2 ((hG'_hit e₂ h2).resolve_left h1e2) he2).1).1).symm
      · rw [if_neg he1, if_pos he2]; have hin : ({h₁, h₂} : Block) ∈ G' := he2 ▸ h2
        by_cases h1e1 : h₁ ∈ e₁
        · rw [if_pos h1e1]; exact hF1'_ne hin _ (hf1_spec _ (ho1 e₁ h1 h1e1 he1).1).1
        · rw [if_neg h1e1]; exact hF2'_ne hin _ (hf2_spec _ (ho2 e₁ h1 ((hG'_hit e₁ h1).resolve_left h1e1) he1).1).1
      · rw [if_neg he1, if_neg he2]
        by_cases h1e1 : h₁ ∈ e₁ <;> by_cases h1e2 : h₁ ∈ e₂
        · rw [if_pos h1e1, if_pos h1e2]; intro heq
          have hs1 := ho1 e₁ h1 h1e1 he1; have hs2 := ho1 e₂ h2 h1e2 he2
          exact hne (hs1.2.trans ((congrArg (fun u => ({h₁, u} : Block)) (hf1_inj hs1.1 hs2.1 heq)).trans hs2.2.symm))
        · rw [if_pos h1e1, if_neg h1e2]
          have hs1 := ho1 e₁ h1 h1e1 he1; have hs2 := ho2 e₂ h2 ((hG'_hit e₂ h2).resolve_left h1e2) he2
          obtain ⟨w, hw⟩ := hint; rw [mem_inter, hs1.2, hs2.2, mem_insert, mem_singleton, mem_insert, mem_singleton] at hw
          have hu_eq : other1 e₁ = other2 e₂ := by
            rcases hw.1 with rfl | rfl <;> rcases hw.2 with h | h
            · exact (h12 h).elim
            · exact ((mem_sdiff.mp (mem_filter.mp hs2.1).1).2 (h ▸ hh1H)).elim
            · exact ((mem_sdiff.mp (mem_filter.mp hs1.1).1).2 (h.symm ▸ hh2H)).elim
            · exact h
          intro heq
          have hbad := (hf2_spec (other2 e₂) hs2.1).2
          rw [if_pos (hu_eq ▸ hs1.1)] at hbad
          exact hbad (mem_insert.mpr (Or.inl (heq.symm.trans (congrArg f₁ hu_eq))))
        · rw [if_neg h1e1, if_pos h1e2]
          have hs1 := ho2 e₁ h1 ((hG'_hit e₁ h1).resolve_left h1e1) he1; have hs2 := ho1 e₂ h2 h1e2 he2
          obtain ⟨w, hw⟩ := hint; rw [mem_inter, hs1.2, hs2.2, mem_insert, mem_singleton, mem_insert, mem_singleton] at hw
          have hu_eq : other2 e₁ = other1 e₂ := by
            rcases hw.1 with rfl | rfl <;> rcases hw.2 with h | h
            · exact (h12 h.symm).elim
            · exact ((mem_sdiff.mp (mem_filter.mp hs2.1).1).2 (h ▸ hh2H)).elim
            · exact ((mem_sdiff.mp (mem_filter.mp hs1.1).1).2 (h.symm ▸ hh1H)).elim
            · exact h
          intro heq
          have hbad := (hf2_spec (other2 e₁) hs1.1).2
          rw [if_pos (hu_eq.symm ▸ hs2.1)] at hbad
          exact hbad (mem_insert.mpr (Or.inl (heq.trans (congrArg f₁ hu_eq.symm))))
        · rw [if_neg h1e1, if_neg h1e2]; intro heq
          have hs1 := ho2 e₁ h1 ((hG'_hit e₁ h1).resolve_left h1e1) he1
          have hs2 := ho2 e₂ h2 ((hG'_hit e₂ h2).resolve_left h1e2) he2
          exact hne (hs1.2.trans ((congrArg (fun u => ({h₂, u} : Block)) (hf2_inj hs1.1 hs2.1 heq)).trans hs2.2.symm))
  obtain ⟨h₁, h₂, h12, hH9_eq⟩ := card_eq_two.mp hH9_2
  by_cases hord : deg G' h₁ ≤ deg G' h₂
  · exact hcore h₁ h₂ h12 hH9_eq hord
  · exact hcore h₂ h₁ h12.symm (by rw [hH9_eq, pair_comm]) (by omega)

lemma contradict_of_3stars {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
    (hnot : ¬ Colorable S' 13)
    {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
    (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
    {c3 cIn : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
    {f₁ f₂ f₃ : Fin 13 → Fin 13} :
    let G' := S'.filter (fun b => b.card = 2)
    let H9 : Block := {h₁, h₂, h₃}
    let U : Block := univ \ H9
    let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
    let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
    IsProper G_in 13 cIn →
    (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) →
    Set.InjOn f₁ (N h₁ : Set (Fin 13)) →
    Set.InjOn f₂ (N h₂ : Set (Fin 13)) →
    Set.InjOn f₃ (N h₃ : Set (Fin 13)) →
    (∀ u ∈ N h₁, f₁ u ∉ U3 L c3 h₁ ∧ f₁ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₁ ∈ e → f₁ u ≠ cIn e) →
    (∀ u ∈ N h₂, f₂ u ∉ U3 L c3 h₂ ∧ f₂ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₂ ∈ e → f₂ u ≠ cIn e) →
    (∀ u ∈ N h₃, f₃ u ∉ U3 L c3 h₃ ∧ f₃ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₃ ∈ e → f₃ u ≠ cIn e) →
    (∀ u ∈ N h₁ ∩ N h₂, f₁ u ≠ f₂ u) →
    (∀ u ∈ N h₁ ∩ N h₃, f₁ u ≠ f₃ u) →
    (∀ u ∈ N h₂ ∩ N h₃, f₂ u ≠ f₃ u) → False := by
  intro G' H9 U G_in N hcIn_prop hcIn_ok hf1_inj hf2_inj hf3_inj hf1 hf2 hf3 h12c h13c h23c

  have hB_decomp : ∀ e ∈ G', e ∉ G_in →
      (h₁ ∈ e ∧ ∃ u ∈ N h₁, e = {h₁, u}) ∨
      (h₂ ∈ e ∧ ∃ u ∈ N h₂, e = {h₂, u}) ∨
      (h₃ ∈ e ∧ ∃ u ∈ N h₃, e = {h₃, u}) := by
    intro e he hnin
    have hmk : ∀ h : Fin 13, h ∈ H9 → h ∈ e → ∃ u ∈ N h, e = {h, u} := fun h hh hhe => by
      obtain ⟨u, huh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe
      have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, fun huH => hnin (mem_filter.mpr ⟨he, by
        have hsub : ({h, u} : Block) ⊆ H9 := by
          intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        rw [inter_eq_left.mpr hsub, card_pair huh.symm]⟩)⟩
      exact ⟨u, mem_filter.mpr ⟨huU, he⟩, rfl⟩
    rcases hG'_hit e he with h1 | h2 | h3
    · exact Or.inl ⟨h1, hmk h₁ (by simp [H9]) h1⟩
    · exact Or.inr (Or.inl ⟨h2, hmk h₂ (by simp [H9]) h2⟩)
    · exact Or.inr (Or.inr ⟨h3, hmk h₃ (by simp [H9]) h3⟩)
  let other : Fin 13 → Block → Fin 13 := fun h e =>
    if hm : e ∈ G' ∧ h ∈ e then Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp hm.1).2 hm.2) else 0
  have hother_ok : ∀ h : Fin 13, h ∈ H9 → ∀ e ∈ G', e ∉ G_in → h ∈ e →
      other h e ∈ N h ∧ e = {h, other h e} := fun h hh e he hnin hhe => by
    dsimp only [other]; rw [dif_pos ⟨he, hhe⟩]
    have hs := Classical.choose_spec (pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe)
    have huU : Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe) ∈ U :=
      mem_sdiff.mpr ⟨mem_univ _, fun huH => hnin (mem_filter.mpr ⟨he, by
        have hsub : e ⊆ H9 := by
          rw [hs.2]; intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        rw [inter_eq_left.mpr hsub, (mem_filter.mp he).2]⟩)⟩
    exact ⟨mem_filter.mpr ⟨huU, hs.2 ▸ he⟩, hs.2⟩

  have hnot_two : ∀ e ∈ G', e ∉ G_in →
      (h₁ ∈ e → h₂ ∉ e ∧ h₃ ∉ e) ∧ (h₂ ∈ e → h₃ ∉ e) := fun e he hnin => by
    have hne_both : ∀ a b : Fin 13, a ∈ H9 → b ∈ H9 → a ≠ b → a ∈ e → b ∈ e → False :=
      fun a b ha hb hab hae hbe => hnin (mem_filter.mpr ⟨he, by
        have hsub : ({a, b} : Block) ⊆ e ∩ H9 := by
          intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
        have hge2 := card_pair hab ▸ card_le_card hsub
        have hle2 := (card_le_card (inter_subset_left (s₁ := e) (s₂ := H9))).trans_eq (mem_filter.mp he).2
        omega⟩)
    exact ⟨fun h1 => ⟨hne_both h₁ h₂ (by simp [H9]) (by simp [H9]) h12 h1,
                      hne_both h₁ h₃ (by simp [H9]) (by simp [H9]) h13 h1⟩,
           fun h2 => hne_both h₂ h₃ (by simp [H9]) (by simp [H9]) h23 h2⟩
  let cG : Block → Fin 13 := fun e =>
    if e ∈ G_in then cIn e
    else if h₁ ∈ e then f₁ (other h₁ e)
    else if h₂ ∈ e then f₂ (other h₂ e)
    else f₃ (other h₃ e)
  apply contradict_of_G'_coloring hL hS'L hnot hc3 (cG := cG)
  · intro e he u hu; dsimp only [cG]
    by_cases hin : e ∈ G_in
    · rw [if_pos hin]; exact hcIn_ok e hin u hu
    · rw [if_neg hin]
      by_cases h1e : h₁ ∈ e
      · rw [if_pos h1e]; have hs := hother_ok h₁ (by simp [H9]) e he hin h1e
        rw [hs.2, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
        · exact (hf1 _ hs.1).1
        · exact (hf1 _ hs.1).2.1
      · rw [if_neg h1e]
        by_cases h2e : h₂ ∈ e
        · rw [if_pos h2e]; have hs := hother_ok h₂ (by simp [H9]) e he hin h2e
          rw [hs.2, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
          · exact (hf2 _ hs.1).1
          · exact (hf2 _ hs.1).2.1
        · rw [if_neg h2e]
          have h3e : h₃ ∈ e := ((hG'_hit e he).resolve_left h1e).resolve_left h2e
          have hs := hother_ok h₃ (by simp [H9]) e he hin h3e
          rw [hs.2, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
          · exact (hf3 _ hs.1).1
          · exact (hf3 _ hs.1).2.1
  ·
    have hGin_sub : ∀ e ∈ G_in, e ⊆ H9 := fun e he =>
      (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9))
        (by rw [(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2])).symm ▸ inter_subset_right
    have hIn_vs_B : ∀ a ∈ G_in, ∀ b ∈ G', b ∉ G_in → (a ∩ b).Nonempty → cG a ≠ cG b := by
      intro a ha b hb hbn ⟨w, hw⟩; rw [mem_inter] at hw
      have hwH : w ∈ H9 := hGin_sub a ha hw.1
      dsimp only [cG]; rw [if_pos ha, if_neg hbn]
      by_cases h1b : h₁ ∈ b
      · rw [if_pos h1b]; have hs := hother_ok h₁ (by simp [H9]) b hb hbn h1b
        have hwh1 : w = h₁ := by
          have hb2 := hs.2 ▸ hw.2; rw [mem_insert, mem_singleton] at hb2
          exact hb2.resolve_right fun h => (mem_sdiff.mp (mem_filter.mp hs.1).1).2 (h ▸ hwH)
        exact ((hf1 _ hs.1).2.2 a ha (hwh1 ▸ hw.1)).symm
      · rw [if_neg h1b]
        by_cases h2b : h₂ ∈ b
        · rw [if_pos h2b]; have hs := hother_ok h₂ (by simp [H9]) b hb hbn h2b
          have hwh2 : w = h₂ := by
            have hb2 := hs.2 ▸ hw.2; rw [mem_insert, mem_singleton] at hb2
            exact hb2.resolve_right fun h => (mem_sdiff.mp (mem_filter.mp hs.1).1).2 (h ▸ hwH)
          exact ((hf2 _ hs.1).2.2 a ha (hwh2 ▸ hw.1)).symm
        · rw [if_neg h2b]
          have h3b : h₃ ∈ b := ((hG'_hit b hb).resolve_left h1b).resolve_left h2b
          have hs := hother_ok h₃ (by simp [H9]) b hb hbn h3b
          have hwh3 : w = h₃ := by
            have hb2 := hs.2 ▸ hw.2; rw [mem_insert, mem_singleton] at hb2
            exact hb2.resolve_right fun h => (mem_sdiff.mp (mem_filter.mp hs.1).1).2 (h ▸ hwH)
          exact ((hf3 _ hs.1).2.2 a ha (hwh3 ▸ hw.1)).symm
    have hdiff_star : ∀ (ha hb : Fin 13), ha ∈ H9 → hb ∈ H9 → ha ≠ hb →
        ∀ a ∈ G', a ∉ G_in → ha ∈ a → ∀ b ∈ G', b ∉ G_in → hb ∈ b → (a ∩ b).Nonempty →
        other ha a = other hb b := fun ha hb hha hhb hab a haG han haa b hbG hbn hbb ⟨w, hw⟩ => by
      rw [mem_inter] at hw
      have hsa := hother_ok ha hha a haG han haa; have hsb := hother_ok hb hhb b hbG hbn hbb
      rw [hsa.2, hsb.2, mem_insert, mem_singleton, mem_insert, mem_singleton] at hw
      rcases hw.1 with rfl | rfl <;> rcases hw.2 with h | h
      · exact (hab h).elim
      · exact ((mem_sdiff.mp (mem_filter.mp hsb.1).1).2 (h ▸ hha)).elim
      · exact ((mem_sdiff.mp (mem_filter.mp hsa.1).1).2 (h.symm ▸ hhb)).elim
      · exact h
    intro a ha b hb hne hint
    by_cases haIn : a ∈ G_in <;> by_cases hbIn : b ∈ G_in
    · dsimp only [cG]; rw [if_pos haIn, if_pos hbIn]; exact hcIn_prop a haIn b hbIn hne hint
    · exact hIn_vs_B a haIn b hb hbIn hint
    · exact (hIn_vs_B b hbIn a ha haIn (inter_comm a b ▸ hint)).symm
    · dsimp only [cG]; rw [if_neg haIn, if_neg hbIn]
      have h1_H : h₁ ∈ H9 := by simp [H9]
      have h2_H : h₂ ∈ H9 := by simp [H9]
      have h3_H : h₃ ∈ H9 := by simp [H9]
      by_cases ha1 : h₁ ∈ a <;> by_cases hb1 : h₁ ∈ b
      · rw [if_pos ha1, if_pos hb1]; intro heq
        have hsa := hother_ok h₁ h1_H a ha haIn ha1; have hsb := hother_ok h₁ h1_H b hb hbIn hb1
        exact hne (hsa.2.trans ((congrArg (fun u => ({h₁, u} : Block)) (hf1_inj hsa.1 hsb.1 heq)).trans hsb.2.symm))
      · rw [if_pos ha1, if_neg hb1]
        have hsa := hother_ok h₁ h1_H a ha haIn ha1
        by_cases hb2 : h₂ ∈ b
        · rw [if_pos hb2]; have hsb := hother_ok h₂ h2_H b hb hbIn hb2
          have hu := hdiff_star h₁ h₂ h1_H h2_H h12 a ha haIn ha1 b hb hbIn hb2 hint
          rw [hu]; exact h12c _ (mem_inter.mpr ⟨hu ▸ hsa.1, hsb.1⟩)
        · rw [if_neg hb2]; have hb3 : h₃ ∈ b := ((hG'_hit b hb).resolve_left hb1).resolve_left hb2
          have hsb := hother_ok h₃ h3_H b hb hbIn hb3
          have hu := hdiff_star h₁ h₃ h1_H h3_H h13 a ha haIn ha1 b hb hbIn hb3 hint
          rw [hu]; exact h13c _ (mem_inter.mpr ⟨hu ▸ hsa.1, hsb.1⟩)
      · rw [if_neg ha1, if_pos hb1]
        have hsb := hother_ok h₁ h1_H b hb hbIn hb1
        by_cases ha2 : h₂ ∈ a
        · rw [if_pos ha2]; have hsa := hother_ok h₂ h2_H a ha haIn ha2
          have hu := hdiff_star h₂ h₁ h2_H h1_H h12.symm a ha haIn ha2 b hb hbIn hb1 hint
          rw [hu]; exact (h12c _ (mem_inter.mpr ⟨hsb.1, hu ▸ hsa.1⟩)).symm
        · rw [if_neg ha2]; have ha3 : h₃ ∈ a := ((hG'_hit a ha).resolve_left ha1).resolve_left ha2
          have hsa := hother_ok h₃ h3_H a ha haIn ha3
          have hu := hdiff_star h₃ h₁ h3_H h1_H h13.symm a ha haIn ha3 b hb hbIn hb1 hint
          rw [hu]; exact (h13c _ (mem_inter.mpr ⟨hsb.1, hu ▸ hsa.1⟩)).symm
      · rw [if_neg ha1, if_neg hb1]
        by_cases ha2 : h₂ ∈ a <;> by_cases hb2 : h₂ ∈ b
        · rw [if_pos ha2, if_pos hb2]; intro heq
          have hsa := hother_ok h₂ h2_H a ha haIn ha2; have hsb := hother_ok h₂ h2_H b hb hbIn hb2
          exact hne (hsa.2.trans ((congrArg (fun u => ({h₂, u} : Block)) (hf2_inj hsa.1 hsb.1 heq)).trans hsb.2.symm))
        · rw [if_pos ha2, if_neg hb2]
          have hsa := hother_ok h₂ h2_H a ha haIn ha2
          have hb3 : h₃ ∈ b := ((hG'_hit b hb).resolve_left hb1).resolve_left hb2
          have hsb := hother_ok h₃ h3_H b hb hbIn hb3
          have hu := hdiff_star h₂ h₃ h2_H h3_H h23 a ha haIn ha2 b hb hbIn hb3 hint
          rw [hu]; exact h23c _ (mem_inter.mpr ⟨hu ▸ hsa.1, hsb.1⟩)
        · rw [if_neg ha2, if_pos hb2]
          have ha3 : h₃ ∈ a := ((hG'_hit a ha).resolve_left ha1).resolve_left ha2
          have hsa := hother_ok h₃ h3_H a ha haIn ha3
          have hsb := hother_ok h₂ h2_H b hb hbIn hb2
          have hu := hdiff_star h₃ h₂ h3_H h2_H h23.symm a ha haIn ha3 b hb hbIn hb2 hint
          rw [hu]; exact (h23c _ (mem_inter.mpr ⟨hsb.1, hu ▸ hsa.1⟩)).symm
        · rw [if_neg ha2, if_neg hb2]; intro heq
          have ha3 : h₃ ∈ a := ((hG'_hit a ha).resolve_left ha1).resolve_left ha2
          have hb3 : h₃ ∈ b := ((hG'_hit b hb).resolve_left hb1).resolve_left hb2
          have hsa := hother_ok h₃ h3_H a ha haIn ha3; have hsb := hother_ok h₃ h3_H b hb hbIn hb3
          exact hne (hsa.2.trans ((congrArg (fun u => ({h₃, u} : Block)) (hf3_inj hsa.1 hsb.1 heq)).trans hsb.2.symm))

lemma contradict_of_bipartite_3 {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
    (hnot : ¬ Colorable S' 13)
    {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
    (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
    {c3 cIn : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
    {cB : Fin 13 × Fin 13 → Fin 13} :
    let G' := S'.filter (fun b => b.card = 2)
    let H9 : Block := {h₁, h₂, h₃}
    let U : Block := univ \ H9
    let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
    let E_B := (H9 ×ˢ U).filter (fun p => ({p.1, p.2} : Block) ∈ G')
    IsProper G_in 13 cIn →
    (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) →
    (∀ p ∈ E_B, cB p ∉ U3 L c3 p.1 ∧ cB p ∉ U3 L c3 p.2 ∧ ∀ e ∈ G_in, p.1 ∈ e → cB p ≠ cIn e) →
    (∀ p₁ ∈ E_B, ∀ p₂ ∈ E_B, p₁ ≠ p₂ → (p₁.1 = p₂.1 ∨ p₁.2 = p₂.2) → cB p₁ ≠ cB p₂) → False := by
  intro G' H9 U G_in E_B hcIn_prop hcIn_ok hcB_ok hcB_prop
  have hmem : ∀ h : Fin 13, h ∈ H9 → ∀ u ∈ U.filter (fun u => ({h, u} : Block) ∈ G'), (h, u) ∈ E_B :=
    fun h hh u hu => mem_filter.mpr ⟨mem_product.mpr ⟨hh, (mem_filter.mp hu).1⟩, (mem_filter.mp hu).2⟩
  refine contradict_of_3stars hL hS'L hnot h12 h13 h23 hG'_hit hc3
    (f₁ := fun u => cB (h₁, u)) (f₂ := fun u => cB (h₂, u)) (f₃ := fun u => cB (h₃, u))
    hcIn_prop hcIn_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu v hv heq; by_contra hne
    exact hcB_prop (h₁, u) (hmem h₁ (by simp [H9]) u hu) (h₁, v) (hmem h₁ (by simp [H9]) v hv)
      (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) heq
  · intro u hu v hv heq; by_contra hne
    exact hcB_prop (h₂, u) (hmem h₂ (by simp [H9]) u hu) (h₂, v) (hmem h₂ (by simp [H9]) v hv)
      (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) heq
  · intro u hu v hv heq; by_contra hne
    exact hcB_prop (h₃, u) (hmem h₃ (by simp [H9]) u hu) (h₃, v) (hmem h₃ (by simp [H9]) v hv)
      (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) heq
  · intro u hu; exact hcB_ok (h₁, u) (hmem h₁ (by simp [H9]) u hu)
  · intro u hu; exact hcB_ok (h₂, u) (hmem h₂ (by simp [H9]) u hu)
  · intro u hu; exact hcB_ok (h₃, u) (hmem h₃ (by simp [H9]) u hu)
  · intro u hu; rw [mem_inter] at hu
    exact hcB_prop (h₁, u) (hmem h₁ (by simp [H9]) u hu.1) (h₂, u) (hmem h₂ (by simp [H9]) u hu.2)
      (fun h => h12 (congrArg Prod.fst h)) (Or.inr rfl)
  · intro u hu; rw [mem_inter] at hu
    exact hcB_prop (h₁, u) (hmem h₁ (by simp [H9]) u hu.1) (h₃, u) (hmem h₃ (by simp [H9]) u hu.2)
      (fun h => h13 (congrArg Prod.fst h)) (Or.inr rfl)
  · intro u hu; rw [mem_inter] at hu
    exact hcB_prop (h₂, u) (hmem h₂ (by simp [H9]) u hu.1) (h₃, u) (hmem h₃ (by simp [H9]) u hu.2)
      (fun h => h23 (congrArg Prod.fst h)) (Or.inr rfl)

lemma mk_cIn_of_three {L : Space} {c3 : Block → Fin 13} {h₁ h₂ h₃ : Fin 13}
    (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
    {G_in : Space} (hGin_sub : ∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃})
    {c12 c13 c23 : Fin 13} (h12_13 : c12 ≠ c13) (h12_23 : c12 ≠ c23) (h13_23 : c13 ≠ c23)
    (h12_ok : c12 ∉ U3 L c3 h₁ ∧ c12 ∉ U3 L c3 h₂)
    (h13_ok : c13 ∉ U3 L c3 h₁ ∧ c13 ∉ U3 L c3 h₃)
    (h23_ok : c23 ∉ U3 L c3 h₂ ∧ c23 ∉ U3 L c3 h₃) :
    let cIn : Block → Fin 13 := fun e => if e = {h₁, h₂} then c12 else if e = {h₁, h₃} then c13 else c23
    IsProper G_in 13 cIn ∧ (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) ∧
    (cIn {h₁, h₂} = c12) ∧ (cIn {h₁, h₃} = c13) ∧ (cIn {h₂, h₃} = c23) := by
  intro cIn
  have hne1 : ({h₁, h₃} : Block) ≠ {h₁, h₂} := fun h => by
    have : h₃ ∈ ({h₁, h₂} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self h₃)
    rw [mem_insert, mem_singleton] at this; rcases this with h' | h' <;> [exact h13 h'.symm; exact h23 h'.symm]
  have hne2 : ({h₂, h₃} : Block) ≠ {h₁, h₂} := fun h => by
    have : h₃ ∈ ({h₁, h₂} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self h₃)
    rw [mem_insert, mem_singleton] at this; rcases this with h' | h' <;> [exact h13 h'.symm; exact h23 h'.symm]
  have hne3 : ({h₂, h₃} : Block) ≠ {h₁, h₃} := fun h => by
    have : h₂ ∈ ({h₁, h₃} : Block) := h ▸ mem_insert_self h₂ {h₃}
    rw [mem_insert, mem_singleton] at this; rcases this with h' | h' <;> [exact h12 h'.symm; exact h23 h']
  have hv12 : cIn {h₁, h₂} = c12 := by simp [cIn]
  have hv13 : cIn {h₁, h₃} = c13 := by dsimp only [cIn]; rw [if_neg hne1, if_pos rfl]
  have hv23 : cIn {h₂, h₃} = c23 := by dsimp only [cIn]; rw [if_neg hne2, if_neg hne3]
  refine ⟨?_, ?_, hv12, hv13, hv23⟩
  · intro a ha b hb hne _
    rcases hGin_sub a ha with rfl | rfl | rfl <;> rcases hGin_sub b hb with rfl | rfl | rfl
    · exact (hne rfl).elim
    · rw [hv12, hv13]; exact h12_13
    · rw [hv12, hv23]; exact h12_23
    · rw [hv13, hv12]; exact h12_13.symm
    · exact (hne rfl).elim
    · rw [hv13, hv23]; exact h13_23
    · rw [hv23, hv12]; exact h12_23.symm
    · rw [hv23, hv13]; exact h13_23.symm
    · exact (hne rfl).elim
  · intro e he v hv
    rcases hGin_sub e he with rfl | rfl | rfl <;> rw [mem_insert, mem_singleton] at hv
    · rw [hv12]; rcases hv with rfl | rfl; exact h12_ok.1; exact h12_ok.2
    · rw [hv13]; rcases hv with rfl | rfl; exact h13_ok.1; exact h13_ok.2
    · rw [hv23]; rcases hv with rfl | rfl; exact h23_ok.1; exact h23_ok.2

lemma case_H9_3_c4_eq_1 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
    (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {h₁, h₂, h₃})
    (hc4_pos : 0 < (L.filter (fun b => b.card = 4)).card) : False := by
  have hstruct := kempe_core_structure hL hmax hL3 hS'L hnot hmin
  set G' := S'.filter (fun b => b.card = 2)
  set H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
  obtain ⟨_, _, hdeg_bal, hH9_deg, hedge, _⟩ := hstruct
  set U := univ \ H9
  set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
  have hG'_hit : ∀ e ∈ G', h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e := fun e he => by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases (hedge u v huv he).1 with hu | hv <;> rw [hH9_eq, mem_insert, mem_insert, mem_singleton] at *
    · rcases hu with rfl | rfl | rfl <;> simp
    · rcases hv with rfl | rfl | rfl <;> simp
  have hGin_sub : ∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃} := fun e he => by
    have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
    have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9))
      (by rw [(mem_filter.mp he).2, he2])).symm ▸ inter_subset_right
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
    have hx := hH9_eq ▸ heH (mem_insert_self x {y})
    have hy := hH9_eq ▸ heH (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [pair_comm]; exact Or.inl rfl
    · exact (hxy rfl).elim
    · exact Or.inr (Or.inr rfl)
    · rw [pair_comm]; exact Or.inr (Or.inl rfl)
    · rw [pair_comm]; exact Or.inr (Or.inr rfl)
    · exact (hxy rfl).elim
  have hGin_le3 : G_in.card ≤ 3 := by
    have hsub : G_in ⊆ {{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} := fun e he => by
      rcases hGin_sub e he with rfl | rfl | rfl <;> simp
    exact (card_le_card hsub).trans (card_insert_le3 _ _ _)

  have hsumG : ∑ h ∈ H9, deg G' h = G'.card + G_in.card := by
    trans ∑ e ∈ G', (e ∩ H9).card
    · trans ∑ h ∈ H9, ∑ e ∈ G', (if h ∈ e then 1 else 0)
      · refine sum_congr rfl fun h _ => ?_
        rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      · rw [sum_comm]; refine sum_congr rfl fun e _ => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
    · have hpt : ∀ e ∈ G', (e ∩ H9).card = 1 + if e ∈ G_in then 1 else 0 := fun e he => by
        have hpos : 1 ≤ (e ∩ H9).card := by
          rcases hG'_hit e he with h | h | h
          · exact card_pos.mpr ⟨h₁, mem_inter.mpr ⟨h, hH9_eq.symm ▸ by simp⟩⟩
          · exact card_pos.mpr ⟨h₂, mem_inter.mpr ⟨h, hH9_eq.symm ▸ by simp⟩⟩
          · exact card_pos.mpr ⟨h₃, mem_inter.mpr ⟨h, hH9_eq.symm ▸ by simp⟩⟩
        have hle2 : (e ∩ H9).card ≤ 2 := (card_le_card (inter_subset_left (s₁ := e) (s₂ := H9))).trans_eq (mem_filter.mp he).2
        by_cases hin : e ∈ G_in
        · rw [if_pos hin, (mem_filter.mp hin).2]
        · rw [if_neg hin]; have hne2 : (e ∩ H9).card ≠ 2 := fun h2 => hin (mem_filter.mpr ⟨he, h2⟩); omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
        sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      congr 2; ext e; simp only [G_in, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
  have hH9_card3 : H9.card = 3 := by
    rw [hH9_eq, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; exact h23
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hlb18 : 18 ≤ ∑ h ∈ H9, deg G' h := by
    calc 18 = ∑ _h ∈ H9, 6 := by rw [sum_const, smul_eq_mul, hH9_card3]
      _ ≤ ∑ h ∈ H9, deg G' h := sum_le_sum fun h hh => (hH9_deg h hh).1
  have hbud := pair_budget_le_five hL hmax
  have hG'subE2 : G' ⊆ E2 L := fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hG'leE2 := card_le_card hG'subE2
  have hG'15 : G'.card = 15 := by omega
  have hE2_15 : (E2 L).card = 15 := by omega
  have hGin3 : G_in.card = 3 := by omega
  have hc4_1 : (L.filter (fun b => b.card = 4)).card = 1 := by omega
  have hc5_0 : (L.filter (fun b => b.card = 5)).card = 0 := by omega
  have hG'eqE2 : G' = E2 L := eq_of_subset_of_card_le hG'subE2 (by omega)
  obtain ⟨b₄, hb4_eq⟩ := card_eq_one.mp hc4_1
  have hb4_in : b₄ ∈ L.filter (fun b => b.card = 4) := hb4_eq.symm ▸ mem_singleton_self b₄
  have hb4L : b₄ ∈ L := (mem_filter.mp hb4_in).1
  have hb4_card : b₄.card = 4 := (mem_filter.mp hb4_in).2

  have hpar : ∀ v : Fin 13, 2 * deg (L3 L) v + (if v ∈ b₄ then 1 else 0) + deg G' v = 12 := by
    intro v
    have h12 := sum_inc_card_sub_one_eq_12 hL v
    have hsplit : inc (L3 L) v ∪ inc G' v = inc L v ∧ Disjoint (inc (L3 L) v) (inc G' v) := by
      refine ⟨?_, ?_⟩
      · ext a; simp only [inc, L3, hG'eqE2, E2, mem_union, mem_filter]
        constructor
        · rintro (⟨⟨ha, _⟩, hv⟩ | ⟨⟨ha, _⟩, hv⟩) <;> exact ⟨ha, hv⟩
        · rintro ⟨ha, hv⟩; have := hL.hcard a ha
          by_cases h3 : 3 ≤ a.card
          · exact Or.inl ⟨⟨ha, h3⟩, hv⟩
          · exact Or.inr ⟨⟨ha, by omega⟩, hv⟩
      · rw [disjoint_left]; intro a h1 h2; have := (mem_filter.mp (mem_filter.mp h1).1).2
        have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    rw [← hsplit.1, sum_union hsplit.2] at h12
    have hG's : ∑ a ∈ inc G' v, (a.card - 1) = deg G' v := by
      have hpt : ∀ a ∈ inc G' v, a.card - 1 = 1 := fun a ha => by have := (mem_filter.mp (mem_filter.mp ha).1).2; omega
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one, deg]
    have hL3s : ∑ a ∈ inc (L3 L) v, (a.card - 1) = 2 * deg (L3 L) v + if v ∈ b₄ then 1 else 0 := by
      have hpt : ∀ a ∈ inc (L3 L) v, a.card - 1 = 2 + if a = b₄ then 1 else 0 := fun a ha => by
        have haL := (mem_filter.mp (mem_filter.mp ha).1).1
        have ha3 := (mem_filter.mp (mem_filter.mp ha).1).2
        have ha5 := hmax a haL
        by_cases hab : a = b₄
        · rw [if_pos hab, hab, hb4_card]
        · rw [if_neg hab]
          have hne4 : a.card ≠ 4 := fun h4 => hab (mem_singleton.mp (hb4_eq ▸ mem_filter.mpr ⟨haL, h4⟩))
          have hne5 : a.card ≠ 5 := fun h5 => by
            have := card_pos.mpr ⟨a, (mem_filter (p := fun b => b.card = 5)).mpr ⟨haL, h5⟩⟩; omega
          omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, deg,
        sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      congr 1
      by_cases hvb : v ∈ b₄
      · rw [if_pos hvb]
        have heq : (inc (L3 L) v).filter (fun a => a = b₄) = {b₄} := by
          ext a; simp only [inc, L3, mem_filter, mem_singleton]
          exact ⟨And.right, fun h => ⟨⟨⟨h ▸ hb4L, by rw [h, hb4_card]; norm_num⟩, h ▸ hvb⟩, h⟩⟩
        rw [heq, card_singleton]
      · rw [if_neg hvb, card_eq_zero, eq_empty_iff_forall_notMem]
        intro a ha; rw [mem_filter, inc, mem_filter] at ha; exact hvb (ha.2 ▸ ha.1.2)
    omega

  have hdegG6 : ∀ h ∈ H9, deg G' h = 6 := fun h hh => by
    by_contra hne6
    have hgt6 : 7 ≤ deg G' h := by have := (hH9_deg h hh).1; omega
    have hrest : 12 ≤ ∑ x ∈ H9.erase h, deg G' x := by
      calc 12 = ∑ _x ∈ H9.erase h, 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hh, hH9_card3]
        _ ≤ ∑ x ∈ H9.erase h, deg G' x := sum_le_sum fun x hx => (hH9_deg x (mem_of_mem_erase hx)).1
    have hadd := add_sum_erase H9 (deg G') hh; omega
  have hb4_subU : b₄ ⊆ U := fun u hu => mem_sdiff.mpr ⟨mem_univ u, fun huH => by
    have := hpar u; rw [if_pos hu, hdegG6 u huH] at this; omega⟩

  have hb4_deg : ∀ u ∈ b₄, deg G' u = 3 ∧ deg (L3 L) u = 4 := fun u hu => by
    have hpu := hpar u; rw [if_pos hu] at hpu
    have hle3 : deg G' u ≤ 3 := by
      have hsub : inc G' u ⊆ {{h₁, u}, {h₂, u}, {h₃, u}} := fun e he => by
        rw [inc, mem_filter] at he
        obtain ⟨w, hwu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
        have huU := hb4_subU hu
        rcases hG'_hit {u, w} he.1 with h | h | h <;> rw [mem_insert, mem_singleton] at h
        · have hw : w = h₁ := (h.resolve_left fun hx => (mem_sdiff.mp huU).2 (hx ▸ hH9_eq.symm ▸ by simp)).symm
          rw [hw, pair_comm u h₁]; simp
        · have hw : w = h₂ := (h.resolve_left fun hx => (mem_sdiff.mp huU).2 (hx ▸ hH9_eq.symm ▸ by simp)).symm
          rw [hw, pair_comm u h₂]; simp
        · have hw : w = h₃ := (h.resolve_left fun hx => (mem_sdiff.mp huU).2 (hx ▸ hH9_eq.symm ▸ by simp)).symm
          rw [hw, pair_comm u h₃]; simp
      exact (card_le_card hsub).trans (card_insert_le3 _ _ _)
    have hne1 : deg G' u ≠ 1 := by
      intro h1
      obtain ⟨e, he⟩ := card_pos.mp (by rw [← deg, h1]; norm_num : 0 < (inc G' u).card)
      rw [inc, mem_filter] at he
      obtain ⟨h, hhu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
      have hhH : h ∈ H9 := (hedge u h hhu.symm he.1).1.resolve_left (mem_sdiff.mp (hb4_subU hu)).2
      have hS'h9 : deg S' h = 9 := by
        have := (mem_filter.mp hhH).2; have := (hH9_deg h hhH).2; have := hdegG6 h hhH
        have : deg S' h ≤ deg (L3 L) h + deg G' h := deg_S'_le hL hS'L h; omega
      have hS'u6 : deg S' u ≤ 6 := by
        have : deg S' u ≤ deg (L3 L) u + deg G' u := deg_S'_le hL hS'L u; omega
      have hbd := min_core_bdeg_ge_13 hnot hmin (mem_filter.mp he.1).1
      have hle := bdeg_le_sum_deg_sub_one ({u, h} : Block) (mem_filter.mp he.1).1
      rw [sum_pair hhu.symm] at hle
      exact (hedge u h hhu.symm he.1).2.1 ⟨by omega, hS'h9⟩
    omega

  set E_B : Finset (Fin 13 × Fin 13) := (H9 ×ˢ U).filter (fun p => ({p.1, p.2} : Block) ∈ G')
  have hEB_eq : E_B = H9 ×ˢ b₄ := by
    have hsub : H9 ×ˢ b₄ ⊆ E_B := fun p hp => by
      rw [mem_product] at hp
      have h3u := (hb4_deg p.2 hp.2).1

      have hsub3 : inc G' p.2 ⊆ H9.image (fun h => ({h, p.2} : Block)) := fun e he => by
        rw [inc, mem_filter] at he
        obtain ⟨w, hwu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
        have hwH : w ∈ H9 := (hedge p.2 w hwu.symm he.1).1.resolve_left (mem_sdiff.mp (hb4_subU hp.2)).2
        exact mem_image.mpr ⟨w, hwH, pair_comm w p.2⟩
      have heq3 : inc G' p.2 = H9.image (fun h => ({h, p.2} : Block)) :=
        eq_of_subset_of_card_le hsub3 (card_image_le.trans (by rw [hH9_card3, ← deg, h3u]))
      have hmem : ({p.1, p.2} : Block) ∈ inc G' p.2 := heq3.symm ▸ mem_image_of_mem _ hp.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp.1, hb4_subU hp.2⟩, (mem_filter.mp hmem).1⟩

    have hEB_card : E_B.card = 12 := by
      have himg : E_B.image (fun p => ({p.1, p.2} : Block)) = G' \ G_in := by
        ext e; simp only [E_B, mem_image, mem_filter, mem_product, mem_sdiff]
        constructor
        · rintro ⟨⟨h, u⟩, ⟨⟨hh, huU⟩, he⟩, rfl⟩
          refine ⟨he, fun hin => ?_⟩
          have heH : ({h, u} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {h, u}) (s₂ := H9))
            (by rw [(mem_filter.mp hin).2, (mem_filter.mp he).2])).symm ▸ inter_subset_right
          exact (mem_sdiff.mp huU).2 (heH (mem_insert_of_mem (mem_singleton_self u)))
        · rintro ⟨he, hnin⟩
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
          rcases (hedge x y hxy he).1 with hx | hy
          · have hyU : y ∈ U := mem_sdiff.mpr ⟨mem_univ y, fun hyH => hnin (mem_filter.mpr ⟨he, by
              have hsub2 : ({x, y} : Block) ⊆ H9 := by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
              rw [inter_eq_left.mpr hsub2, card_pair hxy]⟩)⟩
            exact ⟨(x, y), ⟨⟨hx, hyU⟩, he⟩, rfl⟩
          · have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ x, fun hxH => hnin (mem_filter.mpr ⟨he, by
              have hsub2 : ({x, y} : Block) ⊆ H9 := by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
              rw [inter_eq_left.mpr hsub2, card_pair hxy]⟩)⟩
            exact ⟨(y, x), ⟨⟨hy, hxU⟩, pair_comm x y ▸ he⟩, pair_comm y x⟩
      have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Block)) (E_B : Set (Fin 13 × Fin 13)) := by
        intro p₁ h1 p₂ h2 heq; dsimp only at heq
        have hp1 := mem_product.mp (mem_filter.mp (mem_coe.mp h1)).1
        have hp2 := mem_product.mp (mem_filter.mp (mem_coe.mp h2)).1
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Block) := heq ▸ mem_insert_self _ _
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_insert, mem_singleton] at hm1 hm2
        exact Prod.ext (hm1.resolve_right fun h => (mem_sdiff.mp hp2.2).2 (h ▸ hp1.1))
          (hm2.resolve_left fun h => (mem_sdiff.mp hp1.2).2 (h ▸ hp2.1))
      rw [← card_image_of_injOn hinj, himg, card_sdiff, inter_eq_left.mpr (filter_subset _ G'), hG'15, hGin3]
    exact (eq_of_subset_of_card_le hsub (by rw [card_product, hH9_card3, hb4_card, hEB_card])).symm

  obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
  have hd3_H9 : ∀ h ∈ H9, (U3 L c3 h).card ≤ 3 := fun h hh => (card_U3_eq hb6.1 h).le.trans (hH9_deg h hh).2
  have hpick : ∀ (A B S : Finset (Fin 13)), A.card ≤ 3 → B.card ≤ 3 → S.card ≤ 2 →
      ∃ γ, γ ∉ A ∧ γ ∉ B ∧ γ ∉ S := fun A B S hA hB hS => by
    have h8 : (A ∪ B ∪ S).card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl) |>.trans (by omega)
    obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega : 0 < (univ \ (A ∪ B ∪ S)).card)
    rw [mem_sdiff, mem_union, mem_union, not_or, not_or] at hγ; exact ⟨γ, hγ.2.1.1, hγ.2.1.2, hγ.2.2⟩
  have h1H : h₁ ∈ H9 := hH9_eq.symm ▸ by simp
  have h2H : h₂ ∈ H9 := hH9_eq.symm ▸ by simp
  have h3H : h₃ ∈ H9 := hH9_eq.symm ▸ by simp
  obtain ⟨c12, h12a, h12b, _⟩ := hpick _ _ ∅ (hd3_H9 h₁ h1H) (hd3_H9 h₂ h2H) (by simp)
  obtain ⟨c13, h13a, h13b, h13s⟩ := hpick _ _ {c12} (hd3_H9 h₁ h1H) (hd3_H9 h₃ h3H) (by simp)
  obtain ⟨c23, h23a, h23b, h23s⟩ := hpick _ _ {c12, c13} (hd3_H9 h₂ h2H) (hd3_H9 h₃ h3H) (card_insert_le _ _ |>.trans (by simp))
  simp only [mem_insert, mem_singleton, not_or] at h13s h23s
  have hcIn_all := mk_cIn_of_three h12 h13 h23 hGin_sub (Ne.symm h13s) (Ne.symm h23s.1) (Ne.symm h23s.2)
    ⟨h12a, h12b⟩ ⟨h13a, h13b⟩ ⟨h23a, h23b⟩
  let cIn : Block → Fin 13 := fun e => if e = {h₁, h₂} then c12 else if e = {h₁, h₃} then c13 else c23
  let Ls : Fin 13 × Fin 13 → Finset (Fin 13) := fun p =>
    (F13 L c3 p.1 \ (inc G_in p.1).image cIn) ∩ F13 L c3 p.2
  obtain ⟨cB, hcB_mem, hcB_prop⟩ := galvin_list_edge_coloring E_B 4 (by norm_num)
    (fun h => by
      rw [hEB_eq]
      by_cases hh : h ∈ H9
      · have heq : ((H9 ×ˢ b₄).filter (fun p => p.1 = h)) = ({h} : Finset (Fin 13)) ×ˢ b₄ := by
          ext p; simp only [mem_filter, mem_product, mem_singleton]; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hh, h2⟩, h1⟩⟩
        rw [heq, card_product, card_singleton, hb4_card]
      · have hemp : ((H9 ×ˢ b₄).filter (fun p => p.1 = h)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_product] at hp; exact hh (hp.2 ▸ hp.1.1)
        rw [hemp, card_empty]; omega)
    (fun u => by
      rw [hEB_eq]
      by_cases hu : u ∈ b₄
      · have heq : ((H9 ×ˢ b₄).filter (fun p => p.2 = u)) = H9 ×ˢ ({u} : Finset (Fin 13)) := by
          ext p; simp only [mem_filter, mem_product, mem_singleton]; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hu⟩, h2⟩⟩
        rw [heq, card_product, hH9_card3, card_singleton]; omega
      · have hemp : ((H9 ×ˢ b₄).filter (fun p => p.2 = u)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_product] at hp; exact hu (hp.2 ▸ hp.1.2)
        rw [hemp, card_empty]; omega)
    Ls
    (fun p hp => by
      rw [hEB_eq, mem_product] at hp
      have hF1 : 10 ≤ (F13 L c3 p.1).card := by rw [card_F13_eq hb6.1]; have := (hH9_deg p.1 hp.1).2; omega
      have hF2 : 9 ≤ (F13 L c3 p.2).card := by rw [card_F13_eq hb6.1, (hb4_deg p.2 hp.2).2]
      have hIn2 : ((inc G_in p.1).image cIn).card ≤ 2 := by
        have hsub : inc G_in p.1 ⊆ (H9.erase p.1).image (fun q => ({p.1, q} : Block)) := fun e he => by
          rw [inc, mem_filter] at he
          obtain ⟨q, hqp, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
          have heH : ({p.1, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {p.1, q}) (s₂ := H9))
            (by rw [(mem_filter.mp he.1).2, card_pair hqp.symm])).symm ▸ inter_subset_right
          exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqp, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
        exact card_image_le.trans ((card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem hp.1, hH9_card3])))
      have hrem8 : 8 ≤ (F13 L c3 p.1 \ (inc G_in p.1).image cIn).card := by
        rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := (inc G_in p.1).image cIn) (s₂ := F13 L c3 p.1))).trans hIn2; omega
      have hci := card_union_add_card_inter (F13 L c3 p.1 \ (inc G_in p.1).image cIn) (F13 L c3 p.2)
      have h13 : ((F13 L c3 p.1 \ (inc G_in p.1).image cIn) ∪ F13 L c3 p.2).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
      dsimp only [Ls]; omega)
  refine contradict_of_bipartite_3 hL hS'L hnot h12 h13 h23 hG'_hit hb6.1 (cIn := cIn) (cB := cB)
    (by dsimp only [G_in] at hcIn_all; rw [← hH9_eq]; exact hcIn_all.1)
    (by rw [← hH9_eq]; exact hcIn_all.2.1) ?_ ?_
  · intro p hp
    have hp' : p ∈ E_B := by dsimp only [E_B, U, G']; rw [hH9_eq]; exact hp
    have hm := hcB_mem p hp'; dsimp only [Ls] at hm; rw [mem_inter, mem_sdiff] at hm
    refine ⟨(mem_sdiff.mp hm.1.1).2, (mem_sdiff.mp hm.2).2, fun e he hpe heq => ?_⟩
    have he' : e ∈ G_in := by dsimp only [G_in, G']; rw [hH9_eq]; exact he
    exact hm.1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨he', hpe⟩, heq.symm⟩)
  · intro p₁ h1 p₂ h2
    exact hcB_prop p₁ (by dsimp only [E_B, U, G']; rw [hH9_eq]; exact h1)
      p₂ (by dsimp only [E_B, U, G']; rw [hH9_eq]; exact h2)

lemma case_H9_3_a_ge_3 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
    (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
    (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {h₁, h₂, h₃})
    (hall3 : ∀ b ∈ L3 L, b.card = 3)
    (ha3 : 3 ≤ ((univ \ ((univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v))).filter
      (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card) : False := by
  have hstruct := kempe_core_structure hL hmax hL3 hS'L hnot hmin
  set G' := S'.filter (fun b => b.card = 2)
  set H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
  obtain ⟨_, _, hdeg_bal, hH9_deg, hedge, _⟩ := hstruct
  set U := univ \ H9
  set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
  set Z := U.filter (fun u => deg G' u = 3)
  have hH9_card3 : H9.card = 3 := by
    rw [hH9_eq, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; exact h23
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hG'_hit : ∀ e ∈ G', h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e := fun e he => by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases (hedge u v huv he).1 with hu | hv <;> rw [hH9_eq, mem_insert, mem_insert, mem_singleton] at *
    · rcases hu with rfl | rfl | rfl <;> simp
    · rcases hv with rfl | rfl | rfl <;> simp
  have hGin_sub : ∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃} := fun e he => by
    have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
    have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9))
      (by rw [(mem_filter.mp he).2, he2])).symm ▸ inter_subset_right
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
    have hx := hH9_eq ▸ heH (mem_insert_self x {y}); have hy := hH9_eq ▸ heH (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [pair_comm]; exact Or.inl rfl
    · exact (hxy rfl).elim
    · exact Or.inr (Or.inr rfl)
    · rw [pair_comm]; exact Or.inr (Or.inl rfl)
    · rw [pair_comm]; exact Or.inr (Or.inr rfl)
    · exact (hxy rfl).elim
  have hGin_le3 : G_in.card ≤ 3 :=
    (card_le_card (show G_in ⊆ {{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} from fun e he => by
      rcases hGin_sub e he with rfl | rfl | rfl <;> simp)).trans (card_insert_le3 _ _ _)

  have hE2_even : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (E2 L) v = 12 := fun v => by
    have h12 := sum_inc_card_sub_one_eq_12 hL v
    have hsp : inc (L3 L) v ∪ inc (E2 L) v = inc L v ∧ Disjoint (inc (L3 L) v) (inc (E2 L) v) := by
      refine ⟨?_, ?_⟩
      · ext a; simp only [inc, L3, E2, mem_union, mem_filter]
        exact ⟨fun h => by rcases h with ⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩ <;> exact ⟨h, hv⟩,
               fun ⟨ha, hv⟩ => by have := hL.hcard a ha; by_cases h3 : 3 ≤ a.card; exact Or.inl ⟨⟨ha, h3⟩, hv⟩; exact Or.inr ⟨⟨ha, by omega⟩, hv⟩⟩
      · rw [disjoint_left]; intro a h1 h2; have := (mem_filter.mp (mem_filter.mp h1).1).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    rw [← hsp.1, sum_union hsp.2] at h12
    have h3s : ∑ a ∈ inc (L3 L) v, (a.card - 1) = 2 * deg (L3 L) v := by
      rw [sum_congr rfl fun a ha => by rw [hall3 a (mem_filter.mp ha).1], sum_const, smul_eq_mul, mul_comm, deg]
    have h2s : ∑ a ∈ inc (E2 L) v, (a.card - 1) = deg (E2 L) v := by
      rw [sum_congr rfl fun a ha => show a.card - 1 = 1 by have := (mem_filter.mp (mem_filter.mp ha).1).2; omega,
        sum_const, smul_eq_mul, mul_one, deg]
    omega
  have hG'subE2 : G' ⊆ E2 L := fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hbud := pair_budget_le_five hL hmax
  have hE2_le18 : (E2 L).card ≤ 18 := by omega
  have hZ_odd : Z.card ≤ 2 * ((E2 L).card - G'.card) := by
    have hdiff : ∑ v : Fin 13, (deg (E2 L) v - deg G' v) = 2 * ((E2 L).card - G'.card) := by
      have hsum_deg : ∀ S : Space, (∀ e ∈ S, e.card = 2) → ∑ v : Fin 13, deg S v = 2 * S.card := fun S h2 => by
        trans ∑ v : Fin 13, ∑ e ∈ S, (if v ∈ e then 1 else 0)
        · refine sum_congr rfl fun v _ => by rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
        · rw [sum_comm]; refine (sum_congr rfl fun e he => by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter, h2 e he]).trans ?_
          rw [sum_const, smul_eq_mul, mul_comm]
      have hle : ∀ v : Fin 13, deg G' v ≤ deg (E2 L) v := fun v => card_le_card (filter_subset_filter _ hG'subE2)
      have hadd : ∑ v : Fin 13, (deg (E2 L) v - deg G' v) + ∑ v : Fin 13, deg G' v = ∑ v : Fin 13, deg (E2 L) v := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)
      rw [hsum_deg G' (fun e he => (mem_filter.mp he).2), hsum_deg (E2 L) (fun e he => (mem_filter.mp he).2)] at hadd
      omega
    have hgeZ : Z.card ≤ ∑ v : Fin 13, (deg (E2 L) v - deg G' v) := by
      calc Z.card = ∑ _v ∈ Z, 1 := by simp
        _ ≤ ∑ v ∈ Z, (deg (E2 L) v - deg G' v) := sum_le_sum fun v hv => by
            have hv3 := (mem_filter.mp hv).2; have hev := hE2_even v
            have hle : deg G' v ≤ deg (E2 L) v := card_le_card (filter_subset_filter (v ∈ ·) hG'subE2)
            omega
        _ ≤ ∑ v : Fin 13, (deg (E2 L) v - deg G' v) := sum_le_sum_of_subset_of_nonneg (subset_univ Z) (fun _ _ _ => Nat.zero_le _)
    omega
  have hsumG : ∑ h ∈ H9, deg G' h = G'.card + G_in.card := by
    trans ∑ e ∈ G', (e ∩ H9).card
    · trans ∑ h ∈ H9, ∑ e ∈ G', (if h ∈ e then 1 else 0)
      · refine sum_congr rfl fun h _ => by rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      · rw [sum_comm]; refine sum_congr rfl fun e _ => by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
    · have hpt : ∀ e ∈ G', (e ∩ H9).card = 1 + if e ∈ G_in then 1 else 0 := fun e he => by
        have hpos : 1 ≤ (e ∩ H9).card := by
          rcases hG'_hit e he with h | h | h
          · exact card_pos.mpr ⟨h₁, mem_inter.mpr ⟨h, hH9_eq.symm ▸ by simp⟩⟩
          · exact card_pos.mpr ⟨h₂, mem_inter.mpr ⟨h, hH9_eq.symm ▸ by simp⟩⟩
          · exact card_pos.mpr ⟨h₃, mem_inter.mpr ⟨h, hH9_eq.symm ▸ by simp⟩⟩
        have hle2 : (e ∩ H9).card ≤ 2 := (card_le_card (inter_subset_left (s₁ := e) (s₂ := H9))).trans_eq (mem_filter.mp he).2
        by_cases hin : e ∈ G_in
        · rw [if_pos hin, (mem_filter.mp hin).2]
        · rw [if_neg hin]; have hne2 : (e ∩ H9).card ≠ 2 := fun h2 => hin (mem_filter.mpr ⟨he, h2⟩); omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
        sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      congr 2; ext e; simp only [G_in, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
  have hlb18 : 18 ≤ ∑ h ∈ H9, deg G' h := by
    calc 18 = ∑ _h ∈ H9, 6 := by rw [sum_const, smul_eq_mul, hH9_card3]
      _ ≤ ∑ h ∈ H9, deg G' h := sum_le_sum fun h hh => (hH9_deg h hh).1
  have hG'le16 : G'.card ≤ 16 := by omega
  have hG'ge15 : 15 ≤ G'.card := by omega
  have hGin_ge2 : 2 ≤ G_in.card := by omega
  have hdegG_le7 : ∀ h ∈ H9, deg G' h ≤ 7 := fun h hh => by
    have hrest : 12 ≤ ∑ x ∈ H9.erase h, deg G' x := by
      calc 12 = ∑ _x ∈ H9.erase h, 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hh, hH9_card3]
        _ ≤ ∑ x ∈ H9.erase h, deg G' x := sum_le_sum fun x hx => (hH9_deg x (mem_of_mem_erase hx)).1
    have hadd := add_sum_erase H9 (deg G') hh; omega
  set E_B : Finset (Fin 13 × Fin 13) := (H9 ×ˢ U).filter (fun p => ({p.1, p.2} : Block) ∈ G')
  set E_Z : Finset (Fin 13 × Fin 13) := H9 ×ˢ Z
  set E_rem : Finset (Fin 13 × Fin 13) := E_B \ E_Z
  have hEZ_sub : E_Z ⊆ E_B := fun p hp => by
    rw [mem_product] at hp; have huU := (mem_filter.mp hp.2).1; have hu3 := (mem_filter.mp hp.2).2
    have hsub3 : inc G' p.2 ⊆ H9.image (fun h => ({h, p.2} : Block)) := fun e he => by
      rw [inc, mem_filter] at he; obtain ⟨w, hwu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
      have hwH : w ∈ H9 := (hedge p.2 w hwu.symm he.1).1.resolve_left (mem_sdiff.mp huU).2
      exact mem_image.mpr ⟨w, hwH, pair_comm w p.2⟩
    have heq3 : inc G' p.2 = H9.image (fun h => ({h, p.2} : Block)) :=
      eq_of_subset_of_card_le hsub3 (card_image_le.trans (by rw [hH9_card3, ← deg, hu3]))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp.1, huU⟩, (mem_filter.mp (heq3.symm ▸ mem_image_of_mem _ hp.1)).1⟩
  have hEB_degL : ∀ h ∈ H9, (E_B.filter (fun p => p.1 = h)).card + deg G_in h = deg G' h := fun h hh => by
    have himg : (E_B.filter (fun p => p.1 = h)).image (fun p => ({p.1, p.2} : Block)) = inc G' h \ inc G_in h := by
      ext e; simp only [E_B, inc, mem_image, mem_filter, mem_product, mem_sdiff]
      constructor
      · rintro ⟨⟨h', u⟩, ⟨⟨⟨_, huU⟩, he⟩, rfl⟩, rfl⟩
        refine ⟨⟨he, mem_insert_self _ _⟩, fun hin => (mem_sdiff.mp huU).2 ?_⟩
        have heH : ({h', u} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {h', u}) (s₂ := H9))
          (by rw [(mem_filter.mp hin.1).2, (mem_filter.mp he).2])).symm ▸ inter_subset_right
        exact heH (mem_insert_of_mem (mem_singleton_self u))
      · rintro ⟨⟨he, hhe⟩, hnin⟩
        obtain ⟨u, huh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe
        have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, fun huH => hnin ⟨mem_filter.mpr ⟨he, by
          have hs : ({h, u} : Block) ⊆ H9 := by intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          rw [inter_eq_left.mpr hs, card_pair huh.symm]⟩, hhe⟩⟩
        exact ⟨(h, u), ⟨⟨⟨hh, huU⟩, he⟩, rfl⟩, rfl⟩
    have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Block)) ((E_B.filter (fun p => p.1 = h) : Finset _) : Set _) := by
      intro p₁ h1 p₂ h2 heq; dsimp only at heq
      have h1' := mem_filter.mp (mem_coe.mp h1); have h2' := mem_filter.mp (mem_coe.mp h2)
      have hne : p₁.2 ≠ h := fun he => (mem_sdiff.mp (mem_product.mp (mem_filter.mp h1'.1).1).2).2 (he ▸ hh)
      have hm : p₁.2 ∈ ({p₂.1, p₂.2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton, h2'.2] at hm
      exact Prod.ext (h1'.2.trans h2'.2.symm) (hm.resolve_left hne)
    have hsub : inc G_in h ⊆ inc G' h := filter_subset_filter _ (filter_subset _ G')
    have hc : (E_B.filter (fun p => p.1 = h)).card = deg G' h - deg G_in h := by
      rw [← card_image_of_injOn hinj, himg, card_sdiff, inter_eq_left.mpr hsub, deg, deg]
    have := card_le_card hsub; rw [deg, deg] at *; omega
  have hEZ_degL : ∀ h ∈ H9, (E_Z.filter (fun p => p.1 = h)).card = Z.card := fun h hh => by
    have heq : E_Z.filter (fun p => p.1 = h) = ({h} : Finset (Fin 13)) ×ˢ Z := by
      ext p; simp only [E_Z, mem_filter, mem_product, mem_singleton]; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hh, h2⟩, h1⟩⟩
    rw [heq, card_product, card_singleton, one_mul]
  have hErem_degL : ∀ h ∈ H9, (E_rem.filter (fun p => p.1 = h)).card + Z.card + deg G_in h = deg G' h := fun h hh => by
    have hsub : E_Z.filter (fun p => p.1 = h) ⊆ E_B.filter (fun p => p.1 = h) := filter_subset_filter _ hEZ_sub
    have heq : E_rem.filter (fun p => p.1 = h) = E_B.filter (fun p => p.1 = h) \ E_Z.filter (fun p => p.1 = h) := by
      ext p; simp only [E_rem, mem_filter, mem_sdiff]; tauto
    have h1 := hEB_degL h hh; have h2 := hEZ_degL h hh; have h3 := card_le_card hsub
    rw [heq, card_sdiff, inter_eq_left.mpr hsub, h2] at *; omega
  have hGin_pos : ∀ h ∈ H9, 1 ≤ deg G_in h ∧ deg G_in h ≤ 2 := fun h hh => by
    have hsub : inc G_in h ⊆ (H9.erase h).image (fun q => ({h, q} : Block)) := fun e he => by
      rw [inc, mem_filter] at he
      obtain ⟨q, hqh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
      have heH : ({h, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {h, q}) (s₂ := H9))
        (by rw [(mem_filter.mp he.1).2, card_pair hqh.symm])).symm ▸ inter_subset_right
      exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqh, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
    have hle2 : deg G_in h ≤ 2 := (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem hh, hH9_card3]))
    have hge1 : 1 ≤ deg G_in h := by
      by_contra h0

      have hne_all : ∀ e ∈ G_in, h ∉ e := fun e he hhe => by
        have : 1 ≤ deg G_in h := card_pos.mpr ⟨e, (mem_filter (p := fun b => h ∈ b)).mpr ⟨he, hhe⟩⟩; omega
      have h2er : (H9.erase h).card = 2 := by rw [card_erase_of_mem hh, hH9_card3]
      obtain ⟨q₁, q₂, hq12, hqeq⟩ := card_eq_two.mp h2er
      have hsub1 : G_in ⊆ {{q₁, q₂}} := fun e he => by
        rw [mem_singleton]
        have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
        have heH : e ⊆ H9.erase h := fun x hx => mem_erase.mpr ⟨fun hxh => hne_all e he (hxh ▸ hx),
          ((eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9))
            (by rw [(mem_filter.mp he).2, he2])).symm ▸ inter_subset_right) hx⟩
        exact eq_of_subset_of_card_le (hqeq ▸ heH) (by rw [card_pair hq12, he2])
      have := (card_le_card hsub1).trans_eq (card_singleton _); omega
    exact ⟨hge1, hle2⟩

  have hZ_le4 : Z.card ≤ 4 := by
    have h1 := hErem_degL h₁ (hH9_eq.symm ▸ by simp)
    have h2 := hErem_degL h₂ (hH9_eq.symm ▸ by simp)
    have h3 := hErem_degL h₃ (hH9_eq.symm ▸ by simp)
    have hs := hsumG; rw [hH9_eq, sum_insert, sum_insert, sum_singleton] at hs
    · have : deg G_in h₁ + deg G_in h₂ + deg G_in h₃ = 2 * G_in.card := by
        have hsum_in : ∑ h ∈ H9, deg G_in h = 2 * G_in.card := by
          trans ∑ e ∈ G_in, (e ∩ H9).card
          · trans ∑ h ∈ H9, ∑ e ∈ G_in, (if h ∈ e then 1 else 0)
            · refine sum_congr rfl fun h _ => by rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
            · rw [sum_comm]; refine sum_congr rfl fun e _ => by
                rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
          · rw [sum_congr rfl fun e he => (mem_filter.mp he).2, sum_const, smul_eq_mul, mul_comm]
        rw [hH9_eq, sum_insert, sum_insert, sum_singleton] at hsum_in
        · omega
        · simp only [mem_singleton]; exact h23
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
      omega
    · simp only [mem_singleton]; exact h23
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩

  obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
  have hd3_H9 : ∀ h ∈ H9, (U3 L c3 h).card ≤ 3 := fun h hh => (card_U3_eq hb6.1 h).le.trans (hH9_deg h hh).2
  have hpick : ∀ (A B S : Finset (Fin 13)), A.card ≤ 3 → B.card ≤ 3 → S.card ≤ 2 →
      ∃ γ, γ ∉ A ∧ γ ∉ B ∧ γ ∉ S := fun A B S hA hB hS => by
    have h8 : (A ∪ B ∪ S).card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl) |>.trans (by omega)
    obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega : 0 < (univ \ (A ∪ B ∪ S)).card)
    rw [mem_sdiff, mem_union, mem_union, not_or, not_or] at hγ; exact ⟨γ, hγ.2.1.1, hγ.2.1.2, hγ.2.2⟩
  have h1H : h₁ ∈ H9 := hH9_eq.symm ▸ by simp
  have h2H : h₂ ∈ H9 := hH9_eq.symm ▸ by simp
  have h3H : h₃ ∈ H9 := hH9_eq.symm ▸ by simp
  obtain ⟨c12, h12a, h12b, _⟩ := hpick _ _ ∅ (hd3_H9 h₁ h1H) (hd3_H9 h₂ h2H) (by simp)
  obtain ⟨c13, h13a, h13b, h13s⟩ := hpick _ _ {c12} (hd3_H9 h₁ h1H) (hd3_H9 h₃ h3H) (by simp)
  obtain ⟨c23, h23a, h23b, h23s⟩ := hpick _ _ {c12, c13} (hd3_H9 h₂ h2H) (hd3_H9 h₃ h3H) (card_insert_le _ _ |>.trans (by simp))
  simp only [mem_insert, mem_singleton, not_or] at h13s h23s
  have hcIn_all := mk_cIn_of_three h12 h13 h23 hGin_sub (Ne.symm h13s) (Ne.symm h23s.1) (Ne.symm h23s.2)
    ⟨h12a, h12b⟩ ⟨h13a, h13b⟩ ⟨h23a, h23b⟩
  let cIn : Block → Fin 13 := fun e => if e = {h₁, h₂} then c12 else if e = {h₁, h₃} then c13 else c23
  let Frem : Fin 13 → Finset (Fin 13) := fun h => F13 L c3 h \ (inc G_in h).image cIn
  have hFrem_card : ∀ h ∈ H9, 13 - deg (L3 L) h - deg G_in h ≤ (Frem h).card := fun h _ => by
    dsimp only [Frem]; rw [card_sdiff, card_F13_eq hb6.1 h]
    have h1 : (((inc G_in h).image cIn) ∩ F13 L c3 h).card ≤ deg G_in h :=
      (card_le_card (inter_subset_left (s₁ := (inc G_in h).image cIn) (s₂ := F13 L c3 h))).trans card_image_le
    omega

  obtain ⟨cr, hcr_mem, hcr_prop⟩ := galvin_list_edge_coloring E_rem 3 (by norm_num)
    (fun h => by
      by_cases hh : h ∈ H9
      · have := hErem_degL h hh; have := hdegG_le7 h hh; have := (hGin_pos h hh).1; omega
      · have hemp : E_rem.filter (fun p => p.1 = h) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_sdiff] at hp
          exact hh (hp.2 ▸ (mem_product.mp (mem_filter.mp hp.1.1).1).1)
        rw [hemp, card_empty]; omega)
    (fun u => by
      by_cases hu : u ∈ U \ Z
      · have hle2 : deg G' u ≤ 2 := by
          have hsub : inc G' u ⊆ {{h₁, u}, {h₂, u}, {h₃, u}} := fun e he => by
            rw [inc, mem_filter] at he; obtain ⟨w, hwu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he.1).2 he.2
            have huU := (mem_sdiff.mp hu).1
            rcases hG'_hit {u, w} he.1 with h | h | h <;> rw [mem_insert, mem_singleton] at h
            · have hw : w = h₁ := (h.resolve_left fun hx => (mem_sdiff.mp huU).2 (hx ▸ h1H)).symm; rw [hw, pair_comm u h₁]; simp
            · have hw : w = h₂ := (h.resolve_left fun hx => (mem_sdiff.mp huU).2 (hx ▸ h2H)).symm; rw [hw, pair_comm u h₂]; simp
            · have hw : w = h₃ := (h.resolve_left fun hx => (mem_sdiff.mp huU).2 (hx ▸ h3H)).symm; rw [hw, pair_comm u h₃]; simp
          have hle3 : deg G' u ≤ 3 := (card_le_card hsub).trans (card_insert_le3 _ _ _)
          have hne3 : deg G' u ≠ 3 := fun h3 => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, h3⟩)
          omega
        have himg : (E_rem.filter (fun p => p.2 = u)).image (fun p => ({p.1, p.2} : Block)) ⊆ inc G' u := by
          intro e he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he; rw [mem_filter, mem_sdiff] at hp
          exact mem_filter.mpr ⟨(mem_filter.mp hp.1.1).2, hp.2 ▸ mem_insert_of_mem (mem_singleton_self p.2)⟩
        have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Block)) ((E_rem.filter (fun p => p.2 = u) : Finset _) : Set _) := by
          intro p₁ h1 p₂ h2 heq; dsimp only at heq
          have h1' := mem_filter.mp (mem_coe.mp h1); have h2' := mem_filter.mp (mem_coe.mp h2)
          have hne : p₁.1 ≠ u := fun he => (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (he ▸ (mem_product.mp (mem_filter.mp (mem_sdiff.mp h1'.1).1).1).1)
          have hm : p₁.1 ∈ ({p₂.1, p₂.2} : Block) := heq ▸ mem_insert_self _ _
          rw [mem_insert, mem_singleton, h2'.2] at hm
          exact Prod.ext (hm.resolve_right hne) (h1'.2.trans h2'.2.symm)
        exact ((card_image_of_injOn hinj).symm.trans_le (card_le_card himg)).trans (by rw [← deg]; omega)
      · have hemp : E_rem.filter (fun p => p.2 = u) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_sdiff] at hp
          have hp1 := mem_product.mp (mem_filter.mp hp.1.1).1
          exact hu (mem_sdiff.mpr ⟨hp.2 ▸ hp1.2, fun huZ => hp.1.2 (mem_product.mpr ⟨hp1.1, hp.2.symm ▸ huZ⟩)⟩)
        rw [hemp, card_empty]; omega)
    (fun p => Frem p.1 ∩ F13 L c3 p.2)
    (fun p hp => by
      have hpB := (mem_sdiff.mp hp).1; have hp1 := mem_product.mp (mem_filter.mp hpB).1
      have hF1 := hFrem_card p.1 hp1.1; have h3h := (hH9_deg p.1 hp1.1).2; have hin2 := (hGin_pos p.1 hp1.1).2
      have hposu : 1 ≤ deg G' p.2 := card_pos.mpr ⟨{p.1, p.2}, mem_filter.mpr ⟨(mem_filter.mp hpB).2, mem_insert_of_mem (mem_singleton_self p.2)⟩⟩
      have h5u : deg (L3 L) p.2 ≤ 5 := by have := hdeg_bal p.2; omega
      have hF2 : 8 ≤ (F13 L c3 p.2).card := by rw [card_F13_eq hb6.1]; omega
      have hci := card_union_add_card_inter (Frem p.1) (F13 L c3 p.2)
      have h13 : (Frem p.1 ∪ F13 L c3 p.2).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
      omega)

  let used_r : Fin 13 → Finset (Fin 13) := fun h => (E_rem.filter (fun p => p.1 = h)).image cr
  let LsZ : Fin 13 × Fin 13 → Finset (Fin 13) := fun p => (Frem p.1 \ used_r p.1) ∩ F13 L c3 p.2
  obtain ⟨cz, hcz_mem, hcz_prop⟩ := galvin_list_edge_coloring E_Z Z.card (by omega)
    (fun h => by
      by_cases hh : h ∈ H9
      · rw [hEZ_degL h hh]
      · have hemp : E_Z.filter (fun p => p.1 = h) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_product] at hp; exact hh (hp.2 ▸ hp.1.1)
        rw [hemp, card_empty]; omega)
    (fun u => by
      by_cases hu : u ∈ Z
      · have heq : E_Z.filter (fun p => p.2 = u) = H9 ×ˢ ({u} : Finset (Fin 13)) := by
          ext p; simp only [E_Z, mem_filter, mem_product, mem_singleton]; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hu⟩, h2⟩⟩
        rw [heq, card_product, hH9_card3, card_singleton]; omega
      · have hemp : E_Z.filter (fun p => p.2 = u) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_filter, mem_product] at hp; exact hu (hp.2 ▸ hp.1.2)
        rw [hemp, card_empty]; omega)
    LsZ
    (fun p hp => by
      rw [mem_product] at hp
      have hbal := hdeg_bal p.1; have hle7 := hdegG_le7 p.1 hp.1; have h3h := (hH9_deg p.1 hp.1).2
      have hS9 : deg (L3 L) p.1 + deg G' p.1 ≤ 9 := by omega
      have her := hErem_degL p.1 hp.1
      have hF1 := hFrem_card p.1 hp.1
      have hused : (used_r p.1).card ≤ (E_rem.filter (fun q => q.1 = p.1)).card := card_image_le
      have hrem_a : 4 + Z.card ≤ (Frem p.1 \ used_r p.1).card := by
        rw [card_sdiff]
        have := (card_le_card (inter_subset_left (s₁ := used_r p.1) (s₂ := Frem p.1))).trans hused
        omega
      have h4z : deg (L3 L) p.2 ≤ 4 := by have := hdeg_bal p.2; have := (mem_filter.mp hp.2).2; omega
      have hFz : 9 ≤ (F13 L c3 p.2).card := by rw [card_F13_eq hb6.1]; omega
      have hci := card_union_add_card_inter (Frem p.1 \ used_r p.1) (F13 L c3 p.2)
      have h13 : ((Frem p.1 \ used_r p.1) ∪ F13 L c3 p.2).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
      dsimp only [LsZ]; omega)

  refine contradict_of_bipartite_3 hL hS'L hnot h12 h13 h23 hG'_hit hb6.1 (cIn := cIn)
    (cB := fun p => if p ∈ E_Z then cz p else cr p)
    (by rw [← hH9_eq]; exact hcIn_all.1) (by rw [← hH9_eq]; exact hcIn_all.2.1) ?_ ?_
  · intro p hp
    have hpB : p ∈ E_B := by dsimp only [E_B, U, G']; rw [hH9_eq]; exact hp
    by_cases hpZ : p ∈ E_Z
    · rw [if_pos hpZ]; have hm := hcz_mem p hpZ; dsimp only [LsZ, Frem] at hm; rw [mem_inter, mem_sdiff, mem_sdiff] at hm
      refine ⟨(mem_sdiff.mp hm.1.1.1).2, (mem_sdiff.mp hm.2).2, fun e he hpe heq => ?_⟩
      exact hm.1.1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨by dsimp only [G_in, G']; rw [hH9_eq]; exact he, hpe⟩, heq.symm⟩)
    · rw [if_neg hpZ]; have hm := hcr_mem p (mem_sdiff.mpr ⟨hpB, hpZ⟩); dsimp only [Frem] at hm; rw [mem_inter, mem_sdiff] at hm
      refine ⟨(mem_sdiff.mp hm.1.1).2, (mem_sdiff.mp hm.2).2, fun e he hpe heq => ?_⟩
      exact hm.1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨by dsimp only [G_in, G']; rw [hH9_eq]; exact he, hpe⟩, heq.symm⟩)
  · intro p₁ h1 p₂ h2 hne hsh
    have h1B : p₁ ∈ E_B := by dsimp only [E_B, U, G']; rw [hH9_eq]; exact h1
    have h2B : p₂ ∈ E_B := by dsimp only [E_B, U, G']; rw [hH9_eq]; exact h2
    by_cases h1Z : p₁ ∈ E_Z <;> by_cases h2Z : p₂ ∈ E_Z
    · rw [if_pos h1Z, if_pos h2Z]; exact hcz_prop p₁ h1Z p₂ h2Z hne hsh
    · rw [if_pos h1Z, if_neg h2Z]
      rcases hsh with hL' | hR'
      · intro heq; have hnu := (mem_sdiff.mp (mem_inter.mp (hcz_mem p₁ h1Z)).1).2
        exact hnu (mem_image.mpr ⟨p₂, mem_filter.mpr ⟨mem_sdiff.mpr ⟨h2B, h2Z⟩, hL'.symm⟩, heq.symm⟩)
      · exact (h2Z (mem_product.mpr ⟨(mem_product.mp (mem_filter.mp h2B).1).1, hR'.symm ▸ (mem_product.mp h1Z).2⟩)).elim
    · rw [if_neg h1Z, if_pos h2Z]
      rcases hsh with hL' | hR'
      · intro heq; have hnu := (mem_sdiff.mp (mem_inter.mp (hcz_mem p₂ h2Z)).1).2
        exact hnu (mem_image.mpr ⟨p₁, mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1B, h1Z⟩, hL'⟩, heq⟩)
      · exact (h1Z (mem_product.mpr ⟨(mem_product.mp (mem_filter.mp h1B).1).1, hR' ▸ (mem_product.mp h2Z).2⟩)).elim
    · rw [if_neg h1Z, if_neg h2Z]; exact hcr_prop p₁ (mem_sdiff.mpr ⟨h1B, h1Z⟩) p₂ (mem_sdiff.mpr ⟨h2B, h2Z⟩) hne hsh

end E19H4
end

theorem Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_case1Proof : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro L hcard hinter hcov hcore hL3 S' hS'L hmin hcond
  by_contra hnot
  have hL : E19H4.IsLinSpace L := ⟨hcard, hinter, hcov⟩
  have hL3' : 20 ≤ (E19H4.L3 L).card := hL3
  have hmax := E19H4.max_block_le_five hL hcore hL3'
  have hstruct := E19H4.kempe_core_structure hL hmax hL3' hS'L hnot hmin
  set G' := S'.filter (fun b => b.card = 2)
  set H9 := (Finset.univ : Finset (Fin 13)).filter (fun v => 9 ≤ E19H4.deg S' v)
  obtain ⟨_, _, _, hH9_deg, hedge, hH9_lo, hH9_hi⟩ := hstruct
  have hne3_close : H9.card ≠ 3 → False := fun hne => by
    rcases (by omega : H9.card = 1 ∨ H9.card = 2 ∨ H9.card = 4) with h1 | h2 | h4
    · exact E19H4.case_H9_eq_1 hL hmax hL3' hS'L hnot hmin h1
    · exact E19H4.case_H9_eq_2 hL hmax hL3' hS'L hnot hmin h2
    · exact E19H4.case_H9_eq_4 hL hmax hL3' hS'L hnot hmin h4
  by_cases h3 : H9.card = 3
  · obtain ⟨h₁, h₂, h₃, h12, h13, h23, hH9_eq⟩ := Finset.card_eq_three.mp h3
    have hG'_ge15 : 15 ≤ G'.card := by
      set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
      have hGin_sub : ∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃} := fun e he => by
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have heH : e ⊆ H9 := (Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := e) (s₂ := H9))
          (by rw [(Finset.mem_filter.mp he).2, he2])).symm ▸ Finset.inter_subset_right
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
        have hx := hH9_eq ▸ heH (Finset.mem_insert_self x {y})
        have hy := hH9_eq ▸ heH (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rw [Finset.pair_comm]; exact Or.inl rfl
        · exact (hxy rfl).elim
        · exact Or.inr (Or.inr rfl)
        · rw [Finset.pair_comm]; exact Or.inr (Or.inl rfl)
        · rw [Finset.pair_comm]; exact Or.inr (Or.inr rfl)
        · exact (hxy rfl).elim
      have hGin_le3 : G_in.card ≤ 3 :=
        (Finset.card_le_card (show G_in ⊆ {{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} from fun e he => by
          rcases hGin_sub e he with rfl | rfl | rfl <;> simp)).trans
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      have hsumG : ∑ h ∈ H9, E19H4.deg G' h ≤ G'.card + G_in.card := by
        have h1 : ∑ h ∈ H9, E19H4.deg G' h = ∑ e ∈ G', (e ∩ H9).card := by
          trans ∑ h ∈ H9, ∑ e ∈ G', (if h ∈ e then 1 else 0)
          · refine Finset.sum_congr rfl fun h _ => by rw [E19H4.deg, E19H4.inc, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [h1]
        calc ∑ e ∈ G', (e ∩ H9).card
            ≤ ∑ e ∈ G', (1 + if (e ∩ H9).card = 2 then 1 else 0) := Finset.sum_le_sum fun e he => by
                have := (Finset.card_le_card (Finset.inter_subset_left (s₁ := e) (s₂ := H9))).trans_eq (Finset.mem_filter.mp he).2
                split_ifs <;> omega
          _ = G'.card + G_in.card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hlb : 18 ≤ ∑ h ∈ H9, E19H4.deg G' h :=
        (by rw [Finset.sum_const, smul_eq_mul, h3] : 18 = ∑ _h ∈ H9, 6).trans_le (Finset.sum_le_sum fun h hh => (hH9_deg h hh).1)
      omega
    have hE2_ge15 : 15 ≤ (E19H4.E2 L).card := hG'_ge15.trans (Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨hS'L (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
    have hbud := E19H4.pair_budget_le_five hL hmax
    have hc5_0 : (L.filter (fun b : E19H4.Block => b.card = 5)).card = 0 := by omega
    by_cases hc4 : 0 < (L.filter (fun b : E19H4.Block => b.card = 4)).card
    · exact E19H4.case_H9_3_c4_eq_1 hL hmax hL3' hS'L hnot hmin h12 h13 h23 hH9_eq hc4
    · have hall3 : ∀ b ∈ E19H4.L3 L, b.card = 3 := fun b hb => by
        have hbL := (Finset.mem_filter.mp hb).1; have hb3 := (Finset.mem_filter.mp hb).2; have hb5 := hmax b hbL
        have hne4 : b.card ≠ 4 := fun h4 => hc4 (Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, h4⟩⟩)
        have hne5 : b.card ≠ 5 := fun h5 => by
          have : 0 < (L.filter (fun x : E19H4.Block => x.card = 5)).card := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, h5⟩⟩
          omega
        omega
      rcases hcond with hne3 | ⟨b, hbL, hb4⟩ | hZ3
      · exact hne3 h3
      · have := hall3 b (Finset.mem_filter.mpr ⟨hbL, by omega⟩); omega
      · exact E19H4.case_H9_3_a_ge_3 hL hmax hL3' hS'L hnot hmin h12 h13 h23 hH9_eq hall3 hZ3
  · exact hne3_close h3

end OMACombCase1

namespace OMACombCase2

section

open Finset
open scoped Classical

namespace E19ThreeCenters

abbrev Block := Finset (Fin 13)
abbrev Space := Finset Block

structure IsLinSpace (L : Space) : Prop where
  hcard : ∀ a ∈ L, 2 ≤ a.card
  hinter : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcover : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e

def IsProper (S : Space) (k : ℕ) (c : Block → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def Colorable (S : Space) (k : ℕ) : Prop :=
  ∃ c : Block → Fin k, IsProper S k c

def inc (S : Space) (v : Fin 13) : Space := S.filter (fun b => v ∈ b)
def deg (S : Space) (v : Fin 13) : ℕ := (inc S v).card
def bdeg (S : Space) (a : Block) : ℕ :=
  ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
def L3 (S : Space) : Space := S.filter (fun b => 3 ≤ b.card)
def E2 (S : Space) : Space := S.filter (fun b => b.card = 2)

lemma pair_eq_block_of_card_le_one {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {i j : Fin 13} (hij : i ≠ j) {a b : Block} (ha : a ∈ S) (hb : b ∈ S)
    (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b := by
  by_contra hne
  have h1 := hinter a ha b hb hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have : ({i, j} : Block).card = 2 := card_pair hij
    exact this ▸ card_le_card hsub
  omega

lemma unique_block_of_pair {L : Space} (hL : IsLinSpace L) {i j : Fin 13} (hij : i ≠ j)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b :=
  pair_eq_block_of_card_le_one hL.hinter hij ha hb hai haj hbi hbj

lemma biUnion_inc_erase {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
    (inc L v).biUnion (fun b => b.erase v) = univ.erase v := by
  ext w
  simp only [mem_biUnion, inc, mem_filter, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨_, _, hwv, _⟩; exact hwv
  · intro hwv
    obtain ⟨e, heL, hve, hwe⟩ := hL.hcover v w hwv.symm
    exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩

lemma pairwiseDisjoint_inc_erase {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    Set.PairwiseDisjoint (inc S v : Set Block) (fun b => b.erase v) := by
  intro a ha b hb hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwa hwb
  simp only [mem_coe, inc, mem_filter] at ha hb
  rw [mem_erase] at hwa hwb
  exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2 hb.2 hwb.2)

lemma sum_inc_card_sub_one_eq_12 {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
    ∑ b ∈ inc L v, (b.card - 1) = 12 := by
  have h1 : ∑ b ∈ inc L v, (b.erase v).card = ((inc L v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hL.hinter v)).symm
  rw [biUnion_inc_erase hL v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
  have h2 : ∀ b ∈ inc L v, (b.erase v).card = b.card - 1 := fun b hb =>
    card_erase_of_mem (mem_filter.mp hb).2
  rw [sum_congr rfl h2] at h1
  exact h1

lemma sum_inc_card_sub_one_le_12 {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ∑ b ∈ inc S v, (b.card - 1) ≤ 12 := by
  have h1 : ∑ b ∈ inc S v, (b.erase v).card = ((inc S v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hinter v)).symm
  have h2 : ∀ b ∈ inc S v, (b.erase v).card = b.card - 1 := fun b hb =>
    card_erase_of_mem (mem_filter.mp hb).2
  rw [sum_congr rfl h2] at h1
  rw [h1]
  have hsub : (inc S v).biUnion (fun b => b.erase v) ⊆ univ.erase v := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨b, _, hwb⟩ := hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, mem_univ w⟩
  calc ((inc S v).biUnion (fun b => b.erase v)).card
      ≤ (univ.erase v).card := card_le_card hsub
    _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

lemma sum_pairs_eq_156 {L : Space} (hL : IsLinSpace L) :
    ∑ b ∈ L, b.card * (b.card - 1) = 156 := by
  have h1 : ∑ v : Fin 13, ∑ b ∈ inc L v, (b.card - 1) = 156 := by
    simp_rw [sum_inc_card_sub_one_eq_12 hL]
    simp
  rw [← h1]
  trans ∑ v : Fin 13, ∑ b ∈ L, (if v ∈ b then b.card - 1 else 0)
  · rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
  · refine sum_congr rfl fun v _ => ?_
    rw [inc, sum_filter]

lemma bdeg_le_sum_deg_sub_one {S : Space} (a : Block) (ha : a ∈ S) :
    bdeg S a ≤ ∑ v ∈ a, (deg S v - 1) := by
  have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion (fun v => (inc S v).erase a) := by
    intro b hb
    rw [mem_filter, mem_erase] at hb
    obtain ⟨v, hv⟩ := hb.2
    rw [mem_inter] at hv
    rw [mem_biUnion]
    exact ⟨v, hv.1, mem_erase.mpr ⟨hb.1.1, mem_filter.mpr ⟨hb.1.2, hv.2⟩⟩⟩
  calc bdeg S a
      ≤ (a.biUnion (fun v => (inc S v).erase a)).card := card_le_card hsub
    _ ≤ ∑ v ∈ a, ((inc S v).erase a).card := card_biUnion_le
    _ = ∑ v ∈ a, (deg S v - 1) := by
        refine sum_congr rfl fun v hv => ?_
        rw [deg, card_erase_of_mem (show a ∈ inc S v from mem_filter.mpr ⟨ha, hv⟩)]

lemma deg_eq_E2_add_L3 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card) (v : Fin 13) :
    deg S v = deg (E2 S) v + deg (L3 S) v := by
  have hdisj : Disjoint (inc (E2 S) v) (inc (L3 S) v) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have h3 := (mem_filter.mp (mem_filter.mp hb2).1).2
    omega
  have hun : inc (E2 S) v ∪ inc (L3 S) v = inc S v := by
    ext b; simp only [mem_union, inc, E2, L3, mem_filter]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩) <;> exact ⟨h, hv⟩
    · rintro ⟨hb, hv⟩; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
  rw [deg, deg, deg, ← card_union_of_disjoint hdisj, hun]

lemma deg_E2_add_two_L3_le_12 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    deg (E2 S) v + 2 * deg (L3 S) v ≤ 12 := by
  have h12 := sum_inc_card_sub_one_le_12 hinter v
  have hdisj : Disjoint (inc (E2 S) v) (inc (L3 S) v) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have h3 := (mem_filter.mp (mem_filter.mp hb2).1).2
    omega
  have hun : inc (E2 S) v ∪ inc (L3 S) v = inc S v := by
    ext b; simp only [mem_union, inc, E2, L3, mem_filter]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩) <;> exact ⟨h, hv⟩
    · rintro ⟨hb, hv⟩; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
  rw [← hun, sum_union hdisj] at h12
  have he2 : deg (E2 S) v ≤ ∑ b ∈ inc (E2 S) v, (b.card - 1) := by
    calc deg (E2 S) v = ∑ _b ∈ inc (E2 S) v, 1 := by rw [deg, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ b ∈ inc (E2 S) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  have hl3 : 2 * deg (L3 S) v ≤ ∑ b ∈ inc (L3 S) v, (b.card - 1) := by
    calc 2 * deg (L3 S) v = ∑ _b ∈ inc (L3 S) v, 2 := by
          rw [deg, sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ inc (L3 S) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  omega

lemma deg_add_deg_L3_le_twelve {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    deg S v + deg (L3 S) v ≤ 12 := by
  have h1 := deg_eq_E2_add_L3 h2 v
  have h2' := deg_E2_add_two_L3_le_12 h2 hinter v
  omega

private lemma total_bound {L : Space} (hL : IsLinSpace L)
    (hm : 20 ≤ (L3 L).card) (hs : ∀ b ∈ L, b.card ≤ 3) : L.card ≤ 38 := by
  have h := sum_pairs_eq_156 hL
  have heq : ∀ b ∈ L, b.card * (b.card - 1) = 2 + (if 3 ≤ b.card then 4 else 0) := by
    intro b hb
    have := hL.hcard b hb
    have := hs b hb
    interval_cases b.card <;> decide
  rw [sum_congr rfl heq, sum_add_distrib] at h
  simp [sum_ite, L3] at h hm
  omega

lemma sum_pairs_in_subset {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (Q : Block) :
    ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1) ≤ Q.card * (Q.card - 1) := by
  have h1 : ∀ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) ≤ Q.card - 1 := by
    intro v hv
    have hdisj : Set.PairwiseDisjoint (inc S v : Set Block) (fun b => (b ∩ Q).erase v) := by
      intro a ha b hb hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwa hwb
      simp only [mem_coe, inc, mem_filter] at ha hb
      rw [mem_erase, mem_inter] at hwa hwb
      exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2.1 hb.2 hwb.2.1)
    have hcard : ∑ b ∈ inc S v, ((b ∩ Q).erase v).card =
        ((inc S v).biUnion (fun b => (b ∩ Q).erase v)).card :=
      (card_biUnion hdisj).symm
    have heq : ∀ b ∈ inc S v, ((b ∩ Q).erase v).card = (b ∩ Q).card - 1 := fun b hb =>
      card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2, hv⟩)
    rw [sum_congr rfl heq] at hcard
    rw [hcard]
    have hsub : (inc S v).biUnion (fun b => (b ∩ Q).erase v) ⊆ Q.erase v := by
      intro w hw
      rw [mem_biUnion] at hw
      obtain ⟨b, _, hwb⟩ := hw
      rw [mem_erase, mem_inter] at hwb
      exact mem_erase.mpr ⟨hwb.1, hwb.2.2⟩
    exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)
  calc ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1)
      = ∑ b ∈ S, ∑ v ∈ Q, (if v ∈ b then (b ∩ Q).card - 1 else 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, show Q.filter (fun v => v ∈ b) = b ∩ Q by
          ext x; simp [and_comm], sum_const, smul_eq_mul]
    _ = ∑ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [inc, sum_filter]
    _ ≤ ∑ _v ∈ Q, (Q.card - 1) := sum_le_sum h1
    _ = Q.card * (Q.card - 1) := by rw [sum_const, smul_eq_mul]

lemma kempe_color_hits_partner {M : Space} {u v : Fin 13} (_huv : u ≠ v)
    (heM : ({u, v} : Block) ∉ M)
    (hnotcol : ¬ Colorable (insert ({u, v} : Block) M) 13)
    {c : Block → Fin 13} (hc : IsProper M 13 c)
    {γa γb : Fin 13}
    (hfree_u : ∀ x ∈ M, u ∈ x → c x ≠ γa)
    (hfree_v : ∀ y ∈ M, v ∈ y → c y ≠ γb) :
    γa ≠ γb ∧
    ∃ X ∈ M, c X = γb ∧ u ∈ X ∧
    ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧
    ∃ z ∈ X.erase u, ∃ Z ∈ M, c Z = γa ∧ z ∈ Z := by
  have hne_ab : γa ≠ γb := by
    intro heq; subst heq
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hfree_u y hyM hw.2 hcy.symm
      · exact hfree_v y hyM hw.2 hcy.symm
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hfree_u x hxM hw.1 hcx
      · exact hfree_v x hxM hw.1 hcx
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  have hexX : ∃ X ∈ M, c X = γb ∧ u ∈ X := by
    by_contra hno; push Not at hno
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γb else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hno y hyM hcy.symm hw.2
      · exact hfree_v y hyM hw.2 hcy.symm
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hno x hxM hcx hw.1
      · exact hfree_v x hxM hw.1 hcx
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  have hexY : ∃ Y ∈ M, c Y = γa ∧ v ∈ Y := by
    by_contra hno; push Not at hno
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hfree_u y hyM hw.2 hcy.symm
      · exact hno y hyM hcy.symm hw.2
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hfree_u x hxM hw.1 hcx
      · exact hno x hxM hcx hw.1
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  obtain ⟨X, hXM, hcX, huX⟩ := hexX
  obtain ⟨Y, hYM, hcY, hvY⟩ := hexY
  let step : Block → Block → Prop := fun P Q =>
    P ∈ M ∧ Q ∈ M ∧ P ≠ Q ∧ (c P = γa ∨ c P = γb) ∧ (c Q = γa ∨ c Q = γb) ∧ (P ∩ Q).Nonempty
  let Reach : Block → Prop := Relation.ReflTransGen step X
  have hReachY : Reach Y := by
    by_contra hnotY
    let swap : Fin 13 → Fin 13 := fun γ => if γ = γa then γb else if γ = γb then γa else γ
    let c' : Block → Fin 13 := fun P =>
      if P = {u, v} then γb else if Reach P then swap (c P) else c P
    have hR_col : ∀ P, Reach P → c P = γa ∨ c P = γb := by
      intro P hP
      induction hP with
      | refl => exact Or.inr hcX
      | tail _ hst _ => exact hst.2.2.2.2.1
    have hR_edge : ∀ P Q, P ∈ M → Q ∈ M → P ≠ Q → (c P = γa ∨ c P = γb) → (c Q = γa ∨ c Q = γb) →
        (P ∩ Q).Nonempty → (Reach P ↔ Reach Q) := by
      intro P Q hPM hQM hPQ hcP hcQ hint
      exact ⟨fun h => Relation.ReflTransGen.tail h ⟨hPM, hQM, hPQ, hcP, hcQ, hint⟩,
             fun h => Relation.ReflTransGen.tail h ⟨hQM, hPM, hPQ.symm, hcQ, hcP, inter_comm P Q ▸ hint⟩⟩
    have hswap_inj : Function.Injective swap := by
      intro x y hxy; dsimp only [swap] at hxy
      by_cases hx1 : x = γa <;> by_cases hx2 : x = γb <;>
        by_cases hy1 : y = γa <;> by_cases hy2 : y = γb <;> simp_all
    have hswap_ab : ∀ x, (x = γa ∨ x = γb) → (swap x = γa ∨ swap x = γb) := by
      rintro x (rfl | rfl) <;> simp [swap, hne_ab, hne_ab.symm]
    apply hnotcol
    refine ⟨c', ?_⟩
    have hcheck_e : ∀ P ∈ M, (({u, v} : Block) ∩ P).Nonempty → c' P ≠ γb := by
      intro P hPM hint
      have hneP : P ≠ {u, v} := fun h => heM (h ▸ hPM)
      simp only [c', if_neg hneP]
      obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · by_cases hRP : Reach P
        · rw [if_pos hRP]
          rcases hR_col P hRP with hPa | hPb
          · exact (hfree_u P hPM hw.2 hPa).elim
          · simp [swap, hPb, hne_ab.symm, hne_ab]
        · rw [if_neg hRP]
          intro hPb
          have hPX : P = X := by
            by_contra hnePX
            exact hc P hPM X hXM hnePX ⟨u, mem_inter.mpr ⟨hw.2, huX⟩⟩ (hPb.trans hcX.symm)
          subst hPX
          exact hRP Relation.ReflTransGen.refl
      · by_cases hRP : Reach P
        · rw [if_pos hRP]
          rcases hR_col P hRP with hPa | hPb
          · have hPY : P = Y := by
              by_contra hnePY
              exact hc P hPM Y hYM hnePY ⟨v, mem_inter.mpr ⟨hw.2, hvY⟩⟩ (hPa.trans hcY.symm)
            subst hPY
            exact (hnotY hRP).elim
          · exact (hfree_v P hPM hw.2 hPb).elim
        · rw [if_neg hRP]
          exact hfree_v P hPM hw.2
    intro P hP Q hQ hne hint
    rcases mem_insert.mp hP with rfl | hPM <;> rcases mem_insert.mp hQ with rfl | hQM
    · exact (hne rfl).elim
    · simp only [c', ↓reduceIte]
      exact (hcheck_e Q hQM hint).symm
    · simp only [c', ↓reduceIte]
      exact hcheck_e P hPM (inter_comm P {u, v} ▸ hint)
    · have hPne : P ≠ {u, v} := fun h => heM (h ▸ hPM)
      have hQne : Q ≠ {u, v} := fun h => heM (h ▸ hQM)
      simp only [c', if_neg hPne, if_neg hQne]
      have hdiff := hc P hPM Q hQM hne hint
      by_cases hRP : Reach P <;> by_cases hRQ : Reach Q
      · simp only [hRP, hRQ, ↓reduceIte]; exact fun h => hdiff (hswap_inj h)
      · simp only [hRP, hRQ, ↓reduceIte]
        intro heq
        have hcQ : c Q = γa ∨ c Q = γb := heq ▸ hswap_ab (c P) (hR_col P hRP)
        exact hRQ ((hR_edge P Q hPM hQM hne (hR_col P hRP) hcQ hint).mp hRP)
      · simp only [hRP, hRQ, ↓reduceIte]
        intro heq
        have hcP : c P = γa ∨ c P = γb := heq.symm ▸ hswap_ab (c Q) (hR_col Q hRQ)
        exact hRP ((hR_edge P Q hPM hQM hne hcP (hR_col Q hRQ) hint).mpr hRQ)
      · simp only [hRP, hRQ, ↓reduceIte]; exact hdiff
  have hXY : X ≠ Y := fun h => hne_ab (hcY.symm.trans (h ▸ hcX))
  rcases Relation.ReflTransGen.cases_head hReachY with hEq | ⟨Z, hXZ, _⟩
  · exact (hXY hEq).elim
  · obtain ⟨_, hZM, hXZne, _, hcZ, ⟨z, hz⟩⟩ := hXZ
    rw [mem_inter] at hz
    have hcZa : c Z = γa := by
      rcases hcZ with h | h
      · exact h
      · exact (hc X hXM Z hZM hXZne ⟨z, mem_inter.mpr hz⟩ (hcX.trans h.symm)).elim
    exact ⟨hne_ab, X, hXM, hcX, huX, Y, hYM, hcY, hvY, z,
      mem_erase.mpr ⟨fun hzu => hfree_u Z hZM (hzu ▸ hz.2) hcZa, hz.1⟩, Z, hZM, hcZa, hz.2⟩

lemma min_core_bdeg_ge_13 {S' : Space} (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) {e : Block} (he : e ∈ S') :
    13 ≤ bdeg S' e := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := hmin e he
  set N := (S'.erase e).filter (fun b => (e ∩ b).Nonempty)
  have hcard : (N.image c).card < (univ : Finset (Fin 13)).card := by
    rw [card_univ, Fintype.card_fin]
    exact card_image_le.trans_lt hlt
  obtain ⟨γ, _, hγ⟩ := exists_mem_notMem_of_card_lt_card hcard
  apply hnot
  refine ⟨fun x => if x = e then γ else c x, ?_⟩
  intro x hx y hy hne hint
  by_cases hxe : x = e
  · subst hxe
    simp only [↓reduceIte, if_neg (Ne.symm hne)]
    intro heq
    exact hγ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hy⟩, hint⟩, heq.symm⟩)
  · by_cases hye : y = e
    · subst hye
      simp only [if_neg hne, ↓reduceIte]
      intro heq
      exact hγ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hx⟩, inter_comm x y ▸ hint⟩, heq⟩)
    · simp only [if_neg hxe, if_neg hye]
      exact hc x (mem_erase.mpr ⟨hxe, hx⟩) y (mem_erase.mpr ⟨hye, hy⟩) hne hint

lemma must_hit_high {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    {u v : Fin 13} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S')
    (h38 : S'.card ≤ 38) (hs3 : ∀ b ∈ L, b.card ≤ 3) :
    9 ≤ deg S' u ∨ 9 ≤ deg S' v := by
  by_contra hn
  push Not at hn
  let du := deg S' u
  let dv := deg S' v
  let p := 14 - du
  let q := 14 - dv
  let r := du + dv - 15
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have h13 : 13 ≤ bdeg S' {u, v} := min_core_bdeg_ge_13 hnot hmin heS'
  have hbd : bdeg S' {u, v} ≤ (du - 1) + (dv - 1) := by
    have := bdeg_le_sum_deg_sub_one ({u, v} : Block) heS'
    rw [sum_pair huv] at this; exact this
  have hdu_pos : 1 ≤ du := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩⟩
  have hdv_pos : 1 ≤ dv := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩⟩
  have hsum15 : 15 ≤ du + dv := by omega
  have hdu12 : du ≤ 12 := by
    have h12 := sum_inc_card_sub_one_le_12 hinterS' u
    have hge : du ≤ ∑ b ∈ inc S' u, (b.card - 1) := by
      calc du = ∑ _b ∈ inc S' u, 1 := by dsimp only [du, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' u, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  have hdv12 : dv ≤ 12 := by
    have h12 := sum_inc_card_sub_one_le_12 hinterS' v
    have hge : dv ≤ ∑ b ∈ inc S' v, (b.card - 1) := by
      calc dv = ∑ _b ∈ inc S' v, 1 := by dsimp only [dv, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' v, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  set M := S'.erase ({u, v} : Block)
  have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hnot_ins : ¬ Colorable (insert ({u, v} : Block) M) 13 := by
    rw [insert_erase heS']; exact hnot
  obtain ⟨c, hc⟩ := hmin ({u, v} : Block) heS'
  set A : Finset (Fin 13) := univ.filter (fun γ => ∀ x ∈ M, u ∈ x → c x ≠ γ)
  set B : Finset (Fin 13) := univ.filter (fun γ => ∀ y ∈ M, v ∈ y → c y ≠ γ)
  set C : Finset (Fin 13) := univ \ (A ∪ B)
  have hA_card : A.card = p := by
    have hincM : inc M u = (inc S' u).erase ({u, v} : Block) := by
      ext x; simp [inc, M, mem_filter, mem_erase]; tauto
    have hused_eq : univ \ A = (inc M u).image c := by
      ext γ; simp only [A, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
      push Not; constructor
      · rintro ⟨x, hxM, hux, hcx⟩; exact ⟨x, ⟨hxM, hux⟩, hcx⟩
      · rintro ⟨x, ⟨hxM, hux⟩, hcx⟩; exact ⟨x, hxM, hux, hcx⟩
    have hinj : Set.InjOn c (inc M u : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨u, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hucard : (univ \ A).card = du - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' u from mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩)]
      rfl
    have hAsdiff : (univ \ A).card = 13 - A.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hA13 : A.card ≤ 13 := (card_le_univ A).trans_eq (Fintype.card_fin 13)
    omega
  have hB_card : B.card = q := by
    have hincM : inc M v = (inc S' v).erase ({u, v} : Block) := by
      ext x; simp [inc, M, mem_filter, mem_erase]; tauto
    have hused_eq : univ \ B = (inc M v).image c := by
      ext γ; simp only [B, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
      push Not; constructor
      · rintro ⟨x, hxM, hvx, hcx⟩; exact ⟨x, ⟨hxM, hvx⟩, hcx⟩
      · rintro ⟨x, ⟨hxM, hvx⟩, hcx⟩; exact ⟨x, hxM, hvx, hcx⟩
    have hinj : Set.InjOn c (inc M v : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hvcard : (univ \ B).card = dv - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
          mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
      rfl
    have hBsdiff : (univ \ B).card = 13 - B.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hB13 : B.card ≤ 13 := (card_le_univ B).trans_eq (Fintype.card_fin 13)
    omega
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]; intro γ hγA hγB
    exact (kempe_color_hits_partner huv heM hnot_ins hc (mem_filter.mp hγA).2 (mem_filter.mp hγB).2).1 rfl
  have hC_card : C.card = r := by
    have h1 : C.card = 13 - (A ∪ B).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    rw [card_union_of_disjoint hAB_disj, hA_card, hB_card] at h1
    omega
  have hMγ_vol : ∀ γ : Fin 13, ((M.filter (fun x => c x = γ)).biUnion id).card =
      ∑ x ∈ M.filter (fun x => c x = γ), x.card := by
    intro γ; rw [card_biUnion]
    · rfl
    · intro x hx y hy hne
      dsimp only [Function.onFun, id]
      rw [disjoint_iff_inter_eq_empty]
      by_contra hne_emp
      have hint := nonempty_iff_ne_empty.mpr hne_emp
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne hint (hx'.2.trans hy'.2.symm)
  have hvol_A : ∀ γa ∈ A, q + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γa), x.card := by
    intro γa hγa
    have hfa := (mem_filter.mp hγa).2
    have hBpos : 0 < B.card := by omega
    obtain ⟨γb0, hγb0⟩ := card_pos.mp hBpos
    obtain ⟨_, _, _, _, _, Y0, hY0M, hcY0, hvY0, _⟩ :=
      kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb0).2
    rw [← hMγ_vol γa]
    set Vγ := (M.filter (fun x => c x = γa)).biUnion id
    have hv_in : v ∈ Vγ := mem_biUnion.mpr ⟨Y0, mem_filter.mpr ⟨hY0M, hcY0⟩, hvY0⟩
    have hpick : ∀ γb ∈ B, ∃ z ∈ Vγ, ∃ X ∈ M, c X = γb ∧ u ∈ X ∧ z ∈ X.erase u := by
      intro γb hγb
      obtain ⟨_, X, hXM, hcX, huX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, X, hXM, hcX, huX, hzX⟩
    let zf : Fin 13 → Fin 13 := fun γb => if h : γb ∈ B then Classical.choose (hpick γb h) else v
    have hzf_mem : ∀ γb ∈ B, zf γb ∈ Vγ.erase v := by
      intro γb hγb; dsimp only [zf]; rw [dif_pos hγb]
      obtain ⟨hzV, X, hXM, _, huX, hzX⟩ := Classical.choose_spec (hpick γb hγb)
      refine mem_erase.mpr ⟨fun hzv => ?_, hzV⟩
      have hvX : v ∈ X := hzv ▸ mem_of_mem_erase hzX
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvX (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hzf_inj : Set.InjOn zf (B : Set (Fin 13)) := by
      intro b1 hb1 b2 hb2 heq
      have hb1' := mem_coe.mp hb1; have hb2' := mem_coe.mp hb2
      dsimp only [zf] at heq; rw [dif_pos hb1', dif_pos hb2'] at heq
      obtain ⟨_, X1, hX1M, hcX1, huX1, hzX1⟩ := Classical.choose_spec (hpick b1 hb1')
      obtain ⟨_, X2, hX2M, hcX2, huX2, hzX2⟩ := Classical.choose_spec (hpick b2 hb2')
      have hzu : Classical.choose (hpick b1 hb1') ≠ u := (mem_erase.mp hzX1).1
      have hXeq : X1 = X2 := unique_block_of_pair hL hzu.symm
        (hS'L (mem_of_mem_erase hX1M)) (hS'L (mem_of_mem_erase hX2M))
        huX1 (mem_of_mem_erase hzX1) huX2 (heq ▸ mem_of_mem_erase hzX2)
      exact hcX1.symm.trans ((congrArg c hXeq).trans hcX2)
    have hle : q ≤ (Vγ.erase v).card := by
      rw [← hB_card, ← card_image_of_injOn hzf_inj]
      exact card_le_card (image_subset_iff.mpr hzf_mem)
    rw [card_erase_of_mem hv_in] at hle
    have := card_pos.mpr ⟨v, hv_in⟩
    omega
  have hvol_B : ∀ γb ∈ B, p + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γb), x.card := by
    intro γb hγb
    have hfb := (mem_filter.mp hγb).2
    have hApos : 0 < A.card := by omega
    obtain ⟨γa0, hγa0⟩ := card_pos.mp hApos
    have heM_sym : ({v, u} : Block) ∉ M := by rw [pair_comm]; exact heM
    have hnot_sym : ¬ Colorable (insert ({v, u} : Block) M) 13 := by rw [pair_comm]; exact hnot_ins
    obtain ⟨_, _, _, _, _, X0, hX0M, hcX0, huX0, _⟩ :=
      kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa0).2
    rw [← hMγ_vol γb]
    set Vγ := (M.filter (fun x => c x = γb)).biUnion id
    have hu_in : u ∈ Vγ := mem_biUnion.mpr ⟨X0, mem_filter.mpr ⟨hX0M, hcX0⟩, huX0⟩
    have hpick : ∀ γa ∈ A, ∃ z ∈ Vγ, ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧ z ∈ Y.erase v := by
      intro γa hγa
      obtain ⟨_, Y, hYM, hcY, hvY, _, _, _, _, z, hzY, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, Y, hYM, hcY, hvY, hzY⟩
    let zf : Fin 13 → Fin 13 := fun γa => if h : γa ∈ A then Classical.choose (hpick γa h) else u
    have hzf_mem : ∀ γa ∈ A, zf γa ∈ Vγ.erase u := by
      intro γa hγa; dsimp only [zf]; rw [dif_pos hγa]
      obtain ⟨hzV, Y, hYM, _, hvY, hzY⟩ := Classical.choose_spec (hpick γa hγa)
      refine mem_erase.mpr ⟨fun hzu => ?_, hzV⟩
      have huY : u ∈ Y := hzu ▸ mem_of_mem_erase hzY
      have hYeq : Y = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hYM)) (hS'L heS')
        huY hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hYeq ▸ hYM)
    have hzf_inj : Set.InjOn zf (A : Set (Fin 13)) := by
      intro a1 ha1 a2 ha2 heq
      have ha1' := mem_coe.mp ha1; have ha2' := mem_coe.mp ha2
      dsimp only [zf] at heq; rw [dif_pos ha1', dif_pos ha2'] at heq
      obtain ⟨_, Y1, hY1M, hcY1, hvY1, hzY1⟩ := Classical.choose_spec (hpick a1 ha1')
      obtain ⟨_, Y2, hY2M, hcY2, hvY2, hzY2⟩ := Classical.choose_spec (hpick a2 ha2')
      have hzv : Classical.choose (hpick a1 ha1') ≠ v := (mem_erase.mp hzY1).1
      have hYeq : Y1 = Y2 := unique_block_of_pair hL hzv.symm
        (hS'L (mem_of_mem_erase hY1M)) (hS'L (mem_of_mem_erase hY2M))
        hvY1 (mem_of_mem_erase hzY1) hvY2 (heq ▸ mem_of_mem_erase hzY2)
      exact hcY1.symm.trans ((congrArg c hYeq).trans hcY2)
    have hle : p ≤ (Vγ.erase u).card := by
      rw [← hA_card, ← card_image_of_injOn hzf_inj]
      exact card_le_card (image_subset_iff.mpr hzf_mem)
    rw [card_erase_of_mem hu_in] at hle
    have := card_pos.mpr ⟨u, hu_in⟩
    omega
  have hvol_C : ∀ γc ∈ C, 4 ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card := by
    intro γc hγc
    rw [mem_sdiff, mem_union] at hγc
    have hnotA : γc ∉ A := fun h => hγc.2 (Or.inl h)
    have hnotB : γc ∉ B := fun h => hγc.2 (Or.inr h)
    simp only [A, B, mem_filter, mem_univ, true_and] at hnotA hnotB
    push Not at hnotA hnotB
    obtain ⟨X, hXM, huX, hcX⟩ := hnotA
    obtain ⟨Y, hYM, hvY, hcY⟩ := hnotB
    have hXY : X ≠ Y := by
      intro heq; subst heq
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hsub : ({X, Y} : Space) ⊆ M.filter (fun x => c x = γc) := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hXM, hcX⟩
      · exact mem_filter.mpr ⟨hYM, hcY⟩
    have hX2 := hL.hcard X (hS'L (mem_of_mem_erase hXM))
    have hY2 := hL.hcard Y (hS'L (mem_of_mem_erase hYM))
    calc 4 ≤ X.card + Y.card := by omega
      _ = ∑ x ∈ ({X, Y} : Space), x.card := (sum_pair hXY).symm
      _ ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have huniv_eq : (A ∪ B) ∪ C = univ := by
    ext γ; simp only [C, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hABC_disj : Disjoint (A ∪ B) C := disjoint_sdiff
  have hvol3 (g : Fin 13) : ∑ x ∈ M.filter (fun x => c x = g), x.card ≤
      (M.filter (fun x => c x = g)).card * 3 := by
    simpa using sum_le_sum (s := M.filter (fun x => c x = g))
      (g := fun _ => 3) (fun x hx => hs3 x (hS'L (mem_of_mem_erase (mem_filter.mp hx).1)))
  have h6p : 6 ≤ p := by dsimp [p, du]; omega
  have h6q : 6 ≤ q := by dsimp [q, dv]; omega
  have hbound (U : Block) (n : ℕ) (hh : ∀ g ∈ U, n ≤ (M.filter (fun x => c x = g)).card) :
      U.card * n ≤ ∑ g ∈ U, (M.filter (fun x => c x = g)).card := by
    simpa using sum_le_sum hh
  have ha := hbound A 3 (fun g hg => by have := hvol_A g hg; have := hvol3 g; omega)
  have hb := hbound B 3 (fun g hg => by have := hvol_B g hg; have := hvol3 g; omega)
  have hc' := hbound C 2 (fun g hg => by have := hvol_C g hg; have := hvol3 g; omega)
  have hcount := sum_card_fiberwise_eq_card_filter M (univ : Block) c
  simp only [mem_univ, filter_true] at hcount
  rw [← huniv_eq, sum_union hABC_disj, sum_union hAB_disj] at hcount
  have htot := congrArg Finset.card huniv_eq
  rw [card_union_of_disjoint hABC_disj, card_union_of_disjoint hAB_disj, card_univ,
    Fintype.card_fin] at htot
  have hM : M.card = S'.card - 1 := card_erase_of_mem heS'
  omega

private lemma incCount (K : Space) (V : Block) :
    ∑ v ∈ V, deg K v = ∑ b ∈ K, (b ∩ V).card := by
  calc ∑ v ∈ V, deg K v = ∑ v ∈ V, ∑ b ∈ K, (if v ∈ b then 1 else 0) := by
         exact sum_congr rfl fun v _ => by rw [deg, inc, card_filter]
       _ = ∑ b ∈ K, ∑ v ∈ V, (if v ∈ b then 1 else 0) := sum_comm
       _ = _ := sum_congr rfl fun b _ => by
         rw [← card_filter]; congr 1; ext v; simp [and_comm]

private lemma degMono {J K : Space} (h : J ⊆ K) (v : Fin 13) : deg J v ≤ deg K v :=
  card_le_card (filter_subset_filter _ h)

private lemma pencil {L K : Space} (hL : IsLinSpace L) (hKL : K ⊆ L)
    (v : Fin 13) (V : Block) (hv : v ∉ V)
    (hh : ∀ b ∈ K, v ∈ b → (b ∩ V).Nonempty) : deg K v ≤ V.card := by
  classical
  let f : (inc K v) → Fin 13 := fun b => (hh b.1 (mem_filter.mp b.2).1 (mem_filter.mp b.2).2).choose
  have hf (b : (inc K v)) : f b ∈ b.1 ∩ V :=
    (hh b.1 (mem_filter.mp b.2).1 (mem_filter.mp b.2).2).choose_spec
  have hi : Function.Injective f := by
    intro b d he
    apply Subtype.ext
    apply unique_block_of_pair hL (i := v) (j := f b)
    · intro eq; exact hv (eq ▸ (mem_inter.mp (hf b)).2)
    · exact hKL (mem_filter.mp b.2).1
    · exact hKL (mem_filter.mp d.2).1
    · exact (mem_filter.mp b.2).2
    · exact (mem_inter.mp (hf b)).1
    · exact (mem_filter.mp d.2).2
    · exact he ▸ (mem_inter.mp (hf d)).1
  have he := card_image_of_injective (inc K v).attach hi
  have hs : (inc K v).attach.image f ⊆ V := image_subset_iff.mpr fun b _ => (mem_inter.mp (hf b)).2
  simpa [he, deg] using card_le_card hs

private lemma hitCount {K : Space} {V : Block} (h : ∀ a ∈ K, (a ∩ V).Nonempty) :
    K.card ≤ ∑ v ∈ V, deg K v := by
  rw [incCount]
  simpa using sum_le_sum (f := fun _ => 1) (g := fun a => (a ∩ V).card) (fun a ha => card_pos.mpr (h a ha))

private lemma lowPencil {L D : Space} (hL : IsLinSpace L) (hDL : D ⊆ L) {W : Block}
    (hW : W.card = 10) (hd : ∀ b ∈ D, b ⊆ W ∧ 3 ≤ b.card) (v : Fin 13) :
    deg D v ≤ 4 := by
  by_cases hv : v ∈ W
  · have hdj := pairwiseDisjoint_inc_erase (S := D)
      (fun a ha b hb => hL.hinter a (hDL ha) b (hDL hb)) v
    have hu : (inc D v).biUnion (fun a => a.erase v) ⊆ W.erase v := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, (hd a (mem_filter.mp ha).1).1 (mem_of_mem_erase hx)⟩
    have hz := card_le_card hu
    rw [card_biUnion hdj, card_erase_of_mem hv, hW] at hz
    have hl : (inc D v).card * 2 ≤ ∑ a ∈ inc D v, (a.erase v).card := by
      simpa using sum_le_sum (s := inc D v) (f := fun _ => 2) (g := fun a => (a.erase v).card)
        (fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2]; have := (hd a (mem_filter.mp ha).1).2; omega)
    change (inc D v).card ≤ 4
    omega
  · have he : inc D v = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        hv ((hd a (mem_filter.mp ha).1).1 (mem_filter.mp ha).2)
    simp [deg,he]

private lemma orderedCenters {L S : Space} (hL : IsLinSpace L) (hs : S ⊆ L)
    (hc : ∀ b ∈ L, b.card ≤ 3) (ht : 20 ≤ (L3 L).card)
    {H : Block} (hH : H.card = 3) (hh : ∀ h ∈ H, 9 ≤ deg S h) :
    ∃ x y z : Fin 13, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H = {x,y,z} ∧
      deg S x ≤ 10 ∧ deg S y ≤ 9 ∧ deg S z ≤ 9 := by
  let W := univ \ H
  have hW : W.card = 10 := by simp [W, card_sdiff_of_subset, hH]
  have hlin := sum_pairs_in_subset (S := L3 L)
    (fun a ha b hb => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  have hpt : ∀ b ∈ L3 L, 6 ≤ (b ∩ W).card * ((b ∩ W).card - 1) + 4 * (b ∩ H).card := by
    intro b hb
    have h3 := (mem_filter.mp hb).2
    have hle := hc b (mem_filter.mp hb).1
    have he : b ∩ W = b \ H := by ext i; simp [W]
    have hd := card_sdiff_add_card_inter b H
    rw [he]
    have hdiff : (b \ H).card ≤ 3 := (card_le_card sdiff_subset).trans hle
    interval_cases hx : (b \ H).card <;> omega
  have hsum := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← incCount] at hsum
  rw [hW] at hlin
  have h8 : 8 ≤ ∑ v ∈ H, deg (L3 L) v := by omega
  have hdegree (v : Fin 13) : deg S v + deg (L3 L) v ≤ 12 :=
    (Nat.add_le_add_right (degMono hs v) _).trans (deg_add_deg_L3_le_twelve hL.hcard hL.hinter v)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hH
  rw [sum_insert (by simp [hxy,hxz]), sum_pair hyz] at h8
  have hdx := hh x (by simp)
  have hdy := hh y (by simp)
  have hdz := hh z (by simp)
  have hx := hdegree x
  have hy := hdegree y
  have hz := hdegree z
  by_cases cy : 10 ≤ deg S y
  · exact ⟨y,x,z,hxy.symm,hyz,hxz,by ext i; simp [or_left_comm],by omega,by omega,by omega⟩
  by_cases cz : 10 ≤ deg S z
  · exact ⟨z,x,y,hxz.symm,hyz.symm,hxy,by ext i; simp [or_left_comm,or_comm],by omega,by omega,by omega⟩
  exact ⟨x,y,z,hxy,hxz,hyz,rfl,by omega,by omega,by omega⟩

private lemma assignColors {ι : Type} [DecidableEq ι]
    (I : Finset ι) (C : Block) (ban : ι → Block)
    (hh : ∀ X ⊆ I, X.Nonempty → ∀ B ⊆ C, (∀ x ∈ X, B ⊆ ban x) → X.card + B.card ≤ C.card) :
    ∃ f : ι → Fin 13, Set.InjOn f I ∧ ∀ x ∈ I, f x ∈ C \ ban x := by
  classical
  let av : I → Block := fun x => C \ ban x
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion av).card := by
    intro s
    by_cases hs : s.Nonempty
    · let X := s.image Subtype.val
      let B := C \ s.biUnion av
      have hx : X ⊆ I := image_subset_iff.mpr (fun x _ => x.2)
      have hb : s.biUnion av ⊆ C := biUnion_subset.mpr fun _ _ => sdiff_subset
      have his := hh X hx (hs.image _) B sdiff_subset (by
        intro x hx g hg
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        by_contra hn
        exact (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨w,hw,mem_sdiff.mpr ⟨(mem_sdiff.mp hg).1,hn⟩⟩))
      have hxc : X.card = s.card := card_image_of_injective _ Subtype.val_injective
      have hbc : B.card = C.card - (s.biUnion av).card := card_sdiff_of_subset hb
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective av).mp hall
  let g : ι → Fin 13 := fun x => if h : x ∈ I then f ⟨x,h⟩ else 0
  refine ⟨g, ?_, fun x hx => by simpa [g,hx,av] using hf ⟨x,hx⟩⟩
  intro x hx y hy eq
  exact congrArg Subtype.val (hi (by simpa [g,mem_coe.mp hx,mem_coe.mp hy] using eq))

private lemma injColors (I : Space) (hi : I.card ≤ 13) : ∃ c : Block → Fin 13, Set.InjOn c I := by
  obtain ⟨c,h,_⟩ := assignColors I univ (fun _ => ∅) (by
    intro X hx hX B _ hB
    obtain ⟨x,hx'⟩ := hX
    have := subset_empty.mp (hB x hx')
    have := card_le_card hx
    simp_all
    omega)
  exact ⟨c,h⟩

private lemma initColor {L D E : Space} (hL : IsLinSpace L) {W H : Block}
    (hDL : D ⊆ L) (hEL : E ⊆ L) (hD : ∀ a ∈ D, a ⊆ W ∧ a.card = 3)
    (hE : ∀ e ∈ E, (e ∩ H).Nonempty ∧ (e ∩ W).card ≤ 2)
    (hWH : Disjoint W H) (hH : H.card = 3) (hW : W.card = 10) (hEc : E.card ≤ 13) :
    ∃ c : Block → Fin 13, IsProper (D ∪ E) 13 c ∧ Set.InjOn c D ∧ Set.InjOn c E := by
  classical
  obtain ⟨c0,h0⟩ := injColors E hEc
  have hdeg (v : Fin 13) := lowPencil hL hDL hW (fun a ha => ⟨(hD a ha).1, (hD a ha).2.ge⟩) v
  have hDc : D.card ≤ 13 := by
    have h1 : ∑ v ∈ W, deg D v ≤ W.card * 4 := by simpa using sum_le_sum (fun v (_ : v ∈ W) => hdeg v)
    rw [incCount] at h1
    have eq (a) (ha : a ∈ D) : (a ∩ W).card = 3 := by rw [inter_eq_left.mpr (hD a ha).1,(hD a ha).2]
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,hW] at h1
    omega
  let ban (a : Block) := (E.filter (fun e => (a ∩ e).Nonempty)).image c0
  obtain ⟨f,hi,hf⟩ := assignColors D univ ban (by
    intro X hX hn B _ hb
    rw [card_univ,Fintype.card_fin]
    let F := E.filter (fun e => ∀ a ∈ X, (a ∩ e).Nonempty)
    have hFE : F ⊆ E := filter_subset _ _
    have hbf : B.card ≤ F.card := by
      apply (card_le_card (t := F.image c0) ?_).trans card_image_le
      intro g hg
      obtain ⟨a,ha⟩ := hn
      obtain ⟨e,he,eq⟩ := mem_image.mp (hb a ha hg)
      have heE := (mem_filter.mp he).1
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨heE,?_⟩,eq⟩
      intro b hbx
      obtain ⟨j,hj,ej⟩ := mem_image.mp (hb b hbx hg)
      have ej' : e = j := h0 heE (mem_filter.mp hj).1 (eq.trans ej.symm)
      exact ej' ▸ (mem_filter.mp hj).2
    have hcap (e) (he : e ∈ F) : X.card ≤ 8 := by
      have hit (a) (ha : a ∈ X) : (a ∩ (e ∩ W)).Nonempty := by
        obtain ⟨u,hu⟩ := (mem_filter.mp he).2 a ha
        exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_inter.mpr ⟨(mem_inter.mp hu).2,
          (hD a (hX ha)).1 (mem_inter.mp hu).1⟩⟩⟩
      have hc1 := hitCount hit
      have hc2 : ∑ v ∈ e ∩ W, deg X v ≤ (e ∩ W).card * 4 := by
        simpa using sum_le_sum (fun v (_ : v ∈ e ∩ W) => (degMono hX v).trans (hdeg v))
      have := (hE e (hFE he)).2
      omega
    by_cases hx4 : X.card ≤ 4
    · obtain ⟨a,ha⟩ := hn
      have h1 := hitCount (K := F) (V := a) (fun e he => inter_comm a e ▸ (mem_filter.mp he).2 a ha)
      have h2 : ∑ v ∈ a, deg F v ≤ a.card * 3 := by
        apply (sum_le_sum (g := fun _ => 3) ?_).trans_eq (by simp)
        intro v hv
        rw [← hH]
        exact pencil hL (hFE.trans hEL) v H (disjoint_left.mp hWH ((hD a (hX ha)).1 hv))
          (fun b hb _ => (hE b (hFE hb)).1)
      have := (hD a (hX ha)).2
      omega
    by_cases hnF : F.Nonempty
    · obtain ⟨e,he⟩ := hnF
      have h8 := hcap e he
      have h3 : F.card ≤ 3 := by
        have hu := hitCount (K := F) (V := H) (fun b hb => (hE b (hFE hb)).1)
        have hlim (v) (hv : v ∈ H) : deg F v ≤ 1 := by
          by_contra! hh
          obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (inc F v).card from hh)
          have hp' := (mem_filter.mp hp).1
          have hq' := (mem_filter.mp hq).1
          have hdis : Disjoint (p ∩ W) (q ∩ W) := by
            rw [disjoint_left]
            intro w hw hw'
            apply hpq
            exact unique_block_of_pair hL (i := v) (j := w)
              (fun he => disjoint_left.mp hWH (he ▸ (mem_inter.mp hw).2) hv)
              (hEL (hFE hp')) (hEL (hFE hq')) (mem_filter.mp hp).2 (mem_inter.mp hw).1
              (mem_filter.mp hq).2 (mem_inter.mp hw').1
          have hit (b) (hb : b ∈ F) (a) (ha : a ∈ X) : (a ∩ (b ∩ W)).Nonempty := by
            obtain ⟨u,hu⟩ := (mem_filter.mp hb).2 a ha
            exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_inter.mpr ⟨(mem_inter.mp hu).2,
              (hD a (hX ha)).1 (mem_inter.mp hu).1⟩⟩⟩
          have ha := hitCount (hit p hp')
          have hc2 : ∑ w ∈ p ∩ W, deg X w ≤ (p ∩ W).card * 2 := by
            apply (sum_le_sum (g := fun _ => 2) ?_).trans_eq (by simp)
            intro w hw
            exact (pencil hL (hX.trans hDL) w (q ∩ W) (disjoint_left.mp hdis hw)
              (fun b hb _ => hit q hq' b hb)).trans (hE q (hFE hq')).2
          have := (hE p (hFE hp')).2
          omega
        have := sum_le_sum hlim
        simp [hH] at this
        omega
      omega
    · have := card_le_card hX
      have : F.card = 0 := by simp [not_nonempty_iff_eq_empty.mp hnF]
      omega)
  let c (a : Block) := if a ∈ D then f a else c0 a
  have hcd (a) (ha : a ∈ D) : c a = f a := if_pos ha
  have hce (a) (ha : a ∈ E) : c a = c0 a := by
    apply if_neg; intro hd
    obtain ⟨v,hv⟩ := (hE a ha).1
    exact disjoint_left.mp hWH ((hD a hd).1 (mem_inter.mp hv).1) (mem_inter.mp hv).2
  have hind : Set.InjOn c D := fun a ha b hb q => hi ha hb ((hcd a ha).symm.trans (q.trans (hcd b hb)))
  have hine : Set.InjOn c E := fun a ha b hb q => h0 ha hb ((hce a ha).symm.trans (q.trans (hce b hb)))
  have hcross (a) (ha : a ∈ D) (b) (hb : b ∈ E) (hint : (a ∩ b).Nonempty) : c a ≠ c b := by
    rw [hcd a ha,hce b hb]
    intro eq
    exact (mem_sdiff.mp (hf a ha)).2 (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hint⟩,eq.symm⟩)
  refine ⟨c,?_,hind,hine⟩
  intro a ha b hb hne hint
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact fun eq => hne (hind ha hb eq)
  · exact hcross a ha b hb hint
  · exact (hcross b hb a ha (inter_comm a b ▸ hint)).symm
  · exact fun eq => hne (hine ha hb eq)

private def hitColors (M : Space) (c : Block → Fin 13) (v : Fin 13) := (inc M v).image c

private lemma smallSupport {D E : Space} {W : Block}
    {c : Block → Fin 13} (hi : Set.InjOn c D) (hj : Set.InjOn c E)
    (hD : ∀ a ∈ D, a.card ≤ 3) (hE : ∀ a ∈ E, (a ∩ W).card ≤ 2)
    (g : Fin 13) (X : Block) (hx : X ⊆ W) (hh : ∀ x ∈ X, g ∈ hitColors (D ∪ E) c x) :
    X.card ≤ 5 := by
  let J (K : Space) := K.filter (fun b => c b = g)
  have h1 (K : Space) (hin : Set.InjOn c K) : (J K).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact hin (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hs : X ⊆ ((J D).biUnion (fun b => b ∩ W)) ∪ ((J E).biUnion (fun b => b ∩ W)) := by
    intro x hm
    obtain ⟨b,hb,eq⟩ := mem_image.mp (hh x hm)
    rcases mem_union.mp (mem_filter.mp hb).1 with hd | he
    · exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hd,eq⟩,mem_inter.mpr ⟨(mem_filter.mp hb).2,hx hm⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨he,eq⟩,mem_inter.mpr ⟨(mem_filter.mp hb).2,hx hm⟩⟩)
  have bound (K : Space) (n : ℕ) (hk : Set.InjOn c K) (hb : ∀ a ∈ K, (a ∩ W).card ≤ n) :
      ((J K).biUnion (fun b => b ∩ W)).card ≤ n := by
    have h := card_biUnion_le (s := J K) (t := fun b => b ∩ W)
    have hh' : ∑ b ∈ J K, (b ∩ W).card ≤ (J K).card * n := by
      simpa using sum_le_sum (s := J K) (fun b hb' => hb b (mem_filter.mp hb').1)
    exact (h.trans hh').trans (by simpa using Nat.mul_le_mul_right n (h1 K hk))
  have := (card_le_card hs).trans (card_union_le _ _)
  have := bound D 3 hi (fun b hb => (card_le_card inter_subset_left).trans (hD b hb))
  have := bound E 2 hj hE
  omega

private lemma colorRow {L S M D : Space} {H W N : Block} {h : Fin 13}
    (hL : IsLinSpace L) (hSL : S ⊆ L) (hMS : M ⊆ S) (hDS : D ⊆ S)
    (hH : H.card = 3) (hW : W.card = 10) (hdis : Disjoint W H) (hh : h ∈ H)
    (hD : ∀ b ∈ D, b ⊆ W ∧ 3 ≤ b.card)
    (hout : ∀ b ∈ M \ D, (b ∩ H).Nonempty)
    (hNW : N ⊆ W) (hNS : ∀ w ∈ N, ({h,w} : Block) ∈ S ∧ ({h,w} : Block) ∉ M)
    {c : Block → Fin 13} (hc : IsProper M 13 c) (hi : Set.InjOn c D)
    (hdeg : deg S h ≤ 10) (hmdeg : deg M h ≤ 5)
    (hfirst : deg S h ≤ 9 ∨ (deg M h ≤ 4 ∧ ∀ g X, X ⊆ W →
       (∀ w ∈ X, g ∈ hitColors M c w) → X.card ≤ 5)) :
    ∃ c' : Block → Fin 13, IsProper (M ∪ N.image (fun w => {h,w})) 13 c' ∧ ∀ a ∈ M, c' a = c a := by
  classical
  let row (w : Fin 13) : Block := {h,w}
  have hwH (w) (hw : w ∈ N) : w ∉ H := disjoint_left.mp hdis (hNW hw)
  have hwne (w) (hw : w ∈ N) : w ≠ h := fun eq => hwH w hw (eq ▸ hh)
  have hrinj : Set.InjOn row N := by
    intro x hx y hy eq
    have hm : x ∈ row y := eq ▸ (show x ∈ row x from mem_insert_of_mem (mem_singleton_self x))
    change x ∈ ({h,y} : Block) at hm
    simpa [hwne x hx] using hm
  let C : Block := univ \ hitColors M c h
  have hcC : 13 ≤ C.card + deg M h := by
    have he : C.card = 13 - (hitColors M c h).card := by simp [C,card_sdiff_of_subset]
    have hl : (hitColors M c h).card ≤ deg M h := card_image_le
    omega
  have hcount : deg M h + N.card ≤ deg S h := by
    have hsub : inc M h ∪ N.image row ⊆ inc S h := by
      intro b hb
      rcases mem_union.mp hb with h1 | h2
      · exact mem_filter.mpr ⟨hMS (mem_filter.mp h1).1,(mem_filter.mp h1).2⟩
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp h2
        exact mem_filter.mpr ⟨(hNS w hw).1,mem_insert_self _ _⟩
    have hdj : Disjoint (inc M h) (N.image row) := by
      rw [disjoint_left]; intro b hb hb'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb'
      exact (hNS w hw).2 (mem_filter.mp hb).1
    simpa only [deg,card_union_of_disjoint hdj,card_image_of_injOn hrinj] using card_le_card hsub
  obtain ⟨f,hf,hav⟩ := assignColors N C (hitColors M c) (by
    intro X hX hn B hBC hb
    by_contra! hfail
    have hNX := card_le_card hX
    have hb5 : 5 ≤ B.card := by
      rcases hfirst with h9 | ⟨h4,hcov⟩
      · omega
      · by_contra! hsmall
        have hbpos : 0 < B.card := by omega
        obtain ⟨g,hg⟩ := card_pos.mp hbpos
        have := hcov g X (hX.trans hNW) (fun w hw => hb w hw hg)
        omega
    let K := D.filter (fun a => c a ∈ B)
    have hk : K.card ≤ B.card := by
      have he := card_image_of_injOn (hi.mono (show (K : Set Block) ⊆ D from fun _ hx => (mem_filter.mp hx).1))
      have hs : K.image c ⊆ B := image_subset_iff.mpr fun _ ha => (mem_filter.mp ha).2
      simpa [he] using card_le_card hs
    have hpoint (w) (hw : w ∈ X) : B.card ≤ deg K w + 2 := by
      have hs : B ⊆ (inc K w).image c ∪ (inc (M \ D) w).image c := by
        intro g hg
        obtain ⟨b,hb',eq⟩ := mem_image.mp (hb w hw hg)
        obtain ⟨hm,hw'⟩ := mem_filter.mp hb'
        by_cases hd : b ∈ D
        · exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,eq ▸ hg⟩,hw'⟩,eq⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hd⟩,hw'⟩,eq⟩)
      have he : deg (M \ D) w ≤ 2 := by
        have h := pencil hL ((sdiff_subset.trans hMS).trans hSL) w (H.erase h)
          (fun hx => hwH w (hX hw) (mem_of_mem_erase hx)) (by
            intro b hb1 hbw
            obtain ⟨z,hz⟩ := hout b hb1
            have hzh : z ≠ h := by
              intro hez
              subst z
              have eq := unique_block_of_pair hL (hwne w (hX hw)).symm
                (hSL (hMS (mem_sdiff.mp hb1).1)) (hSL (hNS w (hX hw)).1)
                (mem_inter.mp hz).1 hbw (mem_insert_self h {w}) (mem_insert_of_mem (mem_singleton_self w))
              exact (hNS w (hX hw)).2 (eq ▸ (mem_sdiff.mp hb1).1)
            exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_erase.mpr ⟨hzh,(mem_inter.mp hz).2⟩⟩⟩)
        rwa [card_erase_of_mem hh,hH] at h
      exact ((card_le_card hs).trans (card_union_le _ _)).trans
        (Nat.add_le_add card_image_le (card_image_le.trans he))
    obtain ⟨w,hw⟩ := hn
    have h6 : B.card ≤ 6 := by
      have h1 := hpoint w hw
      have h2 := (degMono (show K ⊆ D from filter_subset _ _) w).trans
        (lowPencil hL (hDS.trans hSL) hW hD w)
      omega
    obtain ⟨Y,hYX,hY⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
    have hsum : Y.card * B.card ≤ (∑ v ∈ Y, deg K v) + Y.card * 2 := by
      simpa [sum_add_distrib] using sum_le_sum (fun v (hv : v ∈ Y) => hpoint v (hYX hv))
    rw [incCount,hY] at hsum
    have hlin := sum_pairs_in_subset (S := K)
      (fun a ha b hb => hL.hinter a (hSL (hDS (mem_filter.mp ha).1)) b (hSL (hDS (mem_filter.mp hb).1))) Y
    rw [hY] at hlin
    have he (a : Block) (_ : a ∈ K) : 2 * (a ∩ Y).card ≤ 2 + (a ∩ Y).card * ((a ∩ Y).card - 1) := by
      have hu := (card_le_card (inter_subset_right (s₁ := a) (s₂ := Y))).trans_eq hY
      interval_cases (a ∩ Y).card <;> decide
    have hh' := sum_le_sum he
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hh'
    omega)
  let c' (a : Block) := if a ∈ M then c a else if w : ∃ v ∈ N, row v = a then f w.choose else 0
  have hM (a) (ha : a ∈ M) : c' a = c a := if_pos ha
  have hR (v) (hv : v ∈ N) : c' (row v) = f v := by
    have hex : ∃ w ∈ N, row w = row v := ⟨v,hv,rfl⟩
    simp only [c',if_neg (show row v ∉ M from (hNS v hv).2),dif_pos hex]
    rw [hrinj hex.choose_spec.1 hv hex.choose_spec.2]
  have hcross (a) (ha : a ∈ M) (v) (hv : v ∈ N) (hint : (row v ∩ a).Nonempty) : c' (row v) ≠ c' a := by
    rw [hM a ha,hR v hv]
    obtain ⟨w,hw⟩ := hint
    obtain ⟨hr,hwa⟩ := mem_inter.mp hw
    rcases mem_insert.mp hr with rfl | hwv
    · exact fun eq => (mem_sdiff.mp (mem_sdiff.mp (hav v hv)).1).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hwa⟩,eq.symm⟩)
    · obtain rfl := mem_singleton.mp hwv
      exact fun eq => (mem_sdiff.mp (hav w hv)).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hwa⟩,eq.symm⟩)
  refine ⟨c',?_,hM⟩
  intro a ha b hb hab hint
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · simpa [hM a ha,hM b hb] using hc a ha b hb hab hint
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (hcross a ha v hv (by simpa only [inter_comm (row v) a] using hint)).symm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact hcross b hb v hv hint
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact fun eq => hab (congrArg row (hf hu hv ((hR u hu).symm.trans (eq.trans (hR v hv)))))

end E19ThreeCenters
end

open Finset E19ThreeCenters in
theorem Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_case2Proof : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  classical
  intro L hs hl hp _ ht S hSL hd hH h3 _
  let space : IsLinSpace L := ⟨hs,hl,hp⟩
  change Colorable S 13
  by_contra hnot
  have h38 := (card_le_card hSL).trans (total_bound space ht h3)
  let H : Block := univ.filter (fun v => 9 ≤ deg S v)
  let W := univ \ H
  change H.card = 3 at hH
  have hW : W.card = 10 := by simp [W,card_sdiff_of_subset,hH]
  have dis : Disjoint W H := disjoint_sdiff_self_left
  have hhi (v) (hv : v ∈ H) : 9 ≤ deg S v := (mem_filter.mp hv).2
  have hmeet (a) (ha : a ∈ S) (ha' : a.card = 2) : (a ∩ H).Nonempty := by
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ha'
    rcases must_hit_high space hSL hnot hd huv ha h38 h3 with h | h
    · exact ⟨u,mem_inter.mpr ⟨mem_insert_self _ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
  let D := S.filter (fun a => a ⊆ W)
  let E := S.filter (fun a => (a ∩ H).Nonempty ∧ (3 ≤ a.card ∨ a ⊆ H))
  have hDS : D ⊆ S := filter_subset _ _
  have hES : E ⊆ S := filter_subset _ _
  have hD (a) (ha : a ∈ D) : a ⊆ W ∧ a.card = 3 := by
    refine ⟨(mem_filter.mp ha).2,?_⟩
    have h2 := hs a (hSL (hDS ha))
    have ht' := h3 a (hSL (hDS ha))
    by_contra hn
    obtain ⟨v,hv⟩ := hmeet a (hDS ha) (by omega)
    exact disjoint_left.mp dis ((mem_filter.mp ha).2 (mem_inter.mp hv).1) (mem_inter.mp hv).2
  have hE (a) (ha : a ∈ E) : (a ∩ H).Nonempty ∧ (a ∩ W).card ≤ 2 := by
    have ha' := (mem_filter.mp ha).2.1
    refine ⟨ha',?_⟩
    have hw : a ∩ W = a \ H := by ext i; simp [W]
    have := card_sdiff_add_card_inter a H
    have := card_pos.mpr ha'
    have := h3 a (hSL (hES ha))
    rw [hw]; omega
  have h2s : ∀ a ∈ S, 2 ≤ a.card := fun a ha => hs a (hSL ha)
  have hls : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hl a (hSL ha) b (hSL hb)
  have hsum (v) := deg_add_deg_L3_le_twelve h2s hls v
  have hEc : E.card ≤ 13 := by
    have hsub : E ⊆ H.biUnion (inc (L3 S)) ∪ H.powersetCard 2 := by
      intro a ha
      obtain ⟨hh,he⟩ := (mem_filter.mp ha).2
      by_cases h3' : 3 ≤ a.card
      · obtain ⟨v,hv⟩ := hh
        exact mem_union_left _ (mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hES ha,h3'⟩,(mem_inter.mp hv).1⟩⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨he.resolve_left h3',by have := h2s a (hES ha); omega⟩)
    have hcap : ∑ v ∈ H, (inc (L3 S) v).card ≤ H.card * 3 := by
      apply (sum_le_sum (g := fun _ => 3) ?_).trans_eq (by simp)
      intro v hv
      change deg (L3 S) v ≤ 3
      have := hhi v hv
      have := hsum v
      omega
    have hb := (card_le_card hsub).trans (card_union_le _ _)
    have hu := card_biUnion_le (s := H) (t := inc (L3 S))
    rw [card_powersetCard,hH] at hb
    rw [hH] at hcap
    norm_num at hb
    omega
  have hedeg (h) (hh : h ∈ H) : deg E h ≤ deg (L3 S) h + 2 := by
    let J := E \ L3 S
    have hj : deg J h ≤ 2 := by
      have hz := pencil space ((sdiff_subset.trans hES).trans hSL) h (H.erase h) (notMem_erase _ _) (by
        intro a ha hha
        obtain ⟨haE,ha3⟩ := mem_sdiff.mp ha
        have hlt : ¬ 3 ≤ a.card := fun hc => ha3 (mem_filter.mpr ⟨hES haE,hc⟩)
        have hsub := (mem_filter.mp haE).2.2.resolve_left hlt
        have h2 := h2s a (hES haE)
        have hpos : 0 < (a.erase h).card := by rw [card_erase_of_mem hha]; omega
        obtain ⟨v,hv⟩ := card_pos.mp hpos
        exact ⟨v,mem_inter.mpr ⟨mem_of_mem_erase hv,mem_erase.mpr ⟨(mem_erase.mp hv).1,hsub (mem_of_mem_erase hv)⟩⟩⟩)
      rwa [card_erase_of_mem hh,hH] at hz
    have hsub : inc E h ⊆ inc (L3 S) h ∪ inc J h := by
      intro a ha
      by_cases h : a ∈ L3 S
      · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp ha).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ha).1,h⟩,(mem_filter.mp ha).2⟩)
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hj _)
  let N (h : Fin 13) := W.filter (fun w => ({h,w} : Block) ∈ S)
  let R (h : Fin 13) := (N h).image (fun w => ({h,w} : Block))
  let M (P : Block) := (D ∪ E) ∪ P.biUnion R
  have hmS (P) : M P ⊆ S := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · exact union_subset hDS hES h
    · obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hw).2
  have hdm (P) : D ⊆ M P := (subset_union_left.trans subset_union_left)
  have hzero : M ∅ = D ∪ E := by simp [M]
  have step (P : Block) (h : Fin 13) (hh : h ∈ H) (hn : h ∉ P)
      (hdeg : deg S h ≤ 10) (c : Block → Fin 13) (hc : IsProper (M P) 13 c)
      (hi : Set.InjOn c D)
      (hfirst : deg S h ≤ 9 ∨ (P = ∅ ∧ Set.InjOn c E)) :
      ∃ c' : Block → Fin 13, IsProper (M (insert h P)) 13 c' ∧ Set.InjOn c' D := by
    have hMP (a) (ha : a ∈ M P) (ha' : h ∈ a) : a ∈ E := by
      rcases mem_union.mp ha with he | hr
      · rcases mem_union.mp he with hd | he
        · exact (disjoint_left.mp dis ((hD a hd).1 ha') hh).elim
        · exact he
      · obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp hr
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hv'
        rcases mem_insert.mp ha' with heq | heq
        · exact (hn (heq ▸ hv)).elim
        · exact (disjoint_left.mp dis (mem_filter.mp hw).1 ((mem_singleton.mp heq) ▸ hh)).elim
    have hdeg' : deg (M P) h ≤ deg (L3 S) h + 2 :=
      (card_le_card (t := inc E h) (fun a ha => mem_filter.mpr ⟨hMP a (mem_filter.mp ha).1
        (mem_filter.mp ha).2,(mem_filter.mp ha).2⟩)).trans (hedeg h hh)
    have h9 := hhi h hh
    have h12 := hsum h
    obtain ⟨c',hc',heq⟩ := colorRow (H := H) (W := W) (N := N h) space hSL (hmS P) hDS hH hW dis hh
      (fun a ha => ⟨(hD a ha).1,(hD a ha).2.ge⟩) (by
        intro b hb
        have hnb : ¬ b ⊆ W := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hmS P (mem_sdiff.mp hb).1,h⟩)
        obtain ⟨w,hw,hwn⟩ := not_subset.mp hnb
        exact ⟨w,mem_inter.mpr ⟨hw,by simpa [W] using hwn⟩⟩)
      (filter_subset _ _) (by
        intro w hw
        have hwW := (mem_filter.mp hw).1
        refine ⟨(mem_filter.mp hw).2,?_⟩
        intro hm
        have he := (mem_filter.mp (hMP _ hm (mem_insert_self _ _))).2.2
        have hne : h ≠ w := fun eq => disjoint_left.mp dis hwW (eq ▸ hh)
        rcases he with h3' | hH'
        · rw [card_pair hne] at h3'; omega
        · exact disjoint_left.mp dis hwW (hH' (mem_insert_of_mem (mem_singleton_self w))))
      hc hi hdeg (by omega) (by
        by_cases hh9 : deg S h ≤ 9
        · exact Or.inl hh9
        · obtain ⟨rfl,hin⟩ := hfirst.resolve_left hh9
          refine Or.inr ⟨by omega,?_⟩
          rw [hzero]
          exact smallSupport hi hin (fun a ha => (hD a ha).2.le) (fun a ha => (hE a ha).2))
    have hstep : M (insert h P) = M P ∪ R h := by
      ext a; simp [M, or_assoc, or_comm]
    refine ⟨c',hstep ▸ hc',?_⟩
    intro a ha b hb he
    exact hi ha hb ((heq a (hdm P ha)).symm.trans (he.trans (heq b (hdm P hb))))
  obtain ⟨x,y,z,hxy,hxz,hyz,heH,hx,hy,hz⟩ := orderedCenters space hSL h3 ht hH hhi
  obtain ⟨c0,hc0,hd0,he0⟩ := initColor space (hDS.trans hSL) (hES.trans hSL) hD hE dis hH hW hEc
  obtain ⟨c1,hc1,hd1⟩ := step ∅ x (by simp [heH]) (notMem_empty _) hx c0
    (hzero ▸ hc0) hd0 (Or.inr ⟨rfl,he0⟩)
  obtain ⟨c2,hc2,hd2⟩ := step {x} y (by simp [heH]) (by simp [hxy.symm]) (by omega)
    c1 hc1 hd1 (Or.inl hy)
  obtain ⟨c3,hc3,_⟩ := step {y,x} z (by simp [heH]) (by simp [hyz.symm,hxz.symm]) (by omega)
    c2 hc2 hd2 (Or.inl hz)
  apply hnot
  refine ⟨c3,?_⟩
  have hfull : S ⊆ M {z,y,x} := by
    intro a ha
    by_cases hw : a ⊆ W
    · exact hdm _ (mem_filter.mpr ⟨ha,hw⟩)
    obtain ⟨u,hu,hu'⟩ := not_subset.mp hw
    have huH : u ∈ H := by simpa [W] using hu'
    by_cases hE' : 3 ≤ a.card ∨ a ⊆ H
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,⟨u,mem_inter.mpr ⟨hu,huH⟩⟩,hE'⟩))
    push Not at hE'
    have h2 : a.card = 2 := by have := h2s a ha; omega
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hE'.2
    have huv : u ≠ v := fun eq => hv' (eq ▸ huH)
    have heq : ({u,v} : Block) = a := eq_of_subset_of_card_le
      (by intro w hw; simp only [mem_insert,mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
      (by rw [card_pair huv,h2])
    refine mem_union_right _ (mem_biUnion.mpr ⟨u,?_,mem_image.mpr ⟨v,mem_filter.mpr ⟨?_,heq ▸ ha⟩,heq⟩⟩)
    · simpa [heH,or_assoc,or_comm,or_left_comm] using huH
    · simp [W,hv']
  exact fun a ha b hb => hc3 a (hfull ha) b (hfull hb)

end OMACombCase2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1.H4 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_R1.main OMACombCase1.Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_case1Proof OMACombCase2.Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_case2Proof
