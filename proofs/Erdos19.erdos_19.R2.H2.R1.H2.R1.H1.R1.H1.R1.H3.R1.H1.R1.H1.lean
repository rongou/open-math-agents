import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
# Complete Purely Analytic Proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1`

Closes the low-block-count `n = 13` leaf (`20 ≤ L.card ≤ 32`, `b_max ≤ 6`) completely via:
1. Minimal non-`13`-colorable core `S' ⊆ L`, universal degree bounds, and the exact volume
   identities `2 * ∑ |b| ≤ 78 + 3 * |L| ≤ 174` and `3 * ∑ |b| + n_2 + n_5 + 3 * n_6 = 78 + 6 * |L| ≤ 270`.
2. Kempe Rule 1 (`p*(q+1) + q*(p+1) + 4*r ≤ ∑_{S'} |b| - 2 ≤ 85`), showing that
   `H_9 := {v : 9 ≤ deg_{S'}(v)}` is a vertex cover of `G' = E_2(S')`, and that `|H_9| ≤ 3`
   forces `∀ h ∈ H_9, 10 ≤ deg_{S'}(h)`.
3. One-step and two-step Hall star-extension theorems extending `E19Wave5.pair_color_le2_of_n_le_cutoff`
   (or singleton coloring when `|S'_3| ≤ 13`), closing `|H_9| ∈ {0, 1, 2}` completely.
4. Pure linear-space arithmetic & `10`-vertex packing bounds eliminating `|H_9| ≥ 3`.
-/

section

open Finset
open scoped Classical

namespace E19H1Close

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

lemma colorable_iff_subtype {L : Space} :
    Colorable L 13 ↔
      ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun A => c A.1, fun A B hne hint =>
      hc A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h)) hint⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun b => if hb : b ∈ L then c ⟨b, hb⟩ else ⟨0, by omega⟩, fun a ha b hb hne hint => by
      simp only [dif_pos ha, dif_pos hb]
      exact hc ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (congrArg Subtype.val h)) hint⟩

lemma exists_min_uncolorable {L : Space} (hnot : ¬ Colorable L 13) :
    ∃ S' ⊆ L, ¬ Colorable S' 13 ∧ ∀ e ∈ S', Colorable (S'.erase e) 13 := by
  have haux : ∀ m : ℕ, ∀ S : Space, S.card ≤ m → S ⊆ L → ¬ Colorable S 13 →
      ∃ S' ⊆ S, ¬ Colorable S' 13 ∧ ∀ e ∈ S', Colorable (S'.erase e) 13 := by
    intro m
    induction m with
    | zero =>
      intro S hm _ hSnot
      exfalso
      apply hSnot
      refine ⟨fun _ => ⟨0, by omega⟩, fun a ha => ?_⟩
      have hpos : 0 < S.card := card_pos.mpr ⟨a, ha⟩
      omega
    | succ m ih =>
      intro S hm hSL hSnot
      by_cases hmin : ∀ e ∈ S, Colorable (S.erase e) 13
      · exact ⟨S, Subset.rfl, hSnot, hmin⟩
      · push Not at hmin
        obtain ⟨e, heS, henot⟩ := hmin
        have hsub : S.erase e ⊆ S := erase_subset e S
        have hcard_lt : (S.erase e).card ≤ m := by
          rw [card_erase_of_mem heS]
          have := card_pos.mpr ⟨e, heS⟩
          omega
        obtain ⟨S', hS'sub, hS'not, hS'min⟩ := ih (S.erase e) hcard_lt (hsub.trans hSL) henot
        exact ⟨S', hS'sub.trans hsub, hS'not, hS'min⟩
  exact haux L.card L le_rfl Subset.rfl hnot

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

lemma sum_deg_eq_sum_card (S : Space) :
    ∑ v : Fin 13, deg S v = ∑ b ∈ S, b.card := by
  calc ∑ v : Fin 13, deg S v
      = ∑ v : Fin 13, ∑ b ∈ S, (if v ∈ b then 1 else 0) := by
        refine sum_congr rfl fun v _ => ?_
        rw [deg, inc, card_filter]
    _ = ∑ b ∈ S, ∑ v : Fin 13, (if v ∈ b then 1 else 0) := sum_comm
    _ = ∑ b ∈ S, b.card := by
        refine sum_congr rfl fun b _ => ?_
        rw [← card_filter, filter_mem_eq_inter, univ_inter]

lemma space_card_eq_E2_add_L3 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card) :
    S.card = (E2 S).card + (L3 S).card := by
  have hdisj : Disjoint (E2 S) (L3 S) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp hb1).2
    have h3 := (mem_filter.mp hb2).2
    omega
  have hun : E2 S ∪ L3 S = S := by
    ext b; simp only [mem_union, E2, L3, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, by omega⟩
  rw [← card_union_of_disjoint hdisj, hun]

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

lemma two_mul_deg_le_twelve_add_deg_E2 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    2 * deg S v ≤ 12 + deg (E2 S) v := by
  have h1 := deg_eq_E2_add_L3 h2 v
  have h2' := deg_E2_add_two_L3_le_12 h2 hinter v
  omega

lemma deg_add_deg_L3_le_twelve {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    deg S v + deg (L3 S) v ≤ 12 := by
  have h1 := deg_eq_E2_add_L3 h2 v
  have h2' := deg_E2_add_two_L3_le_12 h2 hinter v
  omega

lemma deg_L3_le_five_of_mem_E2 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {v : Fin 13} {e : Block} (he : e ∈ E2 S) (hve : v ∈ e) :
    deg (L3 S) v ≤ 5 := by
  have hpos : 1 ≤ deg (E2 S) v := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩⟩
  have h12 := deg_E2_add_two_L3_le_12 h2 hinter v
  omega

lemma three_le_deg {L : Space} (hL : IsLinSpace L) (hle6 : ∀ b ∈ L, b.card ≤ 6) (v : Fin 13) :
    3 ≤ deg L v := by
  have h12 := sum_inc_card_sub_one_eq_12 hL v
  have hub : ∑ b ∈ inc L v, (b.card - 1) ≤ 5 * deg L v := by
    calc ∑ b ∈ inc L v, (b.card - 1)
        ≤ ∑ _b ∈ inc L v, 5 := sum_le_sum fun b hb => by
          have := hle6 b (mem_filter.mp hb).1; omega
      _ = 5 * deg L v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  omega

lemma three_mul_deg_add_deg56_ge_twelve {L : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (v : Fin 13) :
    12 ≤ 3 * deg L v +
      deg (L.filter (fun b => b.card = 5)) v +
      2 * deg (L.filter (fun b => b.card = 6)) v := by
  have h12 := sum_inc_card_sub_one_eq_12 hL v
  have hpt : ∀ b ∈ inc L v, b.card - 1 ≤
      3 + (if b.card = 5 then 1 else 0) + (if b.card = 6 then 2 else 0) := by
    intro b hb
    have hlo := hL.hcard b (mem_filter.mp hb).1
    have hhi := hle6 b (mem_filter.mp hb).1
    interval_cases b.card <;> decide
  have hsum := (sum_le_sum hpt)
  rw [h12, sum_add_distrib, sum_add_distrib] at hsum
  have hs3 : ∑ _b ∈ inc L v, 3 = 3 * deg L v := by
    rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have hs5 : ∑ b ∈ inc L v, (if b.card = 5 then 1 else 0) =
      deg (L.filter (fun b => b.card = 5)) v := by
    rw [← card_filter]
    simp only [deg, inc, filter_filter]
    congr 1; ext b; simp [and_comm]
  have hs6 : ∑ b ∈ inc L v, (if b.card = 6 then 2 else 0) =
      2 * deg (L.filter (fun b => b.card = 6)) v := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    simp only [deg, inc, filter_filter]
    congr 2; ext b; simp [and_comm]
  omega

lemma four_le_deg_of_n5_3n6_le_one {L : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6)
    (h56 : (L.filter (fun b => b.card = 5)).card +
      3 * (L.filter (fun b => b.card = 6)).card ≤ 1) (v : Fin 13) :
    4 ≤ deg L v := by
  have h1 := three_mul_deg_add_deg56_ge_twelve hL hle6 v
  have h5 : deg (L.filter (fun b => b.card = 5)) v ≤ (L.filter (fun b => b.card = 5)).card :=
    card_le_card (filter_subset _ _)
  have h6 : deg (L.filter (fun b => b.card = 6)) v ≤ (L.filter (fun b => b.card = 6)).card :=
    card_le_card (filter_subset _ _)
  omega

lemma sum_card_le_of_le6 {L : Space} (hL : IsLinSpace L) (hle6 : ∀ b ∈ L, b.card ≤ 6) :
    2 * (∑ b ∈ L, b.card) ≤ 78 + 3 * L.card := by
  have h156 := sum_pairs_eq_156 hL
  have hpt : ∀ b ∈ L, 4 * b.card ≤ b.card * (b.card - 1) + 6 := by
    intro b hb
    have hlo := hL.hcard b hb
    have hhi := hle6 b hb
    interval_cases b.card <;> decide
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, h156, sum_const, smul_eq_mul] at hsum
  omega

lemma miracle_identity {L : Space} (hL : IsLinSpace L) (hle6 : ∀ b ∈ L, b.card ≤ 6) :
    3 * (∑ b ∈ L, b.card) + (E2 L).card +
      (L.filter (fun b => b.card = 5)).card +
      3 * (L.filter (fun b => b.card = 6)).card = 78 + 6 * L.card := by
  have h156 := sum_pairs_eq_156 hL
  have hpt : ∀ b ∈ L,
      6 * b.card + (if b.card = 2 then 2 else 0) +
      (if b.card = 5 then 2 else 0) + (if b.card = 6 then 6 else 0) =
      b.card * (b.card - 1) + 12 := by
    intro b hb
    have hlo := hL.hcard b hb
    have hhi := hle6 b hb
    interval_cases b.card <;> decide
  have hsum := sum_congr rfl hpt
  simp only [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul] at hsum
  rw [h156] at hsum
  change 6 * ∑ b ∈ L, b.card + (E2 L).card * 2 +
    (L.filter (fun b => b.card = 5)).card * 2 +
    (L.filter (fun b => b.card = 6)).card * 6 = 156 + L.card * 12 at hsum
  omega

lemma n2_le_28_and_m_ge_4 {L : Space} (hL : IsLinSpace L) (hle6 : ∀ b ∈ L, b.card ≤ 6)
    (hL32 : L.card ≤ 32) :
    4 ≤ (L3 L).card ∧ (E2 L).card ≤ 28 := by
  have h156 := sum_pairs_eq_156 hL
  have hsplit := space_card_eq_E2_add_L3 hL.hcard
  have hpt : ∀ b ∈ L, b.card * (b.card - 1) ≤ (if b.card = 2 then 2 else 30) := by
    intro b hb
    have hlo := hL.hcard b hb
    have hhi := hle6 b hb
    interval_cases b.card <;> decide
  have hsum := sum_le_sum hpt
  rw [h156, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsum
  have hnot2 : (L.filter (fun b => ¬ b.card = 2)).card = (L3 L).card := by
    congr 1; ext b; simp only [L3, mem_filter]
    constructor
    · rintro ⟨hb, hne⟩; have := hL.hcard b hb; exact ⟨hb, by omega⟩
    · rintro ⟨hb, h3⟩; exact ⟨hb, by omega⟩
  rw [hnot2] at hsum
  change 156 ≤ (E2 L).card * 2 + (L3 L).card * 30 at hsum
  omega

lemma sum_card_sub_add_two_sdiff {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L) :
    (∑ b ∈ S', b.card) + 2 * (L \ S').card ≤ ∑ b ∈ L, b.card := by
  have hun : S' ∪ (L \ S') = L := union_sdiff_of_subset hS'L
  have hdisj : Disjoint S' (L \ S') := disjoint_sdiff
  have hsum : ∑ b ∈ S', b.card + ∑ b ∈ L \ S', b.card = ∑ b ∈ L, b.card := by
    rw [← sum_union hdisj, hun]
  have hge : 2 * (L \ S').card ≤ ∑ b ∈ L \ S', b.card := by
    calc 2 * (L \ S').card = ∑ _b ∈ L \ S', 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ L \ S', b.card := sum_le_sum fun b hb => hL.hcard b (mem_sdiff.mp hb).1
  omega

/- ## Section 2: Kempe Rule 1 and High-Degree Vertex Cover `H_9` -/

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

lemma kempe_edge_rule1 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    {u v : Fin 13} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
    let du := deg S' u
    let dv := deg S' v
    let p := 14 - du
    let q := 14 - dv
    let r := du + dv - 15
    15 ≤ du + dv ∧ du ≤ 12 ∧ dv ≤ 12 ∧
    p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 := by
  intro du dv p q r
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
  have hfib : ∑ b ∈ M, b.card = ∑ γ : Fin 13, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]
  have hrule1 : p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 := by
    have hMsum : ∑ b ∈ M, b.card = (∑ b ∈ S', b.card) - 2 := by
      have hadd : ({u, v} : Block).card + ∑ b ∈ M, b.card = ∑ b ∈ S', b.card :=
        add_sum_erase S' (fun b => b.card) heS'
      rw [card_pair huv] at hadd; omega
    rw [← hMsum, hfib, ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
    have hA_lb : p * (q + 1) ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc p * (q + 1) = ∑ _γ ∈ A, (q + 1) := by rw [sum_const, smul_eq_mul, hA_card]
        _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum hvol_A
    have hB_lb : q * (p + 1) ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc q * (p + 1) = ∑ _γ ∈ B, (p + 1) := by rw [sum_const, smul_eq_mul, hB_card]
        _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum hvol_B
    have hC_lb : 4 * r ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc 4 * r = ∑ _γ ∈ C, 4 := by rw [sum_const, smul_eq_mul, hC_card, mul_comm]
        _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum hvol_C
    omega
  exact ⟨hsum15, hdu12, hdv12, hrule1⟩

def H9 (S' : Space) : Block := univ.filter (fun v => 9 ≤ deg S' v)

lemma kempe_pair_bounds {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hsum87 : ∑ b ∈ S', b.card ≤ 87)
    {u v : Fin 13} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
    (u ∈ H9 S' ∨ v ∈ H9 S') ∧
    (deg S' u = 8 → v ∈ H9 S') ∧
    (deg S' u = 9 → 8 ≤ deg S' v) ∧
    (∑ b ∈ S', b.card ≤ 86 → deg S' u = 10 → 6 ≤ deg S' v) ∧
    (∑ b ∈ S', b.card ≤ 81 → deg S' u = 10 → 7 ≤ deg S' v) ∧
    (deg S' u = 11 → 4 ≤ deg S' v) := by
  obtain ⟨h15, hdu12, hdv12, hvol⟩ := kempe_edge_rule1 hL hS'L hnot hmin huv heS'
  have hrule : (14 - deg S' u) * (14 - deg S' v + 1) +
      (14 - deg S' v) * (14 - deg S' u + 1) + 4 * (deg S' u + deg S' v - 15) ≤
      (∑ b ∈ S', b.card) - 2 := hvol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [H9, mem_filter, mem_univ, true_and]
    by_contra hboth; push Not at hboth
    have hdu : deg S' u ≤ 8 := by omega
    have hdv : deg S' v ≤ 8 := by omega
    interval_cases h1 : deg S' u <;> interval_cases h2 : deg S' v <;>
      simp_all <;> omega
  · intro h8
    simp only [H9, mem_filter, mem_univ, true_and]
    by_contra hlt; push Not at hlt
    have hdv : deg S' v ≤ 8 := by omega
    rw [h8] at h15 hrule
    interval_cases deg S' v <;> omega
  · intro h9
    by_contra hlt; push Not at hlt
    rw [h9] at h15 hrule
    interval_cases deg S' v <;> omega
  · intro h86 h10
    by_contra hlt; push Not at hlt
    rw [h10] at h15 hrule
    interval_cases deg S' v <;> omega
  · intro h81 h10
    by_contra hlt; push Not at hlt
    rw [h10] at h15 hrule
    interval_cases deg S' v <;> omega
  · intro h11; omega

lemma g2_nbr_card_eq_deg {S' : Space} (v : Fin 13) :
    (univ.filter (fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S')).card = deg (E2 S') v := by
  refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
  · intro w hw
    have hw' := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨hw'.2, mem_insert_self v {w}⟩
  · intro w1 hw1 w2 hw2 heq
    have h1 := (mem_filter.mp hw1).2.1
    have h2 := (mem_filter.mp hw2).2.1
    have hm : w1 ∈ ({v, w2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
    rw [mem_insert, mem_singleton] at hm
    rcases hm with rfl | h
    · exact (h1 rfl).elim
    · exact h
  · intro e he
    have he' := mem_filter.mp he
    have hcard : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase v).card := by rw [card_erase_of_mem he'.2, hcard]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hw' := mem_erase.mp hw
    have heq : ({v, w} : Block) = e := by
      refine eq_of_subset_of_card_le ?_ (by rw [hcard, card_pair hw'.1.symm])
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he'.2
      · exact hw'.2
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, heq.symm ▸ he'.1⟩, heq⟩

lemma h9_ge10_of_card_le_three {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hsum87 : ∑ b ∈ S', b.card ≤ 87)
    (hk3 : (H9 S').card ≤ 3) :
    ∀ h ∈ H9 S', 10 ≤ deg S' h := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hno_deg8 : ∀ x : Fin 13, deg S' x ≠ 8 := by
    intro x hx8
    have hg4 : 4 ≤ deg (E2 S') x := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' x; omega
    set N := univ.filter (fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 S')
    have hNcard : N.card = deg (E2 S') x := g2_nbr_card_eq_deg x
    have hNsub : N ⊆ H9 S' := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have heS' : ({x, w} : Block) ∈ S' := (mem_filter.mp hw'.2).1
      exact (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm heS').2.1 hx8
    have := card_le_card hNsub
    omega
  intro h hh
  have hh9 : 9 ≤ deg S' h := (mem_filter.mp hh).2
  by_contra hlt
  have hh_eq9 : deg S' h = 9 := by omega
  have hg6 : 6 ≤ deg (E2 S') h := by
    have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; omega
  set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
  have hNcard : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
  have hNsub : N ⊆ H9 S' := by
    intro w hw
    have hw' := (mem_filter.mp hw).2
    have heS' : ({h, w} : Block) ∈ S' := (mem_filter.mp hw'.2).1
    have hw8 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm heS').2.2.1 hh_eq9
    have hwne8 := hno_deg8 w
    exact mem_filter.mpr ⟨mem_univ w, by omega⟩
  have := card_le_card hNsub
  omega

/- ## Section 3: Star-Extension Hall Lemmas (Closes `|H_9| ∈ {0, 1, 2}`) -/

lemma pair_color_le2_S3 {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L) :
    ∃ c3 : Block → Fin 13,
      IsProper (L3 S') 13 c3 ∧
      ∀ γ : Fin 13, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 2 := by
  have hsize3 : ∀ A ∈ L3 S', 3 ≤ A.card := fun A hA => (mem_filter.mp hA).2
  have hlin3 : ∀ A ∈ L3 S', ∀ B ∈ L3 S', A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hL.hinter A (hS'L (mem_filter.mp hA).1) B (hS'L (mem_filter.mp hB).1) hne
  obtain ⟨c, hc_prop, hc_le2⟩ :=
    E19Wave5.pair_color_le2_of_n_le_cutoff (n := 13) (r := 3) (L3 S') (by omega) (by omega) hsize3 hlin3
  refine ⟨fun b => if hb : b ∈ L3 S' then c ⟨b, hb⟩ else ⟨0, by omega⟩, ?_, ?_⟩
  · intro a ha b hb hne hint
    simp only [dif_pos ha, dif_pos hb]
    exact hc_prop ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (congrArg Subtype.val h)) hint
  · intro γ
    have hcard : ((L3 S').filter (fun b => (if hb : b ∈ L3 S' then c ⟨b, hb⟩ else ⟨0, by omega⟩) = γ)).card =
        ((L3 S').attach.filter (fun A => c A = γ)).card := by
      refine card_bij (fun b hb => ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_
      · intro b hb
        have hb' := mem_filter.mp hb
        refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩
        simpa [dif_pos hb'.1] using hb'.2
      · intro b1 _ b2 _ h; exact congrArg Subtype.val h
      · intro A hA
        have hA' := mem_filter.mp hA
        exact ⟨A.1, mem_filter.mpr ⟨A.2, by simpa [dif_pos A.2] using hA'.2⟩, Subtype.ext rfl⟩
    rw [hcard]
    exact hc_le2 γ

lemma convex_pair_bound (k a b : ℕ) (hk : k ≤ a + b) :
    (k / 2) * (k / 2 - 1) + ((k + 1) / 2) * ((k + 1) / 2 - 1) ≤
      a * (a - 1) + b * (b - 1) := by
  have hmul_sub : ∀ x : ℕ, (x : ℤ) * ((x - 1 : ℕ) : ℤ) = (x : ℤ) * x - x := by
    intro x; cases x with
    | zero => simp
    | succ x => simp only [Nat.add_sub_cancel]; push_cast; ring
  set m := k / 2
  have haZ := hmul_sub a
  have hbZ := hmul_sub b
  have hmZ := hmul_sub m
  have hmod : k = 2 * m ∨ k = 2 * m + 1 := by omega
  rcases hmod with hke | hko
  · have h1 : (k + 1) / 2 = m := by omega
    rw [h1]
    by_cases hm0 : m = 0
    · rw [hm0]; simp
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hZ : ((m * (m - 1) + m * (m - 1) : ℕ) : ℤ) ≤ ((a * (a - 1) + b * (b - 1) : ℕ) : ℤ) := by
      push_cast; rw [hmZ, haZ, hbZ]
      have hab : (2 * m : ℤ) ≤ (a : ℤ) + b := by exact_mod_cast (show 2 * m ≤ a + b by omega)
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast hZ
  · have h1 : (k + 1) / 2 = m + 1 := by omega
    rw [h1]
    have hZ : ((m * (m - 1) + (m + 1) * (m + 1 - 1) : ℕ) : ℤ) ≤
        ((a * (a - 1) + b * (b - 1) : ℕ) : ℤ) := by
      simp only [Nat.add_sub_cancel]
      push_cast; rw [hmZ, haZ, hbZ]
      by_cases heq : a + b = 2 * m + 1
      · have hne : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast (show a ≠ b by omega)
        have hdiff : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        have hab : (a : ℤ) + b = 2 * m + 1 := by exact_mod_cast heq
        nlinarith
      · have hab : (2 * m + 2 : ℤ) ≤ (a : ℤ) + b := by
          exact_mod_cast (show 2 * m + 2 ≤ a + b by omega)
        nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast hZ

lemma ordered_pairs_of_le_two_blocks {K : Space} {A : Block}
    (hK : K.card ≤ 2) (hcov : A ⊆ K.biUnion id) :
    (A.card / 2) * (A.card / 2 - 1) + ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1) ≤
      ∑ b ∈ K, (b ∩ A).card * ((b ∩ A).card - 1) := by
  by_cases hK0 : K.card = 0
  · have hKe : K = ∅ := card_eq_zero.mp hK0
    subst hKe
    have hAe : A = ∅ := subset_empty.mp (by simpa using hcov)
    subst hAe; simp
  by_cases hK1 : K.card = 1
  · obtain ⟨P, rfl⟩ := card_eq_one.mp hK1
    have hAP : A ⊆ P := by simpa using hcov
    have hinter : P ∩ A = A := inter_eq_right.mpr hAP
    rw [sum_singleton, hinter]
    have h := convex_pair_bound A.card A.card 0 (by omega)
    simpa using h
  · have hK2 : K.card = 2 := by omega
    obtain ⟨P, Q, hPQ, rfl⟩ := card_eq_two.mp hK2
    rw [sum_pair hPQ]
    have hsub : A ⊆ (P ∩ A) ∪ (Q ∩ A) := by
      intro x hx
      have hmem := hcov hx
      simp only [mem_biUnion, mem_insert, mem_singleton, id_eq] at hmem
      rcases hmem with ⟨b, rfl | rfl, hxb⟩
      · exact mem_union_left _ (mem_inter.mpr ⟨hxb, hx⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxb, hx⟩)
    have hle : A.card ≤ (P ∩ A).card + (Q ∩ A).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    exact convex_pair_bound A.card (P ∩ A).card (Q ∩ A).card hle

lemma sum_disj_color_classes_pairs {S' : Space}
    (hinter : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1)
    {c : Block → Fin 13} (B : Finset (Fin 13)) (A : Block) :
    ∑ γ ∈ B, ∑ b ∈ (L3 S').filter (fun b => c b = γ), (b ∩ A).card * ((b ∩ A).card - 1) ≤
      A.card * (A.card - 1) := by
  have hinter3 : ∀ a ∈ L3 S', ∀ b ∈ L3 S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have h1 := sum_pairs_in_subset hinter3 A
  have hfib : ∑ b ∈ L3 S', (b ∩ A).card * ((b ∩ A).card - 1) =
      ∑ γ : Fin 13, ∑ b ∈ (L3 S').filter (fun b => c b = γ), (b ∩ A).card * ((b ∩ A).card - 1) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]
  rw [hfib] at h1
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => Nat.zero_le _).trans h1

lemma extend_star_of_pair_coloring {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hS'L : S' ⊆ L)
    (hcone : ∀ v₀ : Fin 13, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      31 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2)
    {c3 : Block → Fin 13} (hc3 : IsProper (L3 S') 13 c3)
    (hc3_le2 : ∀ γ : Fin 13, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 2)
    {h1 : Fin 13} (hh1 : 9 ≤ deg S' h1) :
    ∃ c1 : Block → Fin 13,
      IsProper (L3 S' ∪ inc (E2 S') h1) 13 c1 ∧
      ∀ b ∈ L3 S', c1 b = c3 b := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hm1_le3 : deg (L3 S') h1 ≤ 3 := by
    have := deg_add_deg_L3_le_twelve h2S' hinterS' h1; omega
  have hg1_2m1 : deg (E2 S') h1 + 2 * deg (L3 S') h1 ≤ 12 :=
    deg_E2_add_two_L3_le_12 h2S' hinterS' h1
  set N1 : Block := univ.filter (fun w => w ≠ h1 ∧ ({h1, w} : Block) ∈ E2 S')
  have hN1_card : N1.card = deg (E2 S') h1 := g2_nbr_card_eq_deg h1
  set C1 : Finset (Fin 13) := univ.filter (fun γ => ∀ b ∈ inc (L3 S') h1, c3 b ≠ γ)
  have hC1_card : C1.card = 13 - deg (L3 S') h1 := by
    have hused : univ \ C1 = (inc (L3 S') h1).image c3 := by
      ext γ; simp only [C1, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]
      push Not; rfl
    have hinj : Set.InjOn c3 (inc (L3 S') h1 : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc3 x hx'.1 y hy'.1 hne ⟨h1, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hsdiff : (univ \ C1).card = 13 - C1.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C1).card = deg (L3 S') h1 := by
      rw [hused, card_image_of_injOn hinj]; rfl
    have hC13 : C1.card ≤ 13 := (card_le_univ C1).trans_eq (Fintype.card_fin 13)
    omega
  let avail : {w : Fin 13 // w ∈ N1} → Finset (Fin 13) := fun w =>
    C1.filter (fun γ => ∀ b ∈ inc (L3 S') w.1, c3 b ≠ γ)
  have hhall : ∀ s : Finset {w : Fin 13 // w ∈ N1}, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases hs0 : s = ∅
    · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N1 := by
      intro x hx; obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le_g1 : A.card ≤ deg (E2 S') h1 := hN1_card ▸ card_le_card hA_sub
    set B : Finset (Fin 13) := C1 \ s.biUnion avail
    have hsubC1 : s.biUnion avail ⊆ C1 := by
      intro γ hγ; obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C1.card - (s.biUnion avail).card := card_sdiff_of_subset hsubC1
    have hB_le_C1 : B.card ≤ C1.card := card_le_card sdiff_subset
    have hB_cov : ∀ γ ∈ B, A ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
      intro γ hγ x hx
      obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC1 : γ ∈ C1 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail, mem_filter, hγC1, true_and] at hnot
      push Not at hnot
      obtain ⟨b, hb_inc, hcb⟩ := hnot
      have hb' := mem_filter.mp hb_inc
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb'.1, hcb⟩, hb'.2⟩
    have hgoal : B.card + A.card ≤ C1.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      by_cases hA2 : A.card ≤ 2
      · obtain ⟨w0, hw0⟩ := card_pos.mp hApos
        have hw0N1 : w0 ∈ N1 := hA_sub hw0
        have he2 : ({h1, w0} : Block) ∈ E2 S' := (mem_filter.mp hw0N1).2.2
        have hdeg5 : deg (L3 S') w0 ≤ 5 :=
          deg_L3_le_five_of_mem_E2 h2S' hinterS' he2 (mem_insert_of_mem (mem_singleton_self w0))
        have hBsub : B ⊆ (inc (L3 S') w0).image c3 := by
          intro γ hγ
          have hmem := hB_cov γ hγ hw0
          obtain ⟨b, hb, hw0b⟩ := mem_biUnion.mp hmem
          have hb' := mem_filter.mp hb
          exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb'.1, hw0b⟩, hb'.2⟩
        have hBle5 : B.card ≤ 5 := (card_le_card hBsub).trans (card_image_le.trans hdeg5)
        omega
      · by_cases hA12 : A.card = 12
        · have hg1_12 : deg (E2 S') h1 = 12 := by omega
          have hm1_0 : deg (L3 S') h1 = 0 := by omega
          have hcone1 : ∀ a ∈ L, h1 ∈ a → a.card = 2 := by
            intro a haL hh1a
            have h12 := sum_inc_card_sub_one_eq_12 hL h1
            have hsubE : inc (E2 S') h1 ⊆ inc L h1 := fun b hb => by
              have hb' := mem_filter.mp hb
              exact mem_filter.mpr ⟨hS'L (mem_filter.mp hb'.1).1, hb'.2⟩
            have hge12 : 12 ≤ ∑ b ∈ inc (E2 S') h1, (b.card - 1) := by
              calc 12 = deg (E2 S') h1 := hg1_12.symm
                _ = ∑ _b ∈ inc (E2 S') h1, 1 := by rw [deg, sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ b ∈ inc (E2 S') h1, (b.card - 1) := sum_le_sum fun b hb => by
                    have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
            have hdiff0 : ∑ b ∈ inc L h1 \ inc (E2 S') h1, (b.card - 1) = 0 := by
              have hsp : ∑ b ∈ inc L h1, (b.card - 1) =
                  ∑ b ∈ inc (E2 S') h1, (b.card - 1) +
                  ∑ b ∈ inc L h1 \ inc (E2 S') h1, (b.card - 1) := by
                rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsubE]
              omega
            by_contra hne2
            have ha_not : a ∉ inc (E2 S') h1 := fun h => hne2 (mem_filter.mp (mem_filter.mp h).1).2
            have ha_in : a ∈ inc L h1 \ inc (E2 S') h1 :=
              mem_sdiff.mpr ⟨mem_filter.mpr ⟨haL, hh1a⟩, ha_not⟩
            have ha_pos : 1 ≤ a.card - 1 := by have := hL.hcard a haL; omega
            have hle0 : a.card - 1 ≤ 0 :=
              (single_le_sum (fun _ _ => Nat.zero_le _) ha_in).trans_eq hdiff0
            omega
          have hL31 : 31 ≤ L.card := (hcone h1 hcone1).1
          have hB_le1 : B.card ≤ 1 := by
            by_contra hB2
            have hBge2 : 2 ≤ B.card := by omega
            have h6_per_γ : ∀ γ ∈ B, 2 ≤ (((L3 S').filter (fun b => c3 b = γ)).filter
                (fun b => b.card = 6)).card := by
              intro γ hγ
              set K := (L3 S').filter (fun b => c3 b = γ)
              have hK2 : K.card ≤ 2 := hc3_le2 γ
              have hcovγ : A ⊆ K.biUnion id := hB_cov γ hγ
              have hsum12 : 12 ≤ ∑ b ∈ K, b.card := by
                calc 12 = A.card := hA12.symm
                  _ ≤ (K.biUnion id).card := card_le_card hcovγ
                  _ ≤ ∑ b ∈ K, b.card := card_biUnion_le
              have hsum_le : ∑ b ∈ K, b.card ≤ 6 * K.card := by
                calc ∑ b ∈ K, b.card ≤ ∑ _b ∈ K, 6 := sum_le_sum fun b hb =>
                      hle6 b (hS'L (mem_filter.mp (mem_filter.mp hb).1).1)
                  _ = 6 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
              have hKeq2 : K.card = 2 := by omega
              have hall6 : ∀ b ∈ K, b.card = 6 := by
                intro b hb; by_contra hlt6
                have hb5 : b.card ≤ 5 := by
                  have := hle6 b (hS'L (mem_filter.mp (mem_filter.mp hb).1).1); omega
                have her : ∑ x ∈ K.erase b, x.card ≤ 6 * (K.erase b).card := by
                  calc ∑ x ∈ K.erase b, x.card ≤ ∑ _x ∈ K.erase b, 6 := sum_le_sum fun x hx =>
                        hle6 x (hS'L (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hx)).1).1)
                    _ = 6 * (K.erase b).card := by rw [sum_const, smul_eq_mul, mul_comm]
                rw [card_erase_of_mem hb, hKeq2] at her
                have hadd := add_sum_erase K (fun x => x.card) hb
                omega
              have hfilt : K.filter (fun b => b.card = 6) = K :=
                filter_true_of_mem hall6
              rw [hfilt, hKeq2]
            have hdisj : Set.PairwiseDisjoint (B : Set (Fin 13))
                (fun γ => ((L3 S').filter (fun b => c3 b = γ)).filter (fun b => b.card = 6)) := by
              intro g1 _ g2 _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro b hb1 hb2
              have h1' := (mem_filter.mp (mem_filter.mp hb1).1).2
              have h2' := (mem_filter.mp (mem_filter.mp hb2).1).2
              exact hne (h1'.symm.trans h2')
            have hsub6 : B.biUnion (fun γ => ((L3 S').filter (fun b => c3 b = γ)).filter
                (fun b => b.card = 6)) ⊆ L.filter (fun b => b.card = 6) := by
              intro b hb
              obtain ⟨γ, _, hbγ⟩ := mem_biUnion.mp hb
              have hb' := mem_filter.mp hbγ
              exact mem_filter.mpr ⟨hS'L (mem_filter.mp (mem_filter.mp hb'.1).1).1, hb'.2⟩
            have hn6 : 4 ≤ (L.filter (fun b => b.card = 6)).card := by
              calc 4 ≤ 2 * B.card := by omega
                _ = ∑ _γ ∈ B, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ γ ∈ B, (((L3 S').filter (fun b => c3 b = γ)).filter
                    (fun b => b.card = 6)).card := sum_le_sum h6_per_γ
                _ = (B.biUnion (fun γ => ((L3 S').filter (fun b => c3 b = γ)).filter
                    (fun b => b.card = 6))).card := (card_biUnion hdisj).symm
                _ ≤ (L.filter (fun b => b.card = 6)).card := card_le_card hsub6
            have h156 := sum_pairs_eq_156 hL
            have hpt : ∀ b ∈ L, (if b.card = 6 then 28 else 0) + 2 ≤ b.card * (b.card - 1) := by
              intro b hb
              have hlo := hL.hcard b hb; have hhi := hle6 b hb
              interval_cases b.card <;> decide
            have hsum := sum_le_sum hpt
            rw [h156, sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
              smul_eq_mul, smul_eq_mul] at hsum
            omega
          omega
        · have hA_range : 3 ≤ A.card ∧ A.card ≤ 11 := by omega
          have hpair : B.card * ((A.card / 2) * (A.card / 2 - 1) +
              ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1)) ≤ A.card * (A.card - 1) := by
            calc B.card * ((A.card / 2) * (A.card / 2 - 1) +
                  ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1))
                = ∑ _γ ∈ B, ((A.card / 2) * (A.card / 2 - 1) +
                  ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1)) := by rw [sum_const, smul_eq_mul]
              _ ≤ ∑ γ ∈ B, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                  (b ∩ A).card * ((b ∩ A).card - 1) :=
                  sum_le_sum fun γ hγ => ordered_pairs_of_le_two_blocks (hc3_le2 γ) (hB_cov γ hγ)
              _ ≤ A.card * (A.card - 1) := sum_disj_color_classes_pairs hinterS' B A
          set t := A.card
          have ht3 : 3 ≤ t := hA_range.1
          have ht11 : t ≤ 11 := hA_range.2
          interval_cases t <;> omega
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c1 : Block → Fin 13 := fun b =>
    if hb : b ∈ L3 S' then c3 b
    else if hbw : ∃ w : {w : Fin 13 // w ∈ N1}, ({h1, w.1} : Block) = b then f hbw.choose
    else ⟨0, by omega⟩
  have hc1_L3 : ∀ b ∈ L3 S', c1 b = c3 b := fun b hb => by dsimp only [c1]; rw [dif_pos hb]
  have hc1_edge : ∀ w : {w : Fin 13 // w ∈ N1}, c1 ({h1, w.1} : Block) = f w := by
    intro w
    have hnot3 : ({h1, w.1} : Block) ∉ L3 S' := by
      intro h3
      have hcard := (mem_filter.mp h3).2
      have hne : h1 ≠ w.1 := (mem_filter.mp w.2).2.1.symm
      rw [card_pair hne] at hcard; omega
    have hex : ∃ w' : {w : Fin 13 // w ∈ N1}, ({h1, w'.1} : Block) = ({h1, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c1]; rw [dif_neg hnot3, dif_pos hex]
    congr 1
    apply Subtype.ext
    set wc := hex.choose
    have hspec : ({h1, wc.1} : Block) = ({h1, w.1} : Block) := hex.choose_spec
    have hne1 : wc.1 ≠ h1 := (mem_filter.mp wc.2).2.1
    have hmem : wc.1 ∈ ({h1, w.1} : Block) := by
      rw [← hspec]; exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact (hne1 h).elim
    · exact h
  have hincE2_eq : ∀ e ∈ inc (E2 S') h1, ∃ w : {w : Fin 13 // w ∈ N1}, ({h1, w.1} : Block) = e := by
    intro e he
    have he' := mem_filter.mp he
    have hcard : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase h1).card := by rw [card_erase_of_mem he'.2, hcard]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hw' := mem_erase.mp hw
    have heq : ({h1, w} : Block) = e := by
      refine eq_of_subset_of_card_le ?_ (by rw [hcard, card_pair hw'.1.symm])
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he'.2
      · exact hw'.2
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, heq.symm ▸ he'.1⟩⟩, heq⟩
  refine ⟨c1, ?_, hc1_L3⟩
  intro a ha b hb hne hint
  rcases mem_union.mp ha with ha3 | ha2 <;> rcases mem_union.mp hb with hb3 | hb2
  · rw [hc1_L3 a ha3, hc1_L3 b hb3]; exact hc3 a ha3 b hb3 hne hint
  · obtain ⟨w, rfl⟩ := hincE2_eq b hb2
    rw [hc1_L3 a ha3, hc1_edge w]
    have hfw := mem_filter.mp (hf_mem w)
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.2 with rfl | rfl
    · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨ha3, hx.1⟩)
    · exact hfw.2 a (mem_filter.mpr ⟨ha3, hx.1⟩)
  · obtain ⟨w, rfl⟩ := hincE2_eq a ha2
    rw [hc1_edge w, hc1_L3 b hb3]
    have hfw := mem_filter.mp (hf_mem w)
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.1 with rfl | rfl
    · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hb3, hx.2⟩)).symm
    · exact (hfw.2 b (mem_filter.mpr ⟨hb3, hx.2⟩)).symm
  · obtain ⟨w1, rfl⟩ := hincE2_eq a ha2
    obtain ⟨w2, rfl⟩ := hincE2_eq b hb2
    rw [hc1_edge w1, hc1_edge w2]
    intro heq
    have hw_eq : w1 = w2 := hf_inj heq
    exact hne (by rw [hw_eq])

lemma inc_star1_card_le_one {S' : Space} {h1 w : Fin 13} (hw : w ≠ h1) :
    (inc (inc (E2 S') h1) w).card ≤ 1 := by
  have hsub : inc (inc (E2 S') h1) w ⊆ {({h1, w} : Block)} := by
    intro e he
    have he1 := mem_filter.mp he
    have he2 := mem_filter.mp he1.1
    have hcard : e.card = 2 := (mem_filter.mp he2.1).2
    refine mem_singleton.mpr (eq_of_subset_of_card_le ?_ (by rw [hcard, card_pair hw.symm])).symm
    intro x hx; rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he2.2
    · exact he1.2
  exact (card_le_card hsub).trans (by simp)

lemma extend_second_star_deg10 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L)
    {c3 c1 : Block → Fin 13}
    (hc3_le2 : ∀ γ : Fin 13, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 2)
    {h1 h2 : Fin 13} (h12 : h1 ≠ h2) (hh2 : deg S' h2 = 10)
    (hc1 : IsProper (L3 S' ∪ inc (E2 S') h1) 13 c1)
    (hc1_eq : ∀ b ∈ L3 S', c1 b = c3 b)
    (hcov_S' : S' = (L3 S' ∪ inc (E2 S') h1) ∪ inc (E2 S') h2) :
    Colorable S' 13 := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  set M1 : Space := L3 S' ∪ inc (E2 S') h1
  have hm2_le2 : deg (L3 S') h2 ≤ 2 := by
    have := deg_add_deg_L3_le_twelve h2S' hinterS' h2; omega
  have hdeg2_sum : deg (E2 S') h2 + deg (L3 S') h2 = 10 := by
    have := deg_eq_E2_add_L3 h2S' h2; omega
  set e12 : ℕ := if ({h1, h2} : Block) ∈ E2 S' then 1 else 0
  have he12_card : (inc (inc (E2 S') h1) h2).card = e12 := by
    dsimp only [e12]; split_ifs with h
    · have heq : inc (inc (E2 S') h1) h2 = {({h1, h2} : Block)} := by
        ext e; simp only [inc, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
          have hcard : e.card = 2 := (mem_filter.mp heE2).2
          exact (eq_of_subset_of_card_le (fun x hx => by
            rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hcard, card_pair h12])).symm
        · rintro rfl; exact ⟨⟨h, mem_insert_self h1 {h2}⟩, mem_insert_of_mem (mem_singleton_self h2)⟩
      rw [heq, card_singleton]
    · apply card_eq_zero.mpr; ext e; simp only [inc, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
      have hcard : e.card = 2 := (mem_filter.mp heE2).2
      have heq : ({h1, h2} : Block) = e :=
        eq_of_subset_of_card_le (fun x hx => by
          rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [hcard, card_pair h12])
      exact h (heq.symm ▸ heE2)
  have hM1_h2 : deg M1 h2 = deg (L3 S') h2 + e12 := by
    have hdisj : Disjoint (inc (L3 S') h2) (inc (inc (E2 S') h1) h2) := by
      rw [disjoint_left]; intro b hb1 hb2
      have h3 := (mem_filter.mp (mem_filter.mp hb1).1).2
      have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb2).1).1).2
      omega
    have hun : inc (L3 S') h2 ∪ inc (inc (E2 S') h1) h2 = inc M1 h2 := by
      ext b; simp only [M1, inc, mem_union, mem_filter]; tauto
    rw [deg, ← hun, card_union_of_disjoint hdisj, ← deg, he12_card]
  set N2 : Block := univ.filter (fun w => w ≠ h2 ∧ w ≠ h1 ∧ ({h2, w} : Block) ∈ E2 S')
  have hN2_card : N2.card + e12 = deg (E2 S') h2 := by
    have hNall := g2_nbr_card_eq_deg (S' := S') h2
    set Nall := univ.filter (fun w => w ≠ h2 ∧ ({h2, w} : Block) ∈ E2 S')
    have hsub : N2 = Nall.erase h1 := by
      ext w; simp only [N2, Nall, mem_filter, mem_erase, mem_univ, true_and]; tauto
    dsimp only [e12]; split_ifs with h
    · have hh1_in : h1 ∈ Nall := mem_filter.mpr ⟨mem_univ h1, h12, pair_comm h1 h2 ▸ h⟩
      rw [hsub, card_erase_of_mem hh1_in, hNall]
      have hpos : 1 ≤ deg (E2 S') h2 := hNall ▸ card_pos.mpr ⟨h1, hh1_in⟩
      omega
    · have hh1_not : h1 ∉ Nall := fun hm => h (pair_comm h2 h1 ▸ (mem_filter.mp hm).2.2)
      rw [hsub, erase_eq_of_notMem hh1_not, hNall, add_zero]
  set C2 : Finset (Fin 13) := univ.filter (fun γ => ∀ b ∈ inc M1 h2, c1 b ≠ γ)
  have hC2_card : C2.card = 13 - deg (L3 S') h2 - e12 := by
    have hused : univ \ C2 = (inc M1 h2).image c1 := by
      ext γ; simp only [C2, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]
      push Not; rfl
    have hinj : Set.InjOn c1 (inc M1 h2 : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc1 x hx'.1 y hy'.1 hne ⟨h2, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hsdiff : (univ \ C2).card = 13 - C2.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C2).card = deg M1 h2 := by
      rw [hused, card_image_of_injOn hinj]; rfl
    have hC13 : C2.card ≤ 13 := (card_le_univ C2).trans_eq (Fintype.card_fin 13)
    omega
  have he12_le1 : e12 ≤ 1 := by dsimp only [e12]; split_ifs <;> omega
  have hC2_ge10 : 10 ≤ C2.card := by omega
  have hN2_add3 : N2.card + 3 = C2.card := by omega
  let avail : {w : Fin 13 // w ∈ N2} → Finset (Fin 13) := fun w =>
    C2.filter (fun γ => ∀ b ∈ inc M1 w.1, c1 b ≠ γ)
  have hhall : ∀ s : Finset {w : Fin 13 // w ∈ N2}, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases hs0 : s = ∅
    · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N2 := by
      intro x hx; obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le_N2 : A.card ≤ N2.card := card_le_card hA_sub
    set B : Finset (Fin 13) := C2 \ s.biUnion avail
    have hsubC2 : s.biUnion avail ⊆ C2 := by
      intro γ hγ; obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C2.card - (s.biUnion avail).card := card_sdiff_of_subset hsubC2
    have hB_le_C2 : B.card ≤ C2.card := card_le_card sdiff_subset
    have hB_hit : ∀ γ ∈ B, ∀ x ∈ A, ∃ b ∈ inc M1 x, c1 b = γ := by
      intro γ hγ x hx
      obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC2 : γ ∈ C2 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail, mem_filter, hγC2, true_and] at hnot
      push Not at hnot; exact hnot
    have hgoal : B.card + A.card ≤ C2.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      by_cases hA3 : A.card ≤ 3
      · obtain ⟨w0, hw0⟩ := card_pos.mp hApos
        have hw0N2 := (mem_filter.mp (hA_sub hw0)).2
        have hdeg5 : deg (L3 S') w0 ≤ 5 :=
          deg_L3_le_five_of_mem_E2 h2S' hinterS' hw0N2.2.2 (mem_insert_of_mem (mem_singleton_self w0))
        have hinc1 : (inc (inc (E2 S') h1) w0).card ≤ 1 := inc_star1_card_le_one hw0N2.2.1
        have hM1_w0 : deg M1 w0 ≤ 6 := by
          have hun : inc M1 w0 ⊆ inc (L3 S') w0 ∪ inc (inc (E2 S') h1) w0 := by
            intro b hb; simp only [M1, inc, mem_union, mem_filter] at hb ⊢; tauto
          exact (card_le_card hun).trans ((card_union_le _ _).trans (by rw [← deg]; omega))
        have hBsub : B ⊆ (inc M1 w0).image c1 := by
          intro γ hγ
          obtain ⟨b, hb, hcb⟩ := hB_hit γ hγ w0 hw0
          exact mem_image.mpr ⟨b, hb, hcb⟩
        have hBle6 : B.card ≤ 6 := (card_le_card hBsub).trans (card_image_le.trans hM1_w0)
        omega
      · set B_edge : Finset (Fin 13) :=
          B.filter (fun γ => ∃ w ∈ A, ({h1, w} : Block) ∈ E2 S' ∧ c1 ({h1, w} : Block) = γ)
        set B_pure : Finset (Fin 13) := B \ B_edge
        have hB_split : B.card = B_pure.card + B_edge.card := by
          have hun : B_pure ∪ B_edge = B := sdiff_union_of_subset (filter_subset _ _)
          rw [← hun, card_union_of_disjoint disjoint_sdiff_self_left]
        have hBe_le : B_edge.card ≤ A.card := by
          have hsub : B_edge ⊆ A.image (fun w => c1 ({h1, w} : Block)) := by
            intro γ hγ
            obtain ⟨w, hwA, _, hcw⟩ := (mem_filter.mp hγ).2
            exact mem_image.mpr ⟨w, hwA, hcw⟩
          exact (card_le_card hsub).trans card_image_le
        have hcov_pure : ∀ γ ∈ B_pure, A ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
          intro γ hγ x hx
          have hγB : γ ∈ B := (mem_sdiff.mp hγ).1
          have hnot_e : γ ∉ B_edge := (mem_sdiff.mp hγ).2
          obtain ⟨b, hb_inc, hcb⟩ := hB_hit γ hγB x hx
          have hb' := mem_filter.mp hb_inc
          rcases mem_union.mp hb'.1 with hb3 | hbE
          · exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb3, (hc1_eq b hb3).symm.trans hcb⟩, hb'.2⟩
          · exfalso
            have hxne : x ≠ h1 := (mem_filter.mp (hA_sub hx)).2.2.1
            have hbE' := mem_filter.mp hbE
            have hcard : b.card = 2 := (mem_filter.mp hbE'.1).2
            have hbeq : ({h1, x} : Block) = b :=
              eq_of_subset_of_card_le (fun z hz => by
                rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                · exact hbE'.2
                · exact hb'.2) (by rw [hcard, card_pair hxne.symm])
            exact hnot_e (mem_filter.mpr ⟨hγB, x, hx, hbeq.symm ▸ hbE'.1, hbeq.symm ▸ hcb⟩)
        have hcov_edge : ∀ γ ∈ B_edge,
            ∃ w ∈ A, A.erase w ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
          intro γ hγ
          have hγB : γ ∈ B := (mem_filter.mp hγ).1
          obtain ⟨w, hwA, hwE, hcw⟩ := (mem_filter.mp hγ).2
          refine ⟨w, hwA, fun x hx => ?_⟩
          have hx' := mem_erase.mp hx
          obtain ⟨b, hb_inc, hcb⟩ := hB_hit γ hγB x hx'.2
          have hb' := mem_filter.mp hb_inc
          rcases mem_union.mp hb'.1 with hb3 | hbE
          · exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb3, (hc1_eq b hb3).symm.trans hcb⟩, hb'.2⟩
          · exfalso
            have hxne : x ≠ h1 := (mem_filter.mp (hA_sub hx'.2)).2.2.1
            have hbE' := mem_filter.mp hbE
            have hcard : b.card = 2 := (mem_filter.mp hbE'.1).2
            have hbeq : ({h1, x} : Block) = b :=
              eq_of_subset_of_card_le (fun z hz => by
                rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                · exact hbE'.2
                · exact hb'.2) (by rw [hcard, card_pair hxne.symm])
            have hne_blk : ({h1, w} : Block) ≠ ({h1, x} : Block) := by
              intro heq
              have hm : x ∈ ({h1, w} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h | h
              · exact hxne h
              · exact hx'.1 h
            have hmem1 : ({h1, w} : Block) ∈ M1 :=
              mem_union_right _ (mem_filter.mpr ⟨hwE, mem_insert_self h1 {w}⟩)
            have hmem2 : ({h1, x} : Block) ∈ M1 :=
              mem_union_right _ (hbeq.symm ▸ hbE)
            exact hc1 _ hmem1 _ hmem2 hne_blk ⟨h1, mem_inter.mpr ⟨mem_insert_self h1 _, mem_insert_self h1 _⟩⟩
              (hcw.trans (hbeq.symm ▸ hcb).symm)
        set t := A.card
        have ht4 : 4 ≤ t := by omega
        have ht10 : t ≤ 10 := by omega
        have hsum_pure : B_pure.card * ((t / 2) * (t / 2 - 1) + ((t + 1) / 2) * ((t + 1) / 2 - 1)) ≤
            ∑ γ ∈ B_pure, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
              (b ∩ A).card * ((b ∩ A).card - 1) := by
          calc B_pure.card * ((t / 2) * (t / 2 - 1) + ((t + 1) / 2) * ((t + 1) / 2 - 1))
              = ∑ _γ ∈ B_pure, ((t / 2) * (t / 2 - 1) + ((t + 1) / 2) * ((t + 1) / 2 - 1)) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ ∑ γ ∈ B_pure, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                (b ∩ A).card * ((b ∩ A).card - 1) :=
                sum_le_sum fun γ hγ => ordered_pairs_of_le_two_blocks (hc3_le2 γ) (hcov_pure γ hγ)
        have hsum_edge : B_edge.card * (((t - 1) / 2) * ((t - 1) / 2 - 1) +
              (t / 2) * (t / 2 - 1)) ≤
            ∑ γ ∈ B_edge, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
              (b ∩ A).card * ((b ∩ A).card - 1) := by
          calc B_edge.card * (((t - 1) / 2) * ((t - 1) / 2 - 1) + (t / 2) * (t / 2 - 1))
              = ∑ _γ ∈ B_edge, (((t - 1) / 2) * ((t - 1) / 2 - 1) + (t / 2) * (t / 2 - 1)) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ ∑ γ ∈ B_edge, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                (b ∩ A).card * ((b ∩ A).card - 1) := by
                refine sum_le_sum fun γ hγ => ?_
                obtain ⟨w, hwA, hcovw⟩ := hcov_edge γ hγ
                have hcard_er : (A.erase w).card = t - 1 := card_erase_of_mem hwA
                have h1 := ordered_pairs_of_le_two_blocks (hc3_le2 γ) hcovw
                rw [hcard_er, show t - 1 + 1 = t by omega] at h1
                refine h1.trans (sum_le_sum fun b _ => ?_)
                have hsub : b ∩ A.erase w ⊆ b ∩ A := fun x hx =>
                  mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_of_mem_erase (mem_inter.mp hx).2⟩
                have hle := card_le_card hsub
                exact Nat.mul_le_mul hle (by omega)
        have htot : ∑ γ ∈ B_pure, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
              (b ∩ A).card * ((b ∩ A).card - 1) +
            ∑ γ ∈ B_edge, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
              (b ∩ A).card * ((b ∩ A).card - 1) ≤ t * (t - 1) := by
          have hun : B_pure ∪ B_edge = B := sdiff_union_of_subset (filter_subset _ _)
          rw [← sum_union disjoint_sdiff_self_left, hun]
          exact sum_disj_color_classes_pairs hinterS' B A
        have hcomb : B_pure.card * ((t / 2) * (t / 2 - 1) + ((t + 1) / 2) * ((t + 1) / 2 - 1)) +
            B_edge.card * (((t - 1) / 2) * ((t - 1) / 2 - 1) + (t / 2) * (t / 2 - 1)) ≤
            t * (t - 1) := by omega
        interval_cases t <;> omega
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c2 : Block → Fin 13 := fun b =>
    if hb : b ∈ M1 then c1 b
    else if hbw : ∃ w : {w : Fin 13 // w ∈ N2}, ({h2, w.1} : Block) = b then f hbw.choose
    else ⟨0, by omega⟩
  have hc2_M1 : ∀ b ∈ M1, c2 b = c1 b := fun b hb => by dsimp only [c2]; rw [dif_pos hb]
  have hc2_edge : ∀ w : {w : Fin 13 // w ∈ N2}, c2 ({h2, w.1} : Block) = f w := by
    intro w
    have hw' := (mem_filter.mp w.2).2
    have hnotM1 : ({h2, w.1} : Block) ∉ M1 := by
      intro hm
      rcases mem_union.mp hm with h3 | hE1
      · have hcard := (mem_filter.mp h3).2
        rw [card_pair hw'.1.symm] at hcard; omega
      · have hh1in : h1 ∈ ({h2, w.1} : Block) := (mem_filter.mp hE1).2
        rw [mem_insert, mem_singleton] at hh1in
        rcases hh1in with h | h
        · exact h12 h
        · exact hw'.2.1 h.symm
    have hex : ∃ w' : {w : Fin 13 // w ∈ N2}, ({h2, w'.1} : Block) = ({h2, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c2]; rw [dif_neg hnotM1, dif_pos hex]
    congr 1; apply Subtype.ext
    set wc := hex.choose
    have hspec : ({h2, wc.1} : Block) = ({h2, w.1} : Block) := hex.choose_spec
    have hne2 : wc.1 ≠ h2 := (mem_filter.mp wc.2).2.1
    have hmem : wc.1 ∈ ({h2, w.1} : Block) := by
      rw [← hspec]; exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact (hne2 h).elim
    · exact h
  have hS'_split : ∀ b ∈ S', b ∈ M1 ∨ ∃ w : {w : Fin 13 // w ∈ N2}, ({h2, w.1} : Block) = b := by
    intro b hb
    rw [hcov_S'] at hb
    rcases mem_union.mp hb with hbM1 | hbE2
    · exact Or.inl hbM1
    · by_cases hh1b : h1 ∈ b
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hbE2).1, hh1b⟩))
      · right
        have hb' := mem_filter.mp hbE2
        have hcard : b.card = 2 := (mem_filter.mp hb'.1).2
        have hpos : 0 < (b.erase h2).card := by rw [card_erase_of_mem hb'.2, hcard]; omega
        obtain ⟨w, hw⟩ := card_pos.mp hpos
        have hw' := mem_erase.mp hw
        have hwne1 : w ≠ h1 := fun h => hh1b (h ▸ hw'.2)
        have heq : ({h2, w} : Block) = b :=
          eq_of_subset_of_card_le (fun x hx => by
            rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
            · exact hb'.2
            · exact hw'.2) (by rw [hcard, card_pair hw'.1.symm])
        exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, hwne1, heq.symm ▸ hb'.1⟩⟩, heq⟩
  refine ⟨c2, ?_⟩
  intro a ha b hb hne hint
  rcases hS'_split a ha with ha1 | ⟨wa, rfl⟩ <;> rcases hS'_split b hb with hb1 | ⟨wb, rfl⟩
  · rw [hc2_M1 a ha1, hc2_M1 b hb1]; exact hc1 a ha1 b hb1 hne hint
  · rw [hc2_M1 a ha1, hc2_edge wb]
    have hfw := mem_filter.mp (hf_mem wb)
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.2 with rfl | rfl
    · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨ha1, hx.1⟩)
    · exact hfw.2 a (mem_filter.mpr ⟨ha1, hx.1⟩)
  · rw [hc2_edge wa, hc2_M1 b hb1]
    have hfw := mem_filter.mp (hf_mem wa)
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.1 with rfl | rfl
    · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hb1, hx.2⟩)).symm
    · exact (hfw.2 b (mem_filter.mpr ⟨hb1, hx.2⟩)).symm
  · rw [hc2_edge wa, hc2_edge wb]
    intro heq
    have hw_eq : wa = wb := hf_inj heq
    exact hne (by rw [hw_eq])

lemma color_two_stars_of_s3_le13 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L)
    {h1 h2 : Fin 13} (h12 : h1 ≠ h2) (hh1 : 11 ≤ deg S' h1) (hh2 : 11 ≤ deg S' h2)
    (hs3_13 : (L3 S').card ≤ 13)
    (hcov_S' : S' = (L3 S' ∪ inc (E2 S') h1) ∪ inc (E2 S') h2) :
    Colorable S' 13 := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  -- Step 0: Singleton 13-coloring of L3 S'
  have hcard_le : (L3 S').card ≤ (univ : Finset (Fin 13)).card := by
    rw [card_univ, Fintype.card_fin]; exact hs3_13
  obtain ⟨e_emb⟩ := Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_coe] using hcard_le : Fintype.card (L3 S') ≤ Fintype.card (Fin 13))
  let c3 : Block → Fin 13 := fun b => if hb : b ∈ L3 S' then e_emb ⟨b, hb⟩ else ⟨0, by omega⟩
  have hc3_inj : Set.InjOn c3 (L3 S' : Set Block) := by
    intro a ha b hb heq
    have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb
    dsimp only [c3] at heq; rw [dif_pos ha', dif_pos hb'] at heq
    exact congrArg Subtype.val (e_emb.injective heq)
  have hc3_prop : IsProper (L3 S') 13 c3 := fun a ha b hb hne _ heq => hne (hc3_inj ha hb heq)
  have hc3_le1 : ∀ γ : Fin 13, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 1 := by
    intro γ; refine card_le_one.mpr fun a ha b hb => ?_
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    exact hc3_inj ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)
  -- Step 1: Extend to Star 1 at h1 via Hall (singleton classes => |B| <= 1 for t >= 2!)
  have hm1_le1 : deg (L3 S') h1 ≤ 1 := by
    have := deg_add_deg_L3_le_twelve h2S' hinterS' h1; omega
  have hg1_add : deg (E2 S') h1 + deg (L3 S') h1 ≤ 12 := by
    have h1' := deg_eq_E2_add_L3 h2S' h1
    have h2' := deg_E2_add_two_L3_le_12 h2S' hinterS' h1
    omega
  set N1 : Block := univ.filter (fun w => w ≠ h1 ∧ ({h1, w} : Block) ∈ E2 S')
  have hN1_card : N1.card = deg (E2 S') h1 := g2_nbr_card_eq_deg h1
  set C1 : Finset (Fin 13) := univ.filter (fun γ => ∀ b ∈ inc (L3 S') h1, c3 b ≠ γ)
  have hC1_card : C1.card = 13 - deg (L3 S') h1 := by
    have hused : univ \ C1 = (inc (L3 S') h1).image c3 := by
      ext γ; simp only [C1, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]; push Not; rfl
    have hinj : Set.InjOn c3 (inc (L3 S') h1 : Set Block) := fun x hx y hy heq =>
      hc3_inj (mem_filter.mp (mem_coe.mp hx)).1 (mem_filter.mp (mem_coe.mp hy)).1 heq
    have hsdiff : (univ \ C1).card = 13 - C1.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C1).card = deg (L3 S') h1 := by rw [hused, card_image_of_injOn hinj]; rfl
    have hC13 : C1.card ≤ 13 := (card_le_univ C1).trans_eq (Fintype.card_fin 13)
    omega
  let avail1 : {w : Fin 13 // w ∈ N1} → Finset (Fin 13) := fun w =>
    C1.filter (fun γ => ∀ b ∈ inc (L3 S') w.1, c3 b ≠ γ)
  have hhall1 : ∀ s : Finset {w : Fin 13 // w ∈ N1}, s.card ≤ (s.biUnion avail1).card := by
    intro s; by_cases hs0 : s = ∅; · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N1 := fun x hx => by obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le : A.card ≤ deg (E2 S') h1 := hN1_card ▸ card_le_card hA_sub
    set B : Finset (Fin 13) := C1 \ s.biUnion avail1
    have hsubC1 : s.biUnion avail1 ⊆ C1 := fun γ hγ => by
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C1.card - (s.biUnion avail1).card := card_sdiff_of_subset hsubC1
    have hB_le : B.card ≤ C1.card := card_le_card sdiff_subset
    have hB_hit : ∀ γ ∈ B, ∀ x ∈ A, ∃ b ∈ inc (L3 S') x, c3 b = γ := by
      intro γ hγ x hx; obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC1 : γ ∈ C1 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail1 w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail1, mem_filter, hγC1, true_and] at hnot; push Not at hnot; exact hnot
    have hgoal : B.card + A.card ≤ C1.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      by_cases hA1 : A.card = 1
      · obtain ⟨w0, hw0⟩ := card_pos.mp hApos
        have hdeg5 : deg (L3 S') w0 ≤ 5 :=
          deg_L3_le_five_of_mem_E2 h2S' hinterS' (mem_filter.mp (hA_sub hw0)).2.2
            (mem_insert_of_mem (mem_singleton_self w0))
        have hBsub : B ⊆ (inc (L3 S') w0).image c3 := fun γ hγ => by
          obtain ⟨b, hb, hcb⟩ := hB_hit γ hγ w0 hw0; exact mem_image.mpr ⟨b, hb, hcb⟩
        have hBle5 : B.card ≤ 5 := (card_le_card hBsub).trans (card_image_le.trans hdeg5)
        omega
      · have hA2 : 2 ≤ A.card := by omega
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < A.card)
        have hBle1 : B.card ≤ 1 := by
          refine card_le_one.mpr fun g1 hg1 g2 hg2 => ?_
          obtain ⟨b1, hb1, hc1'⟩ := hB_hit g1 hg1 x1 hx1
          obtain ⟨b1', hb1', hc1''⟩ := hB_hit g1 hg1 x2 hx2
          have hb1_eq : b1 = b1' :=
            hc3_inj (mem_filter.mp hb1).1 (mem_filter.mp hb1').1 (hc1'.trans hc1''.symm)
          obtain ⟨b2, hb2, hc2'⟩ := hB_hit g2 hg2 x1 hx1
          obtain ⟨b2', hb2', hc2''⟩ := hB_hit g2 hg2 x2 hx2
          have hb2_eq : b2 = b2' :=
            hc3_inj (mem_filter.mp hb2).1 (mem_filter.mp hb2').1 (hc2'.trans hc2''.symm)
          have hb_eq : b1 = b2 := pair_eq_block_of_card_le_one hinterS' hx12
            (mem_filter.mp (mem_filter.mp hb1).1).1 (mem_filter.mp (mem_filter.mp hb2).1).1
            (mem_filter.mp hb1).2 (hb1_eq ▸ (mem_filter.mp hb1').2)
            (mem_filter.mp hb2).2 (hb2_eq ▸ (mem_filter.mp hb2').2)
          exact hc1'.symm.trans ((congrArg c3 hb_eq).trans hc2')
        omega
    omega
  obtain ⟨f1, hf1_inj, hf1_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail1).mp hhall1
  set M1 : Space := L3 S' ∪ inc (E2 S') h1
  let c1 : Block → Fin 13 := fun b =>
    if hb : b ∈ L3 S' then c3 b
    else if hbw : ∃ w : {w : Fin 13 // w ∈ N1}, ({h1, w.1} : Block) = b then f1 hbw.choose
    else ⟨0, by omega⟩
  have hc1_L3 : ∀ b ∈ L3 S', c1 b = c3 b := fun b hb => by dsimp only [c1]; rw [dif_pos hb]
  have hc1_edge : ∀ w : {w : Fin 13 // w ∈ N1}, c1 ({h1, w.1} : Block) = f1 w := by
    intro w
    have hnot3 : ({h1, w.1} : Block) ∉ L3 S' := fun h3 => by
      have hcard := (mem_filter.mp h3).2
      rw [card_pair (mem_filter.mp w.2).2.1.symm] at hcard; omega
    have hex : ∃ w' : {w : Fin 13 // w ∈ N1}, ({h1, w'.1} : Block) = ({h1, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c1]; rw [dif_neg hnot3, dif_pos hex]
    congr 1; apply Subtype.ext
    set wc := hex.choose
    have hspec : ({h1, wc.1} : Block) = ({h1, w.1} : Block) := hex.choose_spec
    have hne1 : wc.1 ≠ h1 := (mem_filter.mp wc.2).2.1
    have hmem : wc.1 ∈ ({h1, w.1} : Block) := by
      rw [← hspec]; exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact (hne1 h).elim
    · exact h
  have hincE2_h1 : ∀ e ∈ inc (E2 S') h1, ∃ w : {w : Fin 13 // w ∈ N1}, ({h1, w.1} : Block) = e := by
    intro e he
    have he' := mem_filter.mp he; have hcard : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase h1).card := by rw [card_erase_of_mem he'.2, hcard]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos; have hw' := mem_erase.mp hw
    have heq : ({h1, w} : Block) = e :=
      eq_of_subset_of_card_le (fun x hx => by
        rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
        · exact he'.2
        · exact hw'.2) (by rw [hcard, card_pair hw'.1.symm])
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, heq.symm ▸ he'.1⟩⟩, heq⟩
  have hc1_prop : IsProper M1 13 c1 := by
    intro a ha b hb hne hint
    rcases mem_union.mp ha with ha3 | ha2 <;> rcases mem_union.mp hb with hb3 | hb2
    · rw [hc1_L3 a ha3, hc1_L3 b hb3]; exact hc3_prop a ha3 b hb3 hne hint
    · obtain ⟨w, rfl⟩ := hincE2_h1 b hb2
      rw [hc1_L3 a ha3, hc1_edge w]
      have hfw := mem_filter.mp (hf1_mem w); obtain ⟨x, hx⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hx
      rcases hx.2 with rfl | rfl
      · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨ha3, hx.1⟩)
      · exact hfw.2 a (mem_filter.mpr ⟨ha3, hx.1⟩)
    · obtain ⟨w, rfl⟩ := hincE2_h1 a ha2
      rw [hc1_edge w, hc1_L3 b hb3]
      have hfw := mem_filter.mp (hf1_mem w); obtain ⟨x, hx⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hx
      rcases hx.1 with rfl | rfl
      · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hb3, hx.2⟩)).symm
      · exact (hfw.2 b (mem_filter.mpr ⟨hb3, hx.2⟩)).symm
    · obtain ⟨w1, rfl⟩ := hincE2_h1 a ha2; obtain ⟨w2, rfl⟩ := hincE2_h1 b hb2
      rw [hc1_edge w1, hc1_edge w2]
      intro heq; exact hne (by rw [hf1_inj heq])
  -- Step 2: Extend to Star 2 at h2 via Hall (singleton L3 classes => |B|*(t-2) <= t!)
  have hm2_le1 : deg (L3 S') h2 ≤ 1 := by
    have := deg_add_deg_L3_le_twelve h2S' hinterS' h2; omega
  have hdeg2_le12 : deg (E2 S') h2 + deg (L3 S') h2 ≤ 12 := by
    have h1' := deg_eq_E2_add_L3 h2S' h2
    have h2' := deg_E2_add_two_L3_le_12 h2S' hinterS' h2
    omega
  set e12 : ℕ := if ({h1, h2} : Block) ∈ E2 S' then 1 else 0
  have he12_card : (inc (inc (E2 S') h1) h2).card = e12 := by
    dsimp only [e12]; split_ifs with h
    · have heq : inc (inc (E2 S') h1) h2 = {({h1, h2} : Block)} := by
        ext e; simp only [inc, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
          have hcard : e.card = 2 := (mem_filter.mp heE2).2
          exact (eq_of_subset_of_card_le (fun x hx => by
            rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hcard, card_pair h12])).symm
        · rintro rfl; exact ⟨⟨h, mem_insert_self h1 {h2}⟩, mem_insert_of_mem (mem_singleton_self h2)⟩
      rw [heq, card_singleton]
    · apply card_eq_zero.mpr; ext e; simp only [inc, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
      have hcard : e.card = 2 := (mem_filter.mp heE2).2
      have heq : ({h1, h2} : Block) = e :=
        eq_of_subset_of_card_le (fun x hx => by
          rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [hcard, card_pair h12])
      exact h (heq.symm ▸ heE2)
  have hM1_h2 : deg M1 h2 = deg (L3 S') h2 + e12 := by
    have hdisj : Disjoint (inc (L3 S') h2) (inc (inc (E2 S') h1) h2) := by
      rw [disjoint_left]; intro b hb1 hb2
      have h3 := (mem_filter.mp (mem_filter.mp hb1).1).2
      have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb2).1).1).2
      omega
    have hun : inc (L3 S') h2 ∪ inc (inc (E2 S') h1) h2 = inc M1 h2 := by
      ext b; simp only [M1, inc, mem_union, mem_filter]; tauto
    rw [deg, ← hun, card_union_of_disjoint hdisj, ← deg, he12_card]
  set N2 : Block := univ.filter (fun w => w ≠ h2 ∧ w ≠ h1 ∧ ({h2, w} : Block) ∈ E2 S')
  have hN2_card : N2.card + e12 = deg (E2 S') h2 := by
    have hNall := g2_nbr_card_eq_deg (S' := S') h2
    set Nall := univ.filter (fun w => w ≠ h2 ∧ ({h2, w} : Block) ∈ E2 S')
    have hsub : N2 = Nall.erase h1 := by
      ext w; simp only [N2, Nall, mem_filter, mem_erase, mem_univ, true_and]; tauto
    dsimp only [e12]; split_ifs with h
    · have hh1_in : h1 ∈ Nall := mem_filter.mpr ⟨mem_univ h1, h12, pair_comm h1 h2 ▸ h⟩
      rw [hsub, card_erase_of_mem hh1_in, hNall]
      have hpos : 1 ≤ deg (E2 S') h2 := hNall ▸ card_pos.mpr ⟨h1, hh1_in⟩
      omega
    · have hh1_not : h1 ∉ Nall := fun hm => h (pair_comm h2 h1 ▸ (mem_filter.mp hm).2.2)
      rw [hsub, erase_eq_of_notMem hh1_not, hNall, add_zero]
  set C2 : Finset (Fin 13) := univ.filter (fun γ => ∀ b ∈ inc M1 h2, c1 b ≠ γ)
  have hC2_card : C2.card = 13 - deg (L3 S') h2 - e12 := by
    have hused : univ \ C2 = (inc M1 h2).image c1 := by
      ext γ; simp only [C2, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]; push Not; rfl
    have hinj : Set.InjOn c1 (inc M1 h2 : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc1_prop x hx'.1 y hy'.1 hne ⟨h2, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hsdiff : (univ \ C2).card = 13 - C2.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C2).card = deg M1 h2 := by rw [hused, card_image_of_injOn hinj]; rfl
    have hC13 : C2.card ≤ 13 := (card_le_univ C2).trans_eq (Fintype.card_fin 13)
    omega
  have he12_le1 : e12 ≤ 1 := by dsimp only [e12]; split_ifs <;> omega
  have hC2_ge11 : 11 ≤ C2.card := by omega
  have hN2_lt : N2.card + 1 ≤ C2.card := by omega
  let avail2 : {w : Fin 13 // w ∈ N2} → Finset (Fin 13) := fun w =>
    C2.filter (fun γ => ∀ b ∈ inc M1 w.1, c1 b ≠ γ)
  have hhall2 : ∀ s : Finset {w : Fin 13 // w ∈ N2}, s.card ≤ (s.biUnion avail2).card := by
    intro s; by_cases hs0 : s = ∅; · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N2 := fun x hx => by obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le_N2 : A.card ≤ N2.card := card_le_card hA_sub
    set B : Finset (Fin 13) := C2 \ s.biUnion avail2
    have hsubC2 : s.biUnion avail2 ⊆ C2 := fun γ hγ => by
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C2.card - (s.biUnion avail2).card := card_sdiff_of_subset hsubC2
    have hB_le_C2 : B.card ≤ C2.card := card_le_card sdiff_subset
    have hB_hit : ∀ γ ∈ B, ∀ x ∈ A, ∃ b ∈ inc M1 x, c1 b = γ := by
      intro γ hγ x hx; obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC2 : γ ∈ C2 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail2 w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail2, mem_filter, hγC2, true_and] at hnot; push Not at hnot; exact hnot
    have hgoal : B.card + A.card ≤ C2.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      by_cases hA2 : A.card ≤ 2
      · obtain ⟨w0, hw0⟩ := card_pos.mp hApos
        have hw0N2 := (mem_filter.mp (hA_sub hw0)).2
        have hdeg5 : deg (L3 S') w0 ≤ 5 :=
          deg_L3_le_five_of_mem_E2 h2S' hinterS' hw0N2.2.2 (mem_insert_of_mem (mem_singleton_self w0))
        have hinc1 : (inc (inc (E2 S') h1) w0).card ≤ 1 := inc_star1_card_le_one hw0N2.2.1
        have hM1_w0 : deg M1 w0 ≤ 6 := by
          have hun : inc M1 w0 ⊆ inc (L3 S') w0 ∪ inc (inc (E2 S') h1) w0 := by
            intro b hb; simp only [M1, inc, mem_union, mem_filter] at hb ⊢; tauto
          exact (card_le_card hun).trans ((card_union_le _ _).trans (by rw [← deg]; omega))
        have hBsub : B ⊆ (inc M1 w0).image c1 := fun γ hγ => by
          obtain ⟨b, hb, hcb⟩ := hB_hit γ hγ w0 hw0; exact mem_image.mpr ⟨b, hb, hcb⟩
        have hBle6 : B.card ≤ 6 := (card_le_card hBsub).trans (card_image_le.trans hM1_w0)
        omega
      · set t := A.card
        have ht3 : 3 ≤ t := by omega
        have hper_γ : ∀ γ ∈ B, (t - 1) * (t - 2) ≤
            ∑ b ∈ (L3 S').filter (fun b => c3 b = γ), (b ∩ A).card * ((b ∩ A).card - 1) := by
          intro γ hγ
          have hcov_er : ∃ w ∈ A, A.erase w ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
            by_cases hex : ∃ w ∈ A, ({h1, w} : Block) ∈ E2 S' ∧ c1 ({h1, w} : Block) = γ
            · obtain ⟨w, hwA, hwE, hcw⟩ := hex
              refine ⟨w, hwA, fun x hx => ?_⟩
              have hx' := mem_erase.mp hx
              obtain ⟨b, hb_inc, hcb⟩ := hB_hit γ hγ x hx'.2
              have hb' := mem_filter.mp hb_inc
              rcases mem_union.mp hb'.1 with hb3 | hbE
              · exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb3, (hc1_L3 b hb3).symm.trans hcb⟩, hb'.2⟩
              · exfalso
                have hxne : x ≠ h1 := (mem_filter.mp (hA_sub hx'.2)).2.2.1
                have hbE' := mem_filter.mp hbE; have hcard : b.card = 2 := (mem_filter.mp hbE'.1).2
                have hbeq : ({h1, x} : Block) = b :=
                  eq_of_subset_of_card_le (fun z hz => by
                    rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                    · exact hbE'.2
                    · exact hb'.2) (by rw [hcard, card_pair hxne.symm])
                have hne_blk : ({h1, w} : Block) ≠ ({h1, x} : Block) := by
                  intro heq
                  have hm : x ∈ ({h1, w} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
                  rw [mem_insert, mem_singleton] at hm
                  rcases hm with h | h
                  · exact hxne h
                  · exact hx'.1 h
                exact hc1_prop _ (mem_union_right _ (mem_filter.mpr ⟨hwE, mem_insert_self h1 {w}⟩))
                  _ (mem_union_right _ (hbeq.symm ▸ hbE)) hne_blk
                  ⟨h1, mem_inter.mpr ⟨mem_insert_self h1 _, mem_insert_self h1 _⟩⟩
                  (hcw.trans (hbeq.symm ▸ hcb).symm)
            · obtain ⟨w, hwA⟩ := card_pos.mp hApos
              refine ⟨w, hwA, fun x hx => ?_⟩
              have hxA := mem_of_mem_erase hx
              obtain ⟨b, hb_inc, hcb⟩ := hB_hit γ hγ x hxA
              have hb' := mem_filter.mp hb_inc
              rcases mem_union.mp hb'.1 with hb3 | hbE
              · exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb3, (hc1_L3 b hb3).symm.trans hcb⟩, hb'.2⟩
              · exfalso
                have hxne : x ≠ h1 := (mem_filter.mp (hA_sub hxA)).2.2.1
                have hbE' := mem_filter.mp hbE; have hcard : b.card = 2 := (mem_filter.mp hbE'.1).2
                have hbeq : ({h1, x} : Block) = b :=
                  eq_of_subset_of_card_le (fun z hz => by
                    rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                    · exact hbE'.2
                    · exact hb'.2) (by rw [hcard, card_pair hxne.symm])
                exact hex ⟨x, hxA, hbeq.symm ▸ hbE'.1, hbeq.symm ▸ hcb⟩
          obtain ⟨w, hwA, hcovw⟩ := hcov_er
          set K := (L3 S').filter (fun b => c3 b = γ)
          have hK1 : K.card ≤ 1 := hc3_le1 γ
          have hKne : K.Nonempty := by
            have hpos : 0 < (A.erase w).card := by rw [card_erase_of_mem hwA]; omega
            obtain ⟨x, hx⟩ := card_pos.mp hpos
            obtain ⟨b, hbK, _⟩ := mem_biUnion.mp (hcovw hx)
            exact ⟨b, hbK⟩
          have hKeq1 : K.card = 1 := le_antisymm hK1 (card_pos.mpr hKne)
          obtain ⟨P, hPK⟩ := card_eq_one.mp hKeq1
          rw [hPK, sum_singleton]
          have hsub : A.erase w ⊆ P ∩ A := fun x hx => by
            have hmem := hcovw hx; rw [hPK] at hmem
            simp only [mem_biUnion, mem_singleton, id_eq] at hmem
            obtain ⟨_, rfl, hxP⟩ := hmem
            exact mem_inter.mpr ⟨hxP, mem_of_mem_erase hx⟩
          have hle : t - 1 ≤ (P ∩ A).card := by
            rw [← card_erase_of_mem hwA]; exact card_le_card hsub
          exact Nat.mul_le_mul hle (by omega)
        have htot : B.card * ((t - 1) * (t - 2)) ≤ t * (t - 1) := by
          calc B.card * ((t - 1) * (t - 2))
              = ∑ _γ ∈ B, ((t - 1) * (t - 2)) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ γ ∈ B, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                (b ∩ A).card * ((b ∩ A).card - 1) := sum_le_sum hper_γ
            _ ≤ t * (t - 1) := sum_disj_color_classes_pairs hinterS' B A
        have hcancel : B.card * (t - 2) ≤ t := by
          have hpos : 0 < t - 1 := by omega
          have hmul : (B.card * (t - 2)) * (t - 1) ≤ t * (t - 1) := by
            calc (B.card * (t - 2)) * (t - 1) = B.card * ((t - 1) * (t - 2)) := by ring
              _ ≤ t * (t - 1) := htot
          exact Nat.le_of_mul_le_mul_right hmul hpos
        by_cases ht4 : t ≤ 4
        · interval_cases t <;> omega
        · have hB1 : B.card ≤ 1 := by
            by_contra hlt1
            have h2B : 2 ≤ B.card := by omega
            have ht5 : 5 ≤ t := by omega
            have hmul : 2 * (t - 2) ≤ B.card * (t - 2) := Nat.mul_le_mul_right (t - 2) h2B
            omega
          omega
    omega
  obtain ⟨f2, hf2_inj, hf2_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail2).mp hhall2
  let c2 : Block → Fin 13 := fun b =>
    if hb : b ∈ M1 then c1 b
    else if hbw : ∃ w : {w : Fin 13 // w ∈ N2}, ({h2, w.1} : Block) = b then f2 hbw.choose
    else ⟨0, by omega⟩
  have hc2_M1 : ∀ b ∈ M1, c2 b = c1 b := fun b hb => by dsimp only [c2]; rw [dif_pos hb]
  have hc2_edge : ∀ w : {w : Fin 13 // w ∈ N2}, c2 ({h2, w.1} : Block) = f2 w := by
    intro w
    have hw' := (mem_filter.mp w.2).2
    have hnotM1 : ({h2, w.1} : Block) ∉ M1 := by
      intro hm
      rcases mem_union.mp hm with h3 | hE1
      · have hcard := (mem_filter.mp h3).2
        rw [card_pair hw'.1.symm] at hcard; omega
      · have hh1in : h1 ∈ ({h2, w.1} : Block) := (mem_filter.mp hE1).2
        rw [mem_insert, mem_singleton] at hh1in
        rcases hh1in with h | h
        · exact h12 h
        · exact hw'.2.1 h.symm
    have hex : ∃ w' : {w : Fin 13 // w ∈ N2}, ({h2, w'.1} : Block) = ({h2, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c2]; rw [dif_neg hnotM1, dif_pos hex]
    congr 1; apply Subtype.ext
    set wc := hex.choose
    have hspec : ({h2, wc.1} : Block) = ({h2, w.1} : Block) := hex.choose_spec
    have hne2 : wc.1 ≠ h2 := (mem_filter.mp wc.2).2.1
    have hmem : wc.1 ∈ ({h2, w.1} : Block) := by
      rw [← hspec]; exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact (hne2 h).elim
    · exact h
  have hS'_split : ∀ b ∈ S', b ∈ M1 ∨ ∃ w : {w : Fin 13 // w ∈ N2}, ({h2, w.1} : Block) = b := by
    intro b hb
    rw [hcov_S'] at hb
    rcases mem_union.mp hb with hbM1 | hbE2
    · exact Or.inl hbM1
    · by_cases hh1b : h1 ∈ b
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hbE2).1, hh1b⟩))
      · right
        have hb' := mem_filter.mp hbE2; have hcard : b.card = 2 := (mem_filter.mp hb'.1).2
        have hpos : 0 < (b.erase h2).card := by rw [card_erase_of_mem hb'.2, hcard]; omega
        obtain ⟨w, hw⟩ := card_pos.mp hpos; have hw' := mem_erase.mp hw
        have hwne1 : w ≠ h1 := fun h => hh1b (h ▸ hw'.2)
        have heq : ({h2, w} : Block) = b :=
          eq_of_subset_of_card_le (fun x hx => by
            rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
            · exact hb'.2
            · exact hw'.2) (by rw [hcard, card_pair hw'.1.symm])
        exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, hwne1, heq.symm ▸ hb'.1⟩⟩, heq⟩
  refine ⟨c2, ?_⟩
  intro a ha b hb hne hint
  rcases hS'_split a ha with ha1 | ⟨wa, rfl⟩ <;> rcases hS'_split b hb with hb1 | ⟨wb, rfl⟩
  · rw [hc2_M1 a ha1, hc2_M1 b hb1]; exact hc1_prop a ha1 b hb1 hne hint
  · rw [hc2_M1 a ha1, hc2_edge wb]
    have hfw := mem_filter.mp (hf2_mem wb); obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.2 with rfl | rfl
    · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨ha1, hx.1⟩)
    · exact hfw.2 a (mem_filter.mpr ⟨ha1, hx.1⟩)
  · rw [hc2_edge wa, hc2_M1 b hb1]
    have hfw := mem_filter.mp (hf2_mem wa); obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.1 with rfl | rfl
    · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hb1, hx.2⟩)).symm
    · exact (hfw.2 b (mem_filter.mpr ⟨hb1, hx.2⟩)).symm
  · rw [hc2_edge wa, hc2_edge wb]
    intro heq; exact hne (by rw [hf2_inj heq])

lemma h9_card_ge_three {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hcone : ∀ v₀ : Fin 13, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      31 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) :
    3 ≤ (H9 S').card := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hsum87 : ∑ b ∈ S', b.card ≤ 87 := by
    have h1 := sum_card_le_of_le6 hL hle6
    have h2 := sum_card_sub_add_two_sdiff hL hS'L
    omega
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H9 S', h ∈ e := by
    intro e he
    have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds hL hS'L hnot hmin hsum87 huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  by_contra hlt
  have hk2 : (H9 S').card ≤ 2 := by omega
  obtain ⟨c3, hc3, hc3_le2⟩ := pair_color_le2_S3 hL hS'L
  by_cases hk0 : (H9 S').card = 0
  · have hS'eq : S' = L3 S' := by
      ext b; simp only [L3, mem_filter]
      constructor
      · intro hb; refine ⟨hb, ?_⟩
        by_contra hlt3
        have hb2 : b.card = 2 := by have := h2S' b hb; omega
        obtain ⟨h, hh, _⟩ := hvc b (mem_filter.mpr ⟨hb, hb2⟩)
        have := card_pos.mpr ⟨h, hh⟩; omega
      · exact fun h => h.1
    exact hnot ⟨c3, hS'eq ▸ hc3⟩
  by_cases hk1 : (H9 S').card = 1
  · obtain ⟨h1, hh1eq⟩ := card_eq_one.mp hk1
    have hh1_in : h1 ∈ H9 S' := hh1eq.symm ▸ mem_singleton_self h1
    have hh1 : 9 ≤ deg S' h1 := (mem_filter.mp hh1_in).2
    have hS'eq : S' = L3 S' ∪ inc (E2 S') h1 := by
      ext b; simp only [mem_union, L3, inc, E2, mem_filter]
      constructor
      · intro hb
        by_cases h3 : 3 ≤ b.card
        · exact Or.inl ⟨hb, h3⟩
        · have hb2 : b.card = 2 := by have := h2S' b hb; omega
          obtain ⟨h, hh, hhb⟩ := hvc b (mem_filter.mpr ⟨hb, hb2⟩)
          rw [hh1eq, mem_singleton] at hh; subst hh
          exact Or.inr ⟨⟨hb, hb2⟩, hhb⟩
      · rintro (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
    obtain ⟨c1, hc1, _⟩ := extend_star_of_pair_coloring hL hle6 hS'L hcone hc3 hc3_le2 hh1
    exact hnot ⟨c1, hS'eq ▸ hc1⟩
  · have hk2eq : (H9 S').card = 2 := by omega
    obtain ⟨h1, h2, h12, hh12eq⟩ := card_eq_two.mp hk2eq
    have hge10 := h9_ge10_of_card_le_three hL hS'L hnot hmin hsum87 (by omega)
    have hd1 : 10 ≤ deg S' h1 := hge10 h1 (hh12eq ▸ mem_insert_self h1 {h2})
    have hd2 : 10 ≤ deg S' h2 := hge10 h2 (hh12eq ▸ mem_insert_of_mem (mem_singleton_self h2))
    have hcov_of : ∀ a b : Fin 13, ({a, b} : Block) = H9 S' →
        S' = (L3 S' ∪ inc (E2 S') a) ∪ inc (E2 S') b := by
      intro a b hab
      ext e; simp only [mem_union, L3, inc, E2, mem_filter]
      constructor
      · intro he
        by_cases h3 : 3 ≤ e.card
        · exact Or.inl (Or.inl ⟨he, h3⟩)
        · have he2 : e.card = 2 := by have := h2S' e he; omega
          obtain ⟨h, hh, hhe⟩ := hvc e (mem_filter.mpr ⟨he, he2⟩)
          rw [← hab, mem_insert, mem_singleton] at hh
          rcases hh with rfl | rfl
          · exact Or.inl (Or.inr ⟨⟨he, he2⟩, hhe⟩)
          · exact Or.inr ⟨⟨he, he2⟩, hhe⟩
      · rintro ((⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) <;> exact h
    by_cases hd2_10 : deg S' h2 = 10
    · obtain ⟨c1, hc1, hc1_eq⟩ := extend_star_of_pair_coloring hL hle6 hS'L hcone hc3 hc3_le2 (by omega : 9 ≤ deg S' h1)
      exact hnot (extend_second_star_deg10 hL hS'L hc3_le2 h12 hd2_10 hc1 hc1_eq (hcov_of h1 h2 hh12eq.symm))
    by_cases hd1_10 : deg S' h1 = 10
    · obtain ⟨c1, hc1, hc1_eq⟩ := extend_star_of_pair_coloring hL hle6 hS'L hcone hc3 hc3_le2 (by omega : 9 ≤ deg S' h2)
      exact hnot (extend_second_star_deg10 hL hS'L hc3_le2 h12.symm hd1_10 hc1 hc1_eq
        (hcov_of h2 h1 (by rw [pair_comm, hh12eq])))
    · have hd1_11 : 11 ≤ deg S' h1 := by omega
      have hd2_11 : 11 ≤ deg S' h2 := by omega
      have hg1 : 10 ≤ deg (E2 S') h1 := by
        have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h1; omega
      have hg2 : 10 ≤ deg (E2 S') h2 := by
        have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h2; omega
      have hE2_19 : 19 ≤ (E2 S').card := by
        have hsub : inc (E2 S') h1 ∪ inc (E2 S') h2 ⊆ E2 S' :=
          union_subset (filter_subset _ _) (filter_subset _ _)
        have hinter1 : (inc (E2 S') h1 ∩ inc (E2 S') h2).card ≤ 1 := by
          have heq : inc (E2 S') h1 ∩ inc (E2 S') h2 = inc (inc (E2 S') h1) h2 := by
            ext e; simp only [inc, mem_inter, mem_filter]; tauto
          rw [heq]; exact inc_star1_card_le_one h12.symm
        have huc := card_union_add_card_inter (inc (E2 S') h1) (inc (E2 S') h2)
        have hle := card_le_card hsub
        rw [← deg, ← deg] at huc
        omega
      have hs3_13 : (L3 S').card ≤ 13 := by
        have hE2L : (E2 S').card ≤ (E2 L).card :=
          card_le_card fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
        have hL3L : (L3 S').card ≤ (L3 L).card :=
          card_le_card fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
        have hsp := space_card_eq_E2_add_L3 hL.hcard
        omega
      exact hnot (color_two_stars_of_s3_le13 hL hS'L h12 hd1_11 hd2_11 hs3_13 (hcov_of h1 h2 hh12eq.symm))

/- ## Section 4: Elimination of `|H_9| ≥ 3` -/

lemma g2_card_lower_bounds {S' : Space}
    (hinter : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1)
    (hvc : ∀ e ∈ E2 S', ∃ h ∈ H9 S', h ∈ e) :
    ∑ h ∈ H9 S', deg (E2 S') h ≤ 2 * (E2 S').card ∧
    2 * (∑ h ∈ H9 S', deg (E2 S') h) ≤
      2 * (E2 S').card + (H9 S').card * ((H9 S').card - 1) := by
  set Ein := (E2 S').filter (fun e => e ⊆ H9 S')
  set Eout := E2 S' \ Ein
  have hsum_dc : ∑ h ∈ H9 S', deg (E2 S') h = ∑ e ∈ E2 S', (e ∩ H9 S').card := by
    calc ∑ h ∈ H9 S', deg (E2 S') h
        = ∑ h ∈ H9 S', ∑ e ∈ E2 S', (if h ∈ e then 1 else 0) := by
          refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
      _ = ∑ e ∈ E2 S', ∑ h ∈ H9 S', (if h ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ E2 S', (e ∩ H9 S').card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]; congr 1; ext x; simp [and_comm]
  have hun : Ein ∪ Eout = E2 S' := union_sdiff_of_subset (filter_subset _ _)
  have hdisj : Disjoint Ein Eout := disjoint_sdiff
  have hcard_split : Ein.card + Eout.card = (E2 S').card := by
    rw [← card_union_of_disjoint hdisj, hun]
  have hEin_eq : ∑ e ∈ Ein, (e ∩ H9 S').card = 2 * Ein.card := by
    have hpt : ∀ e ∈ Ein, (e ∩ H9 S').card = 2 := by
      intro e he
      have he' := mem_filter.mp he
      rw [inter_eq_left.mpr he'.2]
      exact (mem_filter.mp he'.1).2
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have hEout_eq : ∑ e ∈ Eout, (e ∩ H9 S').card = Eout.card := by
    have hpt : ∀ e ∈ Eout, (e ∩ H9 S').card = 1 := by
      intro e he
      have he' := mem_sdiff.mp he
      have he2 : e.card = 2 := (mem_filter.mp he'.1).2
      obtain ⟨h, hh, hhe⟩ := hvc e he'.1
      have hge1 : 1 ≤ (e ∩ H9 S').card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhe, hh⟩⟩
      have hlt2 : (e ∩ H9 S').card < 2 := by
        by_contra hge2
        have heq : e ∩ H9 S' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hsub : e ⊆ H9 S' := by intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
        exact he'.2 (mem_filter.mpr ⟨he'.1, hsub⟩)
      omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
  have hsum_eq : ∑ h ∈ H9 S', deg (E2 S') h = (E2 S').card + Ein.card := by
    have hsp : ∑ e ∈ Ein, (e ∩ H9 S').card + ∑ e ∈ Eout, (e ∩ H9 S').card =
        ∑ e ∈ E2 S', (e ∩ H9 S').card := by rw [← sum_union hdisj, hun]
    omega
  have hEin_pairs : 2 * Ein.card ≤ (H9 S').card * ((H9 S').card - 1) := by
    have hinter_in : ∀ a ∈ Ein, ∀ b ∈ Ein, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
      hinter a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
    have h1 := sum_pairs_in_subset hinter_in (H9 S')
    have hpt : ∀ e ∈ Ein, (e ∩ H9 S').card * ((e ∩ H9 S').card - 1) = 2 := by
      intro e he
      have he' := mem_filter.mp he
      rw [inter_eq_left.mpr he'.2, (mem_filter.mp he'.1).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  omega

lemma h9_ge3_arith_c9_zero (k c10 c11 c12 n2 sb u8 u7 u6 u4 sW : ℕ)
    (hk3 : 3 ≤ k) (hk7 : k ≤ 7)
    (hc_sum : c10 + c11 + c12 = k)
    (hn2_le28 : n2 ≤ 28)
    (hmir : 3 * sb + n2 ≤ 270)
    (hU87 : u8 ≤ u7) (hU76 : u7 ≤ u6) (hU64 : u6 ≤ u4) (hU4 : u4 ≤ 13 - k)
    (hU6_lb : 1 ≤ c10 → 8 ≤ (k - 1) + u6)
    (hU4_lb : 1 ≤ c11 → 10 ≤ (k - 1) + u4)
    (hExtra : (1 ≤ c10 → 8 ≤ (k - 1) + u7) ∨ 82 ≤ sb)
    (hsumW3 : 3 * (13 - k - u4) ≤ sW)
    (hW_clean : 12 * (13 - k - u4) ≤ 3 * sW + 5 * (270 - 3 * sb - n2))
    (hsb_low : 10 * c10 + 11 * c11 + 12 * c12 +
      8 * u8 + 7 * (u7 - u8) + 6 * (u6 - u7) + 4 * (u4 - u6) + sW ≤ sb)
    (hsdeg_2 : 8 * c10 + 10 * c11 + 12 * c12 ≤ 2 * n2)
    (hsdeg_p : 2 * (8 * c10 + 10 * c11 + 12 * c12) ≤ 2 * n2 + k * (k - 1)) :
    (k = 3 ∧ c11 = 3) ∨ (k = 3 ∧ c10 = 2 ∧ c11 = 1) ∨ (k = 3 ∧ c10 = 3) := by
  rcases Nat.eq_zero_or_pos c10 with hc10z | hc10p
  · clear hU6_lb hExtra
    rcases Nat.eq_zero_or_pos c11 with hc11z | hc11p
    · clear hU4_lb; interval_cases k <;> omega
    · have hu4 := hU4_lb hc11p; clear hU4_lb; interval_cases k <;> omega
  · have hu6 := hU6_lb hc10p; clear hU6_lb
    rcases hExtra with h7 | h82
    · have hu7 := h7 hc10p; clear h7
      rcases Nat.eq_zero_or_pos c11 with hc11z | hc11p
      · clear hU4_lb; interval_cases k <;> omega
      · have hu4 := hU4_lb hc11p; clear hU4_lb; interval_cases k <;> omega
    · rcases Nat.eq_zero_or_pos c11 with hc11z | hc11p
      · clear hU4_lb; interval_cases k <;> omega
      · have hu4 := hU4_lb hc11p; clear hU4_lb; interval_cases k <;> omega

lemma h9_ge3_arith_c9_pos (k c9 c10 c11 c12 n2 sb u8 u7 u6 u4 sW : ℕ)
    (hk4 : 4 ≤ k) (hk7 : k ≤ 7) (hc9p : 0 < c9)
    (hc_sum : c9 + c10 + c11 + c12 = k)
    (hn2_le28 : n2 ≤ 28)
    (hmir : 3 * sb + n2 ≤ 270)
    (hU87 : u8 ≤ u7) (hU76 : u7 ≤ u6) (hU64 : u6 ≤ u4) (hU4 : u4 ≤ 13 - k)
    (hu8 : 6 ≤ (k - 1) + u8)
    (hU6_lb : 1 ≤ c10 → 8 ≤ (k - 1) + u6)
    (hU4_lb : 1 ≤ c11 → 10 ≤ (k - 1) + u4)
    (hExtra : (1 ≤ c10 → 8 ≤ (k - 1) + u7) ∨ 82 ≤ sb)
    (hsumW3 : 3 * (13 - k - u4) ≤ sW)
    (hW_clean : 12 * (13 - k - u4) ≤ 3 * sW + 5 * (270 - 3 * sb - n2))
    (hsb_low : 9 * c9 + 10 * c10 + 11 * c11 + 12 * c12 +
      8 * u8 + 7 * (u7 - u8) + 6 * (u6 - u7) + 4 * (u4 - u6) + sW ≤ sb)
    (hsdeg_2 : 6 * c9 + 8 * c10 + 10 * c11 + 12 * c12 ≤ 2 * n2)
    (hsdeg_p : 2 * (6 * c9 + 8 * c10 + 10 * c11 + 12 * c12) ≤ 2 * n2 + k * (k - 1)) :
    c9 = k ∧ 4 ≤ k ∧ k ≤ 7 := by
  rcases Nat.eq_zero_or_pos c10 with hc10z | hc10p
  · clear hU6_lb hExtra
    rcases Nat.eq_zero_or_pos c11 with hc11z | hc11p
    · clear hU4_lb; interval_cases k <;> omega
    · have hu4 := hU4_lb hc11p; clear hU4_lb; interval_cases k <;> omega
  · have hu6 := hU6_lb hc10p; clear hU6_lb
    rcases hExtra with h7 | h82
    · have hu7 := h7 hc10p; clear h7
      rcases Nat.eq_zero_or_pos c11 with hc11z | hc11p
      · clear hU4_lb; interval_cases k <;> omega
      · have hu4 := hU4_lb hc11p; clear hU4_lb; interval_cases k <;> omega
    · rcases Nat.eq_zero_or_pos c11 with hc11z | hc11p
      · clear hU4_lb; interval_cases k <;> omega
      · have hu4 := hU4_lb hc11p; clear hU4_lb; interval_cases k <;> omega

lemma h9_ge3_arith_core (k c9 c10 c11 c12 sdeg g n2 n5 n6 sb u8 u7 u6 u4 sH sU sW : ℕ)
    (hk3 : 3 ≤ k) (hk7 : k ≤ 7)
    (hc_sum : c9 + c10 + c11 + c12 = k)
    (hc9_k3 : k = 3 → c9 = 0)
    (hsdeg_lb : 6 * c9 + 8 * c10 + 10 * c11 + 12 * c12 ≤ sdeg)
    (hg_two : sdeg ≤ 2 * g)
    (hg_pair : 2 * sdeg ≤ 2 * g + k * (k - 1))
    (hn2_ge : g ≤ n2) (hn2_le28 : n2 ≤ 28)
    (hmir : 3 * sb + n2 + n5 + 3 * n6 ≤ 270)
    (hU87 : u8 ≤ u7) (hU76 : u7 ≤ u6) (hU64 : u6 ≤ u4) (hU4 : u4 ≤ 13 - k)
    (hU8_lb : 1 ≤ c9 → 6 ≤ (k - 1) + u8)
    (hU6_lb : 1 ≤ c10 → 8 ≤ (k - 1) + u6)
    (hU4_lb : 1 ≤ c11 → 10 ≤ (k - 1) + u4)
    (hExtra : (1 ≤ c10 → 8 ≤ (k - 1) + u7) ∨ 82 ≤ sb)
    (hsumH : 9 * c9 + 10 * c10 + 11 * c11 + 12 * c12 ≤ sH)
    (hsumU : 8 * u8 + 7 * (u7 - u8) + 6 * (u6 - u7) + 4 * (u4 - u6) ≤ sU)
    (hsumW3 : 3 * (13 - k - u4) ≤ sW)
    (hsumW56 : 12 * (13 - k - u4) ≤ 3 * sW + 5 * n5 + 12 * n6)
    (hsb_eq : sb = sH + sU + sW) :
    (k = 3 ∧ c11 = 3) ∨
    (k = 3 ∧ c10 = 2 ∧ c11 = 1) ∨
    (k = 3 ∧ c10 = 3) ∨
    (c9 = k ∧ 4 ≤ k ∧ k ≤ 7) := by
  have hW_clean : 12 * (13 - k - u4) ≤ 3 * sW + 5 * (270 - 3 * sb - n2) := by omega
  have hmir' : 3 * sb + n2 ≤ 270 := by omega
  have hsb_low : 9 * c9 + 10 * c10 + 11 * c11 + 12 * c12 +
      8 * u8 + 7 * (u7 - u8) + 6 * (u6 - u7) + 4 * (u4 - u6) + sW ≤ sb := by omega
  have hsdeg_2 : 6 * c9 + 8 * c10 + 10 * c11 + 12 * c12 ≤ 2 * n2 := by omega
  have hsdeg_p : 2 * (6 * c9 + 8 * c10 + 10 * c11 + 12 * c12) ≤ 2 * n2 + k * (k - 1) := by omega
  rcases Nat.eq_zero_or_pos c9 with hc9z | hc9p
  · rcases h9_ge3_arith_c9_zero k c10 c11 c12 n2 sb u8 u7 u6 u4 sW hk3 hk7
      (by omega) hn2_le28 hmir' hU87 hU76 hU64 hU4 hU6_lb hU4_lb hExtra hsumW3 hW_clean
      (by omega) (by omega) (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have hk4 : 4 ≤ k := by by_contra h; have := hc9_k3 (by omega); omega
    exact Or.inr (Or.inr (Or.inr (h9_ge3_arith_c9_pos k c9 c10 c11 c12 n2 sb u8 u7 u6 u4 sW
      hk4 hk7 hc9p hc_sum hn2_le28 hmir' hU87 hU76 hU64 hU4 (hU8_lb hc9p) hU6_lb hU4_lb
      hExtra hsumW3 hW_clean hsb_low hsdeg_2 hsdeg_p)))

lemma h9_ge3_cases {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hk3 : 3 ≤ (H9 S').card) :
    let c9 := ((H9 S').filter (fun v => deg S' v = 9)).card
    let c10 := ((H9 S').filter (fun v => deg S' v = 10)).card
    let c11 := ((H9 S').filter (fun v => deg S' v = 11)).card
    ((H9 S').card = 3 ∧ c11 = 3) ∨
    ((H9 S').card = 3 ∧ c10 = 2 ∧ c11 = 1) ∨
    ((H9 S').card = 3 ∧ c10 = 3) ∨
    (c9 = (H9 S').card ∧ 4 ≤ (H9 S').card ∧ (H9 S').card ≤ 7) := by
  intro c9 c10 c11
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hsum87_L : ∑ b ∈ L, b.card ≤ 87 := by
    have := sum_card_le_of_le6 hL hle6; omega
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := by
    have := sum_card_sub_add_two_sdiff hL hS'L; omega
  have hsum87 : ∑ b ∈ S', b.card ≤ 87 := hsum_le.trans hsum87_L
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H9 S', h ∈ e := by
    intro e he
    have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds hL hS'L hnot hmin hsum87 huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  set k := (H9 S').card
  have hk13 : k ≤ 13 := (card_le_univ (H9 S')).trans_eq (Fintype.card_fin 13)
  set c12 := ((H9 S').filter (fun v => deg S' v = 12)).card
  have hc_sum : c9 + c10 + c11 + c12 = k := by
    have hdeg_le12 : ∀ v ∈ H9 S', deg S' v ≤ 12 := fun v _ => by
      have := deg_add_deg_L3_le_twelve h2S' hinterS' v; omega
    have hpt : ∀ v ∈ H9 S', 1 = (if deg S' v = 9 then 1 else 0) +
        (if deg S' v = 10 then 1 else 0) + (if deg S' v = 11 then 1 else 0) +
        (if deg S' v = 12 then 1 else 0) := by
      intro v hv
      have h9 : 9 ≤ deg S' v := (mem_filter.mp hv).2
      have h12 := hdeg_le12 v hv
      interval_cases deg S' v <;> decide
    have hs := sum_congr rfl hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter] at hs
    omega
  have hc9_k3 : k = 3 → c9 = 0 := by
    intro hk3eq
    apply card_eq_zero.mpr; ext v; simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨hv, hv9⟩
    have := h9_ge10_of_card_le_three hL hS'L hnot hmin hsum87 (by omega) v hv
    omega
  have hsdeg_lb : 6 * c9 + 8 * c10 + 10 * c11 + 12 * c12 ≤ ∑ h ∈ H9 S', deg (E2 S') h := by
    have hpt : ∀ h ∈ H9 S',
        (if deg S' h = 9 then 6 else 0) + (if deg S' h = 10 then 8 else 0) +
        (if deg S' h = 11 then 10 else 0) + (if deg S' h = 12 then 12 else 0) ≤
        deg (E2 S') h := by
      intro h hh
      have h2d := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h
      have h9 : 9 ≤ deg S' h := (mem_filter.mp hh).2
      have h12 : deg S' h ≤ 12 := by have := deg_add_deg_L3_le_twelve h2S' hinterS' h; omega
      interval_cases deg S' h <;> simp <;> omega
    have hs := sum_le_sum hpt
    simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hs
    omega
  obtain ⟨hg_two, hg_pair0⟩ := g2_card_lower_bounds hinterS' hvc
  have hg_pair : 2 * (∑ h ∈ H9 S', deg (E2 S') h) ≤ 2 * (E2 S').card + k * (k - 1) := hg_pair0
  have hn2_ge : (E2 S').card ≤ (E2 L).card :=
    card_le_card fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hn2_le28 : (E2 L).card ≤ 28 := (n2_le_28_and_m_ge_4 hL hle6 hL32).2
  have hmir := miracle_identity hL hle6
  set n5 := (L.filter (fun b => b.card = 5)).card
  set n6 := (L.filter (fun b => b.card = 6)).card
  set sb := ∑ b ∈ L, b.card
  have hmir270 : 3 * sb + (E2 L).card + n5 + 3 * n6 ≤ 270 := by omega
  have hg_ge11 : 11 ≤ (E2 S').card := by
    have : 6 * k ≤ 6 * c9 + 8 * c10 + 10 * c11 + 12 * c12 := by omega
    have hk_cases : 3 ≤ k ∧ k ≤ 13 := ⟨hk3, hk13⟩
    interval_cases k <;> omega
  have hsum86 : ∑ b ∈ S', b.card ≤ 86 := by omega
  -- Partition Fin 13 \ H9 S' into nested sets U8 ⊆ U7 ⊆ U6 ⊆ U4
  set Out : Block := univ \ H9 S'
  have hOut_card : Out.card = 13 - k := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  set U8 : Block := Out.filter (fun v => 8 ≤ deg S' v)
  set U7 : Block := Out.filter (fun v => 7 ≤ deg S' v)
  set U6 : Block := Out.filter (fun v => 6 ≤ deg S' v)
  set U4 : Block := Out.filter (fun v => 4 ≤ deg S' v)
  have hU87 : U8 ⊆ U7 := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
  have hU76 : U7 ⊆ U6 := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
  have hU64 : U6 ⊆ U4 := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
  have hU4Out : U4 ⊆ Out := filter_subset _ _
  have hU_ord : U8.card ≤ U7.card ∧ U7.card ≤ U6.card ∧ U6.card ≤ U4.card ∧ U4.card ≤ 13 - k :=
    ⟨card_le_card hU87, card_le_card hU76, card_le_card hU64, hOut_card ▸ card_le_card hU4Out⟩
  -- Neighbor lower bounds on U8, U7, U6, U4
  have hU8_lb : 1 ≤ c9 → 6 ≤ (k - 1) + U8.card := by
    intro hc9_pos
    obtain ⟨h, hh⟩ := card_pos.mp hc9_pos
    have hhH : h ∈ H9 S' := (mem_filter.mp hh).1
    have hh9 : deg S' h = 9 := (mem_filter.mp hh).2
    have hg6 : 6 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hNsub : N ⊆ (H9 S').erase h ∪ U8 := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hw8 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.1 hh9
      by_cases hwH : w ∈ H9 S'
      · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw8⟩)
    have hle := (card_le_card hNsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hhH] at hle
    omega
  have hU6_lb : 1 ≤ c10 → 8 ≤ (k - 1) + U6.card := by
    intro hc10_pos
    obtain ⟨h, hh⟩ := card_pos.mp hc10_pos
    have hhH : h ∈ H9 S' := (mem_filter.mp hh).1
    have hh10 : deg S' h = 10 := (mem_filter.mp hh).2
    have hg8 : 8 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hNsub : N ⊆ (H9 S').erase h ∪ U6 := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hw6 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.1 hsum86 hh10
      by_cases hwH : w ∈ H9 S'
      · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw6⟩)
    have hle := (card_le_card hNsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hhH] at hle
    omega
  have hU7_lb : 1 ≤ c10 → ∑ b ∈ S', b.card ≤ 81 → 8 ≤ (k - 1) + U7.card := by
    intro hc10_pos h81
    obtain ⟨h, hh⟩ := card_pos.mp hc10_pos
    have hhH : h ∈ H9 S' := (mem_filter.mp hh).1
    have hh10 : deg S' h = 10 := (mem_filter.mp hh).2
    have hg8 : 8 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hNsub : N ⊆ (H9 S').erase h ∪ U7 := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hw7 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.2.1 h81 hh10
      by_cases hwH : w ∈ H9 S'
      · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw7⟩)
    have hle := (card_le_card hNsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hhH] at hle
    omega
  have hU4_lb : 1 ≤ c11 → 10 ≤ (k - 1) + U4.card := by
    intro hc11_pos
    obtain ⟨h, hh⟩ := card_pos.mp hc11_pos
    have hhH : h ∈ H9 S' := (mem_filter.mp hh).1
    have hh11 : deg S' h = 11 := (mem_filter.mp hh).2
    have hg10 : 10 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hNsub : N ⊆ (H9 S').erase h ∪ U4 := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hw4 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.2.2 hh11
      by_cases hwH : w ∈ H9 S'
      · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw4⟩)
    have hle := (card_le_card hNsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hhH] at hle
    omega
  -- Sum of deg L over H9, U8, U7\U8, U6\U7, U4\U6, and W = Out \ U4
  set W : Block := Out \ U4
  have hW_card : W.card = 13 - k - U4.card := by
    rw [card_sdiff_of_subset hU4Out, hOut_card]
  have hdeg_mono : ∀ v : Fin 13, deg S' v ≤ deg L v := fun v =>
    card_le_card fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hsum_H9 : 9 * c9 + 10 * c10 + 11 * c11 + 12 * c12 ≤ ∑ v ∈ H9 S', deg L v := by
    have hpt : ∀ v ∈ H9 S',
        (if deg S' v = 9 then 9 else 0) + (if deg S' v = 10 then 10 else 0) +
        (if deg S' v = 11 then 11 else 0) + (if deg S' v = 12 then 12 else 0) ≤ deg L v := by
      intro v hv
      have h9 : 9 ≤ deg S' v := (mem_filter.mp hv).2
      have h12 : deg S' v ≤ 12 := by have := deg_add_deg_L3_le_twelve h2S' hinterS' v; omega
      have hm := hdeg_mono v
      interval_cases deg S' v <;> simp <;> omega
    have hs := sum_le_sum hpt
    simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hs
    omega
  have hsum_U4 : 8 * U8.card + 7 * (U7.card - U8.card) + 6 * (U6.card - U7.card) +
      4 * (U4.card - U6.card) ≤ ∑ v ∈ U4, deg L v := by
    have h1 : ∑ v ∈ U4, deg L v = ∑ v ∈ U8, deg L v + ∑ v ∈ U7 \ U8, deg L v +
        ∑ v ∈ U6 \ U7, deg L v + ∑ v ∈ U4 \ U6, deg L v := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hU87,
        ← sum_union disjoint_sdiff, union_sdiff_of_subset hU76,
        ← sum_union disjoint_sdiff, union_sdiff_of_subset hU64]
    rw [h1]
    have hs8 : 8 * U8.card ≤ ∑ v ∈ U8, deg L v := by
      calc 8 * U8.card = ∑ _v ∈ U8, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U8, deg L v := sum_le_sum fun v hv => (mem_filter.mp hv).2.trans (hdeg_mono v)
    have hs7 : 7 * (U7.card - U8.card) ≤ ∑ v ∈ U7 \ U8, deg L v := by
      rw [← card_sdiff_of_subset hU87]
      calc 7 * (U7 \ U8).card = ∑ _v ∈ U7 \ U8, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U7 \ U8, deg L v := sum_le_sum fun v hv =>
            (mem_filter.mp (mem_sdiff.mp hv).1).2.trans (hdeg_mono v)
    have hs6 : 6 * (U6.card - U7.card) ≤ ∑ v ∈ U6 \ U7, deg L v := by
      rw [← card_sdiff_of_subset hU76]
      calc 6 * (U6 \ U7).card = ∑ _v ∈ U6 \ U7, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U6 \ U7, deg L v := sum_le_sum fun v hv =>
            (mem_filter.mp (mem_sdiff.mp hv).1).2.trans (hdeg_mono v)
    have hs4 : 4 * (U4.card - U6.card) ≤ ∑ v ∈ U4 \ U6, deg L v := by
      rw [← card_sdiff_of_subset hU64]
      calc 4 * (U4 \ U6).card = ∑ _v ∈ U4 \ U6, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U4 \ U6, deg L v := sum_le_sum fun v hv =>
            (mem_filter.mp (mem_sdiff.mp hv).1).2.trans (hdeg_mono v)
    omega
  have hsum_W_3 : 3 * W.card ≤ ∑ w ∈ W, deg L w := by
    calc 3 * W.card = ∑ _w ∈ W, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W, deg L w := sum_le_sum fun w _ => three_le_deg hL hle6 w
  have hsum_W_56 : 12 * W.card ≤ 3 * (∑ w ∈ W, deg L w) + 5 * n5 + 12 * n6 := by
    have h1 := sum_le_sum (s := W) fun w _ => three_mul_deg_add_deg56_ge_twelve hL hle6 w
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    have h5_tot : ∑ w ∈ W, deg (L.filter (fun b => b.card = 5)) w ≤ 5 * n5 := by
      calc ∑ w ∈ W, deg (L.filter (fun b => b.card = 5)) w
          ≤ ∑ w : Fin 13, deg (L.filter (fun b => b.card = 5)) w :=
            sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ => Nat.zero_le _
        _ = ∑ b ∈ L.filter (fun b => b.card = 5), b.card := sum_deg_eq_sum_card _
        _ = 5 * n5 := by
            rw [sum_congr rfl fun b hb => (mem_filter.mp hb).2, sum_const, smul_eq_mul, mul_comm]
    have h6_tot : ∑ w ∈ W, deg (L.filter (fun b => b.card = 6)) w ≤ 6 * n6 := by
      calc ∑ w ∈ W, deg (L.filter (fun b => b.card = 6)) w
          ≤ ∑ w : Fin 13, deg (L.filter (fun b => b.card = 6)) w :=
            sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ => Nat.zero_le _
        _ = ∑ b ∈ L.filter (fun b => b.card = 6), b.card := sum_deg_eq_sum_card _
        _ = 6 * n6 := by
            rw [sum_congr rfl fun b hb => (mem_filter.mp hb).2, sum_const, smul_eq_mul, mul_comm]
    omega
  have hsb_split : sb = ∑ v ∈ H9 S', deg L v + ∑ v ∈ U4, deg L v + ∑ w ∈ W, deg L w := by
    dsimp only [sb]
    rw [← sum_deg_eq_sum_card L]
    have h1 : H9 S' ∪ Out = univ := union_sdiff_of_subset (subset_univ _)
    have h2 : U4 ∪ W = Out := union_sdiff_of_subset hU4Out
    have hsum1 : ∑ v ∈ H9 S', deg L v + ∑ v ∈ Out, deg L v = ∑ v : Fin 13, deg L v := by
      rw [← sum_union disjoint_sdiff, h1]
    have hsum2 : ∑ v ∈ U4, deg L v + ∑ w ∈ W, deg L w = ∑ v ∈ Out, deg L v := by
      rw [← sum_union disjoint_sdiff, h2]
    omega
  have hk_le7 : k ≤ 7 := by
    have h9k : 9 * k ≤ ∑ v ∈ H9 S', deg L v := by omega
    have hU4_3 : 3 * U4.card ≤ ∑ v ∈ U4, deg L v := by
      calc 3 * U4.card = ∑ _v ∈ U4, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U4, deg L v := sum_le_sum fun v _ => three_le_deg hL hle6 v
    have hU4_le : U4.card ≤ 13 - k := hU_ord.2.2.2
    have h3out : 3 * (13 - k) ≤ ∑ v ∈ U4, deg L v + ∑ w ∈ W, deg L w := by
      have := hW_card; have := hsum_W_3; omega
    have h3k : 3 * k ≤ (E2 S').card := by omega
    have := hsb_split; have := hmir270; have := hn2_ge; omega
  have hW3 : 3 * (13 - k - U4.card) ≤ ∑ w ∈ W, deg L w := by rw [← hW_card]; exact hsum_W_3
  have hW56 : 12 * (13 - k - U4.card) ≤ 3 * (∑ w ∈ W, deg L w) + 5 * n5 + 12 * n6 := by
    rw [← hW_card]; exact hsum_W_56
  have hExtra : (1 ≤ c10 → 8 ≤ (k - 1) + U7.card) ∨ 82 ≤ sb := by
    by_cases h81 : ∑ b ∈ S', b.card ≤ 81
    · exact Or.inl fun h => hU7_lb h h81
    · exact Or.inr (by omega)
  exact h9_ge3_arith_core k c9 c10 c11 c12 (∑ h ∈ H9 S', deg (E2 S') h) (E2 S').card (E2 L).card
    n5 n6 sb U8.card U7.card U6.card U4.card
    (∑ v ∈ H9 S', deg L v) (∑ v ∈ U4, deg L v) (∑ w ∈ W, deg L w)
    hk3 hk_le7 hc_sum hc9_k3 hsdeg_lb hg_two hg_pair hn2_ge hn2_le28 hmir270
    hU_ord.1 hU_ord.2.1 hU_ord.2.2.1 hU_ord.2.2.2 hU8_lb hU6_lb hU4_lb hExtra
    hsum_H9 hsum_U4 hW3 hW56 hsb_split

lemma elim_11_11_11_struct {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hS'L : S' ⊆ L)
    (hk3 : (H9 S').card = 3)
    (hc11 : ((H9 S').filter (fun v => deg S' v = 11)).card = 3) :
    (∀ h ∈ H9 S', deg (L.filter (fun b => b.card = 3)) h = 1 ∧ deg (E2 L) h = 10) ∧
    2 ≤ ((E2 L).filter (fun e => e ⊆ H9 S')).card ∧
    ((E2 L).filter (fun e => e ⊆ H9 S')).card ≤ 3 ∧
    30 ≤ (E2 L).card + ((E2 L).filter (fun e => e ⊆ H9 S')).card := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hall11 : ∀ h ∈ H9 S', deg S' h = 11 := by
    have heq : (H9 S').filter (fun v => deg S' v = 11) = H9 S' :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro h hh
    have hmem : h ∈ (H9 S').filter (fun v => deg S' v = 11) := heq.symm ▸ hh
    exact (mem_filter.mp hmem).2
  have hn2_le28 : (E2 L).card ≤ 28 := (n2_le_28_and_m_ge_4 hL hle6 hL32).2
  -- Every h ∈ H9 S' has deg (E2 L) h ≥ 10
  have hgL_ge10 : ∀ h ∈ H9 S', 10 ≤ deg (E2 L) h := by
    intro h hh
    have h10 : 10 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h
      have := hall11 h hh; omega
    have hmono : deg (E2 S') h ≤ deg (E2 L) h :=
      card_le_card fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L (mem_filter.mp (mem_filter.mp he).1).1,
        (mem_filter.mp (mem_filter.mp he).1).2⟩, (mem_filter.mp he).2⟩
    omega
  -- Count edges of E2 L touching H9 S'
  set Ein := (E2 L).filter (fun e => e ⊆ H9 S')
  set Etouch := (E2 L).filter (fun e => (e ∩ H9 S').Nonempty)
  have hsum_dc : ∑ h ∈ H9 S', deg (E2 L) h = ∑ e ∈ Etouch, (e ∩ H9 S').card := by
    calc ∑ h ∈ H9 S', deg (E2 L) h
        = ∑ h ∈ H9 S', ∑ e ∈ E2 L, (if h ∈ e then 1 else 0) := by
          refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
      _ = ∑ e ∈ E2 L, ∑ h ∈ H9 S', (if h ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ E2 L, (e ∩ H9 S').card := by
          refine sum_congr rfl fun e _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
      _ = ∑ e ∈ Etouch, (e ∩ H9 S').card := by
          symm; refine sum_subset (filter_subset _ _) fun e he hnot => ?_
          have hemp : e ∩ H9 S' = ∅ := by
            by_contra hne; exact hnot (mem_filter.mpr ⟨he, nonempty_iff_ne_empty.mpr hne⟩)
          simp [hemp]
  have hEin_sub : Ein ⊆ Etouch := fun e he => by
    have he' := mem_filter.mp he
    have hpos : 0 < e.card := by have := (mem_filter.mp he'.1).2; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact mem_filter.mpr ⟨he'.1, ⟨x, mem_inter.mpr ⟨hx, he'.2 hx⟩⟩⟩
  have hsum_eq : ∑ h ∈ H9 S', deg (E2 L) h = Etouch.card + Ein.card := by
    have hunE : Ein ∪ (Etouch \ Ein) = Etouch := union_sdiff_of_subset hEin_sub
    have hspE : ∑ e ∈ Ein, (e ∩ H9 S').card + ∑ e ∈ Etouch \ Ein, (e ∩ H9 S').card =
        ∑ e ∈ Etouch, (e ∩ H9 S').card := by rw [← sum_union disjoint_sdiff, hunE]
    have h1 : ∑ e ∈ Ein, (e ∩ H9 S').card = 2 * Ein.card := by
      have hpt : ∀ e ∈ Ein, (e ∩ H9 S').card = 2 := fun e he => by
        rw [inter_eq_left.mpr (mem_filter.mp he).2]; exact (mem_filter.mp (mem_filter.mp he).1).2
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ e ∈ Etouch \ Ein, (e ∩ H9 S').card = (Etouch \ Ein).card := by
      have hpt : ∀ e ∈ Etouch \ Ein, (e ∩ H9 S').card = 1 := fun e he => by
        have he' := mem_sdiff.mp he
        have heT := mem_filter.mp he'.1
        have hge1 : 1 ≤ (e ∩ H9 S').card := card_pos.mpr heT.2
        have hlt2 : (e ∩ H9 S').card < 2 := by
          by_contra hge2
          have he2 : e.card = 2 := (mem_filter.mp heT.1).2
          have heq : e ∩ H9 S' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact he'.2 (mem_filter.mpr ⟨heT.1, fun x hx => (mem_inter.mp (heq.symm ▸ hx)).2⟩)
        omega
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
    have hcard : Ein.card + (Etouch \ Ein).card = Etouch.card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hEin_sub]
    omega
  have hEtouch_le : Etouch.card ≤ (E2 L).card := card_le_card (filter_subset _ _)
  have hEin_le3 : Ein.card ≤ 3 := by
    have hinter_in : ∀ a ∈ Ein, ∀ b ∈ Ein, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
      hL.hinter a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
    have h1 := sum_pairs_in_subset hinter_in (H9 S')
    have hpt : ∀ e ∈ Ein, (e ∩ H9 S').card * ((e ∩ H9 S').card - 1) = 2 := fun e he => by
      rw [inter_eq_left.mpr (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm, hk3] at h1
    omega
  -- No vertex in H9 S' can have deg L h = 12 (else ∑ deg_E2 ≥ 32 ⇒ n2 ≥ 29 > 28)
  have hdegL_11 : ∀ h ∈ H9 S', deg L h = 11 := by
    intro h hh
    have hge11 : 11 ≤ deg L h := by
      have := hall11 h hh
      have hmono : deg S' h ≤ deg L h :=
        card_le_card fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
      omega
    have hle12 : deg L h ≤ 12 := by
      have := deg_add_deg_L3_le_twelve hL.hcard hL.hinter h; omega
    by_contra hne11
    have h12 : deg L h = 12 := by omega
    have hg12 : deg (E2 L) h = 12 := by
      have h1 := two_mul_deg_le_twelve_add_deg_E2 hL.hcard hL.hinter h
      have h2 := deg_eq_E2_add_L3 hL.hcard h
      omega
    have hsum32 : 32 ≤ ∑ v ∈ H9 S', deg (E2 L) v := by
      have her := add_sum_erase (H9 S') (fun v => deg (E2 L) v) hh
      have hrest : 20 ≤ ∑ v ∈ (H9 S').erase h, deg (E2 L) v := by
        calc 20 = 10 * ((H9 S').erase h).card := by rw [card_erase_of_mem hh, hk3]
          _ = ∑ _v ∈ (H9 S').erase h, 10 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ (H9 S').erase h, deg (E2 L) v :=
              sum_le_sum fun v hv => hgL_ge10 v (mem_of_mem_erase hv)
      omega
    omega
  -- Therefore every h ∈ H9 S' has deg (E2 L) h = 10 and lies in a unique 3-block of L!
  have hdeg3_eq1 : ∀ h ∈ H9 S', deg (L.filter (fun b => b.card = 3)) h = 1 ∧ deg (E2 L) h = 10 := by
    intro h hh
    have h11 := hdegL_11 h hh
    have hsum12 := sum_inc_card_sub_one_eq_12 hL h
    have hex1 : ∑ b ∈ inc L h, (b.card - 2) = 1 := by
      have hpt : ∀ b ∈ inc L h, (b.card - 1) = (b.card - 2) + 1 := fun b hb => by
        have := hL.hcard b (mem_filter.mp hb).1; omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum12
      change (∑ b ∈ inc L h, (b.card - 2)) + deg L h = 12 at hsum12
      omega
    have hno4 : ∀ b ∈ inc L h, b.card ≤ 3 := by
      intro b hb; by_contra h4
      have hge2 : 2 ≤ b.card - 2 := by omega
      have hle1 : b.card - 2 ≤ 1 := (single_le_sum (fun _ _ => Nat.zero_le _) hb).trans_eq hex1
      omega
    have hpt3 : ∀ b ∈ inc L h, b.card - 2 = if b.card = 3 then 1 else 0 := by
      intro b hb
      have hlo := hL.hcard b (mem_filter.mp hb).1; have hhi := hno4 b hb
      interval_cases b.card <;> decide
    rw [sum_congr rfl hpt3, ← card_filter] at hex1
    have heq3 : (inc L h).filter (fun b => b.card = 3) = inc (L.filter (fun b => b.card = 3)) h := by
      ext b; simp only [inc, mem_filter]; tauto
    rw [heq3] at hex1
    have hL3_1 : deg (L3 L) h = 1 := by
      have heqL3 : inc (L3 L) h = inc (L.filter (fun b => b.card = 3)) h := by
        ext b; simp only [inc, L3, mem_filter]
        constructor
        · rintro ⟨⟨hbL, h3⟩, hhb⟩; have := hno4 b (mem_filter.mpr ⟨hbL, hhb⟩); exact ⟨⟨hbL, by omega⟩, hhb⟩
        · rintro ⟨⟨hbL, h3⟩, hhb⟩; exact ⟨⟨hbL, by omega⟩, hhb⟩
      rw [deg, heqL3]; exact hex1
    have hE2_10 : deg (E2 L) h = 10 := by
      have := deg_eq_E2_add_L3 hL.hcard h; omega
    exact ⟨hex1, hE2_10⟩
  have hsum30 : ∑ h ∈ H9 S', deg (E2 L) h = 30 := by
    rw [sum_congr rfl fun h hh => (hdeg3_eq1 h hh).2, sum_const, smul_eq_mul, hk3]
  exact ⟨hdeg3_eq1, by omega, hEin_le3, by omega⟩

lemma elim_11_11_11_n3_ge {L S' : Space} (hL : IsLinSpace L)
    (hk3 : (H9 S').card = 3)
    (hdeg3_eq1 : ∀ h ∈ H9 S', deg (L.filter (fun b => b.card = 3)) h = 1 ∧ deg (E2 L) h = 10)
    (hEin_ge2 : 2 ≤ ((E2 L).filter (fun e => e ⊆ H9 S')).card)
    (hEin_le3 : ((E2 L).filter (fun e => e ⊆ H9 S')).card ≤ 3) :
    ((E2 L).filter (fun e => e ⊆ H9 S')).card ≤ (L.filter (fun b => b.card = 3)).card := by
  set Ein := (E2 L).filter (fun e => e ⊆ H9 S')
  set L3_3 := L.filter (fun b => b.card = 3)
  have hsum3 : ∑ b ∈ L3_3, (b ∩ H9 S').card = 3 := by
    calc ∑ b ∈ L3_3, (b ∩ H9 S').card
        = ∑ b ∈ L3_3, ∑ h ∈ H9 S', (if h ∈ b then 1 else 0) := by
          refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
      _ = ∑ h ∈ H9 S', ∑ b ∈ L3_3, (if h ∈ b then 1 else 0) := sum_comm
      _ = ∑ h ∈ H9 S', deg L3_3 h := by
          refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
      _ = 3 := by
          rw [sum_congr rfl fun h hh => (hdeg3_eq1 h hh).1, sum_const, smul_eq_mul, hk3]
  by_cases hE3 : Ein.card = 3
  · have hle1 : ∀ b ∈ L3_3, (b ∩ H9 S').card ≤ 1 := by
      intro b hb; by_contra hgt1
      have hbnot : b ∉ Ein := fun hin => by
        have h3 := (mem_filter.mp hb).2
        have h2 := (mem_filter.mp (mem_filter.mp hin).1).2
        omega
      have hpairs : ∑ e ∈ insert b Ein, (e ∩ H9 S').card * ((e ∩ H9 S').card - 1) ≤ 6 := by
        have h1 := sum_pairs_in_subset (S := insert b Ein) (fun x hx y hy hne => by
          have hxL : x ∈ L := by
            rcases mem_insert.mp hx with rfl | hxE
            · exact (mem_filter.mp hb).1
            · exact (mem_filter.mp (mem_filter.mp hxE).1).1
          have hyL : y ∈ L := by
            rcases mem_insert.mp hy with rfl | hyE
            · exact (mem_filter.mp hb).1
            · exact (mem_filter.mp (mem_filter.mp hyE).1).1
          exact hL.hinter x hxL y hyL hne) (H9 S')
        rw [hk3] at h1; exact h1
      rw [sum_insert hbnot] at hpairs
      have hEin_p : ∑ e ∈ Ein, (e ∩ H9 S').card * ((e ∩ H9 S').card - 1) = 6 := by
        rw [sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2,
          (mem_filter.mp (mem_filter.mp he).1).2], sum_const, smul_eq_mul, hE3]
      have hb2 : 2 ≤ (b ∩ H9 S').card * ((b ∩ H9 S').card - 1) := by
        have hge2 : 2 ≤ (b ∩ H9 S').card := by omega
        have hge1 : 1 ≤ (b ∩ H9 S').card - 1 := by omega
        calc 2 = 2 * 1 := by omega
          _ ≤ (b ∩ H9 S').card * ((b ∩ H9 S').card - 1) := Nat.mul_le_mul hge2 hge1
      omega
    have hle : 3 ≤ L3_3.card := by
      calc 3 = ∑ b ∈ L3_3, (b ∩ H9 S').card := hsum3.symm
        _ ≤ ∑ _b ∈ L3_3, 1 := sum_le_sum hle1
        _ = L3_3.card := by rw [sum_const, smul_eq_mul, mul_one]
    omega
  · have hE2eq : Ein.card = 2 := by omega
    have hle2 : ∀ b ∈ L3_3, (b ∩ H9 S').card ≤ 2 := by
      intro b hb; by_contra hgt2
      have h3eq : (b ∩ H9 S').card = 3 := by
        have hle3 : (b ∩ H9 S').card ≤ 3 := (card_le_card inter_subset_right).trans_eq hk3
        omega
      have hHsub : H9 S' ⊆ b := by
        have heq : b ∩ H9 S' = H9 S' := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
      obtain ⟨e, heEin⟩ := card_pos.mp (by omega : 0 < Ein.card)
      have he' := mem_filter.mp heEin
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp he'.1).2
      have huH : u ∈ H9 S' := he'.2 (mem_insert_self u {v})
      have hvH : v ∈ H9 S' := he'.2 (mem_insert_of_mem (mem_singleton_self v))
      have heq := unique_block_of_pair hL huv (mem_filter.mp hb).1 (mem_filter.mp he'.1).1
        (hHsub huH) (hHsub hvH) (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      have h3 := (mem_filter.mp hb).2; have h2 := (mem_filter.mp he'.1).2
      rw [heq] at h3; omega
    have hle : 3 ≤ 2 * L3_3.card := by
      calc 3 = ∑ b ∈ L3_3, (b ∩ H9 S').card := hsum3.symm
        _ ≤ ∑ _b ∈ L3_3, 2 := sum_le_sum hle2
        _ = 2 * L3_3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega

lemma elim_case_11_11_11 {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hS'L : S' ⊆ L) (_hnot : ¬ Colorable S' 13)
    (_hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hk3 : (H9 S').card = 3)
    (hc11 : ((H9 S').filter (fun v => deg S' v = 11)).card = 3) : False := by
  have hn2_le28 : (E2 L).card ≤ 28 := (n2_le_28_and_m_ge_4 hL hle6 hL32).2
  have hsplit : (E2 L).card + (L3 L).card ≤ 32 := (space_card_eq_E2_add_L3 hL.hcard) ▸ hL32
  obtain ⟨hdeg3_eq1, hEin_ge2, hEin_le3, h30_le⟩ :=
    elim_11_11_11_struct hL hle6 hL32 hS'L hk3 hc11
  have hn3_bound := elim_11_11_11_n3_ge hL hk3 hdeg3_eq1 hEin_ge2 hEin_le3
  have h156 := sum_pairs_eq_156 hL
  have hdisj1 : Disjoint (E2 L) (L3 L) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp hb1).2; have h3 := (mem_filter.mp hb2).2; omega
  have hun1 : E2 L ∪ L3 L = L := by
    ext b; simp only [mem_union, E2, L3, mem_filter]
    constructor
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · intro hb; have := hL.hcard b hb
      by_cases h2 : b.card = 2
      · exact Or.inl ⟨hb, h2⟩
      · exact Or.inr ⟨hb, by omega⟩
  set L3_3 := L.filter (fun b => b.card = 3)
  set L4ge := L.filter (fun b => 4 ≤ b.card)
  have hdisj2 : Disjoint L3_3 L4ge := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp hb1).2; have h2 := (mem_filter.mp hb2).2; omega
  have hun2 : L3_3 ∪ L4ge = L3 L := by
    ext b; simp only [mem_union, L3_3, L4ge, L3, mem_filter]
    constructor
    · rintro (⟨hb, h3⟩ | ⟨hb, h4⟩) <;> exact ⟨hb, by omega⟩
    · rintro ⟨hb, h3⟩
      by_cases h3' : b.card = 3
      · exact Or.inl ⟨hb, h3'⟩
      · exact Or.inr ⟨hb, by omega⟩
  have hn3_4 : L3_3.card + L4ge.card = (L3 L).card := by
    rw [← card_union_of_disjoint hdisj2, hun2]
  have hsum_split : ∑ b ∈ E2 L, b.card * (b.card - 1) +
      (∑ b ∈ L3_3, b.card * (b.card - 1) + ∑ b ∈ L4ge, b.card * (b.card - 1)) = 156 := by
    rw [← sum_union hdisj2, hun2, ← sum_union hdisj1, hun1, h156]
  have hs2 : ∑ b ∈ E2 L, b.card * (b.card - 1) ≤ (E2 L).card * 2 := by
    calc ∑ b ∈ E2 L, b.card * (b.card - 1) ≤ ∑ _b ∈ E2 L, 2 := sum_le_sum fun b hb => by
          rw [(mem_filter.mp hb).2]
      _ = (E2 L).card * 2 := by rw [sum_const, smul_eq_mul]
  have hs3 : ∑ b ∈ L3_3, b.card * (b.card - 1) ≤ L3_3.card * 6 := by
    calc ∑ b ∈ L3_3, b.card * (b.card - 1) ≤ ∑ _b ∈ L3_3, 6 := sum_le_sum fun b hb => by
          rw [(mem_filter.mp hb).2]
      _ = L3_3.card * 6 := by rw [sum_const, smul_eq_mul]
  have hs4 : ∑ b ∈ L4ge, b.card * (b.card - 1) ≤ L4ge.card * 30 := by
    calc ∑ b ∈ L4ge, b.card * (b.card - 1) ≤ ∑ _b ∈ L4ge, 30 := sum_le_sum fun b hb => by
          have hhi := hle6 b (mem_filter.mp hb).1
          have hhi5 : b.card - 1 ≤ 5 := by omega
          calc b.card * (b.card - 1) ≤ 6 * 5 := Nat.mul_le_mul hhi hhi5
            _ = 30 := by omega
      _ = L4ge.card * 30 := by rw [sum_const, smul_eq_mul]
  have h156' : 156 ≤ (E2 L).card * 2 + L3_3.card * 6 + L4ge.card * 30 := by omega
  omega

lemma elim_case_11_10_10 {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hk3 : (H9 S').card = 3)
    (hc10 : ((H9 S').filter (fun v => deg S' v = 10)).card = 2)
    (hc11 : ((H9 S').filter (fun v => deg S' v = 11)).card = 1) : False := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hsum87_L : ∑ b ∈ L, b.card ≤ 87 := by
    have := sum_card_le_of_le6 hL hle6; omega
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := by
    have := sum_card_sub_add_two_sdiff hL hS'L; omega
  have hsum87 : ∑ b ∈ S', b.card ≤ 87 := hsum_le.trans hsum87_L
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H9 S', h ∈ e := by
    intro e he; have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds hL hS'L hnot hmin hsum87 huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  obtain ⟨_, hg_pair⟩ := g2_card_lower_bounds hinterS' hvc
  have hsdeg : 26 ≤ ∑ h ∈ H9 S', deg (E2 S') h := by
    have hpt : ∀ h ∈ H9 S', (if deg S' h = 10 then 8 else 0) + (if deg S' h = 11 then 10 else 0) ≤
        deg (E2 S') h := fun h _ => by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h
      by_cases h10 : deg S' h = 10
      · simp [h10]; omega
      · by_cases h11 : deg S' h = 11
        · simp [h11]; omega
        · simp [h10, h11]
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, add_zero, sum_const_zero, add_zero,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs
    omega
  rw [hk3] at hg_pair
  have hn2_ge23 : 23 ≤ (E2 L).card := by
    have hmono : (E2 S').card ≤ (E2 L).card :=
      card_le_card fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
    omega
  have hmir := miracle_identity hL hle6
  set sb := ∑ b ∈ L, b.card
  set n5 := (L.filter (fun b => b.card = 5)).card
  set n6 := (L.filter (fun b => b.card = 6)).card
  have hsb_le82 : sb ≤ 82 := by omega
  have hsum86 : ∑ b ∈ S', b.card ≤ 86 := by omega
  have hdeg_mono : ∀ v : Fin 13, deg S' v ≤ deg L v := fun v =>
    card_le_card fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hsum_H9 : 31 ≤ ∑ v ∈ H9 S', deg L v := by
    have hpt : ∀ v ∈ H9 S', (if deg S' v = 10 then 10 else 0) + (if deg S' v = 11 then 11 else 0) ≤
        deg L v := fun v _ => by
      have hm := hdeg_mono v
      by_cases h10 : deg S' v = 10
      · simp [h10]; omega
      · by_cases h11 : deg S' v = 11
        · simp [h11]; omega
        · simp [h10, h11]
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, add_zero, sum_const_zero, add_zero,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs
    omega
  set Out : Block := univ \ H9 S'
  have hOut_card : Out.card = 10 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hk3]
  obtain ⟨h10, hh10⟩ := card_pos.mp (by omega : 0 < ((H9 S').filter (fun v => deg S' v = 10)).card)
  have hh10H : h10 ∈ H9 S' := (mem_filter.mp hh10).1
  have hh10eq : deg S' h10 = 10 := (mem_filter.mp hh10).2
  have hg8 : 8 ≤ deg (E2 S') h10 := by
    have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h10; omega
  set N10 := univ.filter (fun w => w ≠ h10 ∧ ({h10, w} : Block) ∈ E2 S')
  have hN10c : N10.card = deg (E2 S') h10 := g2_nbr_card_eq_deg h10
  by_cases h81 : ∑ b ∈ S', b.card ≤ 81
  · set U7 := Out.filter (fun v => 7 ≤ deg S' v)
    have hU7_ge6 : 6 ≤ U7.card := by
      have hsub : N10 ⊆ (H9 S').erase h10 ∪ U7 := fun w hw => by
        have hw' := (mem_filter.mp hw).2
        have hw7 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.2.1 h81 hh10eq
        by_cases hwH : w ∈ H9 S'
        · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw7⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hh10H, hk3] at hle; omega
    have hsum_Out : 7 * U7.card + 3 * (10 - U7.card) ≤ ∑ v ∈ Out, deg L v := by
      have hsp : ∑ v ∈ Out, deg L v = ∑ v ∈ U7, deg L v + ∑ v ∈ Out \ U7, deg L v := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      rw [hsp]
      have hs7 : 7 * U7.card ≤ ∑ v ∈ U7, deg L v := by
        calc 7 * U7.card = ∑ _v ∈ U7, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ U7, deg L v := sum_le_sum fun v hv => (mem_filter.mp hv).2.trans (hdeg_mono v)
      have hs3 : 3 * (10 - U7.card) ≤ ∑ v ∈ Out \ U7, deg L v := by
        have hc : (Out \ U7).card = 10 - U7.card := by
          rw [card_sdiff_of_subset (filter_subset _ _), hOut_card]
        rw [← hc]
        calc 3 * (Out \ U7).card = ∑ _v ∈ Out \ U7, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ Out \ U7, deg L v := sum_le_sum fun v _ => three_le_deg hL hle6 v
      omega
    have hsb_eq : sb = ∑ v ∈ H9 S', deg L v + ∑ v ∈ Out, deg L v := by
      dsimp only [sb]
      rw [← sum_deg_eq_sum_card L]
      have h1 : H9 S' ∪ Out = univ := union_sdiff_of_subset (subset_univ _)
      rw [← h1, sum_union disjoint_sdiff]
    have hU7_le10 : U7.card ≤ 10 := hOut_card ▸ card_le_card (filter_subset _ _)
    omega
  · have hsb82 : sb = 82 := by omega
    have h56 : n5 + 3 * n6 ≤ 1 := by omega
    have hge4 : ∀ v : Fin 13, 4 ≤ deg L v := four_le_deg_of_n5_3n6_le_one hL hle6 h56
    set U6 := Out.filter (fun v => 6 ≤ deg S' v)
    have hU6_ge6 : 6 ≤ U6.card := by
      have hsub : N10 ⊆ (H9 S').erase h10 ∪ U6 := fun w hw => by
        have hw' := (mem_filter.mp hw).2
        have hw6 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.1 hsum86 hh10eq
        by_cases hwH : w ∈ H9 S'
        · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw6⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hh10H, hk3] at hle; omega
    have hsum_Out : 6 * U6.card + 4 * (10 - U6.card) ≤ ∑ v ∈ Out, deg L v := by
      have hsp : ∑ v ∈ Out, deg L v = ∑ v ∈ U6, deg L v + ∑ v ∈ Out \ U6, deg L v := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      rw [hsp]
      have hs6 : 6 * U6.card ≤ ∑ v ∈ U6, deg L v := by
        calc 6 * U6.card = ∑ _v ∈ U6, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ U6, deg L v := sum_le_sum fun v hv => (mem_filter.mp hv).2.trans (hdeg_mono v)
      have hs4 : 4 * (10 - U6.card) ≤ ∑ v ∈ Out \ U6, deg L v := by
        have hc : (Out \ U6).card = 10 - U6.card := by
          rw [card_sdiff_of_subset (filter_subset _ _), hOut_card]
        rw [← hc]
        calc 4 * (Out \ U6).card = ∑ _v ∈ Out \ U6, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ Out \ U6, deg L v := sum_le_sum fun v _ => hge4 v
      omega
    have hsb_eq : sb = ∑ v ∈ H9 S', deg L v + ∑ v ∈ Out, deg L v := by
      dsimp only [sb]
      rw [← sum_deg_eq_sum_card L]
      have h1 : H9 S' ∪ Out = univ := union_sdiff_of_subset (subset_univ _)
      rw [← h1, sum_union disjoint_sdiff]
    have hU6_le10 : U6.card ≤ 10 := hOut_card ▸ card_le_card (filter_subset _ _)
    omega

lemma packing_on_10_verts {L : Space} (hL : IsLinSpace L) {W : Block} (hW : W.card = 10) :
    let B5 := (L.filter (fun b => b.card = 5)).filter (fun b => b ⊆ W)
    let B6 := (L.filter (fun b => b.card = 6)).filter (fun b => b ⊆ W)
    let B4 := (L.filter (fun b => b.card = 4)).filter (fun b => b ⊆ W)
    B5.card ≤ 2 ∧
    (B5.card = 2 → B4.card = 0) ∧
    (1 ≤ B6.card → B4.card ≤ 1) := by
  intro B5 B6 B4
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt2
    have h3 : 3 ≤ B5.card := by omega
    obtain ⟨X, hX⟩ := card_pos.mp (by omega : 0 < B5.card)
    have hrest := card_erase_of_mem hX
    have h2 : 1 < (B5.erase X).card := by omega
    obtain ⟨Y, hY, Z, hZ, hYZ⟩ := one_lt_card.mp h2
    have hY' := mem_erase.mp hY; have hZ' := mem_erase.mp hZ
    have hXc : X.card = 5 := (mem_filter.mp (mem_filter.mp hX).1).2
    have hYc : Y.card = 5 := (mem_filter.mp (mem_filter.mp hY'.2).1).2
    have hZc : Z.card = 5 := (mem_filter.mp (mem_filter.mp hZ'.2).1).2
    have hXY : (X ∩ Y).card ≤ 1 :=
      hL.hinter X (mem_filter.mp (mem_filter.mp hX).1).1 Y (mem_filter.mp (mem_filter.mp hY'.2).1).1 hY'.1.symm
    have hXZ : (X ∩ Z).card ≤ 1 :=
      hL.hinter X (mem_filter.mp (mem_filter.mp hX).1).1 Z (mem_filter.mp (mem_filter.mp hZ'.2).1).1 hZ'.1.symm
    have hYZi : (Y ∩ Z).card ≤ 1 :=
      hL.hinter Y (mem_filter.mp (mem_filter.mp hY'.2).1).1 Z (mem_filter.mp (mem_filter.mp hZ'.2).1).1 hYZ
    have hXYu : 9 ≤ (X ∪ Y).card := by have := card_union_add_card_inter X Y; omega
    have hZint : ((X ∪ Y) ∩ Z).card ≤ 2 := by
      have hsub : (X ∪ Y) ∩ Z ⊆ (X ∩ Z) ∪ (Y ∩ Z) := by
        intro x hx; simp only [mem_inter, mem_union] at hx ⊢; tauto
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hXYZ : 12 ≤ ((X ∪ Y) ∪ Z).card := by have := card_union_add_card_inter (X ∪ Y) Z; omega
    have hsubW : (X ∪ Y) ∪ Z ⊆ W :=
      union_subset (union_subset (mem_filter.mp hX).2 (mem_filter.mp hY'.2).2) (mem_filter.mp hZ'.2).2
    have := card_le_card hsubW
    omega
  · intro hB5_2
    by_contra hB4_ne
    obtain ⟨Q, hQ⟩ := card_pos.mp (by omega : 0 < B4.card)
    obtain ⟨X, Y, hXY, hB5eq⟩ := card_eq_two.mp hB5_2
    have hX : X ∈ B5 := hB5eq.symm ▸ mem_insert_self X {Y}
    have hY : Y ∈ B5 := hB5eq.symm ▸ mem_insert_of_mem (mem_singleton_self Y)
    have hXc : X.card = 5 := (mem_filter.mp (mem_filter.mp hX).1).2
    have hYc : Y.card = 5 := (mem_filter.mp (mem_filter.mp hY).1).2
    have hQc : Q.card = 4 := (mem_filter.mp (mem_filter.mp hQ).1).2
    have hXL := (mem_filter.mp (mem_filter.mp hX).1).1
    have hYL := (mem_filter.mp (mem_filter.mp hY).1).1
    have hQL := (mem_filter.mp (mem_filter.mp hQ).1).1
    have hQX : (Q ∩ X).card ≤ 1 := hL.hinter Q hQL X hXL (fun h => by rw [h] at hQc; omega)
    have hQY : (Q ∩ Y).card ≤ 1 := hL.hinter Q hQL Y hYL (fun h => by rw [h] at hQc; omega)
    have hXYi : (X ∩ Y).card ≤ 1 := hL.hinter X hXL Y hYL hXY
    have hXYu : 9 ≤ (X ∪ Y).card := by have := card_union_add_card_inter X Y; omega
    have hsubW : X ∪ Y ⊆ W := union_subset (mem_filter.mp hX).2 (mem_filter.mp hY).2
    have hQsub : Q ⊆ (Q ∩ X) ∪ (Q ∩ Y) ∪ (W \ (X ∪ Y)) := by
      intro v hv
      have hvW : v ∈ W := (mem_filter.mp hQ).2 hv
      by_cases hvX : v ∈ X
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv, hvX⟩))
      · by_cases hvY : v ∈ Y
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv, hvY⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hvW, fun h => by rcases mem_union.mp h with h | h <;> contradiction⟩)
    have hdiff : (W \ (X ∪ Y)).card ≤ 1 := by rw [card_sdiff_of_subset hsubW, hW]; omega
    have hle : Q.card ≤ (Q ∩ X).card + (Q ∩ Y).card + (W \ (X ∪ Y)).card :=
      (card_le_card hQsub).trans ((card_union_le _ _).trans (by
        have := card_union_le (Q ∩ X) (Q ∩ Y); omega))
    omega
  · intro hB6_1
    by_contra hgt1
    obtain ⟨B, hB⟩ := card_pos.mp hB6_1
    obtain ⟨Q1, hQ1, Q2, hQ2, hQ12⟩ := one_lt_card.mp (by omega : 1 < B4.card)
    have hBL := (mem_filter.mp (mem_filter.mp hB).1).1
    have hBc : B.card = 6 := (mem_filter.mp (mem_filter.mp hB).1).2
    have hQ1L := (mem_filter.mp (mem_filter.mp hQ1).1).1
    have hQ1c : Q1.card = 4 := (mem_filter.mp (mem_filter.mp hQ1).1).2
    have hQ2L := (mem_filter.mp (mem_filter.mp hQ2).1).1
    have hQ2c : Q2.card = 4 := (mem_filter.mp (mem_filter.mp hQ2).1).2
    have h1B : (Q1 ∩ B).card ≤ 1 := hL.hinter Q1 hQ1L B hBL (fun h => by rw [h] at hQ1c; omega)
    have h2B : (Q2 ∩ B).card ≤ 1 := hL.hinter Q2 hQ2L B hBL (fun h => by rw [h] at hQ2c; omega)
    have h12 : (Q1 ∩ Q2).card ≤ 1 := hL.hinter Q1 hQ1L Q2 hQ2L hQ12
    have hs1 : 3 ≤ (Q1 \ B).card := by
      have := card_sdiff_add_card_inter Q1 B; omega
    have hs2 : 3 ≤ (Q2 \ B).card := by
      have := card_sdiff_add_card_inter Q2 B; omega
    have hsub1 : Q1 \ B ⊆ W \ B := sdiff_subset_sdiff (mem_filter.mp hQ1).2 Subset.rfl
    have hsub2 : Q2 \ B ⊆ W \ B := sdiff_subset_sdiff (mem_filter.mp hQ2).2 Subset.rfl
    have hWB : (W \ B).card = 4 := by rw [card_sdiff_of_subset (mem_filter.mp hB).2, hW, hBc]
    have hu4 : ((Q1 \ B) ∪ (Q2 \ B)).card ≤ 4 := hWB ▸ card_le_card (union_subset hsub1 hsub2)
    have hint2 : 2 ≤ ((Q1 \ B) ∩ (Q2 \ B)).card := by
      have := card_union_add_card_inter (Q1 \ B) (Q2 \ B); omega
    have hsubi : (Q1 \ B) ∩ (Q2 \ B) ⊆ Q1 ∩ Q2 := by
      intro x hx; simp only [mem_inter, mem_sdiff] at hx ⊢; exact ⟨hx.1.1, hx.2.1⟩
    have := card_le_card hsubi
    omega

lemma elim_case_10_10_10 {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hk3 : (H9 S').card = 3)
    (hc10 : ((H9 S').filter (fun v => deg S' v = 10)).card = 3) : False := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hall10 : ∀ h ∈ H9 S', deg S' h = 10 := by
    have heq : (H9 S').filter (fun v => deg S' v = 10) = H9 S' :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro h hh
    have hmem : h ∈ (H9 S').filter (fun v => deg S' v = 10) := heq.symm ▸ hh
    exact (mem_filter.mp hmem).2
  have hsum87_L : ∑ b ∈ L, b.card ≤ 87 := by
    have := sum_card_le_of_le6 hL hle6; omega
  have hsum_sdiff := sum_card_sub_add_two_sdiff hL hS'L
  have hsum87 : ∑ b ∈ S', b.card ≤ 87 := by omega
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H9 S', h ∈ e := by
    intro e he; have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds hL hS'L hnot hmin hsum87 huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  obtain ⟨_, hg_pair⟩ := g2_card_lower_bounds hinterS' hvc
  have hsdeg : 24 ≤ ∑ h ∈ H9 S', deg (E2 S') h := by
    calc 24 = 8 * (H9 S').card := by rw [hk3]
      _ = ∑ _h ∈ H9 S', 8 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ H9 S', deg (E2 S') h := sum_le_sum fun h hh => by
          have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h
          have := hall10 h hh; omega
  rw [hk3] at hg_pair
  have hn2_ge21 : 21 ≤ (E2 L).card := by
    have hmono : (E2 S').card ≤ (E2 L).card :=
      card_le_card fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
    omega
  have hmir := miracle_identity hL hle6
  set sb := ∑ b ∈ L, b.card
  set n2 := (E2 L).card
  set n3 := (L.filter (fun b => b.card = 3)).card
  set n4 := (L.filter (fun b => b.card = 4)).card
  set n5 := (L.filter (fun b => b.card = 5)).card
  set n6 := (L.filter (fun b => b.card = 6)).card
  have hsb_le83 : sb ≤ 83 := by omega
  -- First show 82 <= ∑_{S'} |b| (otherwise (6,10) dead => sb >= 84 > 83!)
  have hS'_ge82 : 82 ≤ ∑ b ∈ S', b.card := by
    by_contra hlt82
    have h81 : ∑ b ∈ S', b.card ≤ 81 := by omega
    obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < (H9 S').card)
    have hh0_10 : deg S' h0 = 10 := hall10 h0 hh0
    have hg8 : 8 ≤ deg (E2 S') h0 := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h0; omega
    set Out : Block := univ \ H9 S'
    have hOut_card : Out.card = 10 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hk3]
    set U7 := Out.filter (fun v => 7 ≤ deg S' v)
    set N0 := univ.filter (fun w => w ≠ h0 ∧ ({h0, w} : Block) ∈ E2 S')
    have hN0c : N0.card = deg (E2 S') h0 := g2_nbr_card_eq_deg h0
    have hsub : N0 ⊆ (H9 S').erase h0 ∪ U7 := fun w hw => by
      have hw' := (mem_filter.mp hw).2
      have hw7 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.2.1 h81 hh0_10
      by_cases hwH : w ∈ H9 S'
      · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw7⟩)
    have hU7_ge6 : 6 ≤ U7.card := by
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hh0, hk3] at hle; omega
    have hdeg_mono : ∀ v : Fin 13, deg S' v ≤ deg L v := fun v =>
      card_le_card fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    have hsb_eq : sb = ∑ v ∈ H9 S', deg L v + ∑ v ∈ U7, deg L v + ∑ v ∈ Out \ U7, deg L v := by
      dsimp only [sb]
      rw [← sum_deg_eq_sum_card L]
      have h1 : H9 S' ∪ Out = univ := union_sdiff_of_subset (subset_univ _)
      have h2 : U7 ∪ (Out \ U7) = Out := union_sdiff_of_subset (filter_subset _ Out)
      have hs1 : ∑ v ∈ H9 S', deg L v + ∑ v ∈ Out, deg L v = ∑ v : Fin 13, deg L v := by
        rw [← sum_union disjoint_sdiff, h1]
      have hs2 : ∑ v ∈ U7, deg L v + ∑ v ∈ Out \ U7, deg L v = ∑ v ∈ Out, deg L v := by
        rw [← sum_union disjoint_sdiff, h2]
      omega
    have hH30 : 30 ≤ ∑ v ∈ H9 S', deg L v := by
      calc 30 = ∑ _v ∈ H9 S', 10 := by rw [sum_const, smul_eq_mul, hk3]
        _ ≤ ∑ v ∈ H9 S', deg L v := sum_le_sum fun v hv => (hall10 v hv).symm.trans_le (hdeg_mono v)
    have hU7_42 : 7 * U7.card ≤ ∑ v ∈ U7, deg L v := by
      calc 7 * U7.card = ∑ _v ∈ U7, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U7, deg L v := sum_le_sum fun v hv => (mem_filter.mp hv).2.trans (hdeg_mono v)
    have hW_3 : 3 * (10 - U7.card) ≤ ∑ v ∈ Out \ U7, deg L v := by
      have hc : (Out \ U7).card = 10 - U7.card := by rw [card_sdiff_of_subset (filter_subset _ _), hOut_card]
      rw [← hc]
      calc 3 * (Out \ U7).card = ∑ _v ∈ Out \ U7, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Out \ U7, deg L v := sum_le_sum fun v _ => three_le_deg hL hle6 v
    have hU7_10 : U7.card ≤ 10 := hOut_card ▸ card_le_card (filter_subset _ _)
    omega
  -- Therefore S' = L!
  have hS'_eq_L : S' = L := by
    have h0 : (L \ S').card = 0 := by omega
    have hemp := card_eq_zero.mp h0
    exact Subset.antisymm hS'L (sdiff_eq_empty_iff_subset.mp hemp)
  have hmir24 : n2 + n5 + 3 * n6 ≤ 24 := by omega
  have hdegL10 : ∀ h ∈ H9 S', deg L h = 10 := fun h hh => hS'_eq_L ▸ hall10 h hh
  -- Classify each h ∈ H9 S': sum (|b| - 2) = 2 => no 5/6-blocks, either (deg_E2=9, 1 quad, 0 triples) or (deg_E2=8, 0 quads, 2 triples)
  have hH_struct : ∀ h ∈ H9 S',
      (∀ b ∈ inc L h, b.card ≤ 4) ∧
      ((deg (E2 L) h = 9 ∧ deg (L.filter (fun b => b.card = 3)) h = 0 ∧ deg (L.filter (fun b => b.card = 4)) h = 1) ∨
       (deg (E2 L) h = 8 ∧ deg (L.filter (fun b => b.card = 3)) h = 2 ∧ deg (L.filter (fun b => b.card = 4)) h = 0)) := by
    intro h hh
    have h10 := hdegL10 h hh
    have hsum12 := sum_inc_card_sub_one_eq_12 hL h
    have hex2 : ∑ b ∈ inc L h, (b.card - 2) = 2 := by
      have hpt : ∀ b ∈ inc L h, b.card - 1 = (b.card - 2) + 1 := fun b hb => by
        have := hL.hcard b (mem_filter.mp hb).1; omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum12
      change (∑ b ∈ inc L h, (b.card - 2)) + deg L h = 12 at hsum12
      omega
    have hle4 : ∀ b ∈ inc L h, b.card ≤ 4 := by
      intro b hb; by_contra h5
      have hge3 : 3 ≤ b.card - 2 := by omega
      have hle2 : b.card - 2 ≤ 2 := (single_le_sum (fun _ _ => Nat.zero_le _) hb).trans_eq hex2
      omega
    have hpt34 : ∀ b ∈ inc L h, b.card - 2 =
        (if b.card = 3 then 1 else 0) + (if b.card = 4 then 2 else 0) := by
      intro b hb; have hlo := hL.hcard b (mem_filter.mp hb).1; have hhi := hle4 b hb
      interval_cases b.card <;> decide
    rw [sum_congr rfl hpt34, sum_add_distrib, ← card_filter, sum_ite, sum_const_zero, add_zero,
      sum_const, smul_eq_mul] at hex2
    have hf3 : ((inc L h).filter (fun b => b.card = 3)).card = deg (L.filter (fun b => b.card = 3)) h := by
      congr 1; ext b; simp only [inc, mem_filter]; tauto
    have hf4 : ((inc L h).filter (fun b => b.card = 4)).card = deg (L.filter (fun b => b.card = 4)) h := by
      congr 1; ext b; simp only [inc, mem_filter]; tauto
    rw [hf3, hf4] at hex2
    have hL3_eq : deg (L3 L) h = deg (L.filter (fun b => b.card = 3)) h + deg (L.filter (fun b => b.card = 4)) h := by
      have hdisj : Disjoint (inc (L.filter (fun b => b.card = 3)) h) (inc (L.filter (fun b => b.card = 4)) h) := by
        rw [disjoint_left]; intro b hb1 hb2
        have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
        have h2 := (mem_filter.mp (mem_filter.mp hb2).1).2; omega
      have hun : inc (L.filter (fun b => b.card = 3)) h ∪ inc (L.filter (fun b => b.card = 4)) h = inc (L3 L) h := by
        ext b; simp only [mem_union, inc, L3, mem_filter]
        constructor
        · rintro (⟨⟨hbL, h3⟩, hhb⟩ | ⟨⟨hbL, h4⟩, hhb⟩) <;> exact ⟨⟨hbL, by omega⟩, hhb⟩
        · rintro ⟨⟨hbL, h3⟩, hhb⟩
          have h4 := hle4 b (mem_filter.mpr ⟨hbL, hhb⟩)
          by_cases heq3 : b.card = 3
          · exact Or.inl ⟨⟨hbL, heq3⟩, hhb⟩
          · exact Or.inr ⟨⟨hbL, by omega⟩, hhb⟩
      rw [deg, ← hun, card_union_of_disjoint hdisj]; rfl
    have hE2 := deg_eq_E2_add_L3 hL.hcard h
    refine ⟨hle4, ?_⟩
    by_cases hd4 : deg (L.filter (fun b => b.card = 4)) h = 1
    · left; omega
    · right; omega
  set T9 := (H9 S').filter (fun h => deg (E2 L) h = 9)
  set T8 := (H9 S').filter (fun h => deg (E2 L) h = 8)
  have hT_sum : T9.card + T8.card = 3 := by
    have hdisj : Disjoint T9 T8 := by
      rw [disjoint_left]; intro h h1 h2
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
    have hun : T9 ∪ T8 = H9 S' := by
      ext h; simp only [T9, T8, mem_union, mem_filter]
      constructor
      · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
      · intro hh; rcases (hH_struct h hh).2 with ⟨h9, _, _⟩ | ⟨h8, _, _⟩
        · exact Or.inl ⟨hh, h9⟩
        · exact Or.inr ⟨hh, h8⟩
    rw [← card_union_of_disjoint hdisj, hun, hk3]
  -- Exact E_in bound: 24 + T9.card <= n2 + e_in, and 2*T8.card <= n3 + (3 - e_in)
  set Ein := (E2 L).filter (fun e => e ⊆ H9 S')
  have hEin_le3 : Ein.card ≤ 3 := by
    have hinter_in : ∀ a ∈ Ein, ∀ b ∈ Ein, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
      hL.hinter a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
    have h1 := sum_pairs_in_subset hinter_in (H9 S')
    have hpt : ∀ e ∈ Ein, (e ∩ H9 S').card * ((e ∩ H9 S').card - 1) = 2 := fun e he => by
      rw [inter_eq_left.mpr (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm, hk3] at h1
    omega
  have hsum_E2 : ∑ h ∈ H9 S', deg (E2 L) h = 24 + T9.card := by
    have hpt : ∀ h ∈ H9 S', deg (E2 L) h = 8 + if deg (E2 L) h = 9 then 1 else 0 := fun h hh => by
      rcases (hH_struct h hh).2 with ⟨h9, _, _⟩ | ⟨h8, _, _⟩
      · simp [h9]
      · simp [h8]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, hk3, ← card_filter]
  have hn2_ein : 24 + T9.card ≤ n2 + Ein.card := by
    have hvcL : ∀ e ∈ E2 L, ∃ h ∈ H9 S', h ∈ e := fun e he => hvc e (hS'_eq_L.symm ▸ he)
    have hdc : ∑ h ∈ H9 S', deg (E2 L) h = n2 + Ein.card := by
      have h1 : ∑ h ∈ H9 S', deg (E2 L) h = ∑ e ∈ E2 L, (e ∩ H9 S').card := by
        calc ∑ h ∈ H9 S', deg (E2 L) h
            = ∑ h ∈ H9 S', ∑ e ∈ E2 L, (if h ∈ e then 1 else 0) := by
              refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
          _ = ∑ e ∈ E2 L, ∑ h ∈ H9 S', (if h ∈ e then 1 else 0) := sum_comm
          _ = ∑ e ∈ E2 L, (e ∩ H9 S').card := by
              refine sum_congr rfl fun e _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
      have hunE : Ein ∪ (E2 L \ Ein) = E2 L := union_sdiff_of_subset (filter_subset _ (E2 L))
      have hsumE : ∑ e ∈ Ein, (e ∩ H9 S').card + ∑ e ∈ E2 L \ Ein, (e ∩ H9 S').card =
          ∑ e ∈ E2 L, (e ∩ H9 S').card := by rw [← sum_union disjoint_sdiff, hunE]
      have ha : ∑ e ∈ Ein, (e ∩ H9 S').card = 2 * Ein.card := by
        rw [sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2,
          (mem_filter.mp (mem_filter.mp he).1).2], sum_const, smul_eq_mul, mul_comm]
      have hb : ∑ e ∈ E2 L \ Ein, (e ∩ H9 S').card = (E2 L \ Ein).card := by
        have hpt : ∀ e ∈ E2 L \ Ein, (e ∩ H9 S').card = 1 := fun e he => by
          have he' := mem_sdiff.mp he; obtain ⟨h, hh, hhe⟩ := hvcL e he'.1
          have hge1 : 1 ≤ (e ∩ H9 S').card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhe, hh⟩⟩
          have hlt2 : (e ∩ H9 S').card < 2 := by
            by_contra hge2
            have he2 := (mem_filter.mp he'.1).2
            have heq : e ∩ H9 S' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
            exact he'.2 (mem_filter.mpr ⟨he'.1, fun x hx => (mem_inter.mp (heq.symm ▸ hx)).2⟩)
          omega
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
      have hsp : Ein.card + (E2 L \ Ein).card = n2 := by
        rw [← card_union_of_disjoint disjoint_sdiff, hunE]
      omega
    omega
  have hn3_ein : 2 * T8.card ≤ n3 + (3 - Ein.card) := by
    set L3_3 := L.filter (fun b => b.card = 3)
    have hsum3 : ∑ b ∈ L3_3, (b ∩ H9 S').card = 2 * T8.card := by
      calc ∑ b ∈ L3_3, (b ∩ H9 S').card
          = ∑ b ∈ L3_3, ∑ h ∈ H9 S', (if h ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
        _ = ∑ h ∈ H9 S', ∑ b ∈ L3_3, (if h ∈ b then 1 else 0) := sum_comm
        _ = ∑ h ∈ H9 S', deg L3_3 h := by
            refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
        _ = 2 * T8.card := by
            have hpt : ∀ h ∈ H9 S', deg L3_3 h = if deg (E2 L) h = 8 then 2 else 0 := fun h hh => by
              rcases (hH_struct h hh).2 with ⟨h9, h3, _⟩ | ⟨h8, h3, _⟩
              · simp [h9, h3]
              · simp [h8, h3]
            rw [sum_congr rfl hpt, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    have hpairs_tot : ∑ b ∈ Ein ∪ L3_3, (b ∩ H9 S').card * ((b ∩ H9 S').card - 1) ≤ 6 := by
      have h1 := sum_pairs_in_subset (S := Ein ∪ L3_3) (fun a ha b hb hne => by
        have haL : a ∈ L := by
          rcases mem_union.mp ha with h | h
          · exact (mem_filter.mp (mem_filter.mp h).1).1
          · exact (mem_filter.mp h).1
        have hbL : b ∈ L := by
          rcases mem_union.mp hb with h | h
          · exact (mem_filter.mp (mem_filter.mp h).1).1
          · exact (mem_filter.mp h).1
        exact hL.hinter a haL b hbL hne) (H9 S')
      rw [hk3] at h1; exact h1
    have hdisj : Disjoint Ein L3_3 := by
      rw [disjoint_left]; intro b h1 h2
      have c2 := (mem_filter.mp (mem_filter.mp h1).1).2; have c3 := (mem_filter.mp h2).2; omega
    rw [sum_union hdisj] at hpairs_tot
    have hEin_p : ∑ b ∈ Ein, (b ∩ H9 S').card * ((b ∩ H9 S').card - 1) = 2 * Ein.card := by
      rw [sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2,
        (mem_filter.mp (mem_filter.mp he).1).2], sum_const, smul_eq_mul, mul_comm]
    have h3_p : ∀ b ∈ L3_3, 2 * ((b ∩ H9 S').card) ≤
        2 + (b ∩ H9 S').card * ((b ∩ H9 S').card - 1) := by
      intro b _
      have hle3 : (b ∩ H9 S').card ≤ 3 := (card_le_card inter_subset_right).trans_eq hk3
      interval_cases (b ∩ H9 S').card <;> decide
    have hs := sum_le_sum h3_p
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hsum3] at hs
    have hL33_c : L3_3.card = n3 := rfl
    omega
  -- Packing on W = univ \ H9 S' (W.card = 10)
  set W : Block := univ \ H9 S'
  have hW_card : W.card = 10 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hk3]
  obtain ⟨hW5, hW54, hW64⟩ := packing_on_10_verts hL hW_card
  have hB5_eq : (L.filter (fun b => b.card = 5)).filter (fun b => b ⊆ W) =
      L.filter (fun b => b.card = 5) := by
    refine filter_true_of_mem fun b hb x hxb => mem_sdiff.mpr ⟨mem_univ x, fun hxH => ?_⟩
    have hle4 := (hH_struct x hxH).1 b (mem_filter.mpr ⟨(mem_filter.mp hb).1, hxb⟩)
    have h5 := (mem_filter.mp hb).2; omega
  have hB6_eq : (L.filter (fun b => b.card = 6)).filter (fun b => b.card = 6 ∧ b ⊆ W) =
      L.filter (fun b => b.card = 6) := by
    refine filter_true_of_mem fun b hb => ⟨(mem_filter.mp hb).2, fun x hxb =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxH => ?_⟩⟩
    have hle4 := (hH_struct x hxH).1 b (mem_filter.mpr ⟨(mem_filter.mp hb).1, hxb⟩)
    have h6 := (mem_filter.mp hb).2; omega
  have hB6_eq' : (L.filter (fun b => b.card = 6)).filter (fun b => b ⊆ W) =
      L.filter (fun b => b.card = 6) := by
    refine filter_true_of_mem fun b hb x hxb => mem_sdiff.mpr ⟨mem_univ x, fun hxH => ?_⟩
    have hle4 := (hH_struct x hxH).1 b (mem_filter.mpr ⟨(mem_filter.mp hb).1, hxb⟩)
    have h6 := (mem_filter.mp hb).2; omega
  rw [hB5_eq] at hW5 hW54
  rw [hB6_eq'] at hW64
  set B4W := (L.filter (fun b => b.card = 4)).filter (fun b => b ⊆ W)
  have hB4W_ge : n4 - T9.card ≤ B4W.card := by
    set B4H := (L.filter (fun b => b.card = 4)) \ B4W
    have hsp : n4 = B4W.card + B4H.card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
    have hB4H_sub : B4H ⊆ T9.biUnion (fun h => inc (L.filter (fun b => b.card = 4)) h) := by
      intro b hb
      have hb' := mem_sdiff.mp hb
      have hnotW : ¬ b ⊆ W := fun h => hb'.2 (mem_filter.mpr ⟨hb'.1, h⟩)
      rw [subset_iff] at hnotW; push Not at hnotW
      obtain ⟨h, hhb, hhnotW⟩ := hnotW
      have hhH : h ∈ H9 S' := by
        by_contra hnot; exact hhnotW (mem_sdiff.mpr ⟨mem_univ h, hnot⟩)
      have hhT9 : h ∈ T9 := by
        refine mem_filter.mpr ⟨hhH, ?_⟩
        rcases (hH_struct h hhH).2 with ⟨h9, _, _⟩ | ⟨_, _, h40⟩
        · exact h9
        · have hpos : 0 < deg (L.filter (fun b => b.card = 4)) h :=
            card_pos.mpr ⟨b, mem_filter.mpr ⟨hb'.1, hhb⟩⟩
          omega
      exact mem_biUnion.mpr ⟨h, hhT9, mem_filter.mpr ⟨hb'.1, hhb⟩⟩
    have hB4H_le : B4H.card ≤ T9.card := by
      calc B4H.card ≤ (T9.biUnion (fun h => inc (L.filter (fun b => b.card = 4)) h)).card :=
            card_le_card hB4H_sub
        _ ≤ ∑ h ∈ T9, deg (L.filter (fun b => b.card = 4)) h := card_biUnion_le
        _ ≤ ∑ _h ∈ T9, 1 := sum_le_sum fun h hh => by
            rcases (hH_struct h (mem_filter.mp hh).1).2 with ⟨_, _, h41⟩ | ⟨h8, _, _⟩
            · omega
            · have := (mem_filter.mp hh).2; omega
        _ = T9.card := by rw [sum_const, smul_eq_mul, mul_one]
    omega
  -- Exact pair & block count equations!
  have h156 := sum_pairs_eq_156 hL
  have hpt_p : ∀ b ∈ L, b.card * (b.card - 1) =
      (if b.card = 2 then 2 else 0) + (if b.card = 3 then 6 else 0) +
      (if b.card = 4 then 12 else 0) + (if b.card = 5 then 20 else 0) +
      (if b.card = 6 then 30 else 0) := by
    intro b hb; have hlo := hL.hcard b hb; have hhi := hle6 b hb
    interval_cases b.card <;> decide
  have hsum_p := sum_congr rfl hpt_p
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hsum_p
  rw [h156] at hsum_p
  have hpt_c : ∀ b ∈ L, (1 : ℕ) =
      (if b.card = 2 then 1 else 0) + (if b.card = 3 then 1 else 0) +
      (if b.card = 4 then 1 else 0) + (if b.card = 5 then 1 else 0) +
      (if b.card = 6 then 1 else 0) := by
    intro b hb; have hlo := hL.hcard b hb; have hhi := hle6 b hb
    interval_cases b.card <;> decide
  have hsum_c := sum_congr rfl hpt_c
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at hsum_c
  have hp_eq : 156 = n2 * 2 + n3 * 6 + n4 * 12 + n5 * 20 + n6 * 30 := by
    have h2 : (L.filter (fun b => b.card = 2)).card = n2 := rfl
    have h3 : (L.filter (fun b => b.card = 3)).card = n3 := rfl
    have h4 : (L.filter (fun b => b.card = 4)).card = n4 := rfl
    have h5 : (L.filter (fun b => b.card = 5)).card = n5 := rfl
    have h6 : (L.filter (fun b => b.card = 6)).card = n6 := rfl
    omega
  have hc_eq : L.card = n2 + n3 + n4 + n5 + n6 := by
    have h2 : (L.filter (fun b => b.card = 2)).card = n2 := rfl
    have h3 : (L.filter (fun b => b.card = 3)).card = n3 := rfl
    have h4 : (L.filter (fun b => b.card = 4)).card = n4 := rfl
    have h5 : (L.filter (fun b => b.card = 5)).card = n5 := rfl
    have h6 : (L.filter (fun b => b.card = 6)).card = n6 := rfl
    omega
  have hn5_le2 : n5 ≤ 2 := hW5
  have h54' : n5 = 2 → B4W.card = 0 := hW54
  have h64' : 1 ≤ n6 → B4W.card ≤ 1 := hW64
  have hn6_le1 : n6 ≤ 1 := by omega
  have hclean : ∀ a2 a3 a4 a5 a6 t9 t8 ein b4w : ℕ,
      156 = a2 * 2 + a3 * 6 + a4 * 12 + a5 * 20 + a6 * 30 →
      a2 + a3 + a4 + a5 + a6 ≤ 32 →
      a2 + a5 + 3 * a6 ≤ 24 →
      t9 + t8 = 3 → ein ≤ 3 →
      24 + t9 ≤ a2 + ein →
      2 * t8 ≤ a3 + (3 - ein) →
      a4 - t9 ≤ b4w →
      a5 ≤ 2 → a6 ≤ 1 →
      (a5 = 2 → b4w = 0) →
      (1 ≤ a6 → b4w ≤ 1) → False := by
    intro a2 a3 a4 a5 a6 t9 t8 ein b4w _ _ _ _ _ _ _ _ _ _ _ _
    interval_cases a5 <;> interval_cases a6 <;> omega
  exact hclean n2 n3 n4 n5 n6 T9.card T8.card Ein.card B4W.card
    hp_eq (hc_eq ▸ hL32) hmir24 hT_sum hEin_le3 hn2_ein hn3_ein hB4W_ge hn5_le2 hn6_le1 h54' h64' 

lemma elim_case_H10_empty {L S' : Space} (hL : IsLinSpace L)
    (hle6 : ∀ b ∈ L, b.card ≤ 6) (hL32 : L.card ≤ 32)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    (hc9 : ((H9 S').filter (fun v => deg S' v = 9)).card = (H9 S').card)
    (hk4 : 4 ≤ (H9 S').card) (hk7 : (H9 S').card ≤ 7) : False := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hsum87_L : ∑ b ∈ L, b.card ≤ 87 := by
    have := sum_card_le_of_le6 hL hle6; omega
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := by
    have := sum_card_sub_add_two_sdiff hL hS'L; omega
  have hsum87 : ∑ b ∈ S', b.card ≤ 87 := hsum_le.trans hsum87_L
  set A : Block := H9 S'
  have hall9 : ∀ h ∈ A, deg S' h = 9 := by
    have heq : A.filter (fun v => deg S' v = 9) = A :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro h hh
    have hmem : h ∈ A.filter (fun v => deg S' v = 9) := heq.symm ▸ hh
    exact (mem_filter.mp hmem).2
  set B : Block := (univ \ A).filter (fun v => deg S' v = 8)
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]; intro v hvA hvB; exact (mem_sdiff.mp (mem_filter.mp hvB).1).2 hvA
  -- Every G'-neighbor of h ∈ A lies in (A.erase h) ∪ B; every G'-neighbor of x ∈ B lies in A!
  have hAnbr : ∀ h ∈ A, ∀ w : Fin 13, w ≠ h → ({h, w} : Block) ∈ E2 S' → w ∈ A.erase h ∪ B := by
    intro h hh w hwh he
    have hw8 := (kempe_pair_bounds hL hS'L hnot hmin hsum87 hwh.symm (mem_filter.mp he).1).2.2.1 (hall9 h hh)
    by_cases hwA : w ∈ A
    · exact mem_union_left _ (mem_erase.mpr ⟨hwh, hwA⟩)
    · have hwlt9 : deg S' w < 9 := by
        by_contra hge9; exact hwA (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwA⟩, by omega⟩)
  have hBnbr : ∀ x ∈ B, ∀ w : Fin 13, w ≠ x → ({x, w} : Block) ∈ E2 S' → w ∈ A := by
    intro x hx w hwx he
    exact (kempe_pair_bounds hL hS'L hnot hmin hsum87 hwx.symm (mem_filter.mp he).1).2.1 (mem_filter.mp hx).2
  -- Hence 7 ≤ A.card + B.card, and 3 * A.card + 2 * B.card ≤ (E2 S').card!
  have hAB_ge7 : 7 ≤ A.card + B.card := by
    obtain ⟨h, hh⟩ := card_pos.mp (by omega : 0 < A.card)
    have hg6 : 6 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; have := hall9 h hh; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hsub : N ⊆ A.erase h ∪ B := fun w hw => by
      have hw' := (mem_filter.mp hw).2; exact hAnbr h hh w hw'.1 hw'.2
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hh] at hle; omega
  have hE2_lb : 3 * A.card + 2 * B.card ≤ (E2 S').card := by
    have hdc : ∑ v ∈ A ∪ B, deg (E2 S') v ≤ 2 * (E2 S').card := by
      calc ∑ v ∈ A ∪ B, deg (E2 S') v
          = ∑ v ∈ A ∪ B, ∑ e ∈ E2 S', (if v ∈ e then 1 else 0) := by
            refine sum_congr rfl fun v _ => ?_; rw [deg, inc, card_filter]
        _ = ∑ e ∈ E2 S', ∑ v ∈ A ∪ B, (if v ∈ e then 1 else 0) := sum_comm
        _ = ∑ e ∈ E2 S', (e ∩ (A ∪ B)).card := by
            refine sum_congr rfl fun e _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
        _ ≤ ∑ _e ∈ E2 S', 2 := sum_le_sum fun e he =>
            (card_le_card inter_subset_left).trans_eq (mem_filter.mp he).2
        _ = 2 * (E2 S').card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [sum_union hAB_disj] at hdc
    have hA6 : 6 * A.card ≤ ∑ v ∈ A, deg (E2 S') v := by
      calc 6 * A.card = ∑ _v ∈ A, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ A, deg (E2 S') v := sum_le_sum fun v hv => by
            have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' v; have := hall9 v hv; omega
    have hB4 : 4 * B.card ≤ ∑ v ∈ B, deg (E2 S') v := by
      calc 4 * B.card = ∑ _v ∈ B, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B, deg (E2 S') v := sum_le_sum fun v hv => by
            have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' v
            have := (mem_filter.mp hv).2; omega
    omega
  have hn2_ge : (E2 S').card ≤ (E2 L).card :=
    card_le_card fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hmir := miracle_identity hL hle6
  set sb := ∑ b ∈ L, b.card
  set n5 := (L.filter (fun b => b.card = 5)).card
  set n6 := (L.filter (fun b => b.card = 6)).card
  set W : Block := univ \ (A ∪ B)
  have hAB_le13 : A.card + B.card ≤ 13 := by
    rw [← card_union_of_disjoint hAB_disj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 13)
  have hW_card : W.card = 13 - A.card - B.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_union_of_disjoint hAB_disj]; omega
  have hdeg_mono : ∀ v : Fin 13, deg S' v ≤ deg L v := fun v =>
    card_le_card fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hsb_split : sb = ∑ v ∈ A, deg L v + ∑ v ∈ B, deg L v + ∑ w ∈ W, deg L w := by
    dsimp only [sb]
    rw [← sum_deg_eq_sum_card L]
    have h1 : (A ∪ B) ∪ W = univ := union_sdiff_of_subset (subset_univ _)
    have hs1 : ∑ v ∈ A ∪ B, deg L v + ∑ w ∈ W, deg L w = ∑ v : Fin 13, deg L v := by
      rw [← sum_union disjoint_sdiff, h1]
    rw [sum_union hAB_disj] at hs1
    omega
  have hsumA : 9 * A.card ≤ ∑ v ∈ A, deg L v := by
    calc 9 * A.card = ∑ _v ∈ A, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ A, deg L v := sum_le_sum fun v hv => (hall9 v hv).symm.trans_le (hdeg_mono v)
  have hsumB : 8 * B.card ≤ ∑ v ∈ B, deg L v := by
    calc 8 * B.card = ∑ _v ∈ B, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ B, deg L v := sum_le_sum fun v hv => (mem_filter.mp hv).2.symm.trans_le (hdeg_mono v)
  have hsumW3 : 3 * W.card ≤ ∑ w ∈ W, deg L w := by
    calc 3 * W.card = ∑ _w ∈ W, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W, deg L w := sum_le_sum fun w _ => three_le_deg hL hle6 w
  -- Eliminate A.card + B.card >= 8!
  have hAB_eq7 : A.card + B.card = 7 := by
    by_contra hne7
    have hAB8 : 8 ≤ A.card + B.card := by omega
    -- omega forces A.card = 4, B.card = 4, sb = 83, n5 + 3 * n6 <= 1!
    have h56 : n5 + 3 * n6 ≤ 1 := by omega
    have hge4 := four_le_deg_of_n5_3n6_le_one hL hle6 h56
    have hsumW4 : 4 * W.card ≤ ∑ w ∈ W, deg L w := by
      calc 4 * W.card = ∑ _w ∈ W, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ W, deg L w := sum_le_sum fun w _ => hge4 w
    omega
  -- Now A.card + B.card = 7, so EVERY h ∈ A has deg_{E2 S'}(h) = 6, ALL pairs in A × (A ∪ B) are in E2 S',
  -- and deg_{E2 L}(h) = 6, deg_{L3 L}(h) = 3 (all 3-blocks)!
  have hA_exact : ∀ h ∈ A,
      (∀ w ∈ A.erase h ∪ B, ({h, w} : Block) ∈ E2 S') ∧
      deg (E2 L) h = 6 ∧ deg (L3 L) h = 3 := by
    intro h hh
    have hg6 : 6 ≤ deg (E2 S') h := by
      have := two_mul_deg_le_twelve_add_deg_E2 h2S' hinterS' h; have := hall9 h hh; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hsub : N ⊆ A.erase h ∪ B := fun w hw => by
      have hw' := (mem_filter.mp hw).2; exact hAnbr h hh w hw'.1 hw'.2
    have hTcard : (A.erase h ∪ B).card = 6 := by
      rw [card_union_of_disjoint (hAB_disj.mono_left (erase_subset h A)), card_erase_of_mem hh]; omega
    have hNle6 : N.card ≤ 6 := (card_le_card hsub).trans_eq hTcard
    have hNeq : N = A.erase h ∪ B := eq_of_subset_of_card_le hsub (by omega)
    have hE2S'_6 : deg (E2 S') h = 6 := by omega
    have hL3S'_3 : deg (L3 S') h = 3 := by
      have := deg_eq_E2_add_L3 h2S' h; have := hall9 h hh; omega
    have hE2L_ge6 : 6 ≤ deg (E2 L) h := hE2S'_6 ▸ card_le_card fun e he =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L (mem_filter.mp (mem_filter.mp he).1).1,
        (mem_filter.mp (mem_filter.mp he).1).2⟩, (mem_filter.mp he).2⟩
    have hL3L_ge3 : 3 ≤ deg (L3 L) h := hL3S'_3 ▸ card_le_card fun e he =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L (mem_filter.mp (mem_filter.mp he).1).1,
        (mem_filter.mp (mem_filter.mp he).1).2⟩, (mem_filter.mp he).2⟩
    have h12 := deg_E2_add_two_L3_le_12 hL.hcard hL.hinter h
    exact ⟨fun w hw => (mem_filter.mp (hNeq.symm ▸ hw)).2.2, by omega, by omega⟩
  -- The sets inc (L3 L) h (h ∈ A) are pairwise disjoint => 3 * A.card <= (L3 L).card!
  have hLA_disj : Set.PairwiseDisjoint (A : Set (Fin 13)) (fun h => inc (L3 L) h) := by
    intro h1 hh1 h2 hh2 hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1' := mem_filter.mp hb1; have h2' := mem_filter.mp hb2
    have heE2 : ({h1, h2} : Block) ∈ E2 S' :=
      (hA_exact h1 (mem_coe.mp hh1)).1 h2 (mem_union_left _ (mem_erase.mpr ⟨hne.symm, mem_coe.mp hh2⟩))
    have heq := unique_block_of_pair hL hne (mem_filter.mp h1'.1).1 (hS'L (mem_filter.mp heE2).1)
      h1'.2 h2'.2 (mem_insert_self h1 {h2}) (mem_insert_of_mem (mem_singleton_self h2))
    have h3 := (mem_filter.mp h1'.1).2; have h2c := (mem_filter.mp heE2).2
    rw [heq] at h3; omega
  set LA : Space := A.biUnion (fun h => inc (L3 L) h)
  have hLA_card : LA.card = 3 * A.card := by
    have hdeg3 : ∀ h ∈ A, (inc (L3 L) h).card = 3 := fun h hh => (hA_exact h hh).2.2
    rw [card_biUnion hLA_disj, sum_congr rfl hdeg3, sum_const, smul_eq_mul, mul_comm]
  have hLA_sub : LA ⊆ L3 L := by
    intro b hb; obtain ⟨_, _, hb'⟩ := mem_biUnion.mp hb; exact (mem_filter.mp hb').1
  have hL3_ge : 3 * A.card ≤ (L3 L).card := hLA_card ▸ card_le_card hLA_sub
  have hspL := space_card_eq_E2_add_L3 hL.hcard
  -- Forces A.card = 4 and B.card = 3!
  have hA4 : A.card = 4 := by omega
  have hB3 : B.card = 3 := by omega
  -- Now count the 18 ordered pairs in B × W!
  set RL3 : Space := L3 L \ LA
  set RE2 : Space := E2 L \ E2 S'
  have hE2S'_sub : E2 S' ⊆ E2 L := fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hR_sum : RL3.card + RE2.card ≤ 2 := by
    have h1 : (L3 L).card = LA.card + RL3.card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hLA_sub]
    have h2 : (E2 L).card = (E2 S').card + RE2.card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hE2S'_sub]
    omega
  -- Every (u, w) ∈ B × W is covered by a block in RL3 ∪ RE2!
  have hBW_cov : ∀ u ∈ B, ∀ w ∈ W, ∃ e ∈ RL3 ∪ RE2, u ∈ e ∧ w ∈ e := by
    intro u huB w hwW
    have huw : u ≠ w := fun h => (mem_sdiff.mp hwW).2 (mem_union_right _ (h ▸ huB))
    obtain ⟨e, heL, hue, hwe⟩ := hL.hcover u w huw
    refine ⟨e, ?_, hue, hwe⟩
    by_cases h3 : 3 ≤ e.card
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, h3⟩, fun heLA => ?_⟩)
      obtain ⟨h, hhA, hbh⟩ := mem_biUnion.mp heLA
      have hhe : h ∈ e := (mem_filter.mp hbh).2
      have hhu : h ≠ u := fun h' => (Finset.disjoint_left.mp hAB_disj hhA (h' ▸ huB))
      have heE2 : ({h, u} : Block) ∈ E2 S' := (hA_exact h hhA).1 u (mem_union_right _ huB)
      have heq := unique_block_of_pair hL hhu heL (hS'L (mem_filter.mp heE2).1)
        hhe hue (mem_insert_self h {u}) (mem_insert_of_mem (mem_singleton_self u))
      have h2c := (mem_filter.mp heE2).2
      rw [heq] at h3; omega
    · have he2 : e.card = 2 := by have := hL.hcard e heL; omega
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, fun heS' => ?_⟩)
      have heq : e = {u, w} := (eq_of_subset_of_card_le (fun x hx => by
        rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (by rw [he2, card_pair huw])).symm
      have hwA : w ∈ A := hBnbr u huB w huw.symm (heq ▸ heS')
      exact (mem_sdiff.mp hwW).2 (mem_union_left _ hwA)
  -- Double count B × W pairs via RL3 ∪ RE2!
  have h18_le : 18 ≤ ∑ e ∈ RL3 ∪ RE2, (e ∩ B).card * (e ∩ W).card := by
    have hsub : B ×ˢ W ⊆ (RL3 ∪ RE2).biUnion (fun e => (e ∩ B) ×ˢ (e ∩ W)) := by
      intro p hp
      obtain ⟨huB, hwW⟩ := mem_product.mp hp
      obtain ⟨e, heR, hue, hwe⟩ := hBW_cov p.1 huB p.2 hwW
      exact mem_biUnion.mpr ⟨e, heR, mem_product.mpr ⟨mem_inter.mpr ⟨hue, huB⟩, mem_inter.mpr ⟨hwe, hwW⟩⟩⟩
    calc 18 = (B ×ˢ W).card := by rw [card_product, hB3, hW_card, hA4, hB3]
      _ ≤ ((RL3 ∪ RE2).biUnion (fun e => (e ∩ B) ×ˢ (e ∩ W))).card := card_le_card hsub
      _ ≤ ∑ e ∈ RL3 ∪ RE2, ((e ∩ B) ×ˢ (e ∩ W)).card := card_biUnion_le
      _ = ∑ e ∈ RL3 ∪ RE2, (e ∩ B).card * (e ∩ W).card := by
          refine sum_congr rfl fun e _ => card_product _ _
  have hR_disj : Disjoint RL3 RE2 := by
    rw [disjoint_left]; intro e h1 h2
    have c3 := (mem_filter.mp (mem_sdiff.mp h1).1).2
    have c2 := (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
  rw [sum_union hR_disj] at h18_le
  have hBW_disj : Disjoint B W := by
    rw [disjoint_left]; intro v hvB hvW; exact (mem_sdiff.mp hvW).2 (mem_union_right _ hvB)
  have hE2_1 : ∀ e ∈ RE2, (e ∩ B).card * (e ∩ W).card ≤ 1 := by
    intro e he
    have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
    have hsum : (e ∩ B).card + (e ∩ W).card ≤ 2 := by
      rw [← card_union_of_disjoint (hBW_disj.mono inter_subset_right inter_subset_right)]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq he2
    have hle1 : (e ∩ B).card ≤ 2 := by omega
    interval_cases (e ∩ B).card <;> omega
  have hL3_9 : ∀ e ∈ RL3, (e ∩ B).card * (e ∩ W).card ≤ 9 := by
    intro e he
    have he6 : e.card ≤ 6 := hle6 e (mem_filter.mp (mem_sdiff.mp he).1).1
    have hsum : (e ∩ B).card + (e ∩ W).card ≤ 6 := by
      rw [← card_union_of_disjoint (hBW_disj.mono inter_subset_right inter_subset_right)]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans he6
    have hb3 : (e ∩ B).card ≤ 3 := hB3 ▸ card_le_card inter_subset_right
    interval_cases (e ∩ B).card <;> omega
  have hsum_ub : ∑ e ∈ RL3, (e ∩ B).card * (e ∩ W).card ≤ 9 * RL3.card := by
    calc ∑ e ∈ RL3, (e ∩ B).card * (e ∩ W).card ≤ ∑ _e ∈ RL3, 9 := sum_le_sum hL3_9
      _ = 9 * RL3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_e2 : ∑ e ∈ RE2, (e ∩ B).card * (e ∩ W).card ≤ RE2.card := by
    calc ∑ e ∈ RE2, (e ∩ B).card * (e ∩ W).card ≤ ∑ _e ∈ RE2, 1 := sum_le_sum hE2_1
      _ = RE2.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hRL3_2 : RL3.card = 2 := by omega
  have hRE2_0 : RE2.card = 0 := by omega
  obtain ⟨X, Y, hXY, hR2eq⟩ := card_eq_two.mp hRL3_2
  have hX : X ∈ RL3 := hR2eq.symm ▸ mem_insert_self X {Y}
  have hY : Y ∈ RL3 := hR2eq.symm ▸ mem_insert_of_mem (mem_singleton_self Y)
  have hX9 : (X ∩ B).card * (X ∩ W).card = 9 := by
    have h1 := hL3_9 X hX; have h2 := hL3_9 Y hY
    rw [hR2eq, sum_pair hXY] at h18_le; omega
  have hY9 : (Y ∩ B).card * (Y ∩ W).card = 9 := by
    have h1 := hL3_9 X hX; have h2 := hL3_9 Y hY
    rw [hR2eq, sum_pair hXY] at h18_le; omega
  have hXB3 : (X ∩ B).card = 3 := by
    have he6 : X.card ≤ 6 := hle6 X (mem_filter.mp (mem_sdiff.mp hX).1).1
    have hsum : (X ∩ B).card + (X ∩ W).card ≤ 6 := by
      rw [← card_union_of_disjoint (hBW_disj.mono inter_subset_right inter_subset_right)]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans he6
    have hb3 : (X ∩ B).card ≤ 3 := hB3 ▸ card_le_card inter_subset_right
    interval_cases (X ∩ B).card <;> omega
  have hYB3 : (Y ∩ B).card = 3 := by
    have he6 : Y.card ≤ 6 := hle6 Y (mem_filter.mp (mem_sdiff.mp hY).1).1
    have hsum : (Y ∩ B).card + (Y ∩ W).card ≤ 6 := by
      rw [← card_union_of_disjoint (hBW_disj.mono inter_subset_right inter_subset_right)]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans he6
    have hb3 : (Y ∩ B).card ≤ 3 := hB3 ▸ card_le_card inter_subset_right
    interval_cases (Y ∩ B).card <;> omega
  have hBX : B ⊆ X := fun v hv =>
    (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (X ∩ B).card)).symm ▸ hv)).1
  have hBY : B ⊆ Y := fun v hv =>
    (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (Y ∩ B).card)).symm ▸ hv)).1
  have hBXY : B ⊆ X ∩ Y := subset_inter hBX hBY
  have h3le1 : 3 ≤ (X ∩ Y).card := hB3 ▸ card_le_card hBXY
  have hinterXY := hL.hinter X (mem_filter.mp (mem_sdiff.mp hX).1).1 Y (mem_filter.mp (mem_sdiff.mp hY).1).1 hXY
  omega

theorem close_h1 (L : Space)
    (hcard : ∀ a ∈ L, 2 ≤ a.card)
    (hinter : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcover : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle6 : ∀ b ∈ L, b.card ≤ 6)
    (hL32 : L.card ≤ 32)
    (hcone : ∀ v₀ : Fin 13, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      31 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hL : IsLinSpace L := ⟨hcard, hinter, hcover⟩
  rw [← colorable_iff_subtype]
  by_contra hnotL
  obtain ⟨S', hS'L, hnot, hmin⟩ := exists_min_uncolorable hnotL
  have hk3 := h9_card_ge_three hL hle6 hL32 hcone hS'L hnot hmin
  rcases h9_ge3_cases hL hle6 hL32 hS'L hnot hmin hk3 with
    ⟨hk, hc11⟩ | ⟨hk, hc10, hc11⟩ | ⟨hk, hc10⟩ | ⟨hc9, hk4, hk7⟩
  · exact elim_case_11_11_11 hL hle6 hL32 hS'L hnot hmin hk hc11
  · exact elim_case_11_10_10 hL hle6 hL32 hS'L hnot hmin hk hc10 hc11
  · exact elim_case_10_10_10 hL hle6 hL32 hS'L hnot hmin hk hc10
  · exact elim_case_H10_empty hL hle6 hL32 hS'L hnot hmin hc9 hk4 hk7

end E19H1Close

end

/- ## Section 5: Main Solution for `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1` -/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro L hsize hlin hcov hle6 _ hL32 _ _ _ hcone
  exact E19H1Close.close_h1 L hsize hlin hcov hle6 hL32 hcone
