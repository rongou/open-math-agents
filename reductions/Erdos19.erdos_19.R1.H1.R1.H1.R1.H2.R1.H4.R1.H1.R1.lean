import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
# Analytic Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1`

Analytically reduces the `n = 12` low-block-count core (`19 ≤ L.card ≤ 35`, `b_max ≤ 5`)
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1` by exporting reusable `Fin 12`
Kempe Rule 1 + Hall star-extension machinery (`E19H4H1Kempe`) and closing unconditionally inside `main`:

1. **Kempe Rule 1 & Block-Count Bounds (`E19H4H1Kempe.kempe_edge_rule1_12`)**:
   - On any minimal non-`12`-colorable core `S' ⊆ L` with `∑_{b ∈ S'} |b| ≤ 85`, kills `(7, 7)`
     2-edges so `H_8 := {v : 8 ≤ deg_{S'}(v)}` is a vertex cover of `G_2(S')`, and yields sharp
     neighbor-degree and all-triples block-count lower bounds.
2. **Unconditional Hall Star-Extension (`E19H4H1Kempe.extend_one_star_12`, `color_two_stars_of_s3_le12`,
   `extend_second_star_deg9_le3_common`)**:
   - Extends `E19Wave5.pair_color_le2_of_n_le_cutoff` across any single star unconditionally,
     forcing `2 ≤ |H_8|` everywhere in `H1`, and handles two stars whenever `|L_3(S')| ≤ 12`
     or `deg_{S'}(h_2) = 9` with `≤ 3` common 2-neighbors.
3. **Three or more 5-blocks (`E19H4H1Kempe.close_n5_ge_3`)**:
   - Proves `n_5 ≤ 3` by inclusion-exclusion, and closes `n_5 = 3` by showing the three 5-blocks
     form a triangle covering `Fin 12`, forcing `deg_{S'}(v) ≤ 7` for all `v`, contradicting `2 ≤ |H_8|`.
4. **Entire cone-free low-block regime `19 ≤ L.card ≤ 27` (`E19H4H1Kempe.close_card_le_27`)**:
   - Closes all `19 ≤ L.card ≤ 27` unconditionally via `|H_8| ≥ 3` linear arithmetic elimination
     (using `5 * n_2 + 3 * n_3 + 66 = 6 * |L| + 4 * n_5` and `4 * |W| ≤ s_W + 1` for `n_5 ≤ 2`)
     and `|H_8| = 2` reduction to `(L3 S').card ≤ 12` or `∑ |b| ≤ 71`.
5. **Full-support all-triples with `17 ≤ |L_{≥3}|` (`E19H4H1Kempe.close_all_triples_ge_17`)**:
   - Closes all full-support all-triples spaces with `|L_{≥3}| ∈ {17, 18, 19, 20}` (`L.card ≤ 32`).

Splits the surviving `28 ≤ L.card ≤ 35`, `n_5 ≤ 2` core into four clean, disjoint sub-leaves:
- `H1`: Small-support / cone-vertex low-block core (`28 ≤ L.card ≤ 35`, `n_5 ≤ 2`, `|⋃ L_{≥3}| ≤ 11`);
- `H2`: Full-support `b_max = 5` low-block core (`28 ≤ L.card ≤ 35`, `1 ≤ n_5 ≤ 2`, `|⋃ L_{≥3}| = 12`);
- `H3`: Full-support `b_max = 4` low-block core (`28 ≤ L.card ≤ 35`, `b_max = 4`, `|⋃ L_{≥3}| = 12`);
- `H4`: Full-support all-triples `|L_{≥3}| = 16` core (`L.card = 34`, `|L_{≥3}| = 16`, `b_max = 3`, `|⋃ L_{≥3}| = 12`).
-/

section

open Finset
open scoped Classical

namespace E19H4H1Kempe

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private structure IsLinSpace (L : Space) : Prop where
  hcard : ∀ a ∈ L, 2 ≤ a.card
  hinter : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcover : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e

private def IsProper (S : Space) (c : Block → Fin 12) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

private def Colorable (S : Space) : Prop :=
  ∃ c : Block → Fin 12, IsProper S c

private def inc (S : Space) (v : Fin 12) : Space := S.filter (fun b => v ∈ b)
private def deg (S : Space) (v : Fin 12) : ℕ := (inc S v).card
private def bdeg (S : Space) (a : Block) : ℕ :=
  ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
private def L3 (S : Space) : Space := S.filter (fun b => 3 ≤ b.card)
private def E2 (S : Space) : Space := S.filter (fun b => b.card = 2)
private def H8 (S : Space) : Block := univ.filter (fun v => 8 ≤ deg S v)

/- ## Section 1: Minimal Core, Degree Identities, and Volume Identities on `Fin 12` -/

private lemma colorable_iff_subtype {L : Space} :
    Colorable L ↔
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun A => c A.1, fun A B hne hint =>
      hc A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h)) hint⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun b => if hb : b ∈ L then c ⟨b, hb⟩ else ⟨0, by omega⟩, fun a ha b hb hne hint => by
      simp only [dif_pos ha, dif_pos hb]
      exact hc ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (congrArg Subtype.val h)) hint⟩

private lemma exists_min_uncolorable {L : Space} (hnot : ¬ Colorable L) :
    ∃ S' ⊆ L, ¬ Colorable S' ∧ ∀ e ∈ S', Colorable (S'.erase e) := by
  have haux : ∀ m : ℕ, ∀ S : Space, S.card ≤ m → S ⊆ L → ¬ Colorable S →
      ∃ S' ⊆ S, ¬ Colorable S' ∧ ∀ e ∈ S', Colorable (S'.erase e) := by
    intro m
    induction m with
    | zero =>
      intro S hm _ hSnot
      exfalso; apply hSnot
      refine ⟨fun _ => ⟨0, by omega⟩, fun a ha => ?_⟩
      have hpos : 0 < S.card := card_pos.mpr ⟨a, ha⟩
      omega
    | succ m ih =>
      intro S hm hSL hSnot
      by_cases hmin : ∀ e ∈ S, Colorable (S.erase e)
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

private lemma pair_eq_block_of_card_le_one {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {i j : Fin 12} (hij : i ≠ j) {a b : Block}
    (ha : a ∈ S) (hb : b ∈ S) (hia : i ∈ a) (hja : j ∈ a) (hib : i ∈ b) (hjb : j ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := by
    intro x hx; rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    calc 2 = ({i, j} : Block).card := (card_pair hij).symm
      _ ≤ (a ∩ b).card := card_le_card hsub
  have := hinter a ha b hb hne
  omega

private lemma unique_block_of_pair {L : Space} (hL : IsLinSpace L) {i j : Fin 12} (hij : i ≠ j)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L) (hia : i ∈ a) (hja : j ∈ a) (hib : i ∈ b) (hjb : j ∈ b) :
    a = b :=
  pair_eq_block_of_card_le_one hL.hinter hij ha hb hia hja hib hjb

private lemma biUnion_inc_erase {L : Space} (hL : IsLinSpace L) (v : Fin 12) :
    (inc L v).biUnion (fun b => b.erase v) = univ.erase v := by
  ext w; simp only [mem_biUnion, inc, mem_filter, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨b, _, hwne, _⟩; exact hwne
  · intro hwne
    obtain ⟨b, hbL, hvb, hwb⟩ := hL.hcover v w hwne.symm
    exact ⟨b, ⟨hbL, hvb⟩, hwne, hwb⟩

private lemma pairwiseDisjoint_inc_erase {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 12) :
    ((inc S v : Set Block)).PairwiseDisjoint (fun b => b.erase v) := by
  intro a ha b hb hne
  rw [Function.onFun, disjoint_left]
  intro w hwa hwb
  have ha' := mem_filter.mp (mem_coe.mp ha)
  have hb' := mem_filter.mp (mem_coe.mp hb)
  have hwa' := mem_erase.mp hwa
  have hwb' := mem_erase.mp hwb
  exact hne (pair_eq_block_of_card_le_one hinter hwa'.1.symm ha'.1 hb'.1 ha'.2 hwa'.2 hb'.2 hwb'.2)

private lemma sum_inc_card_sub_one_eq_11 {L : Space} (hL : IsLinSpace L) (v : Fin 12) :
    ∑ b ∈ inc L v, (b.card - 1) = 11 := by
  have h1 : ∑ b ∈ inc L v, (b.erase v).card = ((inc L v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hL.hinter v)).symm
  rw [biUnion_inc_erase hL v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
  have h2 : ∑ b ∈ inc L v, (b.erase v).card = ∑ b ∈ inc L v, (b.card - 1) :=
    sum_congr rfl fun b hb => card_erase_of_mem (mem_filter.mp hb).2
  omega

private lemma sum_inc_card_sub_one_le_11 {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 12) :
    ∑ b ∈ inc S v, (b.card - 1) ≤ 11 := by
  have h1 : ∑ b ∈ inc S v, (b.erase v).card = ((inc S v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hinter v)).symm
  have hsub : (inc S v).biUnion (fun b => b.erase v) ⊆ univ.erase v := by
    intro w hw; obtain ⟨b, _, hwb⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, mem_univ w⟩
  have hle : ((inc S v).biUnion (fun b => b.erase v)).card ≤ 11 := by
    calc ((inc S v).biUnion (fun b => b.erase v)).card
        ≤ (univ.erase v).card := card_le_card hsub
      _ = 11 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have h2 : ∑ b ∈ inc S v, (b.erase v).card = ∑ b ∈ inc S v, (b.card - 1) :=
    sum_congr rfl fun b hb => card_erase_of_mem (mem_filter.mp hb).2
  omega

private lemma sum_pairs_in_subset {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (U : Block) :
    ∑ b ∈ S, (b ∩ U).card * ((b ∩ U).card - 1) ≤ U.card * (U.card - 1) := by
  have hpt : ∀ v ∈ U, ∑ b ∈ inc S v, ((b ∩ U).card - 1) ≤ U.card - 1 := by
    intro v hv
    have hdisj : ((inc S v : Set Block)).PairwiseDisjoint (fun b => (b ∩ U).erase v) := by
      intro a ha b hb hne
      rw [Function.onFun, disjoint_left]
      intro w hwa hwb
      have hwa' := mem_erase.mp hwa; have hwb' := mem_erase.mp hwb
      have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
      exact hne (pair_eq_block_of_card_le_one hinter hwa'.1.symm ha'.1 hb'.1
        ha'.2 (mem_inter.mp hwa'.2).1 hb'.2 (mem_inter.mp hwb'.2).1)
    have h1 : ∑ b ∈ inc S v, ((b ∩ U).erase v).card =
        ((inc S v).biUnion (fun b => (b ∩ U).erase v)).card := (card_biUnion hdisj).symm
    have hsub : (inc S v).biUnion (fun b => (b ∩ U).erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨b, _, hwb⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, (mem_inter.mp (mem_erase.mp hwb).2).2⟩
    have h2 : ∑ b ∈ inc S v, ((b ∩ U).erase v).card = ∑ b ∈ inc S v, ((b ∩ U).card - 1) :=
      sum_congr rfl fun b hb => card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2, hv⟩)
    calc ∑ b ∈ inc S v, ((b ∩ U).card - 1)
        = ((inc S v).biUnion (fun b => (b ∩ U).erase v)).card := h2.symm.trans h1
      _ ≤ (U.erase v).card := card_le_card hsub
      _ = U.card - 1 := card_erase_of_mem hv
  calc ∑ b ∈ S, (b ∩ U).card * ((b ∩ U).card - 1)
      = ∑ b ∈ S, ∑ v ∈ b ∩ U, ((b ∩ U).card - 1) := by
        refine sum_congr rfl fun b _ => ?_; rw [sum_const, smul_eq_mul]
    _ = ∑ b ∈ S, ∑ v ∈ U, (if v ∈ b then (b ∩ U).card - 1 else 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter]; congr 1; ext x; simp [and_comm]
    _ = ∑ v ∈ U, ∑ b ∈ S, (if v ∈ b then (b ∩ U).card - 1 else 0) := sum_comm
    _ = ∑ v ∈ U, ∑ b ∈ inc S v, ((b ∩ U).card - 1) := by
        refine sum_congr rfl fun v _ => ?_; rw [inc, sum_filter]
    _ ≤ ∑ _v ∈ U, (U.card - 1) := sum_le_sum hpt
    _ = U.card * (U.card - 1) := by rw [sum_const, smul_eq_mul]

private lemma bdeg_le_sum_deg_sub_one {S : Space} (a : Block) (ha : a ∈ S) :
    bdeg S a ≤ ∑ v ∈ a, (deg S v - 1) := by
  have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion (fun v => (inc S v).erase a) := by
    intro b hb
    have hb' := mem_filter.mp hb
    obtain ⟨v, hv⟩ := hb'.2
    rw [mem_inter] at hv
    exact mem_biUnion.mpr ⟨v, hv.1, mem_erase.mpr ⟨(mem_erase.mp hb'.1).1,
      mem_filter.mpr ⟨(mem_erase.mp hb'.1).2, hv.2⟩⟩⟩
  calc bdeg S a
      ≤ (a.biUnion (fun v => (inc S v).erase a)).card := card_le_card hsub
    _ ≤ ∑ v ∈ a, ((inc S v).erase a).card := card_biUnion_le
    _ = ∑ v ∈ a, (deg S v - 1) :=
        sum_congr rfl fun v hv => card_erase_of_mem (mem_filter.mpr ⟨ha, hv⟩)

private lemma sum_deg_eq_sum_card (S : Space) :
    ∑ v : Fin 12, deg S v = ∑ b ∈ S, b.card := by
  calc ∑ v : Fin 12, deg S v
      = ∑ v : Fin 12, ∑ b ∈ S, (if v ∈ b then 1 else 0) := by
        refine sum_congr rfl fun v _ => ?_; rw [deg, inc, card_filter]
    _ = ∑ b ∈ S, ∑ v : Fin 12, (if v ∈ b then 1 else 0) := sum_comm
    _ = ∑ b ∈ S, b.card := by
        refine sum_congr rfl fun b _ => ?_; simp

private lemma space_card_eq_E2_add_L3 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card) :
    S.card = (E2 S).card + (L3 S).card := by
  have hdisj : Disjoint (E2 S) (L3 S) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp hb1).2; have h2' := (mem_filter.mp hb2).2; omega
  have hun : E2 S ∪ L3 S = S := by
    ext b; simp only [E2, L3, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, by omega⟩
  rw [← card_union_of_disjoint hdisj, hun]

private lemma deg_eq_E2_add_L3 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card) (v : Fin 12) :
    deg S v = deg (E2 S) v + deg (L3 S) v := by
  have hdisj : Disjoint (inc (E2 S) v) (inc (L3 S) v) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have h2' := (mem_filter.mp (mem_filter.mp hb2).1).2; omega
  have hun : inc (E2 S) v ∪ inc (L3 S) v = inc S v := by
    ext b; simp only [inc, E2, L3, mem_union, mem_filter]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩) <;> exact ⟨h, hv⟩
    · rintro ⟨hb, hv⟩; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
  rw [deg, deg, deg, ← card_union_of_disjoint hdisj, hun]

private lemma deg_E2_add_two_L3_le_11 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 12) :
    deg (E2 S) v + 2 * deg (L3 S) v ≤ 11 := by
  have h11 := sum_inc_card_sub_one_le_11 hinter v
  have hdisj : Disjoint (inc (E2 S) v) (inc (L3 S) v) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have h2' := (mem_filter.mp (mem_filter.mp hb2).1).2; omega
  have hun : inc (E2 S) v ∪ inc (L3 S) v = inc S v := by
    ext b; simp only [inc, E2, L3, mem_union, mem_filter]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩) <;> exact ⟨h, hv⟩
    · rintro ⟨hb, hv⟩; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
  have hsum_split : ∑ b ∈ inc S v, (b.card - 1) =
      ∑ b ∈ inc (E2 S) v, (b.card - 1) + ∑ b ∈ inc (L3 S) v, (b.card - 1) := by
    rw [← hun, sum_union hdisj]
  have hE2 : deg (E2 S) v ≤ ∑ b ∈ inc (E2 S) v, (b.card - 1) := by
    calc deg (E2 S) v = ∑ _b ∈ inc (E2 S) v, 1 := by rw [deg, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ b ∈ inc (E2 S) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  have hL3 : 2 * deg (L3 S) v ≤ ∑ b ∈ inc (L3 S) v, (b.card - 1) := by
    calc 2 * deg (L3 S) v = ∑ _b ∈ inc (L3 S) v, 2 := by rw [deg, sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ inc (L3 S) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  omega

private lemma two_mul_deg_le_11_add_deg_E2 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 12) :
    2 * deg S v ≤ 11 + deg (E2 S) v := by
  have h1 := deg_eq_E2_add_L3 h2 v
  have h2' := deg_E2_add_two_L3_le_11 h2 hinter v
  omega

private lemma deg_add_deg_L3_le_11 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 12) :
    deg S v + deg (L3 S) v ≤ 11 := by
  have h1 := deg_eq_E2_add_L3 h2 v
  have h2' := deg_E2_add_two_L3_le_11 h2 hinter v
  omega

private lemma deg_L3_le_five_of_mem_E2 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {e : Block} (he : e ∈ E2 S) {v : Fin 12} (hv : v ∈ e) :
    deg (L3 S) v ≤ 5 := by
  have hg1 : 1 ≤ deg (E2 S) v := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  have h11 := deg_E2_add_two_L3_le_11 h2 hinter v
  omega

private lemma identities_12 {L : Space} (hL : IsLinSpace L) (hle5 : ∀ b ∈ L, b.card ≤ 5) :
    let n2 := (L.filter fun a => a.card = 2).card
    let n3 := (L.filter fun a => a.card = 3).card
    let n4 := (L.filter fun a => a.card = 4).card
    let n5 := (L.filter fun a => a.card = 5).card
    n2 + n3 + n4 + n5 = L.card ∧
    n2 + 3 * n3 + 6 * n4 + 10 * n5 = 66 ∧
    2 * (∑ a ∈ L, a.card) + n4 + 3 * n5 = 3 * L.card + 66 ∧
    3 * (∑ a ∈ L, a.card) + n2 + n5 = 6 * L.card + 66 ∧
    5 * n2 + 3 * n3 + 66 = 6 * L.card + 4 * n5 := by
  intro n2 n3 n4 n5
  have hsum := E19H4Analytic.sum_choose_two_eq L hL.hcard hL.hinter hL.hcover
  have hc12 : (12 : ℕ).choose 2 = 66 := rfl
  rw [hc12] at hsum
  have hvol := E19H4Analytic.volume_identity_12 L hL.hcard hle5 hL.hinter hL.hcover
  have hcnt : n2 + n3 + n4 + n5 = L.card := by
    have hpt : ∀ a ∈ L,
        (if a.card = 2 then 1 else 0) + (if a.card = 3 then 1 else 0) +
        (if a.card = 4 then 1 else 0) + (if a.card = 5 then 1 else 0) = 1 := by
      intro a ha; have := hL.hcard a ha; have := hle5 a ha; interval_cases a.card <;> decide
    have ht := sum_congr rfl hpt
    simp only [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id] at ht
    exact ht
  have hpairs : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 66 := by
    have hpt : ∀ a ∈ L,
        (if a.card = 2 then 1 else 0) + 3 * (if a.card = 3 then 1 else 0) +
        6 * (if a.card = 4 then 1 else 0) + 10 * (if a.card = 5 then 1 else 0) = a.card.choose 2 := by
      intro a ha; have := hL.hcard a ha; have := hle5 a ha; interval_cases a.card <;> decide
    have ht := sum_congr rfl hpt
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at ht
    rw [hsum] at ht
    exact ht
  have hmir : 3 * (∑ a ∈ L, a.card) + n2 + n5 = 6 * L.card + 66 := by
    have hpt : ∀ a ∈ L,
        3 * a.card + (if a.card = 2 then 1 else 0) + (if a.card = 5 then 1 else 0) =
        6 + a.card.choose 2 := by
      intro a ha; have := hL.hcard a ha; have := hle5 a ha; interval_cases a.card <;> decide
    have ht := sum_congr rfl hpt
    simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, smul_eq_mul, Nat.cast_id] at ht
    rw [hsum, mul_comm L.card 6] at ht
    exact ht
  refine ⟨hcnt, hpairs, hvol, hmir, by omega⟩

private lemma three_le_deg {L : Space} (hL : IsLinSpace L) (hle5 : ∀ b ∈ L, b.card ≤ 5) (v : Fin 12) :
    3 ≤ deg L v := by
  have h11 := sum_inc_card_sub_one_eq_11 hL v
  have hle : ∑ b ∈ inc L v, (b.card - 1) ≤ 4 * deg L v := by
    calc ∑ b ∈ inc L v, (b.card - 1)
        ≤ ∑ _b ∈ inc L v, 4 := sum_le_sum fun b hb => by
          have := hle5 b (mem_filter.mp hb).1; omega
      _ = 4 * deg L v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  omega

private lemma two_5blocks_of_deg_eq_three {L : Space} (hL : IsLinSpace L)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) {v : Fin 12} (hd3 : deg L v ≤ 3) :
    2 ≤ (L.filter fun b => b.card = 5 ∧ v ∈ b).card := by
  have h11 := sum_inc_card_sub_one_eq_11 hL v
  have hle : ∑ b ∈ inc L v, (b.card - 1) ≤
      3 * deg L v + (L.filter fun b => b.card = 5 ∧ v ∈ b).card := by
    have hpt : ∀ b ∈ inc L v, b.card - 1 ≤ 3 + (if b.card = 5 then 1 else 0) := by
      intro b hb; have := hle5 b (mem_filter.mp hb).1
      by_cases h5 : b.card = 5
      · simp [h5]
      · simp [h5]; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm (inc L v).card 3, sum_boole] at hsum
    have hfeq : (inc L v).filter (fun b => b.card = 5) = L.filter (fun b => b.card = 5 ∧ v ∈ b) := by
      ext b; simp only [inc, mem_filter]; tauto
    rw [Nat.cast_id, hfeq] at hsum
    exact hsum
  omega

private lemma sum_deg_lower_of_n5_le_two {L : Space} (hL : IsLinSpace L)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (W : Block) :
    ((L.filter fun b => b.card = 5).card ≤ 1 → 4 * W.card ≤ ∑ v ∈ W, deg L v) ∧
    ((L.filter fun b => b.card = 5).card ≤ 2 → 4 * W.card ≤ (∑ v ∈ W, deg L v) + 1) := by
  have hge3 : ∀ v : Fin 12, 3 ≤ deg L v := three_le_deg hL hle5
  constructor
  · intro hn5
    calc 4 * W.card = ∑ _v ∈ W, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ W, deg L v := sum_le_sum fun v _ => by
          by_contra hlt
          have h2 := two_5blocks_of_deg_eq_three hL hle5 (v := v) (by omega)
          have hsub : L.filter (fun b => b.card = 5 ∧ v ∈ b) ⊆ L.filter (fun b => b.card = 5) :=
            fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩
          have := card_le_card hsub
          omega
  · intro hn5
    set Low := W.filter (fun v => deg L v ≤ 3)
    have hLow_le1 : Low.card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      by_contra hxy
      have hx2 := two_5blocks_of_deg_eq_three hL hle5 (mem_filter.mp hx).2
      have hy2 := two_5blocks_of_deg_eq_three hL hle5 (mem_filter.mp hy).2
      have hxsub : L.filter (fun b => b.card = 5 ∧ x ∈ b) ⊆ L.filter (fun b => b.card = 5) :=
        fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩
      have hysub : L.filter (fun b => b.card = 5 ∧ y ∈ b) ⊆ L.filter (fun b => b.card = 5) :=
        fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩
      have hx_eq : L.filter (fun b => b.card = 5 ∧ x ∈ b) = L.filter (fun b => b.card = 5) :=
        eq_of_subset_of_card_le hxsub (by omega)
      have hy_eq : L.filter (fun b => b.card = 5 ∧ y ∈ b) = L.filter (fun b => b.card = 5) :=
        eq_of_subset_of_card_le hysub (by omega)
      have hcard2 : (L.filter fun b => b.card = 5).card = 2 := by
        have := card_le_card hxsub; omega
      obtain ⟨B1, B2, hB12, hBeq⟩ := card_eq_two.mp hcard2
      have hB1L : B1 ∈ L := (mem_filter.mp (hBeq ▸ mem_insert_self B1 {B2})).1
      have hB2L : B2 ∈ L := (mem_filter.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self B2))).1
      have hxB1 : x ∈ B1 := (mem_filter.mp (hx_eq.symm ▸ (hBeq ▸ mem_insert_self B1 {B2}))).2.2
      have hxB2 : x ∈ B2 := (mem_filter.mp (hx_eq.symm ▸ (hBeq ▸ mem_insert_of_mem (mem_singleton_self B2)))).2.2
      have hyB1 : y ∈ B1 := (mem_filter.mp (hy_eq.symm ▸ (hBeq ▸ mem_insert_self B1 {B2}))).2.2
      have hyB2 : y ∈ B2 := (mem_filter.mp (hy_eq.symm ▸ (hBeq ▸ mem_insert_of_mem (mem_singleton_self B2)))).2.2
      exact hB12 (unique_block_of_pair hL hxy hB1L hB2L hxB1 hyB1 hxB2 hyB2)
    have hpt : ∀ v ∈ W, 4 ≤ deg L v + (if deg L v ≤ 3 then 1 else 0) := by
      intro v _
      have := hge3 v
      by_cases h : deg L v ≤ 3 <;> simp [h] <;> omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm W.card 4, sum_boole, Nat.cast_id] at hsum
    change 4 * W.card ≤ (∑ v ∈ W, deg L v) + Low.card at hsum
    omega

private lemma sum_card_le_of_sub {S' L : Space} (hS'L : S' ⊆ L) :
    ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card :=
  sum_le_sum_of_subset_of_nonneg hS'L fun _ _ _ => Nat.zero_le _

private lemma g2_nbr_card_eq_deg {S' : Space} (v : Fin 12) :
    (univ.filter (fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S')).card = deg (E2 S') v := by
  refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
  · intro w hw
    have hw' := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨hw'.2, mem_insert_self v {w}⟩
  · intro w1 hw1 w2 hw2 heq
    have h1 := (mem_filter.mp hw1).2.1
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

private lemma g2_card_lower_bounds {S' : Space}
    (hinter : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1)
    (hvc : ∀ e ∈ E2 S', ∃ h ∈ H8 S', h ∈ e) :
    ∑ h ∈ H8 S', deg (E2 S') h ≤ 2 * (E2 S').card ∧
    2 * (∑ h ∈ H8 S', deg (E2 S') h) ≤
      2 * (E2 S').card + (H8 S').card * ((H8 S').card - 1) := by
  set Ein := (E2 S').filter (fun e => e ⊆ H8 S')
  set Eout := E2 S' \ Ein
  have hsum_dc : ∑ h ∈ H8 S', deg (E2 S') h = ∑ e ∈ E2 S', (e ∩ H8 S').card := by
    calc ∑ h ∈ H8 S', deg (E2 S') h
        = ∑ h ∈ H8 S', ∑ e ∈ E2 S', (if h ∈ e then 1 else 0) := by
          refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
      _ = ∑ e ∈ E2 S', ∑ h ∈ H8 S', (if h ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ E2 S', (e ∩ H8 S').card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]; congr 1; ext x; simp [and_comm]
  have hun : Ein ∪ Eout = E2 S' := union_sdiff_of_subset (filter_subset _ _)
  have hdisj : Disjoint Ein Eout := disjoint_sdiff
  have hcard_split : Ein.card + Eout.card = (E2 S').card := by
    rw [← card_union_of_disjoint hdisj, hun]
  have hEin_eq : ∑ e ∈ Ein, (e ∩ H8 S').card = 2 * Ein.card := by
    have hpt : ∀ e ∈ Ein, (e ∩ H8 S').card = 2 := by
      intro e he
      have he' := mem_filter.mp he
      rw [inter_eq_left.mpr he'.2]
      exact (mem_filter.mp he'.1).2
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have hEout_eq : ∑ e ∈ Eout, (e ∩ H8 S').card = Eout.card := by
    have hpt : ∀ e ∈ Eout, (e ∩ H8 S').card = 1 := by
      intro e he
      have he' := mem_sdiff.mp he
      have he2 : e.card = 2 := (mem_filter.mp he'.1).2
      obtain ⟨h, hh, hhe⟩ := hvc e he'.1
      have hge1 : 1 ≤ (e ∩ H8 S').card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhe, hh⟩⟩
      have hlt2 : (e ∩ H8 S').card < 2 := by
        by_contra hge2
        have heq : e ∩ H8 S' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hsub : e ⊆ H8 S' := by intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
        exact he'.2 (mem_filter.mpr ⟨he'.1, hsub⟩)
      omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
  have hsum_eq : ∑ h ∈ H8 S', deg (E2 S') h = (E2 S').card + Ein.card := by
    have hsp : ∑ e ∈ Ein, (e ∩ H8 S').card + ∑ e ∈ Eout, (e ∩ H8 S').card =
        ∑ e ∈ E2 S', (e ∩ H8 S').card := by rw [← sum_union hdisj, hun]
    omega
  have hEin_pairs : 2 * Ein.card ≤ (H8 S').card * ((H8 S').card - 1) := by
    have hinter_in : ∀ a ∈ Ein, ∀ b ∈ Ein, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
      hinter a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
    have h1 := sum_pairs_in_subset hinter_in (H8 S')
    have hpt : ∀ e ∈ Ein, (e ∩ H8 S').card * ((e ∩ H8 S').card - 1) = 2 := by
      intro e he
      have he' := mem_filter.mp he
      rw [inter_eq_left.mpr he'.2, (mem_filter.mp he'.1).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  omega

/- ## Section 2: Kempe Rule 1 and Block-Count Bounds on `Fin 12` -/

private lemma min_core_bdeg_ge_12 {S' : Space} (hnot : ¬ Colorable S')
    (hmin : ∀ e ∈ S', Colorable (S'.erase e)) {a : Block} (ha : a ∈ S') :
    12 ≤ bdeg S' a := by
  by_contra hlt
  obtain ⟨c, hc⟩ := hmin a ha
  set used : Finset (Fin 12) := ((S'.erase a).filter fun b => (a ∩ b).Nonempty).image c
  have hused : used.card < 12 := card_image_le.trans_lt (by dsimp only [bdeg] at hlt; omega)
  have hpos : 0 < (univ \ used).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, hγ⟩ := card_pos.mp hpos
  have hγ_not : γ ∉ used := (mem_sdiff.mp hγ).2
  apply hnot
  refine ⟨fun x => if x = a then γ else c x, ?_⟩
  intro x hx y hy hxy hmeet
  by_cases hxa : x = a
  · subst hxa; simp only [↓reduceIte, if_neg hxy.symm]
    intro hEq; apply hγ_not
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.symm, hy⟩, hmeet⟩, hEq.symm⟩
  · by_cases hya : y = a
    · subst hya; simp only [if_neg hxa, ↓reduceIte]
      intro hEq; apply hγ_not
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxa, hx⟩, inter_comm x y ▸ hmeet⟩, hEq⟩
    · simp only [if_neg hxa, if_neg hya]
      exact hc x (mem_erase.mpr ⟨hxa, hx⟩) y (mem_erase.mpr ⟨hya, hy⟩) hxy hmeet

private lemma kempe_color_hits_partner_12 {M : Space} {u v : Fin 12} (_huv : u ≠ v)
    (heM : ({u, v} : Block) ∉ M)
    (hnotcol : ¬ Colorable (insert ({u, v} : Block) M))
    {c : Block → Fin 12} (hc : IsProper M c)
    {γa γb : Fin 12}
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
    let swap : Fin 12 → Fin 12 := fun γ => if γ = γa then γb else if γ = γb then γa else γ
    let c' : Block → Fin 12 := fun P =>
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
    have hzu : z ≠ u := fun h => hfree_u Z hZM (h ▸ hz.2) hcZa
    exact ⟨hne_ab, X, hXM, hcX, huX, Y, hYM, hcY, hvY, z, mem_erase.mpr ⟨hzu, hz.1⟩, Z, hZM, hcZa, hz.2⟩

private lemma kempe_edge_rule1_12 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S')
    (hmin : ∀ e ∈ S', Colorable (S'.erase e))
    {u v : Fin 12} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
    let du := deg S' u
    let dv := deg S' v
    let p := 13 - du
    let q := 13 - dv
    let r := du + dv - 14
    14 ≤ du + dv ∧ du ≤ 11 ∧ dv ≤ 11 ∧
    p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 ∧
    ((∀ b ∈ L, b.card ≤ 3) →
      1 + p * ((q + 3) / 3) + q * ((p + 3) / 3) + 2 * r ≤ S'.card) := by
  intro du dv p q r
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have h12 : 12 ≤ bdeg S' {u, v} := min_core_bdeg_ge_12 hnot hmin heS'
  have hbd : bdeg S' {u, v} ≤ (du - 1) + (dv - 1) := by
    have := bdeg_le_sum_deg_sub_one ({u, v} : Block) heS'
    rw [sum_pair huv] at this; exact this
  have hdu_pos : 1 ≤ du := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩⟩
  have hdv_pos : 1 ≤ dv := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩⟩
  have hsum14 : 14 ≤ du + dv := by omega
  have hdu11 : du ≤ 11 := by
    have h11 := sum_inc_card_sub_one_le_11 hinterS' u
    have hge : du ≤ ∑ b ∈ inc S' u, (b.card - 1) := by
      calc du = ∑ _b ∈ inc S' u, 1 := by dsimp only [du, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' u, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  have hdv11 : dv ≤ 11 := by
    have h11 := sum_inc_card_sub_one_le_11 hinterS' v
    have hge : dv ≤ ∑ b ∈ inc S' v, (b.card - 1) := by
      calc dv = ∑ _b ∈ inc S' v, 1 := by dsimp only [dv, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' v, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  set M := S'.erase ({u, v} : Block)
  have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hnot_ins : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [insert_erase heS']; exact hnot
  obtain ⟨c, hc⟩ := hmin ({u, v} : Block) heS'
  set A : Finset (Fin 12) := univ.filter (fun γ => ∀ x ∈ M, u ∈ x → c x ≠ γ)
  set B : Finset (Fin 12) := univ.filter (fun γ => ∀ y ∈ M, v ∈ y → c y ≠ γ)
  set C : Finset (Fin 12) := univ \ (A ∪ B)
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
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨u, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hucard : (univ \ A).card = du - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' u from mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩)]
      rfl
    have hAsdiff : (univ \ A).card = 12 - A.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hA12 : A.card ≤ 12 := (card_le_univ A).trans_eq (Fintype.card_fin 12)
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
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hvcard : (univ \ B).card = dv - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
          mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
      rfl
    have hBsdiff : (univ \ B).card = 12 - B.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hB12 : B.card ≤ 12 := (card_le_univ B).trans_eq (Fintype.card_fin 12)
    omega
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]; intro γ hγA hγB
    exact (kempe_color_hits_partner_12 huv heM hnot_ins hc (mem_filter.mp hγA).2 (mem_filter.mp hγB).2).1 rfl
  have hC_card : C.card = r := by
    have h1 : C.card = 12 - (A ∪ B).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    rw [card_union_of_disjoint hAB_disj, hA_card, hB_card] at h1
    omega
  have hMγ_vol : ∀ γ : Fin 12,
      ((M.filter fun x => c x = γ).biUnion id).card = ∑ x ∈ M.filter (fun x => c x = γ), x.card := by
    intro γ
    rw [card_biUnion]
    · rfl
    · intro x hx y hy hxy
      rw [Function.onFun, disjoint_left]
      intro w hwx hwy
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hxy ⟨w, mem_inter.mpr ⟨hwx, hwy⟩⟩ (hx'.2.trans hy'.2.symm)
  have hvol_A : ∀ γa ∈ A, q + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γa), x.card := by
    intro γa hγa
    have hfa := (mem_filter.mp hγa).2
    have hBpos : 0 < B.card := by omega
    obtain ⟨γb0, hγb0⟩ := card_pos.mp hBpos
    obtain ⟨_, _, _, _, _, Y0, hY0M, hcY0, hvY0, _⟩ :=
      kempe_color_hits_partner_12 huv heM hnot_ins hc hfa (mem_filter.mp hγb0).2
    rw [← hMγ_vol γa]
    set Vγ := (M.filter (fun x => c x = γa)).biUnion id
    have hv_in : v ∈ Vγ := mem_biUnion.mpr ⟨Y0, mem_filter.mpr ⟨hY0M, hcY0⟩, hvY0⟩
    have hpick : ∀ γb ∈ B, ∃ z ∈ Vγ, ∃ X ∈ M, c X = γb ∧ u ∈ X ∧ z ∈ X.erase u := by
      intro γb hγb
      obtain ⟨_, X, hXM, hcX, huX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner_12 huv heM hnot_ins hc hfa (mem_filter.mp hγb).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, X, hXM, hcX, huX, hzX⟩
    let zf : Fin 12 → Fin 12 := fun γb => if h : γb ∈ B then Classical.choose (hpick γb h) else v
    have hzf_mem : ∀ γb ∈ B, zf γb ∈ Vγ.erase v := by
      intro γb hγb; dsimp only [zf]; rw [dif_pos hγb]
      obtain ⟨hzV, X, hXM, _, huX, hzX⟩ := Classical.choose_spec (hpick γb hγb)
      refine mem_erase.mpr ⟨fun hzv => ?_, hzV⟩
      have hvX : v ∈ X := hzv ▸ mem_of_mem_erase hzX
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvX (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hzf_inj : Set.InjOn zf (B : Set (Fin 12)) := by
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
    have hnot_sym : ¬ Colorable (insert ({v, u} : Block) M) := by rw [pair_comm]; exact hnot_ins
    obtain ⟨_, _, _, _, _, X0, hX0M, hcX0, huX0, _⟩ :=
      kempe_color_hits_partner_12 huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa0).2
    rw [← hMγ_vol γb]
    set Vγ := (M.filter (fun x => c x = γb)).biUnion id
    have hu_in : u ∈ Vγ := mem_biUnion.mpr ⟨X0, mem_filter.mpr ⟨hX0M, hcX0⟩, huX0⟩
    have hpick : ∀ γa ∈ A, ∃ z ∈ Vγ, ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧ z ∈ Y.erase v := by
      intro γa hγa
      obtain ⟨_, Y, hYM, hcY, hvY, _, _, _, _, z, hzY, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner_12 huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, Y, hYM, hcY, hvY, hzY⟩
    let zf : Fin 12 → Fin 12 := fun γa => if h : γa ∈ A then Classical.choose (hpick γa h) else u
    have hzf_mem : ∀ γa ∈ A, zf γa ∈ Vγ.erase u := by
      intro γa hγa; dsimp only [zf]; rw [dif_pos hγa]
      obtain ⟨hzV, Y, hYM, _, hvY, hzY⟩ := Classical.choose_spec (hpick γa hγa)
      refine mem_erase.mpr ⟨fun hzu => ?_, hzV⟩
      have huY : u ∈ Y := hzu ▸ mem_of_mem_erase hzY
      have hYeq : Y = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hYM)) (hS'L heS')
        huY hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hYeq ▸ hYM)
    have hzf_inj : Set.InjOn zf (A : Set (Fin 12)) := by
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
  have hC_ge2 : ∀ γc ∈ C, 2 ≤ (M.filter fun x => c x = γc).card ∧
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
    have hX2 := hL.hcard X (hS'L (mem_of_mem_erase hXM))
    have hY2 := hL.hcard Y (hS'L (mem_of_mem_erase hYM))
    refine ⟨(card_pair hXY).symm.trans_le (card_le_card hsub), ?_⟩
    calc 4 ≤ X.card + Y.card := by omega
      _ = ∑ x ∈ ({X, Y} : Space), x.card := (sum_pair hXY).symm
      _ ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have huniv_eq : (A ∪ B) ∪ C = univ := by
    ext γ; simp only [C, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hABC_disj : Disjoint (A ∪ B) C := disjoint_sdiff
  have hrule1 : p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 := by
    have hfib : ∑ b ∈ M, b.card = ∑ γ : Fin 12, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]
    have hMsum : ∑ b ∈ M, b.card = (∑ b ∈ S', b.card) - 2 := by
      have hadd : ({u, v} : Block).card + ∑ b ∈ M, b.card = ∑ b ∈ S', b.card :=
        add_sum_erase S' (fun b => b.card) heS'
      rw [card_pair huv] at hadd; omega
    rw [← hMsum, hfib, ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
    have hA_lb : p * (q + 1) ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc p * (q + 1) = ∑ _γ ∈ A, (q + 1) := by rw [sum_const, smul_eq_mul, hA_card]
        _ ≤ _ := sum_le_sum hvol_A
    have hB_lb : q * (p + 1) ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc q * (p + 1) = ∑ _γ ∈ B, (p + 1) := by rw [sum_const, smul_eq_mul, hB_card]
        _ ≤ _ := sum_le_sum hvol_B
    have hC_lb : 4 * r ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
      calc 4 * r = ∑ _γ ∈ C, 4 := by rw [sum_const, smul_eq_mul, hC_card, mul_comm]
        _ ≤ _ := sum_le_sum fun γ hγ => (hC_ge2 γ hγ).2
    omega
  have hblk3 : (∀ b ∈ L, b.card ≤ 3) →
      1 + p * ((q + 3) / 3) + q * ((p + 3) / 3) + 2 * r ≤ S'.card := by
    intro hle3
    have hMcard : M.card + 1 = S'.card := by
      rw [card_erase_of_mem heS']; have := card_pos.mpr ⟨{u, v}, heS'⟩; omega
    have hfib_c : M.card = ∑ γ : Fin 12, (M.filter fun x => c x = γ).card := by
      have := sum_fiberwise_of_maps_to (s := M) (t := (univ : Finset (Fin 12))) (g := c)
        (f := fun _ => 1) (fun _ _ => mem_univ _)
      simp only [sum_const, smul_eq_mul, mul_one] at this
      exact this.symm
    have hvol_le3 : ∀ γ : Fin 12,
        ∑ x ∈ M.filter (fun x => c x = γ), x.card ≤ 3 * (M.filter fun x => c x = γ).card := by
      intro γ
      calc ∑ x ∈ M.filter (fun x => c x = γ), x.card
          ≤ ∑ _x ∈ M.filter (fun x => c x = γ), 3 := sum_le_sum fun x hx =>
              hle3 x (hS'L (mem_of_mem_erase (mem_filter.mp hx).1))
        _ = 3 * (M.filter fun x => c x = γ).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hA_c : p * ((q + 3) / 3) ≤ ∑ γ ∈ A, (M.filter fun x => c x = γ).card := by
      calc p * ((q + 3) / 3) = ∑ _γ ∈ A, ((q + 3) / 3) := by rw [sum_const, smul_eq_mul, hA_card]
        _ ≤ _ := sum_le_sum fun γ hγ => by
            have := hvol_A γ hγ; have := hvol_le3 γ; omega
    have hB_c : q * ((p + 3) / 3) ≤ ∑ γ ∈ B, (M.filter fun x => c x = γ).card := by
      calc q * ((p + 3) / 3) = ∑ _γ ∈ B, ((p + 3) / 3) := by rw [sum_const, smul_eq_mul, hB_card]
        _ ≤ _ := sum_le_sum fun γ hγ => by
            have := hvol_B γ hγ; have := hvol_le3 γ; omega
    have hC_c : 2 * r ≤ ∑ γ ∈ C, (M.filter fun x => c x = γ).card := by
      calc 2 * r = ∑ _γ ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC_card, mul_comm]
        _ ≤ _ := sum_le_sum fun γ hγ => (hC_ge2 γ hγ).1
    rw [← huniv_eq, sum_union hABC_disj, sum_union hAB_disj] at hfib_c
    omega
  exact ⟨hsum14, hdu11, hdv11, hrule1, hblk3⟩

private lemma kempe_pair_bounds_12 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S')
    (hmin : ∀ e ∈ S', Colorable (S'.erase e))
    (hsum85 : ∑ b ∈ S', b.card ≤ 85)
    {u v : Fin 12} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
    (u ∈ H8 S' ∨ v ∈ H8 S') ∧
    (deg S' u = 7 → v ∈ H8 S') ∧
    (∑ b ∈ S', b.card ≤ 83 → deg S' u = 8 → 7 ≤ deg S' v) ∧
    (∑ b ∈ S', b.card ≤ 76 → deg S' u = 8 → v ∈ H8 S') ∧
    (∑ b ∈ S', b.card ≤ 77 → deg S' u = 9 → 6 ≤ deg S' v) ∧
    (∑ b ∈ S', b.card ≤ 72 → deg S' u = 9 → 7 ≤ deg S' v) := by
  obtain ⟨h14, hdu11, hdv11, hvol, _⟩ := kempe_edge_rule1_12 hL hS'L hnot hmin huv heS'
  have hrule : (13 - deg S' u) * (13 - deg S' v + 1) +
      (13 - deg S' v) * (13 - deg S' u + 1) + 4 * (deg S' u + deg S' v - 14) ≤
      (∑ b ∈ S', b.card) - 2 := hvol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [H8, mem_filter, mem_univ, true_and]
    by_contra hboth; push Not at hboth
    have hdu : deg S' u = 7 := by omega
    have hdv : deg S' v = 7 := by omega
    rw [hdu, hdv] at hrule; omega
  · intro h7
    simp only [H8, mem_filter, mem_univ, true_and]
    by_contra hlt; push Not at hlt
    have hdv : deg S' v ≤ 7 := by omega
    rw [h7] at h14 hrule
    interval_cases deg S' v <;> omega
  · intro h83 h8
    by_contra hlt; push Not at hlt
    rw [h8] at h14 hrule
    interval_cases deg S' v <;> omega
  · intro h76 h8
    simp only [H8, mem_filter, mem_univ, true_and]
    by_contra hlt; push Not at hlt
    rw [h8] at h14 hrule
    interval_cases deg S' v <;> omega
  · intro h77 h9
    by_contra hlt; push Not at hlt
    rw [h9] at h14 hrule
    interval_cases deg S' v <;> omega
  · intro h72 h9
    by_contra hlt; push Not at hlt
    rw [h9] at h14 hrule
    interval_cases deg S' v <;> omega


/- ## Section 3: Unconditional Hall Star-Extension Lemmas on `Fin 12` -/

private lemma pair_color_le2_S3_12 {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L) :
    ∃ c3 : Block → Fin 12,
      IsProper (L3 S') c3 ∧
      ∀ γ : Fin 12, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 2 := by
  have hsize3 : ∀ A ∈ L3 S', 3 ≤ A.card := fun A hA => (mem_filter.mp hA).2
  have hlin3 : ∀ A ∈ L3 S', ∀ B ∈ L3 S', A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hL.hinter A (hS'L (mem_filter.mp hA).1) B (hS'L (mem_filter.mp hB).1) hne
  obtain ⟨c, hc_prop, hc_le2⟩ :=
    E19Wave5.pair_color_le2_of_n_le_cutoff (n := 12) (r := 3) (L3 S') (by omega) (by omega) hsize3 hlin3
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
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro A hA
        have hA' := mem_filter.mp hA
        exact ⟨A.1, mem_filter.mpr ⟨A.2, by simpa [dif_pos A.2] using hA'.2⟩, Subtype.ext rfl⟩
    rw [hcard]
    exact hc_le2 γ

private lemma convex_pair_bound (k a b : ℕ) (hk : k ≤ a + b) :
    (k / 2) * (k / 2 - 1) + ((k + 1) / 2) * ((k + 1) / 2 - 1) ≤
      a * (a - 1) + b * (b - 1) := by
  have hmul_sub : ∀ x : ℕ, (x : ℤ) * ((x - 1 : ℕ) : ℤ) = (x : ℤ) * x - x := by
    intro x; cases x with
    | zero => simp
    | succ x => simp only [Nat.add_sub_cancel]; push_cast; ring
  set m := k / 2
  have haZ := hmul_sub a; have hbZ := hmul_sub b; have hmZ := hmul_sub m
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

private lemma ordered_pairs_of_le_two_blocks {K : Space} {A : Block}
    (hK : K.card ≤ 2) (hcov : A ⊆ K.biUnion id) :
    (A.card / 2) * (A.card / 2 - 1) + ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1) ≤
      ∑ b ∈ K, (b ∩ A).card * ((b ∩ A).card - 1) := by
  by_cases hK0 : K.card = 0
  · have hKe : K = ∅ := card_eq_zero.mp hK0; subst hKe
    have hAe : A = ∅ := subset_empty.mp (by simpa using hcov); subst hAe; simp
  by_cases hK1 : K.card = 1
  · obtain ⟨P, rfl⟩ := card_eq_one.mp hK1
    have hAP : A ⊆ P := by simpa using hcov
    rw [sum_singleton, inter_eq_right.mpr hAP]
    simpa using convex_pair_bound A.card A.card 0 (by omega)
  · have hK2 : K.card = 2 := by omega
    obtain ⟨P, Q, hPQ, rfl⟩ := card_eq_two.mp hK2
    rw [sum_pair hPQ]
    have hsub : A ⊆ (P ∩ A) ∪ (Q ∩ A) := by
      intro x hx; have hmem := hcov hx
      simp only [mem_biUnion, mem_insert, mem_singleton, id_eq] at hmem
      rcases hmem with ⟨b, rfl | rfl, hxb⟩
      · exact mem_union_left _ (mem_inter.mpr ⟨hxb, hx⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxb, hx⟩)
    exact convex_pair_bound A.card (P ∩ A).card (Q ∩ A).card ((card_le_card hsub).trans (card_union_le _ _))

private lemma sum_disj_color_classes_pairs {S' : Space}
    (hinter : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1)
    {c : Block → Fin 12} (B : Finset (Fin 12)) (A : Block) :
    ∑ γ ∈ B, ∑ b ∈ (L3 S').filter (fun b => c b = γ), (b ∩ A).card * ((b ∩ A).card - 1) ≤
      A.card * (A.card - 1) := by
  have hinter3 : ∀ a ∈ L3 S', ∀ b ∈ L3 S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have h1 := sum_pairs_in_subset hinter3 A
  have hfib : ∑ b ∈ L3 S', (b ∩ A).card * ((b ∩ A).card - 1) =
      ∑ γ : Fin 12, ∑ b ∈ (L3 S').filter (fun b => c b = γ), (b ∩ A).card * ((b ∩ A).card - 1) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]
  rw [hfib] at h1
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => Nat.zero_le _).trans h1

/-- Unconditional 1-star Hall extension on `Fin 12` for any `h1 : Fin 12` when `b_max ≤ 5`. -/
private lemma extend_one_star_12 {L S' : Space} (hL : IsLinSpace L)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hS'L : S' ⊆ L)
    {c3 : Block → Fin 12} (hc3 : IsProper (L3 S') c3)
    (hc3_le2 : ∀ γ : Fin 12, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 2)
    (h1 : Fin 12) :
    ∃ c1 : Block → Fin 12,
      IsProper (L3 S' ∪ inc (E2 S') h1) c1 ∧
      ∀ b ∈ L3 S', c1 b = c3 b := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have hg1_2m1 : deg (E2 S') h1 + 2 * deg (L3 S') h1 ≤ 11 :=
    deg_E2_add_two_L3_le_11 h2S' hinterS' h1
  set N1 : Block := univ.filter (fun w => w ≠ h1 ∧ ({h1, w} : Block) ∈ E2 S')
  have hN1_card : N1.card = deg (E2 S') h1 := g2_nbr_card_eq_deg h1
  set C1 : Finset (Fin 12) := univ.filter (fun γ => ∀ b ∈ inc (L3 S') h1, c3 b ≠ γ)
  have hC1_card : C1.card = 12 - deg (L3 S') h1 := by
    have hused : univ \ C1 = (inc (L3 S') h1).image c3 := by
      ext γ; simp only [C1, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]; push Not; rfl
    have hinj : Set.InjOn c3 (inc (L3 S') h1 : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc3 x hx'.1 y hy'.1 hne ⟨h1, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hsdiff : (univ \ C1).card = 12 - C1.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C1).card = deg (L3 S') h1 := by rw [hused, card_image_of_injOn hinj]; rfl
    have hC12 : C1.card ≤ 12 := (card_le_univ C1).trans_eq (Fintype.card_fin 12)
    omega
  let avail : {w : Fin 12 // w ∈ N1} → Finset (Fin 12) := fun w =>
    C1.filter (fun γ => ∀ b ∈ inc (L3 S') w.1, c3 b ≠ γ)
  have hhall : ∀ s : Finset {w : Fin 12 // w ∈ N1}, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases hs0 : s = ∅
    · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N1 := fun x hx => by obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le : A.card ≤ deg (E2 S') h1 := hN1_card ▸ card_le_card hA_sub
    set B : Finset (Fin 12) := C1 \ s.biUnion avail
    have hsubC1 : s.biUnion avail ⊆ C1 := fun γ hγ => by
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C1.card - (s.biUnion avail).card := card_sdiff_of_subset hsubC1
    have hB_le : B.card ≤ C1.card := card_le_card sdiff_subset
    have hB_cov : ∀ γ ∈ B, A ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
      intro γ hγ x hx
      obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC1 : γ ∈ C1 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail, mem_filter, hγC1, true_and] at hnot
      push Not at hnot
      obtain ⟨b, hb, hcb⟩ := hnot
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, hcb⟩, (mem_filter.mp hb).2⟩
    have hgoal : B.card + A.card ≤ C1.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      by_cases hA2 : A.card ≤ 2
      · obtain ⟨w0, hw0⟩ := card_pos.mp hApos
        have hw0_deg : deg (L3 S') w0 ≤ 5 :=
          deg_L3_le_five_of_mem_E2 h2S' hinterS' (mem_filter.mp (hA_sub hw0)).2.2
            (mem_insert_of_mem (mem_singleton_self w0))
        have hB_sub : B ⊆ (inc (L3 S') w0).image c3 := by
          intro γ hγ
          obtain ⟨b, hb, hbw0⟩ := mem_biUnion.mp (hB_cov γ hγ hw0)
          exact mem_image.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, hbw0⟩, (mem_filter.mp hb).2⟩
        have hB5 : B.card ≤ 5 := (card_le_card hB_sub).trans (card_image_le.trans hw0_deg)
        omega
      by_cases hA11 : A.card = 11
      · have hB0 : B.card = 0 := by
          by_contra hBpos
          obtain ⟨γ, hγ⟩ := card_pos.mp (by omega : 0 < B.card)
          set K := (L3 S').filter (fun b => c3 b = γ)
          have hK2 : K.card ≤ 2 := hc3_le2 γ
          have hvol : (K.biUnion id).card ≤ 10 := by
            calc (K.biUnion id).card
                ≤ ∑ b ∈ K, b.card := card_biUnion_le
              _ ≤ ∑ _b ∈ K, 5 := sum_le_sum fun b hb => hle5 b (hS'L (mem_filter.mp (mem_filter.mp hb).1).1)
              _ = 5 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 10 := by omega
          have hcard_le : A.card ≤ (K.biUnion id).card := card_le_card (hB_cov γ hγ)
          omega
        omega
      · have hsum_le := sum_disj_color_classes_pairs hinterS' (c := c3) B A
        have hlb : B.card * ((A.card / 2) * (A.card / 2 - 1) +
            ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1)) ≤ A.card * (A.card - 1) := by
          calc B.card * ((A.card / 2) * (A.card / 2 - 1) +
                  ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1))
              = ∑ _γ ∈ B, ((A.card / 2) * (A.card / 2 - 1) +
                  ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1)) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ γ ∈ B, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                  (b ∩ A).card * ((b ∩ A).card - 1) :=
                sum_le_sum fun γ hγ => ordered_pairs_of_le_two_blocks (hc3_le2 γ) (hB_cov γ hγ)
            _ ≤ A.card * (A.card - 1) := hsum_le
        have hA_le10 : A.card ≤ 10 := by omega
        interval_cases hAc : A.card <;> norm_num at hlb <;> omega
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c1 : Block → Fin 12 := fun b =>
    if hb : b ∈ L3 S' then c3 b
    else if hbw : ∃ w : {w : Fin 12 // w ∈ N1}, ({h1, w.1} : Block) = b then f hbw.choose
    else ⟨0, by omega⟩
  have hc1_L3 : ∀ b ∈ L3 S', c1 b = c3 b := fun b hb => by dsimp only [c1]; rw [dif_pos hb]
  have hc1_edge : ∀ w : {w : Fin 12 // w ∈ N1}, c1 ({h1, w.1} : Block) = f w := by
    intro w
    have hnot3 : ({h1, w.1} : Block) ∉ L3 S' := by
      intro hm; have h3 := (mem_filter.mp hm).2
      have h2 := card_pair (mem_filter.mp w.2).2.1.symm; omega
    have hex : ∃ w' : {w' : Fin 12 // w' ∈ N1}, ({h1, w'.1} : Block) = ({h1, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c1]; rw [dif_neg hnot3, dif_pos hex]
    have heq : hex.choose = w := by
      apply Subtype.ext
      have hmem : hex.choose.1 ∈ ({h1, w.1} : Block) :=
        Eq.mp (congrArg (fun S : Block => hex.choose.1 ∈ S) hex.choose_spec)
          (mem_insert_of_mem (mem_singleton_self hex.choose.1))
      rw [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact ((mem_filter.mp hex.choose.2).2.1 h).elim
      · exact h
    rw [heq]
  have hedge_repr : ∀ e ∈ inc (E2 S') h1, ∃ w : {w : Fin 12 // w ∈ N1}, ({h1, w.1} : Block) = e := by
    intro e he
    have he' := mem_filter.mp he
    have hcard2 : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase h1).card := by rw [card_erase_of_mem he'.2, hcard2]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hw' := mem_erase.mp hw
    have heq : ({h1, w} : Block) = e := by
      refine eq_of_subset_of_card_le ?_ (by rw [hcard2, card_pair hw'.1.symm])
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he'.2
      · exact hw'.2
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, heq.symm ▸ he'.1⟩⟩, heq⟩
  refine ⟨c1, ?_, hc1_L3⟩
  intro a ha b hb hne hint
  rcases mem_union.mp ha with ha3 | ha2 <;> rcases mem_union.mp hb with hb3 | hb2
  · rw [hc1_L3 a ha3, hc1_L3 b hb3]; exact hc3 a ha3 b hb3 hne hint
  · obtain ⟨w, rfl⟩ := hedge_repr b hb2
    rw [hc1_L3 a ha3, hc1_edge w]
    have hfw := mem_filter.mp (hf_mem w)
    obtain ⟨z, hz⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.2 with rfl | rfl
    · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨ha3, hz.1⟩)
    · exact hfw.2 a (mem_filter.mpr ⟨ha3, hz.1⟩)
  · obtain ⟨w, rfl⟩ := hedge_repr a ha2
    rw [hc1_edge w, hc1_L3 b hb3]
    have hfw := mem_filter.mp (hf_mem w)
    obtain ⟨z, hz⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hb3, hz.2⟩)).symm
    · exact (hfw.2 b (mem_filter.mpr ⟨hb3, hz.2⟩)).symm
  · obtain ⟨w1, rfl⟩ := hedge_repr a ha2
    obtain ⟨w2, rfl⟩ := hedge_repr b hb2
    rw [hc1_edge w1, hc1_edge w2]
    intro hcol; exact hne (congrArg (fun x : {w : Fin 12 // w ∈ N1} => ({h1, x.1} : Block)) (hf_inj hcol))

private lemma h8_card_ge_two {L S' : Space} (hL : IsLinSpace L)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hL35 : L.card ≤ 35)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S')
    (hmin : ∀ e ∈ S', Colorable (S'.erase e)) :
    2 ≤ (H8 S').card := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hsum85 : ∑ b ∈ S', b.card ≤ 85 := by
    have hvol := (identities_12 hL hle5).2.2.1
    have hsumL : ∑ b ∈ L, b.card ≤ 85 := by omega
    exact (sum_card_le_of_sub hS'L).trans hsumL
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H8 S', h ∈ e := by
    intro e he
    have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds_12 hL hS'L hnot hmin hsum85 huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  obtain ⟨c3, hc3, hc3_le2⟩ := pair_color_le2_S3_12 hL hS'L
  by_contra hlt
  by_cases hk0 : (H8 S').card = 0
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
  · have hk1 : (H8 S').card = 1 := by omega
    obtain ⟨h1, hh1eq⟩ := card_eq_one.mp hk1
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
    obtain ⟨c1, hc1, _⟩ := extend_one_star_12 hL hle5 hS'L hc3 hc3_le2 h1
    exact hnot ⟨c1, hS'eq ▸ hc1⟩

private lemma inc_star1_card_le_one {S' : Space} {h1 w : Fin 12} (hw : w ≠ h1) :
    (inc (inc (E2 S') h1) w).card ≤ 1 := by
  refine card_le_one.mpr fun e1 he1 e2 he2 => ?_
  have h1' := mem_filter.mp he1; have h2' := mem_filter.mp he2
  have h1'' := mem_filter.mp h1'.1; have h2'' := mem_filter.mp h2'.1
  have hc1 : e1.card = 2 := (mem_filter.mp h1''.1).2
  have hc2 : e2.card = 2 := (mem_filter.mp h2''.1).2
  have heq1 : ({h1, w} : Block) = e1 :=
    eq_of_subset_of_card_le (fun x hx => by
      rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact h1''.2; exact h1'.2)
      (by rw [hc1, card_pair hw.symm])
  have heq2 : ({h1, w} : Block) = e2 :=
    eq_of_subset_of_card_le (fun x hx => by
      rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact h2''.2; exact h2'.2)
      (by rw [hc2, card_pair hw.symm])
  exact heq1.symm.trans heq2

/-- Unconditional 2-star Hall extension on `Fin 12` whenever `(L3 S').card ≤ 12`. -/
private lemma color_two_stars_of_s3_le12 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) {h1 h2 : Fin 12} (h12 : h1 ≠ h2)
    (hs3 : (L3 S').card ≤ 12)
    (hcov_S' : S' = (L3 S' ∪ inc (E2 S') h1) ∪ inc (E2 S') h2) :
    Colorable S' := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  let e3 : {b : Block // b ∈ L3 S'} ≃ Fin (L3 S').card :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
  let c3 : Block → Fin 12 := fun b =>
    if hb : b ∈ L3 S' then ⟨(e3 ⟨b, hb⟩).1, by have := (e3 ⟨b, hb⟩).2; omega⟩ else ⟨0, by omega⟩
  have hc3_inj : ∀ {a b : Block}, a ∈ L3 S' → b ∈ L3 S' → c3 a = c3 b → a = b := by
    intro a b ha hb heq
    dsimp only [c3] at heq; rw [dif_pos ha, dif_pos hb] at heq
    have hval : (e3 ⟨a, ha⟩).1 = (e3 ⟨b, hb⟩).1 := congrArg (fun x : Fin 12 => x.val) heq
    exact congrArg Subtype.val (e3.injective (Fin.ext hval))
  have hc3 : IsProper (L3 S') c3 := fun _ ha _ hb hne _ hcol => hne (hc3_inj ha hb hcol)
  have hg1_2m1 : deg (E2 S') h1 + 2 * deg (L3 S') h1 ≤ 11 := deg_E2_add_two_L3_le_11 h2S' hinterS' h1
  set N1 : Block := univ.filter (fun w => w ≠ h1 ∧ ({h1, w} : Block) ∈ E2 S')
  have hN1_card : N1.card = deg (E2 S') h1 := g2_nbr_card_eq_deg h1
  set C1 : Finset (Fin 12) := univ.filter (fun γ => ∀ b ∈ inc (L3 S') h1, c3 b ≠ γ)
  have hC1_card : C1.card = 12 - deg (L3 S') h1 := by
    have hused : univ \ C1 = (inc (L3 S') h1).image c3 := by
      ext γ; simp only [C1, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]; push Not; rfl
    have hinj : Set.InjOn c3 (inc (L3 S') h1 : Set Block) := fun x hx y hy heq =>
      hc3_inj (mem_filter.mp (mem_coe.mp hx)).1 (mem_filter.mp (mem_coe.mp hy)).1 heq
    have hsdiff : (univ \ C1).card = 12 - C1.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C1).card = deg (L3 S') h1 := by rw [hused, card_image_of_injOn hinj]; rfl
    have hC12 : C1.card ≤ 12 := (card_le_univ C1).trans_eq (Fintype.card_fin 12)
    omega
  let avail1 : {w : Fin 12 // w ∈ N1} → Finset (Fin 12) := fun w =>
    C1.filter (fun γ => ∀ b ∈ inc (L3 S') w.1, c3 b ≠ γ)
  have hhall1 : ∀ s : Finset {w : Fin 12 // w ∈ N1}, s.card ≤ (s.biUnion avail1).card := by
    intro s; by_cases hs0 : s = ∅; · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N1 := fun x hx => by obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le : A.card ≤ deg (E2 S') h1 := hN1_card ▸ card_le_card hA_sub
    set B : Finset (Fin 12) := C1 \ s.biUnion avail1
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
      · obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < A.card)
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
  let c1 : Block → Fin 12 := fun b =>
    if hb : b ∈ L3 S' then c3 b
    else if hbw : ∃ w : {w : Fin 12 // w ∈ N1}, ({h1, w.1} : Block) = b then f1 hbw.choose
    else ⟨0, by omega⟩
  have hc1_L3 : ∀ b ∈ L3 S', c1 b = c3 b := fun b hb => by dsimp only [c1]; rw [dif_pos hb]
  have hc1_edge : ∀ w : {w : Fin 12 // w ∈ N1}, c1 ({h1, w.1} : Block) = f1 w := by
    intro w
    have hnot3 : ({h1, w.1} : Block) ∉ L3 S' := by
      intro hm; have h3 := (mem_filter.mp hm).2
      have h2 := card_pair (mem_filter.mp w.2).2.1.symm; omega
    have hex : ∃ w' : {w' : Fin 12 // w' ∈ N1}, ({h1, w'.1} : Block) = ({h1, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c1]; rw [dif_neg hnot3, dif_pos hex]
    have heq : hex.choose = w := by
      apply Subtype.ext
      have hmem : hex.choose.1 ∈ ({h1, w.1} : Block) :=
        Eq.mp (congrArg (fun S : Block => hex.choose.1 ∈ S) hex.choose_spec)
          (mem_insert_of_mem (mem_singleton_self hex.choose.1))
      rw [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact ((mem_filter.mp hex.choose.2).2.1 h).elim
      · exact h
    rw [heq]
  have hedge1_repr : ∀ e ∈ inc (E2 S') h1, ∃ w : {w : Fin 12 // w ∈ N1}, ({h1, w.1} : Block) = e := by
    intro e he; have he' := mem_filter.mp he
    have hcard2 : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase h1).card := by rw [card_erase_of_mem he'.2, hcard2]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos; have hw' := mem_erase.mp hw
    have heq : ({h1, w} : Block) = e :=
      eq_of_subset_of_card_le (fun x hx => by
        rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact he'.2; exact hw'.2)
        (by rw [hcard2, card_pair hw'.1.symm])
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, heq.symm ▸ he'.1⟩⟩, heq⟩
  have hc1 : IsProper M1 c1 := by
    intro a ha b hb hne hint
    rcases mem_union.mp ha with ha3 | ha2 <;> rcases mem_union.mp hb with hb3 | hb2
    · rw [hc1_L3 a ha3, hc1_L3 b hb3]; exact hc3 a ha3 b hb3 hne hint
    · obtain ⟨w, rfl⟩ := hedge1_repr b hb2; rw [hc1_L3 a ha3, hc1_edge w]
      have hfw := mem_filter.mp (hf1_mem w); obtain ⟨z, hz⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨ha3, hz.1⟩)
      · exact hfw.2 a (mem_filter.mpr ⟨ha3, hz.1⟩)
    · obtain ⟨w, rfl⟩ := hedge1_repr a ha2; rw [hc1_edge w, hc1_L3 b hb3]
      have hfw := mem_filter.mp (hf1_mem w); obtain ⟨z, hz⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hz
      rcases hz.1 with rfl | rfl
      · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hb3, hz.2⟩)).symm
      · exact (hfw.2 b (mem_filter.mpr ⟨hb3, hz.2⟩)).symm
    · obtain ⟨w1, rfl⟩ := hedge1_repr a ha2; obtain ⟨w2, rfl⟩ := hedge1_repr b hb2
      rw [hc1_edge w1, hc1_edge w2]
      intro hcol; exact hne (congrArg (fun x : {w : Fin 12 // w ∈ N1} => ({h1, x.1} : Block)) (hf1_inj hcol))
  -- Second star at h2
  have hg2_2m2 : deg (E2 S') h2 + 2 * deg (L3 S') h2 ≤ 11 := deg_E2_add_two_L3_le_11 h2S' hinterS' h2
  set e12 : ℕ := if ({h1, h2} : Block) ∈ E2 S' then 1 else 0
  have he12_card : (inc (inc (E2 S') h1) h2).card = e12 := by
    dsimp only [e12]; split_ifs with h
    · have heq : inc (inc (E2 S') h1) h2 = {({h1, h2} : Block)} := by
        ext e; simp only [inc, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
          exact (eq_of_subset_of_card_le (fun x hx => by
            rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [(mem_filter.mp heE2).2, card_pair h12])).symm
        · rintro rfl; exact ⟨⟨h, mem_insert_self h1 {h2}⟩, mem_insert_of_mem (mem_singleton_self h2)⟩
      rw [heq, card_singleton]
    · apply card_eq_zero.mpr; ext e; simp only [inc, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
      have heq : ({h1, h2} : Block) = e :=
        eq_of_subset_of_card_le (fun x hx => by
          rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [(mem_filter.mp heE2).2, card_pair h12])
      exact h (heq.symm ▸ heE2)
  have hM1_h2 : deg M1 h2 = deg (L3 S') h2 + e12 := by
    have hdisj : Disjoint (inc (L3 S') h2) (inc (inc (E2 S') h1) h2) := by
      rw [disjoint_left]; intro b hb1 hb2
      have h3 := (mem_filter.mp (mem_filter.mp hb1).1).2
      have h2' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb2).1).1).2; omega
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
  set C2 : Finset (Fin 12) := univ.filter (fun γ => ∀ b ∈ inc M1 h2, c1 b ≠ γ)
  have hC2_card : C2.card = 12 - deg (L3 S') h2 - e12 := by
    have hused : univ \ C2 = (inc M1 h2).image c1 := by
      ext γ; simp only [C2, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]; push Not; rfl
    have hinj : Set.InjOn c1 (inc M1 h2 : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc1 x hx'.1 y hy'.1 hne ⟨h2, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hsdiff : (univ \ C2).card = 12 - C2.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C2).card = deg M1 h2 := by rw [hused, card_image_of_injOn hinj]; rfl
    have hC12 : C2.card ≤ 12 := (card_le_univ C2).trans_eq (Fintype.card_fin 12)
    omega
  have he12_le1 : e12 ≤ 1 := by dsimp only [e12]; split_ifs <;> omega
  let avail2 : {w : Fin 12 // w ∈ N2} → Finset (Fin 12) := fun w =>
    C2.filter (fun γ => ∀ b ∈ inc M1 w.1, c1 b ≠ γ)
  have hhall2 : ∀ s : Finset {w : Fin 12 // w ∈ N2}, s.card ≤ (s.biUnion avail2).card := by
    intro s; by_cases hs0 : s = ∅; · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N2 := fun x hx => by obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le : A.card ≤ N2.card := card_le_card hA_sub
    set B : Finset (Fin 12) := C2 \ s.biUnion avail2
    have hsubC2 : s.biUnion avail2 ⊆ C2 := fun γ hγ => by
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C2.card - (s.biUnion avail2).card := card_sdiff_of_subset hsubC2
    have hB_le : B.card ≤ C2.card := card_le_card sdiff_subset
    have hB_hit : ∀ γ ∈ B, ∀ x ∈ A, ∃ b ∈ inc M1 x, c1 b = γ := by
      intro γ hγ x hx; obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC2 : γ ∈ C2 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail2 w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail2, mem_filter, hγC2, true_and] at hnot; push Not at hnot; exact hnot
    -- Any vertex w ∈ A has at most 5 incident blocks in M1!
    have hM1_deg_le5 : ∀ w ∈ A, deg M1 w ≤ 5 := by
      intro w hw
      have hw' := (mem_filter.mp (hA_sub hw)).2
      have hdisj : Disjoint (inc (L3 S') w) (inc (inc (E2 S') h1) w) := by
        rw [disjoint_left]; intro b hb1 hb2
        have h3 := (mem_filter.mp (mem_filter.mp hb1).1).2
        have h2' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb2).1).1).2; omega
      have hun : inc (L3 S') w ∪ inc (inc (E2 S') h1) w = inc M1 w := by
        ext b; simp only [M1, inc, mem_union, mem_filter]; tauto
      have hdeg_eq : deg M1 w = deg (L3 S') w + (inc (inc (E2 S') h1) w).card := by
        rw [deg, ← hun, card_union_of_disjoint hdisj]; rfl
      have h11 := deg_E2_add_two_L3_le_11 h2S' hinterS' w
      have h_in2 : ({h2, w} : Block) ∈ inc (E2 S') w :=
        mem_filter.mpr ⟨hw'.2.2, mem_insert_of_mem (mem_singleton_self w)⟩
      by_cases h1w : ({h1, w} : Block) ∈ E2 S'
      · have hne12 : ({h1, w} : Block) ≠ ({h2, w} : Block) := by
          intro heq
          have hm : h1 ∈ ({h2, w} : Block) := heq ▸ mem_insert_self h1 {w}
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact hw'.2.1 h.symm
        have h2e : 2 ≤ deg (E2 S') w := by
          have hsub : ({({h1, w} : Block), ({h2, w} : Block)} : Space) ⊆ inc (E2 S') w := by
            intro e he; rw [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_filter.mpr ⟨h1w, mem_insert_of_mem (mem_singleton_self w)⟩
            · exact h_in2
          exact (card_pair hne12).symm.trans_le (card_le_card hsub)
        have hst := inc_star1_card_le_one (S' := S') hw'.2.1
        omega
      · have hst0 : (inc (inc (E2 S') h1) w).card = 0 := by
          apply card_eq_zero.mpr; ext e; simp only [inc, mem_filter, notMem_empty, iff_false]
          rintro ⟨⟨heE2, hh1e⟩, hwe⟩
          have heq : ({h1, w} : Block) = e :=
            eq_of_subset_of_card_le (fun x hx => by
              rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
              (by rw [(mem_filter.mp heE2).2, card_pair hw'.2.1.symm])
          exact h1w (heq.symm ▸ heE2)
        have h1e : 1 ≤ deg (E2 S') w := card_pos.mpr ⟨{h2, w}, h_in2⟩
        omega
    have hgoal : B.card + A.card ≤ C2.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      by_cases hA2 : A.card ≤ 2
      · obtain ⟨w0, hw0⟩ := card_pos.mp hApos
        have hBsub : B ⊆ (inc M1 w0).image c1 := fun γ hγ => by
          obtain ⟨b, hb, hcb⟩ := hB_hit γ hγ w0 hw0; exact mem_image.mpr ⟨b, hb, hcb⟩
        have hB5 : B.card ≤ 5 := (card_le_card hBsub).trans (card_image_le.trans (hM1_deg_le5 w0 hw0))
        omega
      · -- For A.card ≥ 3: each γ ∈ B hits at least A.card - 1 vertices of A via a SINGLE block of L3 S'!
        have hA3 : 3 ≤ A.card := by omega
        have hB_single : ∀ γ ∈ B, ∃ b ∈ L3 S', c3 b = γ ∧ A.card - 1 ≤ (b ∩ A).card := by
          intro γ hγ
          -- At most one x ∈ A is hit by an edge in inc (E2 S') h1 with color γ
          set A1 := A.filter (fun x => ∃ e ∈ inc (E2 S') h1, x ∈ e ∧ c1 e = γ)
          have hA1_le1 : A1.card ≤ 1 := by
            refine card_le_one.mpr fun x1 hx1 x2 hx2 => ?_
            obtain ⟨e1, he1, hx1e1, hc1e1⟩ := (mem_filter.mp hx1).2
            obtain ⟨e2, he2, hx2e2, hc1e2⟩ := (mem_filter.mp hx2).2
            have he12 : e1 = e2 := by
              by_contra hne
              exact hc1 e1 (mem_union_right _ he1) e2 (mem_union_right _ he2) hne
                ⟨h1, mem_inter.mpr ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩⟩
                (hc1e1.trans hc1e2.symm)
            subst he12
            have hx1ne : x1 ≠ h1 := (mem_filter.mp (hA_sub (mem_filter.mp hx1).1)).2.2.1
            have hx2ne : x2 ≠ h1 := (mem_filter.mp (hA_sub (mem_filter.mp hx2).1)).2.2.1
            have h2e : e1.card = 2 := (mem_filter.mp (mem_filter.mp he1).1).2
            have her1 : (e1.erase h1).card = 1 := by
              rw [card_erase_of_mem (mem_filter.mp he1).2, h2e]
            exact card_le_one.mp (le_of_eq her1) x1 (mem_erase.mpr ⟨hx1ne, hx1e1⟩)
              x2 (mem_erase.mpr ⟨hx2ne, hx2e2⟩)
          set A0 := A \ A1
          have hA0_card : A.card - 1 ≤ A0.card := by
            have hsd : A0.card = A.card - A1.card := card_sdiff_of_subset (filter_subset _ _)
            omega
          obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < A0.card)
          have hx0A : x0 ∈ A := (mem_sdiff.mp hx0).1
          have hx0_not1 : x0 ∉ A1 := (mem_sdiff.mp hx0).2
          obtain ⟨b0, hb0M1, hcb0⟩ := hB_hit γ hγ x0 hx0A
          have hb0_L3 : b0 ∈ L3 S' := by
            rcases mem_union.mp (mem_filter.mp hb0M1).1 with h3 | h2'
            · exact h3
            · exact (hx0_not1 (mem_filter.mpr ⟨hx0A, b0, h2', (mem_filter.mp hb0M1).2, hcb0⟩)).elim
          have hcb0' : c3 b0 = γ := by rw [← hc1_L3 b0 hb0_L3]; exact hcb0
          have hA0_sub : A0 ⊆ b0 ∩ A := by
            intro x hx
            have hxA : x ∈ A := (mem_sdiff.mp hx).1
            have hxnot1 : x ∉ A1 := (mem_sdiff.mp hx).2
            obtain ⟨b, hbM1, hcb⟩ := hB_hit γ hγ x hxA
            have hb_L3 : b ∈ L3 S' := by
              rcases mem_union.mp (mem_filter.mp hbM1).1 with h3 | h2'
              · exact h3
              · exact (hxnot1 (mem_filter.mpr ⟨hxA, b, h2', (mem_filter.mp hbM1).2, hcb⟩)).elim
            have hcb' : c3 b = γ := by rw [← hc1_L3 b hb_L3]; exact hcb
            have hbeq : b = b0 := hc3_inj hb_L3 hb0_L3 (hcb'.trans hcb0'.symm)
            exact mem_inter.mpr ⟨hbeq ▸ (mem_filter.mp hbM1).2, hxA⟩
          exact ⟨b0, hb0_L3, hcb0', hA0_card.trans (card_le_card hA0_sub)⟩
        have hsum_le := sum_disj_color_classes_pairs hinterS' (c := c3) B A
        have hlb : B.card * ((A.card - 1) * (A.card - 2)) ≤ A.card * (A.card - 1) := by
          calc B.card * ((A.card - 1) * (A.card - 2))
              = ∑ _γ ∈ B, ((A.card - 1) * (A.card - 2)) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ γ ∈ B, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                  (b ∩ A).card * ((b ∩ A).card - 1) := by
                refine sum_le_sum fun γ hγ => ?_
                obtain ⟨b0, hb0, hcb0, hle⟩ := hB_single γ hγ
                have hm : b0 ∈ (L3 S').filter (fun b => c3 b = γ) := mem_filter.mpr ⟨hb0, hcb0⟩
                calc (A.card - 1) * (A.card - 2)
                    ≤ (b0 ∩ A).card * ((b0 ∩ A).card - 1) := Nat.mul_le_mul hle (by omega)
                  _ ≤ ∑ b ∈ (L3 S').filter (fun b => c3 b = γ),
                        (b ∩ A).card * ((b ∩ A).card - 1) :=
                      single_le_sum (f := fun b => (b ∩ A).card * ((b ∩ A).card - 1))
                        (fun _ _ => Nat.zero_le _) hm
            _ ≤ A.card * (A.card - 1) := hsum_le
        have hA_le11 : A.card ≤ 11 := by omega
        interval_cases hAc : A.card <;> norm_num at hlb <;> omega
    omega
  obtain ⟨f2, hf2_inj, hf2_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail2).mp hhall2
  let c2 : Block → Fin 12 := fun b =>
    if hb : b ∈ M1 then c1 b
    else if hbw : ∃ w : {w : Fin 12 // w ∈ N2}, ({h2, w.1} : Block) = b then f2 hbw.choose
    else ⟨0, by omega⟩
  have hc2_M1 : ∀ b ∈ M1, c2 b = c1 b := fun b hb => by dsimp only [c2]; rw [dif_pos hb]
  have hc2_edge : ∀ w : {w : Fin 12 // w ∈ N2}, c2 ({h2, w.1} : Block) = f2 w := by
    intro w
    have hnotM1 : ({h2, w.1} : Block) ∉ M1 := by
      intro hm
      rcases mem_union.mp hm with h3 | h1'
      · have := (mem_filter.mp h3).2; have := card_pair (mem_filter.mp w.2).2.1.symm; omega
      · have hh1in := (mem_filter.mp h1').2
        rw [mem_insert, mem_singleton] at hh1in
        rcases hh1in with h | h
        · exact h12 h
        · exact (mem_filter.mp w.2).2.2.1 h.symm
    have hex : ∃ w' : {w' : Fin 12 // w' ∈ N2}, ({h2, w'.1} : Block) = ({h2, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c2]; rw [dif_neg hnotM1, dif_pos hex]
    have heq : hex.choose = w := by
      apply Subtype.ext
      have hmem : hex.choose.1 ∈ ({h2, w.1} : Block) :=
        Eq.mp (congrArg (fun S : Block => hex.choose.1 ∈ S) hex.choose_spec)
          (mem_insert_of_mem (mem_singleton_self hex.choose.1))
      rw [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact ((mem_filter.mp hex.choose.2).2.1 h).elim
      · exact h
    rw [heq]
  have hedge2_repr : ∀ e ∈ inc (E2 S') h2, e ∉ M1 →
      ∃ w : {w : Fin 12 // w ∈ N2}, ({h2, w.1} : Block) = e := by
    intro e he hnotM1
    have he' := mem_filter.mp he
    have hcard2 : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase h2).card := by rw [card_erase_of_mem he'.2, hcard2]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos; have hw' := mem_erase.mp hw
    have heq : ({h2, w} : Block) = e :=
      eq_of_subset_of_card_le (fun x hx => by
        rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact he'.2; exact hw'.2)
        (by rw [hcard2, card_pair hw'.1.symm])
    have hw1 : w ≠ h1 := by
      intro rfl
      exact hnotM1 (mem_union_right _ (mem_filter.mpr ⟨he'.1, hw'.2⟩))
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, hw1, heq.symm ▸ he'.1⟩⟩, heq⟩
  refine ⟨c2, ?_⟩
  rw [hcov_S']
  intro a ha b hb hne hint
  by_cases haM : a ∈ M1 <;> by_cases hbM : b ∈ M1
  · rw [hc2_M1 a haM, hc2_M1 b hbM]; exact hc1 a haM b hbM hne hint
  · have hb2 : b ∈ inc (E2 S') h2 := (mem_union.mp hb).resolve_left hbM
    obtain ⟨w, rfl⟩ := hedge2_repr b hb2 hbM
    rw [hc2_M1 a haM, hc2_edge w]
    have hfw := mem_filter.mp (hf2_mem w); obtain ⟨z, hz⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.2 with rfl | rfl
    · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨haM, hz.1⟩)
    · exact hfw.2 a (mem_filter.mpr ⟨haM, hz.1⟩)
  · have ha2 : a ∈ inc (E2 S') h2 := (mem_union.mp ha).resolve_left haM
    obtain ⟨w, rfl⟩ := hedge2_repr a ha2 haM
    rw [hc2_edge w, hc2_M1 b hbM]
    have hfw := mem_filter.mp (hf2_mem w); obtain ⟨z, hz⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hbM, hz.2⟩)).symm
    · exact (hfw.2 b (mem_filter.mpr ⟨hbM, hz.2⟩)).symm
  · have ha2 : a ∈ inc (E2 S') h2 := (mem_union.mp ha).resolve_left haM
    have hb2 : b ∈ inc (E2 S') h2 := (mem_union.mp hb).resolve_left hbM
    obtain ⟨w1, rfl⟩ := hedge2_repr a ha2 haM
    obtain ⟨w2, rfl⟩ := hedge2_repr b hb2 hbM
    rw [hc2_edge w1, hc2_edge w2]
    intro hcol; exact hne (congrArg (fun x : {w : Fin 12 // w ∈ N2} => ({h2, x.1} : Block)) (hf2_inj hcol))

/-- Second-star Hall extension at `deg S' h2 = 9` when `h1, h2` share at most `3` common 2-neighbors. -/
private lemma extend_second_star_deg9_le3_common {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L)
    {c3 c1 : Block → Fin 12}
    (hc3_le2 : ∀ γ : Fin 12, ((L3 S').filter (fun b => c3 b = γ)).card ≤ 2)
    {h1 h2 : Fin 12} (h12 : h1 ≠ h2) (hh2 : deg S' h2 = 9)
    (hcomm : (univ.filter (fun w => w ≠ h1 ∧ w ≠ h2 ∧
        ({h1, w} : Block) ∈ E2 S' ∧ ({h2, w} : Block) ∈ E2 S')).card ≤ 3)
    (hc1 : IsProper (L3 S' ∪ inc (E2 S') h1) c1)
    (hc1_eq : ∀ b ∈ L3 S', c1 b = c3 b)
    (hcov_S' : S' = (L3 S' ∪ inc (E2 S') h1) ∪ inc (E2 S') h2) :
    Colorable S' := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  set M1 : Space := L3 S' ∪ inc (E2 S') h1
  have hm2_le2 : deg (L3 S') h2 ≤ 2 := by
    have := deg_add_deg_L3_le_11 h2S' hinterS' h2; omega
  have hdeg2_sum : deg (E2 S') h2 + deg (L3 S') h2 = 9 := by
    have := deg_eq_E2_add_L3 h2S' h2; omega
  set e12 : ℕ := if ({h1, h2} : Block) ∈ E2 S' then 1 else 0
  have he12_card : (inc (inc (E2 S') h1) h2).card = e12 := by
    dsimp only [e12]; split_ifs with h
    · have heq : inc (inc (E2 S') h1) h2 = {({h1, h2} : Block)} := by
        ext e; simp only [inc, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
          exact (eq_of_subset_of_card_le (fun x hx => by
            rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [(mem_filter.mp heE2).2, card_pair h12])).symm
        · rintro rfl; exact ⟨⟨h, mem_insert_self h1 {h2}⟩, mem_insert_of_mem (mem_singleton_self h2)⟩
      rw [heq, card_singleton]
    · apply card_eq_zero.mpr; ext e; simp only [inc, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨heE2, hh1e⟩, hh2e⟩
      have heq : ({h1, h2} : Block) = e :=
        eq_of_subset_of_card_le (fun x hx => by
          rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [(mem_filter.mp heE2).2, card_pair h12])
      exact h (heq.symm ▸ heE2)
  have hM1_h2 : deg M1 h2 = deg (L3 S') h2 + e12 := by
    have hdisj : Disjoint (inc (L3 S') h2) (inc (inc (E2 S') h1) h2) := by
      rw [disjoint_left]; intro b hb1 hb2
      have h3 := (mem_filter.mp (mem_filter.mp hb1).1).2
      have h2' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb2).1).1).2; omega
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
  set C2 : Finset (Fin 12) := univ.filter (fun γ => ∀ b ∈ inc M1 h2, c1 b ≠ γ)
  have hC2_card : C2.card = 12 - deg (L3 S') h2 - e12 := by
    have hused : univ \ C2 = (inc M1 h2).image c1 := by
      ext γ; simp only [C2, mem_sdiff, mem_univ, true_and, mem_filter, mem_image]; push Not; rfl
    have hinj : Set.InjOn c1 (inc M1 h2 : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx); have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc1 x hx'.1 y hy'.1 hne ⟨h2, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hsdiff : (univ \ C2).card = 12 - C2.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hucard : (univ \ C2).card = deg M1 h2 := by rw [hused, card_image_of_injOn hinj]; rfl
    have hC12 : C2.card ≤ 12 := (card_le_univ C2).trans_eq (Fintype.card_fin 12)
    omega
  have he12_le1 : e12 ≤ 1 := by dsimp only [e12]; split_ifs <;> omega
  have hN2_add3 : N2.card + 3 = C2.card := by omega
  let avail : {w : Fin 12 // w ∈ N2} → Finset (Fin 12) := fun w =>
    C2.filter (fun γ => ∀ b ∈ inc M1 w.1, c1 b ≠ γ)
  have hhall : ∀ s : Finset {w : Fin 12 // w ∈ N2}, s.card ≤ (s.biUnion avail).card := by
    intro s; by_cases hs0 : s = ∅; · simp [hs0]
    set A : Block := s.image Subtype.val
    have hA_card : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have hA_sub : A ⊆ N2 := fun x hx => by obtain ⟨w, _, rfl⟩ := mem_image.mp hx; exact w.2
    have hA_le : A.card ≤ N2.card := card_le_card hA_sub
    set B : Finset (Fin 12) := C2 \ s.biUnion avail
    have hsubC2 : s.biUnion avail ⊆ C2 := fun γ hγ => by
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hγ; exact (mem_filter.mp hw).1
    have hB_card : B.card = C2.card - (s.biUnion avail).card := card_sdiff_of_subset hsubC2
    have hB_le : B.card ≤ C2.card := card_le_card sdiff_subset
    have hB_hit : ∀ γ ∈ B, ∀ x ∈ A, ∃ b ∈ inc M1 x, c1 b = γ := by
      intro γ hγ x hx; obtain ⟨w, hws, rfl⟩ := mem_image.mp hx
      have hγC2 : γ ∈ C2 := (mem_sdiff.mp hγ).1
      have hnot : γ ∉ avail w := fun h => (mem_sdiff.mp hγ).2 (mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail, mem_filter, hγC2, true_and] at hnot; push Not at hnot; exact hnot
    have hM1_deg_le5 : ∀ w ∈ A, deg M1 w ≤ 5 := by
      intro w hw
      have hw' := (mem_filter.mp (hA_sub hw)).2
      have hdisj : Disjoint (inc (L3 S') w) (inc (inc (E2 S') h1) w) := by
        rw [disjoint_left]; intro b hb1 hb2
        have h3 := (mem_filter.mp (mem_filter.mp hb1).1).2
        have h2' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb2).1).1).2; omega
      have hun : inc (L3 S') w ∪ inc (inc (E2 S') h1) w = inc M1 w := by
        ext b; simp only [M1, inc, mem_union, mem_filter]; tauto
      have hdeg_eq : deg M1 w = deg (L3 S') w + (inc (inc (E2 S') h1) w).card := by
        rw [deg, ← hun, card_union_of_disjoint hdisj]; rfl
      have h11 := deg_E2_add_two_L3_le_11 h2S' hinterS' w
      have h_in2 : ({h2, w} : Block) ∈ inc (E2 S') w :=
        mem_filter.mpr ⟨hw'.2.2, mem_insert_of_mem (mem_singleton_self w)⟩
      by_cases h1w : ({h1, w} : Block) ∈ E2 S'
      · have hne12 : ({h1, w} : Block) ≠ ({h2, w} : Block) := by
          intro heq
          have hm : h1 ∈ ({h2, w} : Block) := heq ▸ mem_insert_self h1 {w}
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact hw'.2.1 h.symm
        have h2e : 2 ≤ deg (E2 S') w := by
          have hsub : ({({h1, w} : Block), ({h2, w} : Block)} : Space) ⊆ inc (E2 S') w := by
            intro e he; rw [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_filter.mpr ⟨h1w, mem_insert_of_mem (mem_singleton_self w)⟩
            · exact h_in2
          exact (card_pair hne12).symm.trans_le (card_le_card hsub)
        have hst := inc_star1_card_le_one (S' := S') hw'.2.1
        omega
      · have hst0 : (inc (inc (E2 S') h1) w).card = 0 := by
          apply card_eq_zero.mpr; ext e; simp only [inc, mem_filter, notMem_empty, iff_false]
          rintro ⟨⟨heE2, hh1e⟩, hwe⟩
          have heq : ({h1, w} : Block) = e :=
            eq_of_subset_of_card_le (fun x hx => by
              rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
              (by rw [(mem_filter.mp heE2).2, card_pair hw'.2.1.symm])
          exact h1w (heq.symm ▸ heE2)
        have h1e : 1 ≤ deg (E2 S') w := card_pos.mpr ⟨{h2, w}, h_in2⟩
        omega
    have hgoal : B.card + A.card ≤ C2.card := by
      have hApos : 1 ≤ A.card := by rw [hA_card]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs0)
      obtain ⟨w0, hw0⟩ := card_pos.mp hApos
      have hB5 : B.card ≤ 5 := by
        have hBsub : B ⊆ (inc M1 w0).image c1 := fun γ hγ => by
          obtain ⟨b, hb, hcb⟩ := hB_hit γ hγ w0 hw0; exact mem_image.mpr ⟨b, hb, hcb⟩
        exact (card_le_card hBsub).trans (card_image_le.trans (hM1_deg_le5 w0 hw0))
      by_cases hA4 : A.card ≤ 4
      · omega
      · -- Split B into B1 (colors appearing on some {h1, x} with x ∈ A) and B0 = B \ B1
        set B1 := B.filter (fun γ => ∃ x ∈ A, ({h1, x} : Block) ∈ E2 S' ∧ c1 ({h1, x} : Block) = γ)
        set B0 := B \ B1
        have hB_split : B1.card + B0.card = B.card := by
          rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
        -- B1.card ≤ |A ∩ comm| ≤ 3
        have hB1_le3 : B1.card ≤ 3 := by
          set Com := univ.filter (fun w => w ≠ h1 ∧ w ≠ h2 ∧
            ({h1, w} : Block) ∈ E2 S' ∧ ({h2, w} : Block) ∈ E2 S')
          have hsub : B1 ⊆ Com.image (fun w => c1 ({h1, w} : Block)) := by
            intro γ hγ
            obtain ⟨x, hxA, hx1, hcx⟩ := (mem_filter.mp hγ).2
            have hxN2 := (mem_filter.mp (hA_sub hxA)).2
            exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxN2.2.1, hxN2.1, hx1, hxN2.2.2⟩, hcx⟩
          exact (card_le_card hsub).trans (card_image_le.trans hcomm)
        have hB0_cov : ∀ γ ∈ B0, A ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
          intro γ hγ x hxA
          have hγB : γ ∈ B := (mem_sdiff.mp hγ).1
          have hnot1 : γ ∉ B1 := (mem_sdiff.mp hγ).2
          obtain ⟨b, hbM1, hcb⟩ := hB_hit γ hγB x hxA
          have hbL3 : b ∈ L3 S' := by
            rcases mem_union.mp (mem_filter.mp hbM1).1 with h3 | h2'
            · exact h3
            · exfalso; apply hnot1
              have hxe := (mem_filter.mp hbM1).2
              have hh1e := (mem_filter.mp h2').2
              have h2c : b.card = 2 := (mem_filter.mp (mem_filter.mp h2').1).2
              have hne : x ≠ h1 := (mem_filter.mp (hA_sub hxA)).2.2.1
              have heq : ({h1, x} : Block) = b :=
                eq_of_subset_of_card_le (fun z hz => by
                  rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
                  (by rw [h2c, card_pair hne.symm])
              exact mem_filter.mpr ⟨hγB, x, hxA, heq.symm ▸ (mem_filter.mp h2').1, heq.symm ▸ hcb⟩
          exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL3, (hc1_eq b hbL3).symm.trans hcb⟩, (mem_filter.mp hbM1).2⟩
        have hB1_cov : ∀ γ ∈ B1, ∃ x1 ∈ A, A.erase x1 ⊆ ((L3 S').filter (fun b => c3 b = γ)).biUnion id := by
          intro γ hγ
          have hγB : γ ∈ B := (mem_filter.mp hγ).1
          obtain ⟨x1, hx1A, hx1E2, hcx1⟩ := (mem_filter.mp hγ).2
          refine ⟨x1, hx1A, fun x hx => ?_⟩
          have hxne : x ≠ x1 := (mem_erase.mp hx).1
          have hxA : x ∈ A := (mem_erase.mp hx).2
          obtain ⟨b, hbM1, hcb⟩ := hB_hit γ hγB x hxA
          have hbL3 : b ∈ L3 S' := by
            rcases mem_union.mp (mem_filter.mp hbM1).1 with h3 | h2'
            · exact h3
            · exfalso
              have hxe := (mem_filter.mp hbM1).2
              have hh1e := (mem_filter.mp h2').2
              have h2c : b.card = 2 := (mem_filter.mp (mem_filter.mp h2').1).2
              have hxne1 : x ≠ h1 := (mem_filter.mp (hA_sub hxA)).2.2.1
              have heq : ({h1, x} : Block) = b :=
                eq_of_subset_of_card_le (fun z hz => by
                  rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
                  (by rw [h2c, card_pair hxne1.symm])
              have hne_e : ({h1, x1} : Block) ≠ b := by
                intro h
                have hm : x1 ∈ ({h1, x} : Block) := (heq.trans h.symm) ▸ mem_insert_of_mem (mem_singleton_self x1)
                rw [mem_insert, mem_singleton] at hm
                rcases hm with h' | h'
                · exact (mem_filter.mp (hA_sub hx1A)).2.2.1 h'
                · exact hxne h'.symm
              exact hc1 ({h1, x1} : Block) (mem_union_right _ (mem_filter.mpr ⟨hx1E2, mem_insert_self h1 {x1}⟩))
                b (mem_union_right _ h2') hne_e ⟨h1, mem_inter.mpr ⟨mem_insert_self h1 {x1}, hh1e⟩⟩
                (hcx1.trans hcb.symm)
          exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL3, (hc1_eq b hbL3).symm.trans hcb⟩, (mem_filter.mp hbM1).2⟩
        have hsum_le := sum_disj_color_classes_pairs hinterS' (c := c3) B A
        have hsplit_sum :
            ∑ γ ∈ B1, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ), (b ∩ A).card * ((b ∩ A).card - 1) +
            ∑ γ ∈ B0, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ), (b ∩ A).card * ((b ∩ A).card - 1) ≤
              A.card * (A.card - 1) := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
          exact hsum_le
        have hB0_lb : B0.card * ((A.card / 2) * (A.card / 2 - 1) +
            ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1)) ≤
            ∑ γ ∈ B0, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ), (b ∩ A).card * ((b ∩ A).card - 1) := by
          calc _ = ∑ _γ ∈ B0, _ := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun γ hγ => ordered_pairs_of_le_two_blocks (hc3_le2 γ) (hB0_cov γ hγ)
        have hB1_lb : B1.card * (((A.card - 1) / 2) * ((A.card - 1) / 2 - 1) +
            (A.card / 2) * (A.card / 2 - 1)) ≤
            ∑ γ ∈ B1, ∑ b ∈ (L3 S').filter (fun b => c3 b = γ), (b ∩ A).card * ((b ∩ A).card - 1) := by
          calc _ = ∑ _γ ∈ B1, _ := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := by
                refine sum_le_sum fun γ hγ => ?_
                obtain ⟨x1, hx1A, hcov1⟩ := hB1_cov γ hγ
                have hcard_er : (A.erase x1).card = A.card - 1 := card_erase_of_mem hx1A
                have hord := ordered_pairs_of_le_two_blocks (hc3_le2 γ) hcov1
                rw [hcard_er, show A.card - 1 + 1 = A.card by omega] at hord
                exact hord.trans (sum_le_sum fun b _ =>
                  Nat.mul_le_mul (card_le_card (inter_subset_inter_left (erase_subset x1 A)))
                    (Nat.sub_le_sub_right (card_le_card (inter_subset_inter_left (erase_subset x1 A))) 1))
        have hcomb : B1.card * (((A.card - 1) / 2) * ((A.card - 1) / 2 - 1) +
              (A.card / 2) * (A.card / 2 - 1)) +
            B0.card * ((A.card / 2) * (A.card / 2 - 1) +
              ((A.card + 1) / 2) * ((A.card + 1) / 2 - 1)) ≤ A.card * (A.card - 1) := by omega
        have hA_le9 : A.card ≤ 9 := by omega
        interval_cases hAc : A.card <;> norm_num at hcomb <;> omega
    omega
  obtain ⟨f2, hf2_inj, hf2_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c2 : Block → Fin 12 := fun b =>
    if hb : b ∈ M1 then c1 b
    else if hbw : ∃ w : {w : Fin 12 // w ∈ N2}, ({h2, w.1} : Block) = b then f2 hbw.choose
    else ⟨0, by omega⟩
  have hc2_M1 : ∀ b ∈ M1, c2 b = c1 b := fun b hb => by dsimp only [c2]; rw [dif_pos hb]
  have hc2_edge : ∀ w : {w : Fin 12 // w ∈ N2}, c2 ({h2, w.1} : Block) = f2 w := by
    intro w
    have hnotM1 : ({h2, w.1} : Block) ∉ M1 := by
      intro hm
      rcases mem_union.mp hm with h3 | h1'
      · have := (mem_filter.mp h3).2; have := card_pair (mem_filter.mp w.2).2.1.symm; omega
      · have hh1in := (mem_filter.mp h1').2
        rw [mem_insert, mem_singleton] at hh1in
        rcases hh1in with h | h
        · exact h12 h
        · exact (mem_filter.mp w.2).2.2.1 h.symm
    have hex : ∃ w' : {w' : Fin 12 // w' ∈ N2}, ({h2, w'.1} : Block) = ({h2, w.1} : Block) := ⟨w, rfl⟩
    dsimp only [c2]; rw [dif_neg hnotM1, dif_pos hex]
    have heq : hex.choose = w := by
      apply Subtype.ext
      have hmem : hex.choose.1 ∈ ({h2, w.1} : Block) :=
        Eq.mp (congrArg (fun S : Block => hex.choose.1 ∈ S) hex.choose_spec)
          (mem_insert_of_mem (mem_singleton_self hex.choose.1))
      rw [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact ((mem_filter.mp hex.choose.2).2.1 h).elim
      · exact h
    rw [heq]
  have hedge2_repr : ∀ e ∈ inc (E2 S') h2, e ∉ M1 →
      ∃ w : {w : Fin 12 // w ∈ N2}, ({h2, w.1} : Block) = e := by
    intro e he hnotM1
    have he' := mem_filter.mp he
    have hcard2 : e.card = 2 := (mem_filter.mp he'.1).2
    have hpos : 0 < (e.erase h2).card := by rw [card_erase_of_mem he'.2, hcard2]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos; have hw' := mem_erase.mp hw
    have heq : ({h2, w} : Block) = e :=
      eq_of_subset_of_card_le (fun x hx => by
        rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact he'.2; exact hw'.2)
        (by rw [hcard2, card_pair hw'.1.symm])
    have hw1 : w ≠ h1 := by
      intro rfl; exact hnotM1 (mem_union_right _ (mem_filter.mpr ⟨he'.1, hw'.2⟩))
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw'.1, hw1, heq.symm ▸ he'.1⟩⟩, heq⟩
  refine ⟨c2, ?_⟩
  rw [hcov_S']
  intro a ha b hb hne hint
  by_cases haM : a ∈ M1 <;> by_cases hbM : b ∈ M1
  · rw [hc2_M1 a haM, hc2_M1 b hbM]; exact hc1 a haM b hbM hne hint
  · have hb2 : b ∈ inc (E2 S') h2 := (mem_union.mp hb).resolve_left hbM
    obtain ⟨w, rfl⟩ := hedge2_repr b hb2 hbM
    rw [hc2_M1 a haM, hc2_edge w]
    have hfw := mem_filter.mp (hf2_mem w); obtain ⟨z, hz⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.2 with rfl | rfl
    · exact (mem_filter.mp hfw.1).2 a (mem_filter.mpr ⟨haM, hz.1⟩)
    · exact hfw.2 a (mem_filter.mpr ⟨haM, hz.1⟩)
  · have ha2 : a ∈ inc (E2 S') h2 := (mem_union.mp ha).resolve_left haM
    obtain ⟨w, rfl⟩ := hedge2_repr a ha2 haM
    rw [hc2_edge w, hc2_M1 b hbM]
    have hfw := mem_filter.mp (hf2_mem w); obtain ⟨z, hz⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    · exact ((mem_filter.mp hfw.1).2 b (mem_filter.mpr ⟨hbM, hz.2⟩)).symm
    · exact (hfw.2 b (mem_filter.mpr ⟨hbM, hz.2⟩)).symm
  · have ha2 : a ∈ inc (E2 S') h2 := (mem_union.mp ha).resolve_left haM
    have hb2 : b ∈ inc (E2 S') h2 := (mem_union.mp hb).resolve_left hbM
    obtain ⟨w1, rfl⟩ := hedge2_repr a ha2 haM
    obtain ⟨w2, rfl⟩ := hedge2_repr b hb2 hbM
    rw [hc2_edge w1, hc2_edge w2]
    intro hcol; exact hne (congrArg (fun x : {w : Fin 12 // w ∈ N2} => ({h2, x.1} : Block)) (hf2_inj hcol))


/- ## Section 4: Analytic Closure of `3 ≤ n_5` (`close_n5_ge_3`) -/

private lemma no_four_5blocks_12 {L : Space} (hL : IsLinSpace L) :
    (L.filter fun b => b.card = 5).card ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ (L.filter fun b => b.card = 5).card := by omega
  obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq h4
  have hinter_le1 : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hne =>
    hL.hinter A (mem_filter.mp (hFsub hA)).1 B (mem_filter.mp (hFsub hB)).1 hne
  have hcard5 : ∀ A ∈ F, A.card = 5 := fun A hA => (mem_filter.mp (hFsub hA)).2
  obtain ⟨A1, hA1⟩ := card_pos.mp (by omega : 0 < F.card)
  set F1 := F.erase A1
  have hF1c : F1.card = 3 := by rw [card_erase_of_mem hA1, hFcard]
  obtain ⟨A2, hA2⟩ := card_pos.mp (by omega : 0 < F1.card)
  set F2 := F1.erase A2
  have hF2c : F2.card = 2 := by rw [card_erase_of_mem hA2, hF1c]
  obtain ⟨A3, A4, h34, hF2eq⟩ := card_eq_two.mp hF2c
  have hA2F : A2 ∈ F := mem_of_mem_erase hA2
  have h12 : A1 ≠ A2 := (mem_erase.mp hA2).1.symm
  have hA3F2 : A3 ∈ F2 := hF2eq ▸ mem_insert_self A3 {A4}
  have hA4F2 : A4 ∈ F2 := hF2eq ▸ mem_insert_of_mem (mem_singleton_self A4)
  have hA3F1 : A3 ∈ F1 := mem_of_mem_erase hA3F2
  have hA4F1 : A4 ∈ F1 := mem_of_mem_erase hA4F2
  have hA3F : A3 ∈ F := mem_of_mem_erase hA3F1
  have hA4F : A4 ∈ F := mem_of_mem_erase hA4F1
  have h13 : A1 ≠ A3 := (mem_erase.mp hA3F1).1.symm
  have h14 : A1 ≠ A4 := (mem_erase.mp hA4F1).1.symm
  have h23 : A2 ≠ A3 := (mem_erase.mp hA3F2).1.symm
  have h24 : A2 ≠ A4 := (mem_erase.mp hA4F2).1.symm
  have h5_1 := hcard5 A1 hA1; have h5_2 := hcard5 A2 hA2F
  have h5_3 := hcard5 A3 hA3F; have h5_4 := hcard5 A4 hA4F
  have hi12 := hinter_le1 A1 hA1 A2 hA2F h12
  have hi13 := hinter_le1 A1 hA1 A3 hA3F h13
  have hi14 := hinter_le1 A1 hA1 A4 hA4F h14
  have hi23 := hinter_le1 A2 hA2F A3 hA3F h23
  have hi24 := hinter_le1 A2 hA2F A4 hA4F h24
  have hi34 := hinter_le1 A3 hA3F A4 hA4F h34
  have hu12 : 9 ≤ (A1 ∪ A2).card := by
    have := card_union_add_card_inter A1 A2; omega
  have hu123 : 12 ≤ ((A1 ∪ A2) ∪ A3).card := by
    have h1 := card_union_add_card_inter (A1 ∪ A2) A3
    have h2 : ((A1 ∪ A2) ∩ A3).card ≤ (A1 ∩ A3).card + (A2 ∩ A3).card := by
      rw [union_inter_distrib_right]; exact card_union_le _ _
    omega
  have hu1234 : 14 ≤ (((A1 ∪ A2) ∪ A3) ∪ A4).card := by
    have h1 := card_union_add_card_inter ((A1 ∪ A2) ∪ A3) A4
    have h2 : (((A1 ∪ A2) ∪ A3) ∩ A4).card ≤ (A1 ∩ A4).card + (A2 ∩ A4).card + (A3 ∩ A4).card := by
      rw [union_inter_distrib_right, union_inter_distrib_right]
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    omega
  have hle12 : (((A1 ∪ A2) ∪ A3) ∪ A4).card ≤ 12 :=
    (card_le_univ _).trans_eq (Fintype.card_fin 12)
  omega

/-- Analytic closure of all `n = 12`, `b_max ≤ 5`, `L.card ≤ 35` spaces with at least 3 blocks of size 5. -/
private theorem close_n5_ge_3 {L : Space} (hL : IsLinSpace L)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hL35 : L.card ≤ 35)
    (hn5_3 : 3 ≤ (L.filter fun b => b.card = 5).card) :
    Colorable L := by
  by_contra hnot
  obtain ⟨S', hS'L, hS'not, hS'min⟩ := exists_min_uncolorable hnot
  have hk2 : 2 ≤ (H8 S').card := h8_card_ge_two hL hle5 hL35 hS'L hS'not hS'min
  have hn5_eq3 : (L.filter fun b => b.card = 5).card = 3 := by
    have := no_four_5blocks_12 hL; omega
  set F5 := L.filter fun b => b.card = 5
  obtain ⟨B1, hB1⟩ := card_pos.mp (by omega : 0 < F5.card)
  obtain ⟨B2, B3, h23, hF5eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hB1, hn5_eq3] : (F5.erase B1).card = 2)
  have hB2_er : B2 ∈ F5.erase B1 := hF5eq ▸ mem_insert_self B2 {B3}
  have hB3_er : B3 ∈ F5.erase B1 := hF5eq ▸ mem_insert_of_mem (mem_singleton_self B3)
  have h12 : B1 ≠ B2 := (mem_erase.mp hB2_er).1.symm
  have h13 : B1 ≠ B3 := (mem_erase.mp hB3_er).1.symm
  have hB2 : B2 ∈ F5 := mem_of_mem_erase hB2_er
  have hB3 : B3 ∈ F5 := mem_of_mem_erase hB3_er
  have hB1L : B1 ∈ L := (mem_filter.mp hB1).1; have hB1c : B1.card = 5 := (mem_filter.mp hB1).2
  have hB2L : B2 ∈ L := (mem_filter.mp hB2).1; have hB2c : B2.card = 5 := (mem_filter.mp hB2).2
  have hB3L : B3 ∈ L := (mem_filter.mp hB3).1; have hB3c : B3.card = 5 := (mem_filter.mp hB3).2
  have hi12 : (B1 ∩ B2).card ≤ 1 := hL.hinter B1 hB1L B2 hB2L h12
  have hi13 : (B1 ∩ B3).card ≤ 1 := hL.hinter B1 hB1L B3 hB3L h13
  have hi23 : (B2 ∩ B3).card ≤ 1 := hL.hinter B2 hB2L B3 hB3L h23
  -- Exact triangle intersection & full cover B1 ∪ B2 ∪ B3 = univ
  have hu12 := card_union_add_card_inter B1 B2
  have hu123 := card_union_add_card_inter (B1 ∪ B2) B3
  have hint_u : ((B1 ∪ B2) ∩ B3).card + ((B1 ∩ B3) ∩ (B2 ∩ B3)).card =
      (B1 ∩ B3).card + (B2 ∩ B3).card := by
    rw [union_inter_distrib_right]; exact card_union_add_card_inter _ _
  have hle12 : ((B1 ∪ B2) ∪ B3).card ≤ 12 := (card_le_univ _).trans_eq (Fintype.card_fin 12)
  have hcard_u : ((B1 ∪ B2) ∪ B3).card = 12 := by omega
  have huniv : (B1 ∪ B2) ∪ B3 = univ := eq_univ_of_card _ (by simpa using hcard_u)
  have hi12_eq1 : (B1 ∩ B2).card = 1 := by omega
  have hi13_eq1 : (B1 ∩ B3).card = 1 := by omega
  have hi23_eq1 : (B2 ∩ B3).card = 1 := by omega
  have htri_empty : ((B1 ∩ B3) ∩ (B2 ∩ B3)).card = 0 := by omega
  have hno_triple : ∀ w : Fin 12, ¬ (w ∈ B1 ∧ w ∈ B2 ∧ w ∈ B3) := by
    intro w ⟨hw1, hw2, hw3⟩
    have hm : w ∈ (B1 ∩ B3) ∩ (B2 ∩ B3) := mem_inter.mpr ⟨mem_inter.mpr ⟨hw1, hw3⟩, mem_inter.mpr ⟨hw2, hw3⟩⟩
    have := card_pos.mpr ⟨w, hm⟩; omega
  -- Helper: any vertex in two distinct 5-blocks has deg L ≤ 5
  have hdeg_inter : ∀ {X Y : Block}, X ∈ L → Y ∈ L → X ≠ Y → X.card = 5 → Y.card = 5 →
      ∀ z : Fin 12, z ∈ X → z ∈ Y → deg L z ≤ 5 := by
    intro X Y hXL hYL hXY hXc hYc z hzX hzY
    have h11 := sum_inc_card_sub_one_eq_11 hL z
    have hsub : ({X, Y} : Space) ⊆ inc L z := by
      intro b hb; rw [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
    have hsplit : ∑ b ∈ ({X, Y} : Space), (b.card - 1) +
        ∑ b ∈ inc L z \ {X, Y}, (b.card - 1) = 11 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub, h11]
    rw [sum_pair hXY, hXc, hYc] at hsplit
    have hrem : (inc L z \ {X, Y}).card ≤ ∑ b ∈ inc L z \ {X, Y}, (b.card - 1) := by
      calc (inc L z \ {X, Y}).card = ∑ _b ∈ inc L z \ {X, Y}, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun b hb => by
            have := hL.hcard b (mem_filter.mp (mem_sdiff.mp hb).1).1; omega
    have hc := card_sdiff_of_subset hsub
    rw [card_pair hXY] at hc
    have hge2 : 2 ≤ deg L z := (card_pair hXY).symm.trans_le (card_le_card hsub)
    dsimp only [deg] at hge2 ⊢; omega
  -- Helper: any vertex in a single 5-block has deg L ≤ 8
  have hdeg_single : ∀ {X : Block}, X ∈ L → X.card = 5 → ∀ v : Fin 12, v ∈ X → deg L v ≤ 8 := by
    intro X hXL hXc v hvX
    have h11 := sum_inc_card_sub_one_eq_11 hL v
    have hXin : X ∈ inc L v := mem_filter.mpr ⟨hXL, hvX⟩
    have hadd : (X.card - 1) + ∑ b ∈ (inc L v).erase X, (b.card - 1) = 11 := by
      rw [add_sum_erase (inc L v) (fun b => b.card - 1) hXin, h11]
    have hrem : ((inc L v).erase X).card ≤ ∑ b ∈ (inc L v).erase X, (b.card - 1) := by
      calc ((inc L v).erase X).card = ∑ _b ∈ (inc L v).erase X, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun b hb => by
            have := hL.hcard b (mem_filter.mp (mem_of_mem_erase hb)).1; omega
    rw [card_erase_of_mem hXin] at hrem
    have hpos : 1 ≤ deg L v := card_pos.mpr ⟨X, hXin⟩
    dsimp only [deg] at hpos ⊢; omega
  -- Helper: for any permutation (X, Y, Z) of (B1, B2, B3), v ∈ X \ (Y ∪ Z) and z ∈ Y ∩ Z implies {v, z} ∈ L
  have hpair_opp : ∀ {X Y Z : Block}, X ∈ L → Y ∈ L → Z ∈ L → X ≠ Y → X ≠ Z → Y ≠ Z →
      (X ∪ Y) ∪ Z = univ → (∀ w, ¬ (w ∈ X ∧ w ∈ Y ∧ w ∈ Z)) →
      ∀ v z : Fin 12, v ∈ X → v ∉ Y → v ∉ Z → z ∈ Y → z ∈ Z → ({v, z} : Block) ∈ L := by
    intro X Y Z hXL hYL hZL _ _ _ hcov3 hnotri v z hvX hvY hvZ hzY hzZ
    have hvz : v ≠ z := fun h => hvY (h ▸ hzY)
    obtain ⟨b, hbL, hvb, hzb⟩ := hL.hcover v z hvz
    have hbeq : b = {v, z} := by
      ext w; simp only [mem_insert, mem_singleton]
      constructor
      · intro hwb
        by_contra hne; push Not at hne
        have hw_in : w ∈ (X ∪ Y) ∪ Z := hcov3.symm ▸ mem_univ w
        simp only [mem_union] at hw_in
        rcases hw_in with (hwX | hwY) | hwZ
        · have hbX : b = X := unique_block_of_pair hL hne.1.symm hbL hXL hvb hwb hvX hwX
          exact hnotri z ⟨hbX ▸ hzb, hzY, hzZ⟩
        · have hbY : b = Y := unique_block_of_pair hL hne.2.symm hbL hYL hzb hwb hzY hwY
          exact hvY (hbY ▸ hvb)
        · have hbZ : b = Z := unique_block_of_pair hL hne.2.symm hbL hZL hzb hwb hzZ hwZ
          exact hvZ (hbZ ▸ hvb)
      · rintro (rfl | rfl) <;> assumption
    exact hbeq ▸ hbL
  -- Every vertex v : Fin 12 satisfies deg S' v ≤ 7!
  have hall_le7 : ∀ v : Fin 12, deg S' v ≤ 7 := by
    intro v
    have hdeg_le : deg S' v ≤ deg L v := card_le_card (filter_subset_filter _ hS'L)
    have hdrop : ∀ {X Y Z : Block}, X ∈ L → Y ∈ L → Z ∈ L → X ≠ Y → X ≠ Z → Y ≠ Z →
        X.card = 5 → Y.card = 5 → Z.card = 5 →
        (X ∪ Y) ∪ Z = univ → (∀ w, ¬ (w ∈ X ∧ w ∈ Y ∧ w ∈ Z)) → (Y ∩ Z).Nonempty →
        v ∈ X → v ∉ Y → v ∉ Z → deg S' v ≤ 7 := by
      intro X Y Z hXL hYL hZL hXY hXZ hYZ hXc hYc hZc hcov3 hnotri hYZne hvX hvY hvZ
      obtain ⟨z, hz⟩ := hYZne
      have hzY := (mem_inter.mp hz).1; have hzZ := (mem_inter.mp hz).2
      have hvz : v ≠ z := fun h => hvY (h ▸ hzY)
      have heL : ({v, z} : Block) ∈ L :=
        hpair_opp hXL hYL hZL hXY hXZ hYZ hcov3 hnotri v z hvX hvY hvZ hzY hzZ
      have hdv8 : deg L v ≤ 8 := hdeg_single hXL hXc v hvX
      have hdz5 : deg L z ≤ 5 := hdeg_inter hYL hZL hYZ hYc hZc z hzY hzZ
      have hnotS' : ({v, z} : Block) ∉ S' := by
        intro heS'
        have h14 := (kempe_edge_rule1_12 hL hS'L hS'not hS'min hvz heS').1
        have hdzS' : deg S' z ≤ deg L z := card_le_card (filter_subset_filter _ hS'L)
        omega
      have hsub : inc S' v ⊆ (inc L v).erase ({v, z} : Block) := by
        intro b hb
        have hb' := mem_filter.mp hb
        exact mem_erase.mpr ⟨fun h => hnotS' (h ▸ hb'.1), mem_filter.mpr ⟨hS'L hb'.1, hb'.2⟩⟩
      have hle := card_le_card hsub
      have hvz_in : ({v, z} : Block) ∈ inc L v := mem_filter.mpr ⟨heL, mem_insert_self v {z}⟩
      rw [card_erase_of_mem hvz_in] at hle
      dsimp only [deg] at hdv8 ⊢; omega
    by_cases hv1 : v ∈ B1 <;> by_cases hv2 : v ∈ B2 <;> by_cases hv3 : v ∈ B3
    · exact (hno_triple v ⟨hv1, hv2, hv3⟩).elim
    · exact hdeg_le.trans ((hdeg_inter hB1L hB2L h12 hB1c hB2c v hv1 hv2).trans (by omega))
    · exact hdeg_le.trans ((hdeg_inter hB1L hB3L h13 hB1c hB3c v hv1 hv3).trans (by omega))
    · exact hdrop hB1L hB2L hB3L h12 h13 h23 hB1c hB2c hB3c huniv hno_triple
        (card_pos.mp (by omega)) hv1 hv2 hv3
    · exact hdeg_le.trans ((hdeg_inter hB2L hB3L h23 hB2c hB3c v hv2 hv3).trans (by omega))
    · exact hdrop hB2L hB1L hB3L h12.symm h23 h13 hB2c hB1c hB3c
        (by rw [union_comm B2 B1, huniv]) (fun w ⟨h2, h1, h3⟩ => hno_triple w ⟨h1, h2, h3⟩)
        (card_pos.mp (by omega)) hv2 hv1 hv3
    · exact hdrop hB3L hB1L hB2L h13.symm h23.symm h12 hB3c hB1c hB2c
        (by ext w; have := mem_univ w; rw [← huniv] at this; simp only [mem_union, mem_univ, iff_true] at this ⊢; tauto)
        (fun w ⟨h3, h1, h2⟩ => hno_triple w ⟨h1, h2, h3⟩)
        (card_pos.mp (by omega)) hv3 hv1 hv2
    · exfalso; have hm : v ∈ (B1 ∪ B2) ∪ B3 := huniv.symm ▸ mem_univ v
      simp only [mem_union] at hm; tauto
  have hH8_empty : (H8 S').card = 0 := by
    apply card_eq_zero.mpr; ext v; simp only [H8, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    have := hall_le7 v; omega
  omega

/- ## Section 5: Analytic Closure of `19 ≤ L.card ≤ 27` (`close_card_le_27`) -/

private lemma h8_ge3_le27_arith (n5 sL n2 k c8 c9 c10 u6 : ℕ)
    (hn5 : n5 ≤ 2)
    (hvol : 2 * sL + 3 * n5 ≤ 147)
    (hmir : 3 * sL + n2 + n5 ≤ 228)
    (hn2_bound : 5 * n2 ≤ 96 + 4 * n5)
    (hk3 : 3 ≤ k) (hk12 : k ≤ 12)
    (hc_sum : c8 + c9 + c10 = k)
    (hc8_k6 : 1 ≤ c8 → 6 ≤ k)
    (hu6_le : u6 ≤ 12 - k)
    (hu6_lb : 1 ≤ c9 → 7 ≤ (k - 1) + u6)
    (hsdeg_2 : 5 * c8 + 7 * c9 + 9 * c10 ≤ 2 * n2)
    (hsdeg_p : 2 * (5 * c8 + 7 * c9 + 9 * c10) ≤ 2 * n2 + k * (k - 1))
    (hsL_lb1 : n5 ≤ 1 → 8 * c8 + 9 * c9 + 10 * c10 + 4 * (12 - k) + 2 * u6 ≤ sL)
    (hsL_lb2 : n5 = 2 → 8 * c8 + 9 * c9 + 10 * c10 + 4 * (12 - k) + 2 * u6 ≤ sL + 1) :
    False := by
  rcases Nat.eq_zero_or_pos c8 with hc8z | hc8p
  · rcases Nat.eq_zero_or_pos c9 with hc9z | hc9p
    · interval_cases k <;> interval_cases n5 <;> omega
    · have := hu6_lb hc9p; interval_cases k <;> interval_cases n5 <;> omega
  · have := hc8_k6 hc8p
    rcases Nat.eq_zero_or_pos c9 with hc9z | hc9p
    · interval_cases k <;> interval_cases n5 <;> omega
    · have := hu6_lb hc9p; interval_cases k <;> interval_cases n5 <;> omega

/-- Analytic closure of the entire cone-free low-block regime `19 ≤ L.card ≤ 27`. -/
private theorem close_card_le_27 {L : Space} (hL : IsLinSpace L)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hL27 : L.card ≤ 27)
    (hno_cone : ∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      28 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) :
    Colorable L := by
  by_cases hn5_3 : 3 ≤ (L.filter fun b => b.card = 5).card
  · exact close_n5_ge_3 hL hle5 (by omega) hn5_3
  have hn5_le2 : (L.filter fun b => b.card = 5).card ≤ 2 := by omega
  by_contra hnot
  obtain ⟨S', hS'L, hS'not, hS'min⟩ := exists_min_uncolorable hnot
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  -- No cone vertex => every vertex has deg L v ≤ 10
  have hdeg_le10 : ∀ v : Fin 12, deg S' v ≤ 10 := by
    intro v
    have hex3 : ∃ a ∈ L, v ∈ a ∧ 3 ≤ a.card := by
      by_contra hno; push Not at hno
      have hall2 : ∀ a ∈ L, v ∈ a → a.card = 2 := fun a ha hva => by
        have := hL.hcard a ha; have := hno a ha hva; omega
      have := (hno_cone v hall2).1; omega
    obtain ⟨a, haL, hva, ha3⟩ := hex3
    have hL3pos : 1 ≤ deg (L3 L) v := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨haL, ha3⟩, hva⟩⟩
    have h11 := deg_add_deg_L3_le_11 hL.hcard hL.hinter v
    have hle : deg S' v ≤ deg L v := card_le_card (filter_subset_filter _ hS'L)
    omega
  obtain ⟨hcnt, hpairs, hvol, hmir, h5n2⟩ := identities_12 hL hle5
  set n2 := (L.filter fun a => a.card = 2).card
  set n3 := (L.filter fun a => a.card = 3).card
  set n4 := (L.filter fun a => a.card = 4).card
  set n5 := (L.filter fun a => a.card = 5).card
  set sL := ∑ a ∈ L, a.card
  have hsL73 : sL ≤ 73 := by omega
  have hsum_le : ∑ b ∈ S', b.card ≤ sL := sum_card_le_of_sub hS'L
  have hsum73 : ∑ b ∈ S', b.card ≤ 73 := hsum_le.trans hsL73
  have hk2 : 2 ≤ (H8 S').card := h8_card_ge_two hL hle5 (by omega) hS'L hS'not hS'min
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H8 S', h ∈ e := by
    intro e he; have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega) huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  by_cases hk_eq2 : (H8 S').card = 2
  · -- Case |H8| = 2
    obtain ⟨h1, h2, h12, hh12eq⟩ := card_eq_two.mp hk_eq2
    have hcov_S' : S' = (L3 S' ∪ inc (E2 S') h1) ∪ inc (E2 S') h2 := by
      ext e; simp only [mem_union, L3, inc, E2, mem_filter]
      constructor
      · intro he
        by_cases h3 : 3 ≤ e.card
        · exact Or.inl (Or.inl ⟨he, h3⟩)
        · have he2 : e.card = 2 := by have := h2S' e he; omega
          obtain ⟨h, hh, hhe⟩ := hvc e (mem_filter.mpr ⟨he, he2⟩)
          rw [hh12eq, mem_insert, mem_singleton] at hh
          rcases hh with rfl | rfl
          · exact Or.inl (Or.inr ⟨⟨he, he2⟩, hhe⟩)
          · exact Or.inr ⟨⟨he, he2⟩, hhe⟩
      · rintro ((⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) <;> exact h
    by_cases hs3_12 : (L3 S').card ≤ 12
    · exact hS'not (color_two_stars_of_s3_le12 hL hS'L h12 hs3_12 hcov_S')
    · -- 13 ≤ (L3 S').card!
      have hno7 : ∀ x : Fin 12, deg S' x ≠ 7 := by
        intro x hx7
        have hg3 : 3 ≤ deg (E2 S') x := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' x; omega
        set N := univ.filter (fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 S')
        have hNc : N.card = deg (E2 S') x := g2_nbr_card_eq_deg x
        have hNsub : N ⊆ H8 S' := fun w hw =>
          (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
            (mem_filter.mp hw).2.1.symm (mem_filter.mp (mem_filter.mp hw).2.2).1).2.1 hx7
        have := card_le_card hNsub; omega
      have hge9 : ∀ h ∈ H8 S', 9 ≤ deg S' h := by
        intro h hh; have hh8 := (mem_filter.mp hh).2
        by_contra hlt; have heq8 : deg S' h = 8 := by omega
        have hg5 : 5 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
        set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
        have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
        have hNsub : N ⊆ H8 S' := fun w hw =>
          (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
            (mem_filter.mp hw).2.1.symm (mem_filter.mp (mem_filter.mp hw).2.2).1).2.2.2.1 (by omega) heq8
        have := card_le_card hNsub; omega
      have hd1 : 9 ≤ deg S' h1 := hge9 h1 (hh12eq.symm ▸ mem_insert_self h1 {h2})
      have hd2 : 9 ≤ deg S' h2 := hge9 h2 (hh12eq.symm ▸ mem_insert_of_mem (mem_singleton_self h2))
      have hg1 : 7 ≤ deg (E2 S') h1 := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h1; omega
      have hg2 : 7 ≤ deg (E2 S') h2 := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h2; omega
      have hE2_13 : 13 ≤ (E2 S').card := by
        have hsub : inc (E2 S') h1 ∪ inc (E2 S') h2 ⊆ E2 S' := union_subset (filter_subset _ _) (filter_subset _ _)
        have hinter1 : (inc (E2 S') h1 ∩ inc (E2 S') h2).card ≤ 1 := by
          have heq : inc (E2 S') h1 ∩ inc (E2 S') h2 = inc (inc (E2 S') h1) h2 := by
            ext e; simp only [inc, mem_inter, mem_filter]; exact ⟨fun ⟨⟨ha, hb⟩, ⟨_, hc⟩⟩ => ⟨⟨ha, hb⟩, hc⟩, fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hb⟩, ⟨ha, hc⟩⟩⟩
          rw [heq]; exact inc_star1_card_le_one h12.symm
        have huc := card_union_add_card_inter (inc (E2 S') h1) (inc (E2 S') h2)
        have hle := card_le_card hsub; rw [← deg, ← deg] at huc; omega
      have hn2_ge13 : 13 ≤ n2 := hE2_13.trans (card_le_card (filter_subset_filter _ hS'L))
      have hL3_ge13 : 13 ≤ n3 + n4 + n5 := by
        have h1 : (L3 S').card ≤ (L3 L).card := card_le_card (filter_subset_filter _ hS'L)
        have h2 := space_card_eq_E2_add_L3 hL.hcard
        change L.card = n2 + (L3 L).card at h2
        omega
      -- Pure arithmetic forces n2 ≤ 14 and sL ≤ 71!
      have hn2_le14 : n2 ≤ 14 := by omega
      have hsL_le71 : sL ≤ 71 := by
        -- 3*n4 + 7*n5 = 66 - L.card - 2*(n3+n4+n5) = 66 - n2 - 3*(n3+n4+n5)
        -- With n2 ∈ {13, 14} and n3+n4+n5 ∈ {13, 14}: only (13,13) => sL=69 and (14,13) => sL=71!
        have hL3_le14 : n3 + n4 + n5 ≤ 14 := by omega
        have h37 : 3 * n4 + 7 * n5 + n2 + 3 * (n3 + n4 + n5) = 66 := by omega
        interval_cases h_n2 : n2 <;> interval_cases h_n5 : n5 <;> omega
      -- Now deg S' h1 = 9 (cannot be 10 since 9 + 7 - 1 = 15 > 14 = n2!)
      have hd1_eq9 : deg S' h1 = 9 := by
        by_contra hne9
        have hd1_10 : deg S' h1 = 10 := by have := hdeg_le10 h1; omega
        have hg1_9 : 9 ≤ deg (E2 S') h1 := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h1; omega
        have hE2_15 : 15 ≤ (E2 S').card := by
          have hsub : inc (E2 S') h1 ∪ inc (E2 S') h2 ⊆ E2 S' := union_subset (filter_subset _ _) (filter_subset _ _)
          have hinter1 : (inc (E2 S') h1 ∩ inc (E2 S') h2).card ≤ 1 := by
            have heq : inc (E2 S') h1 ∩ inc (E2 S') h2 = inc (inc (E2 S') h1) h2 := by
              ext e; simp only [inc, mem_inter, mem_filter]; exact ⟨fun ⟨⟨ha, hb⟩, ⟨_, hc⟩⟩ => ⟨⟨ha, hb⟩, hc⟩, fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hb⟩, ⟨ha, hc⟩⟩⟩
            rw [heq]; exact inc_star1_card_le_one h12.symm
          have huc := card_union_add_card_inter (inc (E2 S') h1) (inc (E2 S') h2)
          have hle := card_le_card hsub; rw [← deg, ← deg] at huc; omega
        have hle_n2 : (E2 S').card ≤ n2 := card_le_card (filter_subset_filter _ hS'L)
        omega
      -- Since ∑ |b| ≤ 71 ≤ 72, every 2-neighbor of h1 has deg ≥ 7, hence lies in H8 (since no deg 7)!
      set N := univ.filter (fun w => w ≠ h1 ∧ ({h1, w} : Block) ∈ E2 S')
      have hNc : N.card = deg (E2 S') h1 := g2_nbr_card_eq_deg h1
      have hNsub : N ⊆ H8 S' := by
        intro w hw
        have hw' := (mem_filter.mp hw).2
        have hw7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
          hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.2.2 (by omega) hd1_eq9
        have hne7 := hno7 w
        exact mem_filter.mpr ⟨mem_univ w, by omega⟩
      have := card_le_card hNsub
      omega
  · -- Case |H8| ≥ 3: killed by pure linear arithmetic h8_ge3_le27_arith!
    have hk3 : 3 ≤ (H8 S').card := by omega
    have hk12 : (H8 S').card ≤ 12 := (card_le_univ _).trans_eq (Fintype.card_fin 12)
    set H := H8 S'
    set C8 := H.filter (fun v => deg S' v = 8)
    set C9 := H.filter (fun v => deg S' v = 9)
    set C10 := H.filter (fun v => deg S' v = 10)
    have hc_sum : C8.card + C9.card + C10.card = H.card := by
      have hd1 : Disjoint C8 C9 := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (C8 ∪ C9) C10 := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
      have hun : (C8 ∪ C9) ∪ C10 = H := by
        ext v; simp only [C8, C9, C10, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hv; have h8 := (mem_filter.mp hv).2; have h10 := hdeg_le10 v
          interval_cases deg S' v
          · exact Or.inl (Or.inl ⟨hv, rfl⟩)
          · exact Or.inl (Or.inr ⟨hv, rfl⟩)
          · exact Or.inr ⟨hv, rfl⟩
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hun]
    have hc8_k6 : 1 ≤ C8.card → 6 ≤ H.card := by
      intro hc8p
      obtain ⟨h, hh⟩ := card_pos.mp hc8p
      have hhH : h ∈ H := (mem_filter.mp hh).1
      have hh8 : deg S' h = 8 := (mem_filter.mp hh).2
      have hg5 : 5 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
      set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
      have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
      have hNsub : N ⊆ H.erase h := fun w hw =>
        mem_erase.mpr ⟨(mem_filter.mp hw).2.1,
          (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
            (mem_filter.mp hw).2.1.symm (mem_filter.mp (mem_filter.mp hw).2.2).1).2.2.2.1 (by omega) hh8⟩
      have hle := card_le_card hNsub
      rw [card_erase_of_mem hhH] at hle; omega
    set U6 := (univ \ H).filter (fun v => 6 ≤ deg S' v)
    have hu6_le : U6.card ≤ 12 - H.card := by
      have h1 : U6.card ≤ (univ \ H).card := card_le_card (filter_subset _ _)
      have h2 : (univ \ H).card = 12 - H.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      omega
    have hu6_lb : 1 ≤ C9.card → 7 ≤ (H.card - 1) + U6.card := by
      intro hc9p
      obtain ⟨h, hh⟩ := card_pos.mp hc9p
      have hhH : h ∈ H := (mem_filter.mp hh).1
      have hh9 : deg S' h = 9 := (mem_filter.mp hh).2
      have hg7 : 7 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
      set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
      have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
      have hNsub : N ⊆ H.erase h ∪ U6 := by
        intro w hw; have hw' := (mem_filter.mp hw).2
        have hw6 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
          hw'.1.symm (mem_filter.mp hw'.2).1).2.2.2.2.1 (by omega) hh9
        by_cases hwH : w ∈ H
        · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, hw6⟩)
      have hle := (card_le_card hNsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hhH] at hle; omega
    have hsdeg_lb : 5 * C8.card + 7 * C9.card + 9 * C10.card ≤ ∑ h ∈ H, deg (E2 S') h := by
      have hd1 : Disjoint C8 C9 := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (C8 ∪ C9) C10 := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
      have hun : (C8 ∪ C9) ∪ C10 = H := by
        ext v; simp only [C8, C9, C10, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hv; have h8 := (mem_filter.mp hv).2; have h10 := hdeg_le10 v
          interval_cases deg S' v
          · exact Or.inl (Or.inl ⟨hv, rfl⟩)
          · exact Or.inl (Or.inr ⟨hv, rfl⟩)
          · exact Or.inr ⟨hv, rfl⟩
      rw [← hun, sum_union hd2, sum_union hd1]
      have h8 : 5 * C8.card ≤ ∑ h ∈ C8, deg (E2 S') h := by
        calc 5 * C8.card = ∑ _h ∈ C8, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun h hh => by
              have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; have := (mem_filter.mp hh).2; omega
      have h9 : 7 * C9.card ≤ ∑ h ∈ C9, deg (E2 S') h := by
        calc 7 * C9.card = ∑ _h ∈ C9, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun h hh => by
              have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; have := (mem_filter.mp hh).2; omega
      have h10 : 9 * C10.card ≤ ∑ h ∈ C10, deg (E2 S') h := by
        calc 9 * C10.card = ∑ _h ∈ C10, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun h hh => by
              have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; have := (mem_filter.mp hh).2; omega
      omega
    obtain ⟨hg2, hgp⟩ := g2_card_lower_bounds hinterS' hvc
    change ∑ h ∈ H, deg (E2 S') h ≤ 2 * (E2 S').card at hg2
    change 2 * (∑ h ∈ H, deg (E2 S') h) ≤ 2 * (E2 S').card + H.card * (H.card - 1) at hgp
    have hE2_le_n2 : (E2 S').card ≤ n2 := card_le_card (filter_subset_filter _ hS'L)
    set W := (univ \ H) \ U6
    have hW_card : W.card + U6.card = 12 - H.card := by
      have h1 : W.card = (univ \ H).card - U6.card := card_sdiff_of_subset (filter_subset _ _)
      have h2 : (univ \ H).card = 12 - H.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      omega
    have hsum_split : ∑ v ∈ H, deg L v + ∑ v ∈ U6, deg L v + ∑ v ∈ W, deg L v = sL := by
      have h1 : Disjoint H (univ \ H) := disjoint_sdiff
      have h2 : Disjoint U6 W := disjoint_sdiff
      have hu1 : H ∪ (univ \ H) = univ := union_sdiff_of_subset (subset_univ H)
      have hu2 : U6 ∪ W = univ \ H := union_sdiff_of_subset (filter_subset _ _)
      rw [add_assoc, ← sum_union h2, hu2, ← sum_union h1, hu1, sum_deg_eq_sum_card]
    have hsH : 8 * C8.card + 9 * C9.card + 10 * C10.card ≤ ∑ v ∈ H, deg L v := by
      have hd1 : Disjoint C8 C9 := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (C8 ∪ C9) C10 := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
      have hun : (C8 ∪ C9) ∪ C10 = H := by
        ext v; simp only [C8, C9, C10, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hv; have h8 := (mem_filter.mp hv).2; have h10 := hdeg_le10 v
          interval_cases deg S' v
          · exact Or.inl (Or.inl ⟨hv, rfl⟩)
          · exact Or.inl (Or.inr ⟨hv, rfl⟩)
          · exact Or.inr ⟨hv, rfl⟩
      rw [← hun, sum_union hd2, sum_union hd1]
      have h8 : 8 * C8.card ≤ ∑ h ∈ C8, deg L h := by
        calc 8 * C8.card = ∑ _h ∈ C8, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun h hh => by
              have := (mem_filter.mp hh).2; have : deg S' h ≤ deg L h := card_le_card (filter_subset_filter _ hS'L); omega
      have h9 : 9 * C9.card ≤ ∑ h ∈ C9, deg L h := by
        calc 9 * C9.card = ∑ _h ∈ C9, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun h hh => by
              have := (mem_filter.mp hh).2; have : deg S' h ≤ deg L h := card_le_card (filter_subset_filter _ hS'L); omega
      have h10 : 10 * C10.card ≤ ∑ h ∈ C10, deg L h := by
        calc 10 * C10.card = ∑ _h ∈ C10, 10 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun h hh => by
              have := (mem_filter.mp hh).2; have : deg S' h ≤ deg L h := card_le_card (filter_subset_filter _ hS'L); omega
      omega
    have hsU6 : 6 * U6.card ≤ ∑ v ∈ U6, deg L v := by
      calc 6 * U6.card = ∑ _v ∈ U6, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by
            have := (mem_filter.mp hv).2; have : deg S' v ≤ deg L v := card_le_card (filter_subset_filter _ hS'L); omega
    obtain ⟨hW1, hW2⟩ := sum_deg_lower_of_n5_le_two hL hle5 W
    exact h8_ge3_le27_arith n5 sL n2 H.card C8.card C9.card C10.card U6.card
      hn5_le2 (by omega) (by omega) (by omega) hk3 hk12 hc_sum hc8_k6 hu6_le hu6_lb
      (by omega) (by omega)
      (fun h => by have := hW1 h; omega)
      (fun h => by have := hW2 (by omega); omega)

/- ## Section 6: Analytic Closure of Full-Support All-Triples with `17 ≤ |L_{≥3}|` -/

private lemma all_triples_counts_12 {L : Space} (hL : IsLinSpace L) (hle3 : ∀ b ∈ L, b.card ≤ 3) :
    (E2 L).card + 3 * (L3 L).card = 66 ∧
    L.card + 2 * (L3 L).card = 66 ∧
    (∑ b ∈ L, b.card) + 3 * (L3 L).card = 132 ∧
    (∀ v : Fin 12, deg (E2 L) v + 2 * deg (L3 L) v = 11) ∧
    (∀ v : Fin 12, deg L v + deg (L3 L) v = 11) ∧
    (∑ v : Fin 12, (5 - deg (L3 L) v)) + 3 * (L3 L).card = 60 := by
  have hle5 : ∀ b ∈ L, b.card ≤ 5 := fun b hb => (hle3 b hb).trans (by omega)
  obtain ⟨hcnt, hpairs, hvol, _, _⟩ := identities_12 hL hle5
  have hn4 : (L.filter fun a => a.card = 4).card = 0 :=
    card_eq_zero.mpr (by ext a; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨ha, h4⟩; have := hle3 a ha; omega)
  have hn5 : (L.filter fun a => a.card = 5).card = 0 :=
    card_eq_zero.mpr (by ext a; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨ha, h5⟩; have := hle3 a ha; omega)
  have hL3_eq : L3 L = L.filter fun a => a.card = 3 := by
    ext a; simp only [L3, mem_filter]
    exact ⟨fun ⟨ha, h3⟩ => ⟨ha, by have := hle3 a ha; omega⟩, fun ⟨ha, h3⟩ => ⟨ha, by omega⟩⟩
  have hdeg23 : ∀ v : Fin 12, deg (E2 L) v + 2 * deg (L3 L) v = 11 := by
    intro v
    have h11 := E19H4Analytic.deg_L2_add_sum_L3_12 L hL.hcard hL.hinter hL.hcover v
    have hfeq : L.filter (fun e => e.card = 2 ∧ v ∈ e) = inc (E2 L) v := by
      ext b; simp only [inc, E2, mem_filter]; tauto
    have hfeq3 : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) = inc (L3 L) v := by
      ext b; simp only [inc, L3, mem_filter]; tauto
    rw [hfeq, hfeq3] at h11
    have hpt : ∀ a ∈ inc (L3 L) v, a.card - 1 = 2 := fun a ha => by
      have h3 := (mem_filter.mp (mem_filter.mp ha).1).2
      have hle := hle3 a (mem_filter.mp (mem_filter.mp ha).1).1; omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm] at h11
    exact h11
  have hdegL : ∀ v : Fin 12, deg L v + deg (L3 L) v = 11 := by
    intro v; have := deg_eq_E2_add_L3 hL.hcard v; have := hdeg23 v; omega
  have hsum3 : ∑ v : Fin 12, deg (L3 L) v = 3 * (L3 L).card := by
    rw [sum_deg_eq_sum_card]
    have hpt : ∀ b ∈ L3 L, b.card = 3 := fun b hb => by
      have h3 := (mem_filter.mp hb).2; have hle := hle3 b (mem_filter.mp hb).1; omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have hdef : (∑ v : Fin 12, (5 - deg (L3 L) v)) + 3 * (L3 L).card = 60 := by
    have hpt : ∀ v ∈ (univ : Finset (Fin 12)), (5 - deg (L3 L) v) + deg (L3 L) v = 5 := by
      intro v _; have := hdeg23 v; omega
    have hs := sum_congr rfl hpt
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum3] at hs
    exact hs
  have hL3_c : (L3 L).card = (L.filter fun a => a.card = 3).card := congrArg card hL3_eq
  refine ⟨by dsimp only [E2]; omega, by omega, by omega, hdeg23, hdegL, hdef⟩

private lemma close_all_triples_ge_18 {L S' : Space} (hL : IsLinSpace L)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (hS'L : S' ⊆ L)
    (hS'not : ¬ Colorable S') (hS'min : ∀ e ∈ S', Colorable (S'.erase e))
    (hm18 : 18 ≤ (L3 L).card)
    (_hdeg_le10 : ∀ v : Fin 12, deg S' v ≤ 10)
    (hdef_v : ∀ v : Fin 12, deg S' v ≤ 6 + (5 - deg (L3 L) v))
    (hk2 : 2 ≤ (H8 S').card) : False := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  obtain ⟨hn2, _, hvol, _, _, hdef⟩ := all_triples_counts_12 hL hle3
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := sum_card_le_of_sub hS'L
  have hdef6 : ∑ v : Fin 12, (5 - deg (L3 L) v) ≤ 6 := by omega
  have hsum78 : ∑ b ∈ S', b.card ≤ 78 := by omega
  have hn2_12 : (E2 L).card ≤ 12 := by omega
  by_cases hk_eq2 : (H8 S').card = 2
  · obtain ⟨h1, h2, h12, hh12eq⟩ := card_eq_two.mp hk_eq2
    have hno7 : ∀ x : Fin 12, deg S' x ≠ 7 := by
      intro x hx7
      have hg3 : 3 ≤ deg (E2 S') x := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' x; omega
      set N := univ.filter (fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 S')
      have hNc : N.card = deg (E2 S') x := g2_nbr_card_eq_deg x
      have hNsub : N ⊆ H8 S' := fun w hw =>
        (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
          (mem_filter.mp hw).2.1.symm (mem_filter.mp (mem_filter.mp hw).2.2).1).2.1 hx7
      have := card_le_card hNsub; omega
    have hge9 : ∀ h ∈ H8 S', 9 ≤ deg S' h := by
      intro h hh; have hh8 := (mem_filter.mp hh).2
      by_contra hlt; have heq8 : deg S' h = 8 := by omega
      have hg5 : 5 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
      set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
      have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
      have hNsub : N ⊆ H8 S' := by
        intro w hw; have hw' := (mem_filter.mp hw).2
        have hw7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
          hw'.1.symm (mem_filter.mp hw'.2).1).2.2.1 (by omega) heq8
        have := hno7 w; exact mem_filter.mpr ⟨mem_univ w, by omega⟩
      have := card_le_card hNsub; omega
    have hd1 : 9 ≤ deg S' h1 := hge9 h1 (hh12eq.symm ▸ mem_insert_self h1 {h2})
    have hd2 : 9 ≤ deg S' h2 := hge9 h2 (hh12eq.symm ▸ mem_insert_of_mem (mem_singleton_self h2))
    have hg1 : 7 ≤ deg (E2 S') h1 := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h1; omega
    have hg2 : 7 ≤ deg (E2 S') h2 := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h2; omega
    have hE2_13 : 13 ≤ (E2 S').card := by
      have hsub : inc (E2 S') h1 ∪ inc (E2 S') h2 ⊆ E2 S' := union_subset (filter_subset _ _) (filter_subset _ _)
      have hinter1 : (inc (E2 S') h1 ∩ inc (E2 S') h2).card ≤ 1 := by
        have heq : inc (E2 S') h1 ∩ inc (E2 S') h2 = inc (inc (E2 S') h1) h2 := by
          ext e; simp only [inc, mem_inter, mem_filter]; exact ⟨fun ⟨⟨ha, hb⟩, ⟨_, hc⟩⟩ => ⟨⟨ha, hb⟩, hc⟩, fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hb⟩, ⟨ha, hc⟩⟩⟩
        rw [heq]; exact inc_star1_card_le_one h12.symm
      have huc := card_union_add_card_inter (inc (E2 S') h1) (inc (E2 S') h2)
      have hle := card_le_card hsub; rw [← deg, ← deg] at huc; omega
    have hle_n2 : (E2 S').card ≤ (E2 L).card := card_le_card (filter_subset_filter _ hS'L)
    omega
  · have hk3 : 3 ≤ (H8 S').card := by omega
    have hsumH : 2 * (H8 S').card ≤ ∑ v ∈ H8 S', (5 - deg (L3 L) v) := by
      calc 2 * (H8 S').card = ∑ _v ∈ H8 S', 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by
            have h8 := (mem_filter.mp hv).2; have := hdef_v v; omega
    have hsum_all : ∑ v ∈ H8 S', (5 - deg (L3 L) v) + ∑ v ∈ univ \ H8 S', (5 - deg (L3 L) v) =
        ∑ v : Fin 12, (5 - deg (L3 L) v) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have hk_eq3 : (H8 S').card = 3 := by omega
    have hall_out0 : ∀ v ∈ univ \ H8 S', 5 - deg (L3 L) v = 0 := by
      intro v hv
      have hle : 5 - deg (L3 L) v ≤ ∑ w ∈ univ \ H8 S', (5 - deg (L3 L) w) :=
        single_le_sum (f := fun w => 5 - deg (L3 L) w) (fun _ _ => Nat.zero_le _) hv
      omega
    have hall_in8 : ∀ h ∈ H8 S', deg S' h = 8 := by
      intro h hh
      have h8 := (mem_filter.mp hh).2
      have h3_le : (5 - deg (L3 L) h) + 2 * ((H8 S').erase h).card ≤ ∑ v ∈ H8 S', (5 - deg (L3 L) v) := by
        rw [← add_sum_erase (H8 S') (fun v => 5 - deg (L3 L) v) hh]
        have : 2 * ((H8 S').erase h).card ≤ ∑ v ∈ (H8 S').erase h, (5 - deg (L3 L) v) := by
          calc _ = ∑ _v ∈ (H8 S').erase h, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun v hv => by
                have := (mem_filter.mp (mem_of_mem_erase hv)).2; have := hdef_v v; omega
        omega
      rw [card_erase_of_mem hh, hk_eq3] at h3_le
      have := hdef_v h; omega
    obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < (H8 S').card)
    have hh0_8 := hall_in8 h0 hh0
    have hg5 : 5 ≤ deg (E2 S') h0 := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h0; omega
    set N := univ.filter (fun w => w ≠ h0 ∧ ({h0, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h0 := g2_nbr_card_eq_deg h0
    have hNsub : N ⊆ (H8 S').erase h0 := by
      intro w hw; have hw' := (mem_filter.mp hw).2
      have hw7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
        hw'.1.symm (mem_filter.mp hw'.2).1).2.2.1 (by omega) hh0_8
      by_cases hwH : w ∈ H8 S'
      · exact mem_erase.mpr ⟨hw'.1, hwH⟩
      · exfalso
        have h0' := hall_out0 w (mem_sdiff.mpr ⟨mem_univ w, hwH⟩)
        have := hdef_v w; omega
    have hle := card_le_card hNsub
    rw [card_erase_of_mem hh0, hk_eq3] at hle; omega

private lemma close_all_triples_17_h8_eq2 {L S' : Space} (hL : IsLinSpace L)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (hS'L : S' ⊆ L)
    (hS'not : ¬ Colorable S') (hS'min : ∀ e ∈ S', Colorable (S'.erase e))
    (hm17_eq : (L3 L).card = 17)
    (hdeg_le10 : ∀ v : Fin 12, deg S' v ≤ 10)
    (hdef_v : ∀ v : Fin 12, deg S' v ≤ 6 + (5 - deg (L3 L) v))
    (hvc : ∀ e ∈ E2 S', ∃ h ∈ H8 S', h ∈ e)
    (hk_eq2 : (H8 S').card = 2) : False := by
  have hle5 : ∀ b ∈ L, b.card ≤ 5 := fun b hb => (hle3 b hb).trans (by omega)
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  obtain ⟨hn2, _, hvol, hdeg23, _, hdef⟩ := all_triples_counts_12 hL hle3
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := sum_card_le_of_sub hS'L
  have hsum81 : ∑ b ∈ S', b.card ≤ 81 := by omega
  have hn2_15 : (E2 L).card = 15 := by omega
  have hdef9 : ∑ v : Fin 12, (5 - deg (L3 L) v) = 9 := by omega
  obtain ⟨h1, h2, h12, hh12eq⟩ := card_eq_two.mp hk_eq2
  have hcov_S' : S' = (L3 S' ∪ inc (E2 S') h1) ∪ inc (E2 S') h2 := by
    ext e; simp only [mem_union, L3, inc, E2, mem_filter]
    constructor
    · intro he
      by_cases h3 : 3 ≤ e.card
      · exact Or.inl (Or.inl ⟨he, h3⟩)
      · have he2 : e.card = 2 := by have := h2S' e he; omega
        obtain ⟨h, hh, hhe⟩ := hvc e (mem_filter.mpr ⟨he, he2⟩)
        rw [hh12eq, mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact Or.inl (Or.inr ⟨⟨he, he2⟩, hhe⟩)
        · exact Or.inr ⟨⟨he, he2⟩, hhe⟩
    · rintro ((⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) <;> exact h
  have hno7 : ∀ x : Fin 12, deg S' x ≠ 7 := by
    intro x hx7
    have hg3 : 3 ≤ deg (E2 S') x := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' x; omega
    set N := univ.filter (fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') x := g2_nbr_card_eq_deg x
    have hNsub : N ⊆ H8 S' := fun w hw =>
      (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
        (mem_filter.mp hw).2.1.symm (mem_filter.mp (mem_filter.mp hw).2.2).1).2.1 hx7
    have := card_le_card hNsub; omega
  have hge9 : ∀ h ∈ H8 S', 9 ≤ deg S' h := by
    intro h hh; have hh8 := (mem_filter.mp hh).2
    by_contra hlt; have heq8 : deg S' h = 8 := by omega
    have hg5 : 5 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hNsub : N ⊆ H8 S' := by
      intro w hw; have hw' := (mem_filter.mp hw).2
      have hw7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
        hw'.1.symm (mem_filter.mp hw'.2).1).2.2.1 (by omega) heq8
      have := hno7 w; exact mem_filter.mpr ⟨mem_univ w, by omega⟩
    have := card_le_card hNsub; omega
  have hd1 : 9 ≤ deg S' h1 := hge9 h1 (hh12eq.symm ▸ mem_insert_self h1 {h2})
  have hd2 : 9 ≤ deg S' h2 := hge9 h2 (hh12eq.symm ▸ mem_insert_of_mem (mem_singleton_self h2))
  have hne10 : ∀ a b : Fin 12, a ≠ b → ({a, b} : Block) = H8 S' → deg S' a = 10 → False := by
    intro a b hab habeq ha10
    have hb9 : 9 ≤ deg S' b := hge9 b (habeq ▸ mem_insert_of_mem (mem_singleton_self b))
    have hga : 9 ≤ deg (E2 S') a := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' a; omega
    have hgb : 7 ≤ deg (E2 S') b := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' b; omega
    have hsub_e : inc (E2 S') a ∪ inc (E2 S') b ⊆ E2 S' := union_subset (filter_subset _ _) (filter_subset _ _)
    have hinter1 : (inc (E2 S') a ∩ inc (E2 S') b).card ≤ 1 := by
      have heq : inc (E2 S') a ∩ inc (E2 S') b = inc (inc (E2 S') a) b := by
        ext e; simp only [inc, mem_inter, mem_filter]; exact ⟨fun ⟨⟨ha, hb⟩, ⟨_, hc⟩⟩ => ⟨⟨ha, hb⟩, hc⟩, fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hb⟩, ⟨ha, hc⟩⟩⟩
      rw [heq]; exact inc_star1_card_le_one hab.symm
    have huc := card_union_add_card_inter (inc (E2 S') a) (inc (E2 S') b)
    have hle1 := card_le_card hsub_e
    have hle2 : (E2 S').card ≤ (E2 L).card := card_le_card (filter_subset_filter _ hS'L)
    rw [← deg, ← deg] at huc
    have hE2_eq : E2 S' = E2 L := eq_of_subset_of_card_le (filter_subset_filter _ hS'L) (by omega)
    have hga9 : deg (E2 S') a = 9 := by omega
    have hgb7 : deg (E2 S') b = 7 := by omega
    have hw_deg1 : ∀ w ∈ univ \ ({a, b} : Block), deg (E2 S') w ≤ 1 := by
      intro w hw
      have hwa : w ≠ a := fun h => (mem_sdiff.mp hw).2 (by rw [h]; exact mem_insert_self a {b})
      have hwb : w ≠ b := fun h => (mem_sdiff.mp hw).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
      have hsub_w : inc (E2 S') w ⊆ inc (inc (E2 S') a) w ∪ inc (inc (E2 S') b) w := by
        intro e he
        have he' := mem_filter.mp he
        obtain ⟨h, hh, hhe⟩ := hvc e he'.1
        rw [← habeq, mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he'.1, hhe⟩, he'.2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he'.1, hhe⟩, he'.2⟩)
      have hle2' : deg (E2 S') w ≤ 2 :=
        (card_le_card hsub_w).trans ((card_union_le _ _).trans
          (Nat.add_le_add (inc_star1_card_le_one hwa) (inc_star1_card_le_one hwb)))
      have hodd := hdeg23 w
      rw [← hE2_eq] at hodd
      omega
    have htot : ∑ v : Fin 12, deg (E2 S') v = 2 * (E2 S').card := by
      rw [sum_deg_eq_sum_card]
      have hpt : ∀ e ∈ E2 S', e.card = 2 := fun e he => (mem_filter.mp he).2
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have hsp : ∑ v ∈ ({a, b} : Block), deg (E2 S') v +
        ∑ v ∈ univ \ ({a, b} : Block), deg (E2 S') v = ∑ v : Fin 12, deg (E2 S') v := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    rw [sum_pair hab] at hsp
    have hout_le10 : ∑ v ∈ univ \ ({a, b} : Block), deg (E2 S') v ≤ 10 := by
      calc ∑ v ∈ univ \ ({a, b} : Block), deg (E2 S') v
          ≤ ∑ _v ∈ univ \ ({a, b} : Block), 1 := sum_le_sum hw_deg1
        _ = (univ \ ({a, b} : Block)).card := by rw [sum_const, smul_eq_mul, mul_one]
        _ = 10 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_pair hab]
    omega
  have hd2_eq9 : deg S' h2 = 9 := by
    by_contra hne9; exact hne10 h2 h1 h12.symm (by rw [pair_comm, hh12eq]) (by have := hdeg_le10 h2; omega)
  set Com := univ.filter (fun w => w ≠ h1 ∧ w ≠ h2 ∧ ({h1, w} : Block) ∈ E2 S' ∧ ({h2, w} : Block) ∈ E2 S')
  have hcomm_le3 : Com.card ≤ 3 := by
    have hsub_out : Com ⊆ univ \ ({h1, h2} : Block) := by
      intro w hw; have hw' := (mem_filter.mp hw).2
      refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
      rw [mem_insert, mem_singleton]; push Not; exact ⟨hw'.1, hw'.2.1⟩
    have hpt : ∀ w ∈ Com, 1 ≤ 5 - deg (L3 L) w := by
      intro w hw; have hw' := (mem_filter.mp hw).2
      have hne_e : ({h1, w} : Block) ≠ ({h2, w} : Block) := by
        intro heq
        have hm : h1 ∈ ({h2, w} : Block) := heq ▸ mem_insert_self h1 {w}
        rw [mem_insert, mem_singleton] at hm
        rcases hm with h | h
        · exact h12 h
        · exact hw'.1 h.symm
      have hsub2 : ({({h1, w} : Block), ({h2, w} : Block)} : Space) ⊆ inc (E2 L) w := by
        intro e he; rw [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L (mem_filter.mp hw'.2.2.1).1, (mem_filter.mp hw'.2.2.1).2⟩,
            mem_insert_of_mem (mem_singleton_self w)⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L (mem_filter.mp hw'.2.2.2).1, (mem_filter.mp hw'.2.2.2).2⟩,
            mem_insert_of_mem (mem_singleton_self w)⟩
      have h2le : 2 ≤ deg (E2 L) w := (card_pair hne_e).symm.trans_le (card_le_card hsub2)
      have := hdeg23 w; omega
    have hsp : ∑ v ∈ ({h1, h2} : Block), (5 - deg (L3 L) v) +
        ∑ v ∈ univ \ ({h1, h2} : Block), (5 - deg (L3 L) v) = 9 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _), hdef9]
    rw [sum_pair h12] at hsp
    have hh1_def : 3 ≤ 5 - deg (L3 L) h1 := by have := hdef_v h1; omega
    have hh2_def : 3 ≤ 5 - deg (L3 L) h2 := by have := hdef_v h2; omega
    have hCom_le : Com.card ≤ ∑ v ∈ univ \ ({h1, h2} : Block), (5 - deg (L3 L) v) := by
      calc Com.card = ∑ _v ∈ Com, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ Com, (5 - deg (L3 L) v) := sum_le_sum hpt
        _ ≤ ∑ v ∈ univ \ ({h1, h2} : Block), (5 - deg (L3 L) v) :=
            sum_le_sum_of_subset_of_nonneg hsub_out fun _ _ _ => Nat.zero_le _
    omega
  obtain ⟨c3, hc3, hc3_le2⟩ := pair_color_le2_S3_12 hL hS'L
  obtain ⟨c1, hc1, hc1_eq⟩ := extend_one_star_12 hL hle5 hS'L hc3 hc3_le2 h1
  exact hS'not (extend_second_star_deg9_le3_common hL hS'L hc3_le2 h12 hd2_eq9 hcomm_le3 hc1 hc1_eq hcov_S')

private lemma close_all_triples_17_h8_ge3 {L S' : Space} (hL : IsLinSpace L)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (hS'L : S' ⊆ L)
    (hS'not : ¬ Colorable S') (hS'min : ∀ e ∈ S', Colorable (S'.erase e))
    (hm17_eq : (L3 L).card = 17)
    (hdeg_le10 : ∀ v : Fin 12, deg S' v ≤ 10)
    (hdef_v : ∀ v : Fin 12, deg S' v ≤ 6 + (5 - deg (L3 L) v))
    (hvc : ∀ e ∈ E2 S', ∃ h ∈ H8 S', h ∈ e)
    (hk3 : 3 ≤ (H8 S').card) : False := by
  have h2S' : ∀ b ∈ S', 2 ≤ b.card := fun b hb => hL.hcard b (hS'L hb)
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  obtain ⟨hn2, _, hvol, hdeg23, _, hdef⟩ := all_triples_counts_12 hL hle3
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := sum_card_le_of_sub hS'L
  have hsum81 : ∑ b ∈ S', b.card ≤ 81 := by omega
  have hn2_15 : (E2 L).card = 15 := by omega
  have hdef9 : ∑ v : Fin 12, (5 - deg (L3 L) v) = 9 := by omega
  set H := H8 S'
  change 3 ≤ H.card at hk3
  set C8 := H.filter (fun v => deg S' v = 8)
  set C9 := H.filter (fun v => deg S' v = 9)
  set C10 := H.filter (fun v => deg S' v = 10)
  set U7 := (univ \ H).filter (fun v => deg S' v = 7)
  have hd1 : Disjoint C8 C9 := by
    rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd2 : Disjoint (C8 ∪ C9) C10 := by
    rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
  have hunH : (C8 ∪ C9) ∪ C10 = H := by
    ext v; simp only [C8, C9, C10, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hv; have h8 := (mem_filter.mp hv).2; have h10 := hdeg_le10 v
      interval_cases deg S' v
      · exact Or.inl (Or.inl ⟨hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨hv, rfl⟩)
      · exact Or.inr ⟨hv, rfl⟩
  have hc_sum : C8.card + C9.card + C10.card = H.card := by
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hunH]
  have hHU_disj : Disjoint H U7 := by
    rw [disjoint_left]; intro v hvH hvU; exact (mem_sdiff.mp (mem_filter.mp hvU).1).2 hvH
  have hdef_lb : 2 * C8.card + 3 * C9.card + 4 * C10.card + U7.card ≤ 9 := by
    have h1 : ∑ v ∈ H ∪ U7, (5 - deg (L3 L) v) ≤ 9 :=
      hdef9 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [sum_union hHU_disj, ← hunH, sum_union hd2, sum_union hd1] at h1
    have h8 : 2 * C8.card ≤ ∑ v ∈ C8, (5 - deg (L3 L) v) := by
      calc _ = ∑ _v ∈ C8, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
    have h9 : 3 * C9.card ≤ ∑ v ∈ C9, (5 - deg (L3 L) v) := by
      calc _ = ∑ _v ∈ C9, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
    have h10 : 4 * C10.card ≤ ∑ v ∈ C10, (5 - deg (L3 L) v) := by
      calc _ = ∑ _v ∈ C10, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
    have h7 : U7.card ≤ ∑ v ∈ U7, (5 - deg (L3 L) v) := by
      calc _ = ∑ _v ∈ U7, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
    omega
  have hc8_u7 : 1 ≤ C8.card → 5 ≤ (H.card - 1) + U7.card := by
    intro hc8p
    obtain ⟨h, hh⟩ := card_pos.mp hc8p
    have hhH : h ∈ H := (mem_filter.mp hh).1; have hh8 : deg S' h = 8 := (mem_filter.mp hh).2
    have hg5 : 5 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
    set N := univ.filter (fun w => w ≠ h ∧ ({h, w} : Block) ∈ E2 S')
    have hNc : N.card = deg (E2 S') h := g2_nbr_card_eq_deg h
    have hNsub : N ⊆ H.erase h ∪ U7 := by
      intro w hw; have hw' := (mem_filter.mp hw).2
      have hw7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
        hw'.1.symm (mem_filter.mp hw'.2).1).2.2.1 (by omega) hh8
      by_cases hwH : w ∈ H
      · exact mem_union_left _ (mem_erase.mpr ⟨hw'.1, hwH⟩)
      · have hwlt8 : deg S' w < 8 := by
          by_contra hge; exact hwH (mem_filter.mpr ⟨mem_univ w, by omega⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwH⟩, by omega⟩)
    have hle := (card_le_card hNsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hhH] at hle; omega
  have hsdeg_lb : 5 * C8.card + 7 * C9.card + 9 * C10.card ≤ ∑ h ∈ H, deg (E2 S') h := by
    rw [← hunH, sum_union hd2, sum_union hd1]
    have h8 : 5 * C8.card ≤ ∑ h ∈ C8, deg (E2 S') h := by
      calc _ = ∑ _h ∈ C8, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun h hh => by
            have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; have := (mem_filter.mp hh).2; omega
    have h9 : 7 * C9.card ≤ ∑ h ∈ C9, deg (E2 S') h := by
      calc _ = ∑ _h ∈ C9, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun h hh => by
            have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; have := (mem_filter.mp hh).2; omega
    have h10 : 9 * C10.card ≤ ∑ h ∈ C10, deg (E2 S') h := by
      calc _ = ∑ _h ∈ C10, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun h hh => by
            have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; have := (mem_filter.mp hh).2; omega
    omega
  obtain ⟨hg2, hgp⟩ := g2_card_lower_bounds hinterS' hvc
  change ∑ h ∈ H, deg (E2 S') h ≤ 2 * (E2 S').card at hg2
  change 2 * (∑ h ∈ H, deg (E2 S') h) ≤ 2 * (E2 S').card + H.card * (H.card - 1) at hgp
  have hE2_le15 : (E2 S').card ≤ 15 := hn2_15 ▸ card_le_card (filter_subset_filter _ hS'L)
  have hforced : H.card = 3 ∧ C8.card = 3 ∧ U7.card = 3 := by
    rcases Nat.eq_zero_or_pos C8.card with hc8z | hc8p
    · have hk_le4 : H.card ≤ 4 := by omega
      interval_cases H.card <;> omega
    · have := hc8_u7 hc8p
      have hk_le4 : H.card ≤ 4 := by omega
      interval_cases H.card <;> omega
  obtain ⟨hH3, hC8_3, hU7_3⟩ := hforced
  have hC8_eq : C8 = H := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hall8 : ∀ h ∈ H, deg S' h = 8 := by
    intro h hh
    have hmem : h ∈ C8 := by rwa [hC8_eq]
    exact (mem_filter.mp hmem).2
  have hsum_HU : ∑ v ∈ H ∪ U7, (5 - deg (L3 L) v) = 9 := by
    have h1 : ∑ v ∈ H ∪ U7, (5 - deg (L3 L) v) ≤ 9 :=
      hdef9 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [sum_union hHU_disj] at h1 ⊢
    have h8 : 6 ≤ ∑ v ∈ H, (5 - deg (L3 L) v) := by
      calc 6 = ∑ _v ∈ H, 2 := by rw [sum_const, smul_eq_mul, hH3]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
    have h7 : 3 ≤ ∑ v ∈ U7, (5 - deg (L3 L) v) := by
      calc 3 = ∑ _v ∈ U7, 1 := by rw [sum_const, smul_eq_mul, hU7_3, mul_one]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
    omega
  have hH_deg2 : ∀ h ∈ H, deg (E2 S') h = 5 := by
    intro h hh
    have hh8 : deg S' h = 8 := hall8 h hh
    have hge5 : 5 ≤ deg (E2 S') h := by have := two_mul_deg_le_11_add_deg_E2 h2S' hinterS' h; omega
    have hdef_h : 5 - deg (L3 L) h ≤ 2 := by
      rw [sum_union hHU_disj, ← add_sum_erase H (fun v => 5 - deg (L3 L) v) hh] at hsum_HU
      have h1 : 4 ≤ ∑ v ∈ H.erase h, (5 - deg (L3 L) v) := by
        calc 4 = ∑ _v ∈ H.erase h, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hh, hH3]
          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp (mem_of_mem_erase hv)).2; have := hdef_v v; omega
      have h2 : 3 ≤ ∑ v ∈ U7, (5 - deg (L3 L) v) := by
        calc 3 = ∑ _v ∈ U7, 1 := by rw [sum_const, smul_eq_mul, hU7_3, mul_one]
          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
      omega
    have hleL : deg (E2 S') h ≤ deg (E2 L) h := card_le_card (filter_subset_filter _ (filter_subset_filter _ hS'L))
    have := hdeg23 h; omega
  have hU_deg2 : ∀ u ∈ U7, deg (E2 S') u ≤ 3 := by
    intro u hu
    have hdef_u : 5 - deg (L3 L) u ≤ 1 := by
      rw [sum_union hHU_disj, ← add_sum_erase U7 (fun v => 5 - deg (L3 L) v) hu] at hsum_HU
      have h1 : 6 ≤ ∑ v ∈ H, (5 - deg (L3 L) v) := by
        calc 6 = ∑ _v ∈ H, 2 := by rw [sum_const, smul_eq_mul, hH3]
          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hdef_v v; omega
      have h2 : 2 ≤ ∑ v ∈ U7.erase u, (5 - deg (L3 L) v) := by
        calc 2 = ∑ _v ∈ U7.erase u, 1 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hu, hU7_3, mul_one]
          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp (mem_of_mem_erase hv)).2; have := hdef_v v; omega
      omega
    have hleL : deg (E2 S') u ≤ deg (E2 L) u := card_le_card (filter_subset_filter _ (filter_subset_filter _ hS'L))
    have := hdeg23 u; omega
  have hOut_deg2 : ∀ v ∈ univ \ (H ∪ U7), deg (E2 S') v = 0 := by
    intro v hv
    have hv_notH : v ∉ H := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
    have hv_notU : v ∉ U7 := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ h)
    have hv_le6 : deg S' v ≤ 6 := by
      have hlt8 : deg S' v < 8 := by by_contra hge; exact hv_notH (mem_filter.mpr ⟨mem_univ v, by omega⟩)
      have hne7 : deg S' v ≠ 7 := fun h7 => hv_notU (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv_notH⟩, h7⟩)
      omega
    by_contra hpos
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < deg (E2 S') v)
    have he' := mem_filter.mp he
    obtain ⟨h, hhH, hhe⟩ := hvc e he'.1
    have hne : h ≠ v := fun hEq => hv_notH (hEq ▸ hhH)
    have he_eq : ({h, v} : Block) = e :=
      eq_of_subset_of_card_le (fun x hx => by
        rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hhe; exact he'.2)
        (by rw [(mem_filter.mp he'.1).2, card_pair hne])
    have hh8 : deg S' h = 8 := hall8 h hhH
    have hw7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
      hne (he_eq ▸ (mem_filter.mp he'.1).1)).2.2.1 (by omega) hh8
    omega
  have hE2_le12 : (E2 S').card ≤ 12 := by
    have htot : ∑ v : Fin 12, deg (E2 S') v = 2 * (E2 S').card := by
      rw [sum_deg_eq_sum_card]
      have hpt : ∀ e ∈ E2 S', e.card = 2 := fun e he => (mem_filter.mp he).2
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have hsp : ∑ v ∈ H ∪ U7, deg (E2 S') v + ∑ v ∈ univ \ (H ∪ U7), deg (E2 S') v =
        2 * (E2 S').card := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _), htot]
    rw [sum_union hHU_disj, sum_congr rfl hH_deg2, sum_const, smul_eq_mul, hH3,
      sum_congr rfl hOut_deg2, sum_const_zero] at hsp
    have hUle : ∑ v ∈ U7, deg (E2 S') v ≤ 9 := by
      calc ∑ v ∈ U7, deg (E2 S') v ≤ ∑ _v ∈ U7, 3 := sum_le_sum hU_deg2
        _ = 9 := by rw [sum_const, smul_eq_mul, hU7_3]
    omega
  have hS'_le29 : S'.card ≤ 29 := by
    have hsp := space_card_eq_E2_add_L3 h2S'
    have hL3_le17 : (L3 S').card ≤ 17 := hm17_eq ▸ card_le_card (filter_subset_filter _ hS'L)
    omega
  obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < H.card)
  have hh0_8 : deg S' h0 = 8 := hall8 h0 hh0
  set N := univ.filter (fun w => w ≠ h0 ∧ ({h0, w} : Block) ∈ E2 S')
  have hNc : N.card = 5 := by rw [g2_nbr_card_eq_deg, hH_deg2 h0 hh0]
  have hnot_sub : ¬ (N ⊆ H.erase h0) := fun hsub => by
    have hle := card_le_card hsub; rw [card_erase_of_mem hh0, hH3] at hle; omega
  obtain ⟨u0, hu0N, hu0notH⟩ := not_subset.mp hnot_sub
  have hu0' := (mem_filter.mp hu0N).2
  have hu0_notH : u0 ∉ H := fun h => hu0notH (mem_erase.mpr ⟨hu0'.1, h⟩)
  have hu0_ge7 := (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega)
    hu0'.1.symm (mem_filter.mp hu0'.2).1).2.2.1 (by omega) hh0_8
  have hu0_eq7 : deg S' u0 = 7 := by
    have hlt8 : deg S' u0 < 8 := by by_contra hge; exact hu0_notH (mem_filter.mpr ⟨mem_univ u0, by omega⟩)
    omega
  have h30 := (kempe_edge_rule1_12 hL hS'L hS'not hS'min hu0'.1.symm (mem_filter.mp hu0'.2).1).2.2.2.2 hle3
  rw [hh0_8, hu0_eq7] at h30
  norm_num at h30
  omega

/-- Analytic closure of all full-support all-triples spaces on `Fin 12` with `17 ≤ |L_{≥3}|`. -/
private theorem close_all_triples_ge_17 {L : Space} (hL : IsLinSpace L)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hm17 : 17 ≤ (L.filter fun b => 3 ≤ b.card).card) :
    Colorable L := by
  have hle5 : ∀ b ∈ L, b.card ≤ 5 := fun b hb => (hle3 b hb).trans (by omega)
  have hm17' : 17 ≤ (L3 L).card := hm17
  obtain ⟨_, hLcnt, hvol, hdeg23, hdegL, _⟩ := all_triples_counts_12 hL hle3
  have hfull : ∀ v : Fin 12, 1 ≤ deg (L3 L) v := by
    intro v
    have huniv : (L3 L).biUnion id = univ := eq_univ_of_card _ (by simpa [L3] using hw12)
    have hv_in : v ∈ (L3 L).biUnion id := huniv.symm ▸ mem_univ v
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hv_in
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩⟩
  have hno_cone : ∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      28 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2 := by
    intro v₀ hv₀; exfalso
    obtain ⟨b, hb⟩ := card_pos.mp (hfull v₀)
    have hb' := mem_filter.mp hb; have hb3 := mem_filter.mp hb'.1
    have := hv₀ b hb3.1 hb'.2; omega
  by_cases hL27 : L.card ≤ 27
  · exact close_card_le_27 hL hle5 hL27 hno_cone
  have hL32 : L.card ≤ 32 := by omega
  by_contra hnot
  obtain ⟨S', hS'L, hS'not, hS'min⟩ := exists_min_uncolorable hnot
  have hsum_le : ∑ b ∈ S', b.card ≤ ∑ b ∈ L, b.card := sum_card_le_of_sub hS'L
  have hsum81 : ∑ b ∈ S', b.card ≤ 81 := by omega
  have hdeg_le10 : ∀ v : Fin 12, deg S' v ≤ 10 := fun v => by
    have h1 := hdegL v; have h2 := hfull v
    have h3 : deg S' v ≤ deg L v := card_le_card (filter_subset_filter _ hS'L); omega
  have hdef_v : ∀ v : Fin 12, deg S' v ≤ 6 + (5 - deg (L3 L) v) := fun v => by
    have h1 := hdegL v; have h2 := hdeg23 v
    have h3 : deg S' v ≤ deg L v := card_le_card (filter_subset_filter _ hS'L); omega
  have hk2 : 2 ≤ (H8 S').card := h8_card_ge_two hL hle5 (by omega) hS'L hS'not hS'min
  have hvc : ∀ e ∈ E2 S', ∃ h ∈ H8 S', h ∈ e := by
    intro e he; have he' := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he'.2
    rcases (kempe_pair_bounds_12 hL hS'L hS'not hS'min (by omega) huv he'.1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  by_cases hm18 : 18 ≤ (L3 L).card
  · exact close_all_triples_ge_18 hL hle3 hS'L hS'not hS'min hm18 hdeg_le10 hdef_v hk2
  · have hm17_eq : (L3 L).card = 17 := by omega
    by_cases hk_eq2 : (H8 S').card = 2
    · exact close_all_triples_17_h8_eq2 hL hle3 hS'L hS'not hS'min hm17_eq hdeg_le10 hdef_v hvc hk_eq2
    · exact close_all_triples_17_h8_ge3 hL hle3 hS'L hS'not hS'min hm17_eq hdeg_le10 hdef_v hvc (by omega)


/- ## Public Exported Theorems (Standard `Finset (Finset (Fin 12))` Signatures) -/

theorem kempe_rule1_fin12 (L S' : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hS'L : S' ⊆ L)
    (hnot : ¬ ∃ c : Finset (Fin 12) → Fin 12, ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (hmin : ∀ e ∈ S', ∃ c : Finset (Fin 12) → Fin 12,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    {u v : Fin 12} (huv : u ≠ v) (heS' : ({u, v} : Finset (Fin 12)) ∈ S') :
    let du := (S'.filter fun b => u ∈ b).card
    let dv := (S'.filter fun b => v ∈ b).card
    let p := 13 - du
    let q := 13 - dv
    let r := du + dv - 14
    14 ≤ du + dv ∧ du ≤ 11 ∧ dv ≤ 11 ∧
    p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 ∧
    ((∀ b ∈ L, b.card ≤ 3) →
      1 + p * ((q + 3) / 3) + q * ((p + 3) / 3) + 2 * r ≤ S'.card) :=
  kempe_edge_rule1_12 ⟨hsize, hlin, hcov⟩ hS'L hnot hmin huv heS'

theorem h8_card_ge_two_fin12 (L S' : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hL35 : L.card ≤ 35) (hS'L : S' ⊆ L)
    (hnot : ¬ ∃ c : Finset (Fin 12) → Fin 12, ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (hmin : ∀ e ∈ S', ∃ c : Finset (Fin 12) → Fin 12,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    2 ≤ (univ.filter fun v : Fin 12 => 8 ≤ (S'.filter fun b => v ∈ b).card).card :=
  h8_card_ge_two ⟨hsize, hlin, hcov⟩ hle5 hL35 hS'L hnot hmin

theorem close_n5_ge_3_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hL35 : L.card ≤ 35)
    (hn5_3 : 3 ≤ (L.filter fun b => b.card = 5).card) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  colorable_iff_subtype.mp (close_n5_ge_3 ⟨hsize, hlin, hcov⟩ hle5 hL35 hn5_3)

theorem close_card_le_27_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hL27 : L.card ≤ 27)
    (hno_cone : ∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      28 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  colorable_iff_subtype.mp (close_card_le_27 ⟨hsize, hlin, hcov⟩ hle5 hL27 hno_cone)

theorem close_all_triples_ge_17_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hm17 : 17 ≤ (L.filter fun b => 3 ≤ b.card).card) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  colorable_iff_subtype.mp (close_all_triples_ge_17 ⟨hsize, hlin, hcov⟩ hle3 hw12 hm17)

theorem all_triples_card_eq_66_sub_two_L3 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) :
    L.card + 2 * (L.filter fun b => 3 ≤ b.card).card = 66 :=
  (all_triples_counts_12 ⟨hsize, hlin, hcov⟩ hle3).2.1

end E19H4H1Kempe

end

/- ## Section 7: Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1` -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open scoped Classical

/-- H1: Small-support / cone-vertex `n = 12` low-block core (`28 ≤ L.card ≤ 35`, `b_max ≤ 5`,
`n_5 ≤ 2`, `|⋃ L_{≥3}| ≤ 11`, outside peeled-core `Δ(G_2(M)) ≤ 3`, Peeled-Core Fournier, and
all-large-outside cone lift). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    28 ≤ L.card →
    L.card ≤ 35 →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) → ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Full-support `b_max = 5` low-block core on `Fin 12` (`28 ≤ L.card ≤ 35`,
`1 ≤ n_5 ≤ 2`, `|⋃ L_{≥3}| = 12`, outside peeled-core `Δ(G_2(M)) ≤ 3` and Peeled-Core Fournier). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    1 ≤ (L.filter fun b => b.card = 5).card →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    28 ≤ L.card →
    L.card ≤ 35 →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: Full-support `b_max = 4` low-block core on `Fin 12` (`28 ≤ L.card ≤ 35`,
`∀ b ∈ L, b.card ≤ 4`, `∃ b ∈ L, b.card = 4`, `|⋃ L_{≥3}| = 12`, outside peeled-core
`Δ(G_2(M)) ≤ 3` and Peeled-Core Fournier). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 4) →
    (∃ b ∈ L, b.card = 4) →
    28 ≤ L.card →
    L.card ≤ 35 →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: Full-support all-triples `|L_{≥3}| = 16` core on `Fin 12` (`L.card = 34`,
`(L.filter fun b => 3 ≤ b.card).card = 16`, `∀ b ∈ L, b.card ≤ 3`, `|⋃ L_{≥3}| = 12`,
outside peeled-core `Δ(G_2(M)) ≤ 3` and Peeled-Core Fournier). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    L.card = 34 →
    (L.filter fun b => 3 ≤ b.card).card = 16 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hle5 _hL19 hL35 hL3_4 hMpack hno_cone
  -- Closure 1: 3 ≤ n_5
  by_cases hn5_3 : 3 ≤ (L.filter fun b => b.card = 5).card
  · exact E19H4H1Kempe.close_n5_ge_3_fin12 L hsize hlin hcov hle5 hL35 hn5_3
  have hn5_le2 : (L.filter fun b => b.card = 5).card ≤ 2 := by omega
  -- Closure 2: 19 ≤ L.card ≤ 27
  by_cases hL27 : L.card ≤ 27
  · exact E19H4H1Kempe.close_card_le_27_fin12 L hsize hlin hcov hle5 hL27 hno_cone
  have hL28 : 28 ≤ L.card := by omega
  -- Split surviving 28 ≤ L.card ≤ 35, n_5 ≤ 2 into small-support vs full-support
  by_cases hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11
  · exact h1 L hsize hlin hcov hle5 hn5_le2 hL28 hL35 hL3_4 hw11 hMpack
      (fun v₀ hv₀ => (hno_cone v₀ hv₀).2)
  have hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 := by
    have hle12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 12 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 12)
    omega
  -- Split full-support by max block size: b_max = 5 (H2), b_max = 4 (H3), b_max = 3 (close ≥ 17, leaving H4: |L3| = 16)
  by_cases hn5_1 : 1 ≤ (L.filter fun b => b.card = 5).card
  · exact h2 L hsize hlin hcov hle5 hn5_1 hn5_le2 hL28 hL35 hL3_4 hw12 hMpack
  have hle4 : ∀ b ∈ L, b.card ≤ 4 := by
    intro b hb; by_contra hgt4
    have h5 : b.card = 5 := by have := hle5 b hb; omega
    have hpos : 1 ≤ (L.filter fun a => a.card = 5).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, h5⟩⟩
    omega
  by_cases hex4 : ∃ b ∈ L, b.card = 4
  · exact h3 L hsize hlin hcov hle4 hex4 hL28 hL35 hL3_4 hw12 hMpack
  have hle3 : ∀ b ∈ L, b.card ≤ 3 := by
    intro b hb; by_contra hgt3
    exact hex4 ⟨b, hb, by have := hle4 b hb; omega⟩
  -- Closure 3: full-support all-triples with 17 ≤ |L_{≥3}|
  by_cases hm17 : 17 ≤ (L.filter fun b => 3 ≤ b.card).card
  · exact E19H4H1Kempe.close_all_triples_ge_17_fin12 L hsize hlin hcov hle3 hw12 hm17
  have hcnt := E19H4H1Kempe.all_triples_card_eq_66_sub_two_L3 L hsize hlin hcov hle3
  have hm16 : (L.filter fun b => 3 ≤ b.card).card = 16 := by omega
  have hL34 : L.card = 34 := by omega
  exact h4 L hsize hlin hcov hle3 hL34 hm16 hw12 hMpack

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
