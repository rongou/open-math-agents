import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
A smallest uncolorable subspace has a vertex cover for its two-point blocks:
the points incident to at least eight blocks. The surviving cases distinguish
two cover points, three to five cover points, and at least six cover points.
-/

/- The parent reduction keeps its degree counts and two-star extension private.
   Reproduce those lemmas here and use the parent's public Kempe rule. -/
namespace E19H4H1Four

open Finset
open scoped Classical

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

private def L3 (S : Space) : Space := S.filter (fun b => 3 ≤ b.card)

private def E2 (S : Space) : Space := S.filter (fun b => b.card = 2)

private def highPoints (S : Space) : Block := univ.filter (fun v => 8 ≤ deg S v)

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
    (hvc : ∀ e ∈ E2 S', ∃ h ∈ highPoints S', h ∈ e) :
    ∑ h ∈ highPoints S', deg (E2 S') h ≤ 2 * (E2 S').card ∧
    2 * (∑ h ∈ highPoints S', deg (E2 S') h) ≤
      2 * (E2 S').card + (highPoints S').card * ((highPoints S').card - 1) := by
  set Ein := (E2 S').filter (fun e => e ⊆ highPoints S')
  set Eout := E2 S' \ Ein
  have hsum_dc : ∑ h ∈ highPoints S', deg (E2 S') h = ∑ e ∈ E2 S', (e ∩ highPoints S').card := by
    calc ∑ h ∈ highPoints S', deg (E2 S') h
        = ∑ h ∈ highPoints S', ∑ e ∈ E2 S', (if h ∈ e then 1 else 0) := by
          refine sum_congr rfl fun h _ => ?_; rw [deg, inc, card_filter]
      _ = ∑ e ∈ E2 S', ∑ h ∈ highPoints S', (if h ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ E2 S', (e ∩ highPoints S').card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]; congr 1; ext x; simp [and_comm]
  have hun : Ein ∪ Eout = E2 S' := union_sdiff_of_subset (filter_subset _ _)
  have hdisj : Disjoint Ein Eout := disjoint_sdiff
  have hcard_split : Ein.card + Eout.card = (E2 S').card := by
    rw [← card_union_of_disjoint hdisj, hun]
  have hEin_eq : ∑ e ∈ Ein, (e ∩ highPoints S').card = 2 * Ein.card := by
    have hpt : ∀ e ∈ Ein, (e ∩ highPoints S').card = 2 := by
      intro e he
      have he' := mem_filter.mp he
      rw [inter_eq_left.mpr he'.2]
      exact (mem_filter.mp he'.1).2
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have hEout_eq : ∑ e ∈ Eout, (e ∩ highPoints S').card = Eout.card := by
    have hpt : ∀ e ∈ Eout, (e ∩ highPoints S').card = 1 := by
      intro e he
      have he' := mem_sdiff.mp he
      have he2 : e.card = 2 := (mem_filter.mp he'.1).2
      obtain ⟨h, hh, hhe⟩ := hvc e he'.1
      have hge1 : 1 ≤ (e ∩ highPoints S').card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhe, hh⟩⟩
      have hlt2 : (e ∩ highPoints S').card < 2 := by
        by_contra hge2
        have heq : e ∩ highPoints S' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hsub : e ⊆ highPoints S' := by intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
        exact he'.2 (mem_filter.mpr ⟨he'.1, hsub⟩)
      omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
  have hsum_eq : ∑ h ∈ highPoints S', deg (E2 S') h = (E2 S').card + Ein.card := by
    have hsp : ∑ e ∈ Ein, (e ∩ highPoints S').card + ∑ e ∈ Eout, (e ∩ highPoints S').card =
        ∑ e ∈ E2 S', (e ∩ highPoints S').card := by rw [← sum_union hdisj, hun]
    omega
  have hEin_pairs : 2 * Ein.card ≤ (highPoints S').card * ((highPoints S').card - 1) := by
    have hinter_in : ∀ a ∈ Ein, ∀ b ∈ Ein, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
      hinter a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
    have h1 := sum_pairs_in_subset hinter_in (highPoints S')
    have hpt : ∀ e ∈ Ein, (e ∩ highPoints S').card * ((e ∩ highPoints S').card - 1) = 2 := by
      intro e he
      have he' := mem_filter.mp he
      rw [inter_eq_left.mpr he'.2, (mem_filter.mp he'.1).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  omega

private lemma kempe_pair_bounds_12 {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S')
    (hmin : ∀ e ∈ S', Colorable (S'.erase e))
    (hsum85 : ∑ b ∈ S', b.card ≤ 85)
    {u v : Fin 12} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
    (u ∈ highPoints S' ∨ v ∈ highPoints S') ∧
    (deg S' u = 7 → v ∈ highPoints S') ∧
    (∑ b ∈ S', b.card ≤ 83 → deg S' u = 8 → 7 ≤ deg S' v) ∧
    (∑ b ∈ S', b.card ≤ 76 → deg S' u = 8 → v ∈ highPoints S') ∧
    (∑ b ∈ S', b.card ≤ 77 → deg S' u = 9 → 6 ≤ deg S' v) ∧
    (∑ b ∈ S', b.card ≤ 72 → deg S' u = 9 → 7 ≤ deg S' v) := by
  obtain ⟨h14, hdu11, hdv11, hvol, _⟩ :=
    E19H4H1Kempe.kempe_rule1_fin12 L S' hL.hcard hL.hinter hL.hcover hS'L hnot hmin huv heS'
  change 14 ≤ deg S' u + deg S' v at h14
  change deg S' u ≤ 11 at hdu11
  change deg S' v ≤ 11 at hdv11
  have hrule : (13 - deg S' u) * (13 - deg S' v + 1) +
      (13 - deg S' v) * (13 - deg S' u + 1) + 4 * (deg S' u + deg S' v - 14) ≤
      (∑ b ∈ S', b.card) - 2 := hvol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [highPoints, mem_filter, mem_univ, true_and]
    by_contra hboth; push Not at hboth
    have hdu : deg S' u = 7 := by omega
    have hdv : deg S' v = 7 := by omega
    rw [hdu, hdv] at hrule; omega
  · intro h7
    simp only [highPoints, mem_filter, mem_univ, true_and]
    by_contra hlt; push Not at hlt
    have hdv : deg S' v ≤ 7 := by omega
    rw [h7] at h14 hrule
    interval_cases deg S' v <;> omega
  · intro h83 h8
    by_contra hlt; push Not at hlt
    rw [h8] at h14 hrule
    interval_cases deg S' v <;> omega
  · intro h76 h8
    simp only [highPoints, mem_filter, mem_univ, true_and]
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



private def volume (S : Space) : ℕ := ∑ b ∈ S, b.card
private def neighbors (S : Space) (v : Fin 12) : Block :=
  univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S

private structure Frame (L : Space) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  size_le : ∀ a ∈ L, a.card ≤ 4
  has_four : ∃ a ∈ L, a.card = 4
  card_ge : 28 ≤ L.card
  card_le : L.card ≤ 35
  large_ge : 4 ≤ (L3 L).card
  support_full : ((L3 L).biUnion id).card = 12
  peeled : ∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L3 L) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Block,
          B ⊆ univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)

private structure CriticalCore (L S : Space) : Prop where
  sub : S ⊆ L
  uncolorable : ¬ Colorable S
  erase_colorable : ∀ e ∈ S, Colorable (S.erase e)
  volume_le : volume S ≤ 85
  high_ge : 2 ≤ (highPoints S).card
  degree_le : ∀ v, deg S v ≤ 10
  two_degree_lower : ∀ v, 2 * deg S v ≤ 11 + deg (E2 S) v
  vertex_cover : ∀ e ∈ E2 S, ∃ v ∈ highPoints S, v ∈ e
  high_degree_sum : ∑ v ∈ highPoints S, deg (E2 S) v ≤ 2 * (E2 S).card
  high_degree_sum_pairs : 2 * (∑ v ∈ highPoints S, deg (E2 S) v) ≤
    2 * (E2 S).card + (highPoints S).card * ((highPoints S).card - 1)
  neighbor_of_seven : ∀ v w, w ∈ neighbors S v → deg S v = 7 → w ∈ highPoints S
  neighbor_of_eight : ∀ v w, w ∈ neighbors S v →
    (volume S ≤ 83 → deg S v = 8 → 7 ≤ deg S w) ∧
    (volume S ≤ 76 → deg S v = 8 → w ∈ highPoints S)
  neighbor_of_nine : ∀ v w, w ∈ neighbors S v →
    (volume S ≤ 77 → deg S v = 9 → 6 ≤ deg S w) ∧
    (volume S ≤ 72 → deg S v = 9 → 7 ≤ deg S w)

private lemma linSpace {L : Space} (h : Frame L) : IsLinSpace L :=
  ⟨h.size, h.linear, h.cover⟩

private lemma counts {L : Space} (h : Frame L) :
    let q := (L.filter fun b => b.card = 4).card
    (E2 L).card + (L3 L).card = L.card ∧
    L.card + 2 * (L3 L).card + 3 * q = 66 ∧
    2 * volume L + q = 3 * L.card + 66 := by
  dsimp
  have h5 : ∀ b ∈ L, b.card ≤ 5 := fun b hb => (h.size_le b hb).trans (by decide)
  obtain ⟨_, hpairs, hvol, _, _⟩ := identities_12 (linSpace h) h5
  have hzero : (L.filter fun b => b.card = 5).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb hb5 => by have := h.size_le b hb; omega)
  simp only [hzero, mul_zero, add_zero] at hpairs hvol
  have hpart := space_card_eq_E2_add_L3 (linSpace h).hcard
  change L.card = (E2 L).card + (L3 L).card at hpart
  have hsplits : (L3 L).card =
      (L.filter fun b => b.card = 3).card + (L.filter fun b => b.card = 4).card := by
    have hu : (L.filter fun b => b.card = 3) ∪ (L.filter fun b => b.card = 4) = L3 L := by
      ext b
      simp only [mem_union, mem_filter, L3]
      constructor
      · rintro (⟨hb, hcb⟩ | ⟨hb, hcb⟩) <;> exact ⟨hb, by omega⟩
      · rintro ⟨hb, hcb⟩
        have := h.size_le b hb
        rcases (show b.card = 3 ∨ b.card = 4 by omega) with hc | hc
        · exact Or.inl ⟨hb, hc⟩
        · exact Or.inr ⟨hb, hc⟩
    have hd : Disjoint (L.filter fun b => b.card = 3) (L.filter fun b => b.card = 4) := by
      rw [disjoint_left]
      intro b hb hb'
      have h3 := (mem_filter.mp hb).2
      have h4 := (mem_filter.mp hb').2
      omega
    rw [← hu, card_union_of_disjoint hd]
  change (E2 L).card + 3 * (L.filter fun b => b.card = 3).card +
      6 * (L.filter fun b => b.card = 4).card = 66 at hpairs
  exact ⟨hpart.symm, by omega, hvol⟩

private lemma core_facts {L S : Space} (h : Frame L) (hSL : S ⊆ L)
    (hn : ¬ Colorable S) (hm : ∀ e ∈ S, Colorable (S.erase e)) : CriticalCore L S := by
  have h5 : ∀ b ∈ L, b.card ≤ 5 := fun b hb => (h.size_le b hb).trans (by decide)
  have hlinS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => h.linear a (hSL ha) b (hSL hb) hne
  have hsizeS : ∀ a ∈ S, 2 ≤ a.card := fun a ha => h.size a (hSL ha)
  have hv := (counts h).2.2
  have hcard := h.card_le
  have hvol : volume S ≤ 85 :=
    (show volume S ≤ volume L from sum_card_le_of_sub hSL).trans (by omega)
  have hk : 2 ≤ (highPoints S).card :=
    E19H4H1Kempe.h8_card_ge_two_fin12 L S h.size h.linear h.cover h5 h.card_le hSL hn hm
  have hdeg : ∀ v, deg S v ≤ 10 := by
    intro v
    have huv : (L3 L).biUnion id = univ := eq_of_subset_of_card_le
      (subset_univ _) (by rw [h.support_full, card_univ, Fintype.card_fin])
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (huv.symm ▸ mem_univ v)
    have hpos : 0 < deg (L3 L) v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩⟩
    have h11 : deg L v + deg (L3 L) v ≤ 11 :=
      deg_add_deg_L3_le_11 h.size h.linear v
    have hle : deg S v ≤ deg L v := card_le_card (filter_subset_filter _ hSL)
    omega
  have hlow : ∀ v, 2 * deg S v ≤ 11 + deg (E2 S) v :=
    two_mul_deg_le_11_add_deg_E2 hsizeS hlinS
  have hvc : ∀ e ∈ E2 S, ∃ v ∈ highPoints S, v ∈ e := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases (kempe_pair_bounds_12 (linSpace h) hSL hn hm hvol huv (mem_filter.mp he).1).1 with hu | hv
    · exact ⟨u, hu, mem_insert_self u {v}⟩
    · exact ⟨v, hv, mem_insert_of_mem (mem_singleton_self v)⟩
  obtain ⟨hsum, hpairs⟩ := g2_card_lower_bounds hlinS hvc
  refine ⟨hSL, hn, hm, hvol, hk, hdeg, hlow, hvc, hsum, hpairs, ?_, ?_, ?_⟩
  · intro v w hw
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    exact (kempe_pair_bounds_12 (linSpace h) hSL hn hm hvol hne.symm (mem_filter.mp he).1).2.1
  · intro v w hw
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    have hkempe := (kempe_pair_bounds_12 (linSpace h) hSL hn hm hvol hne.symm (mem_filter.mp he).1).2.2
    exact ⟨hkempe.1, hkempe.2.1⟩
  · intro v w hw
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    exact (kempe_pair_bounds_12 (linSpace h) hSL hn hm hvol hne.symm (mem_filter.mp he).1).2.2.2.2

private lemma two_stars_large {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 2) : 13 ≤ (L3 S).card := by
  by_contra hn
  obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hH
  have hS : S = (L3 S ∪ inc (E2 S) u) ∪ inc (E2 S) v := by
    ext e
    simp only [mem_union, L3, E2, inc, mem_filter]
    constructor
    · intro he
      by_cases h3 : 3 ≤ e.card
      · exact Or.inl (Or.inl ⟨he, h3⟩)
      · have h2 : e.card = 2 := by have := h.size e (hc.sub he); omega
        obtain ⟨w, hw, hwe⟩ := hc.vertex_cover e (mem_filter.mpr ⟨he, h2⟩)
        rw [heq, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inl (Or.inr ⟨⟨he, h2⟩, hwe⟩)
        · exact Or.inr ⟨⟨he, h2⟩, hwe⟩
    · rintro ((⟨he, _⟩ | ⟨⟨he, _⟩, _⟩) | ⟨⟨he, _⟩, _⟩) <;> exact he
  exact hc.uncolorable (color_two_stars_of_s3_le12 (linSpace h) hc.sub huv (by omega) hS)

private lemma two_edges_ge {L S : Space} (h : Frame L) (hc : CriticalCore L S) :
    13 ≤ (E2 L).card := by
  by_contra hlt
  have hTwoLe : (E2 S).card ≤ (E2 L).card := card_le_card (filter_subset_filter _ hc.sub)
  have hv := (counts h).2.2
  have hp := (counts h).2.1
  have hm := (counts h).1
  have hL28 := h.card_ge
  obtain ⟨b, hb, hb4⟩ := h.has_four
  have hq : 0 < (L.filter fun b => b.card = 4).card :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb4⟩⟩
  -- With at most twelve two-point blocks, the pair count and block count cap the volume.
  have hvolL : volume L ≤ 76 := by omega
  have hvol : volume S ≤ 76 := (show volume S ≤ volume L from sum_card_le_of_sub hc.sub).trans hvolL
  have hsum : (∑ v ∈ highPoints S, deg (E2 S) v) ≤ 24 := hc.high_degree_sum.trans (by omega)
  have hsum_lower {k : ℕ} (hk : ∀ v ∈ highPoints S, k ≤ deg (E2 S) v) :
      (highPoints S).card * k ≤ ∑ v ∈ highPoints S, deg (E2 S) v := by
    calc
      _ = ∑ _v ∈ highPoints S, k := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hk
  have h5 : 5 * (highPoints S).card ≤ ∑ v ∈ highPoints S, deg (E2 S) v := by
    rw [mul_comm]
    exact hsum_lower fun v hv => by
      have hd : 8 ≤ deg S v := (mem_filter.mp hv).2
      have := hc.two_degree_lower v
      omega
  have hn8 : ∀ v ∈ highPoints S, deg S v ≠ 8 := by
    intro v hv hd
    have hsub : neighbors S v ⊆ (highPoints S).erase v := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_filter.mp hw).2.1, (hc.neighbor_of_eight v w hw).2 hvol hd⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hv] at hle
    have hdeg : (neighbors S v).card = deg (E2 S) v := g2_nbr_card_eq_deg v
    have := hc.two_degree_lower v
    omega
  have h7 : 7 * (highPoints S).card ≤ ∑ v ∈ highPoints S, deg (E2 S) v := by
    rw [mul_comm]
    exact hsum_lower fun v hv => by
      have hd : 8 ≤ deg S v := (mem_filter.mp hv).2
      have := hn8 v hv
      have := hc.two_degree_lower v
      omega
  have hk2 := hc.high_ge
  have hk3 : (highPoints S).card ≤ 3 := by omega
  have hs := hc.high_degree_sum_pairs
  interval_cases (highPoints S).card <;> omega

private lemma two_stars_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 2) (hlarge : 13 ≤ (L3 S).card) : 73 ≤ volume S := by
  by_contra hlt
  have hv : volume S ≤ 72 := by omega
  have hneighbor (v : Fin 12) : (neighbors S v).card = deg (E2 S) v :=
    g2_nbr_card_eq_deg v
  have hno7 : ∀ v, deg S v ≠ 7 := by
    intro v hv7
    have ht := hc.two_degree_lower v
    have hN : neighbors S v ⊆ highPoints S := fun w hw => hc.neighbor_of_seven v w hw hv7
    have hcard := card_le_card hN
    rw [hneighbor, hH] at hcard
    omega
  have h10 : ∀ v ∈ highPoints S, 10 ≤ deg S v := by
    intro v hvH
    have hv8 : 8 ≤ deg S v := (mem_filter.mp hvH).2
    have ht := hc.two_degree_lower v
    by_contra hle
    have hN : neighbors S v ⊆ highPoints S := by
      intro w hw
      rcases (show deg S v = 8 ∨ deg S v = 9 by omega) with he | he
      · exact (hc.neighbor_of_eight v w hw).2 (by omega) he
      · have h7 := (hc.neighbor_of_nine v w hw).2 hv he
        exact mem_filter.mpr ⟨mem_univ w, by have := hno7 w; omega⟩
    have hcard := card_le_card hN
    rw [hneighbor, hH] at hcard
    omega
  have hsum : 18 ≤ ∑ v ∈ highPoints S, deg (E2 S) v := by
    calc
      18 = ∑ _v ∈ highPoints S, 9 := by rw [sum_const, smul_eq_mul, hH]
      _ ≤ _ := sum_le_sum fun v hv => by
        have := h10 v hv
        have := hc.two_degree_lower v
        omega
  have hpair := hc.high_degree_sum_pairs
  rw [hH] at hpair
  have htwo : 17 ≤ (E2 S).card := by omega
  have hpoint : ∀ b ∈ S,
      2 * (if b.card = 2 then 1 else 0) + 3 * (if 3 ≤ b.card then 1 else 0) ≤ b.card := by
    intro b hb
    have := h.size b (hc.sub hb)
    split_ifs <;> omega
  have hbound := sum_le_sum hpoint
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at hbound
  change 2 * (E2 S).card + 3 * (L3 S).card ≤ volume S at hbound
  omega

end E19H4H1Four

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open E19H4H1Four

/-- The two-point blocks lie in two stars and the core has at least thirteen large blocks. -/
def H1 : Prop := ∀ L S, Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 2 → 13 ≤ (L3 S).card → 73 ≤ volume S → False

/-- The vertex cover of the two-point blocks has three to five points. -/
def H2 : Prop := ∀ L S, Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → 3 ≤ (highPoints S).card → (highPoints S).card ≤ 5 → False

/-- The vertex cover of the two-point blocks has at least six points. -/
def H3 : Prop := ∀ L S, Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → 6 ≤ (highPoints S).card → False


theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 L hsize hlin hcov h4 hfour hlo hhi hlarge hfull hpack
  have hL : Frame L := ⟨hsize, hlin, hcov, h4, hfour, hlo, hhi, hlarge, hfull, hpack⟩
  apply colorable_iff_subtype.mp
  by_contra hn
  obtain ⟨S, hSL, hnot, hmin⟩ := exists_min_uncolorable hn
  have hc := core_facts hL hSL hnot hmin
  have htwo := two_edges_ge hL hc
  by_cases heq : (highPoints S).card = 2
  · have hlargeS := two_stars_large hL hc heq
    exact h1 L S hL hc htwo heq hlargeS (two_stars_volume hL hc heq hlargeS)
  by_cases hle : (highPoints S).card ≤ 5
  · exact h2 L S hL hc htwo (by have := hc.high_ge; omega) hle
  · exact h3 L S hL hc htwo (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
