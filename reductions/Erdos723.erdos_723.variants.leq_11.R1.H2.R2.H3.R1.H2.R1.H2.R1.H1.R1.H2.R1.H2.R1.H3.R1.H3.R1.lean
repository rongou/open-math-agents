import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.Colex
/-!
At the intersection of heavy lines 0 and 2 the other rows partition
eight coordinates into good pairs. Enumerating by the least uncovered
coordinate gives eight matchings. Two reuse a second row of the point
on lines 0 and 1. Group the six survivors by the partner of coordinate 5.
-/
-- Credit: @denstu473 for the parent matching argument
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean

open Finset
open scoped Classical

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

private abbrev Pt := Fin 111
private abbrev Coord := Fin 16
private abbrev Heavy := Fin 8
private abbrev Foot := Finset Coord
private abbrev Block := Finset Foot

private def labels : List (Heavy × Heavy) :=
  [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),
   (3,4),(3,7),(4,6),(5,7),(6,7)]
private def atCoord (i : Coord) : Finset Heavy := {labels[i.val]!.1, labels[i.val]!.2}
private def star (a : Heavy) : Foot := univ.filter fun i => a ∈ atCoord i
private def edge (e : Coord × Coord) : Foot := {e.1, e.2}
private def good (e : Coord × Coord) : Prop :=
  e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)
private instance (e : Coord × Coord) : Decidable (good e) := by
  unfold good
  infer_instance
private def rows : Block := (univ.image star) ∪ ((univ.filter good).image edge)
private def shape (hs : Finset Heavy) (ms : Finset (Coord × Coord)) : Block :=
  hs.image star ∪ ms.image edge
private def Cover (P : Finset Pt) (K : Pt → Block) : Prop :=
  P.card = 95 ∧
  (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : Coord, ∃ v ∈ K p, i ∈ v) ∧
  ∀ v w : Foot, v ≠ w →
    (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)
private def Has (P : Finset Pt) (K : Pt → Block) (b : Block) : Prop := ∃ p ∈ P, K p = b
private def triple1 : Block := shape {2,4,7} {(1,5),(2,7)}
private def triple2 : Block := shape {3,5,6} {(0,4),(3,6)}
private def qShape (ms : Finset (Coord × Coord)) : Block := shape {0,1} ms
private def qCases : Finset Block := {qShape {(8,15),(9,11),(10,14),(12,13)}}
private def group3 : Finset Block := {{{2,5},{3,10},{4,12},{8,15}}}

private def pool : Block :=
  {{5,13},{5,14},{5,15},{6,12},{6,14},{6,15},{7,11},{7,12},{7,13},{7,15},
   {11,14},{11,15},{12,13},{13,14}}

private def remaining : Foot := {5,6,7,11,12,13,14,15}

private def Match02 (b : Block) : Prop :=
  (∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w) ∧ b.biUnion id = remaining

private theorem pool_size (v : Foot) (hv : v ∈ pool) : v.card = 2 := by
  have hh : ∀ w ∈ pool, w.card = 2 := by
    let : Decidable (∀ w ∈ pool, w.card = 2) := Finset.decidableDforallFinset
    decide
  exact hh v hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem matching02 {P : Finset Pt} {K : Pt → Block} (h : Cover P K) :
    ∃ b ∈ pool.powersetCard 4, Match02 b ∧ Has P K ({star 0, star 2} ∪ b) := by
  have hn : star 0 ≠ star 2 := by decide
  obtain ⟨p, ⟨hp, h0, h2⟩, _⟩ := (h.2.2 _ _ hn).1
    (by decide) (by decide) (by decide)
  have row_case : ∀ v ∈ K p, v = star 0 ∨ v = star 2 ∨ v ∈ pool := by
    intro v hv
    by_cases h0' : v = star 0
    · exact Or.inl h0'
    by_cases h2' : v = star 2
    · exact Or.inr (Or.inl h2')
    have d0 := (h.2.2 _ _ h0').2 p hp hv h0
    have d2 := (h.2.2 _ _ h2').2 p hp hv h2
    have hs : ∀ a : Heavy, Disjoint (star a) (star 0) → Disjoint (star a) (star 2) →
        False := by decide
    have hm : ∀ e : Coord × Coord, good e → Disjoint (edge e) (star 0) →
        Disjoint (edge e) (star 2) → edge e ∈ pool := by decide
    rcases mem_union.mp ((h.2.1 p hp).1 hv) with hrow | hrow
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hrow
      exact (hs a d0 d2).elim
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hrow
      exact Or.inr (Or.inr (hm e (mem_filter.mp he).2 d0 d2))
  let b := K p ∩ pool
  have hb : b ⊆ pool := inter_subset_right
  have hp_eq : K p = {star 0, star 2} ∪ b := by
    ext v
    constructor
    · intro hv
      rcases row_case v hv with rfl | rfl | hv'
      · simp
      · simp
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hv'⟩)
    · simp only [mem_union, mem_insert, mem_singleton, b, mem_inter]
      rintro ((rfl | rfl) | hv)
      · exact h0
      · exact h2
      · exact hv.1
  have hdis : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w := by
    intro v hv w hw ne
    exact (h.2.2 _ _ ne).2 p hp (mem_inter.mp hv).1 (mem_inter.mp hw).1
  have hcover : b.biUnion id = remaining := by
    ext i
    constructor
    · intro hi
      obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp hi
      have check : ∀ v ∈ pool, v ⊆ remaining := by
        let : Decidable (∀ v ∈ pool, v ⊆ remaining) := Finset.decidableDforallFinset
        decide
      exact check v (hb hv) hiv
    · intro hi
      obtain ⟨v, hv, hiv⟩ := (h.2.1 p hp).2 i
      have hd : Disjoint remaining (star 0 ∪ star 2) := by decide
      have hn0 : i ∉ star 0 :=
        fun hx => disjoint_left.mp hd hi (mem_union_left _ hx)
      have hn2 : i ∉ star 2 :=
        fun hx => disjoint_left.mp hd hi (mem_union_right _ hx)
      rcases row_case v hv with rfl | rfl | hv'
      · exact (hn0 hiv).elim
      · exact (hn2 hiv).elim
      · exact mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨hv, hv'⟩, hiv⟩
  have hsize : b.card = 4 := by
    have hh : (↑b : Set Foot).PairwiseDisjoint id :=
      fun v hv w hw ne => hdis v hv w hw ne
    have hcard := card_biUnion hh
    rw [hcover] at hcard
    change remaining.card = ∑ v ∈ b, v.card at hcard
    rw [sum_congr rfl (fun v hv => pool_size v (hb hv)), sum_const, smul_eq_mul] at hcard
    have hr : remaining.card = 8 := by decide
    rw [hr] at hcard
    omega
  exact ⟨b, mem_powersetCard.mpr ⟨hb, hsize⟩, ⟨hdis, hcover⟩, p, hp, hp_eq⟩

private def enumerate02 : Nat → Foot → Finset Block
  | 0, todo => if todo = ∅ then {∅} else ∅
  | n + 1, todo =>
    if h : todo.Nonempty then
      (pool.filter fun v => todo.min' h ∈ v ∧ v ⊆ todo).biUnion
        fun v => (enumerate02 n (todo \ v)).image (insert v)
    else ∅

private theorem enumerate_complete (n : Nat) (todo : Foot) (b : Block)
    (hsub : b ⊆ pool) (hsize : b.card = n)
    (hpair : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w) (hcover : b.biUnion id = todo) :
    b ∈ enumerate02 n todo := by
  induction n generalizing todo b with
  | zero =>
    have hb := card_eq_zero.mp hsize
    subst b
    have ht : todo = ∅ := by simpa using hcover.symm
    simp [enumerate02, ht]
  | succ n ih =>
    have hne : todo.Nonempty := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < b.card)
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [pool_size v (hsub hv)]; decide : 0 < v.card)
      exact ⟨i, hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩⟩
    have hmin : todo.min' hne ∈ b.biUnion id := by
      rw [hcover]
      exact min'_mem todo hne
    obtain ⟨v, hv, hi⟩ := mem_biUnion.mp hmin
    have hv_sub : v ⊆ todo := by
      intro i hi
      exact hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩
    have hs : (b.erase v).card = n := by rw [card_erase_of_mem hv, hsize]; rfl
    have he : (b.erase v).biUnion id = todo \ v := by
      ext i
      constructor
      · intro hi
        obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp hi
        obtain ⟨hn, hw⟩ := mem_erase.mp hw
        exact mem_sdiff.mpr ⟨hcover ▸ mem_biUnion.mpr ⟨w, hw, hiw⟩,
          disjoint_left.mp (hpair w hw v hv hn) hiw⟩
      · intro hi
        obtain ⟨hit, hiv⟩ := mem_sdiff.mp hi
        obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp (hcover.symm ▸ hit)
        have hn : w ≠ v := fun eq => hiv (eq ▸ hiw)
        exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hn, hw⟩, hiw⟩
    have hrec := ih (todo \ v) (b.erase v)
      (fun _ hw => hsub (mem_erase.mp hw).2) hs
      (fun w hw u hu ne => hpair w (mem_erase.mp hw).2 u (mem_erase.mp hu).2 ne) he
    rw [enumerate02, dif_pos hne]
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hsub hv, hi, hv_sub⟩,
      mem_image.mpr ⟨b.erase v, hrec, insert_erase hv⟩⟩

private theorem overlap_bound {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    {b Q : Block} (hm : Has P K ({star 0, star 2} ∪ b)) (hq : Has P K Q)
    (hne : star 2 ∉ Q) : (({star 0, star 2} ∪ b) ∩ Q).card ≤ 1 := by
  obtain ⟨p, hp, hm⟩ := hm
  obtain ⟨q, hq, hqeq⟩ := hq
  have hpq : p ≠ q := by
    rintro rfl
    apply hne
    rw [← hqeq, hm]
    simp
  by_contra! hbad
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp hbad
  have vp : v ∈ K p := hm ▸ (mem_inter.mp hv).1
  have wp : w ∈ K p := hm ▸ (mem_inter.mp hw).1
  have vq : v ∈ K q := hqeq ▸ (mem_inter.mp hv).2
  have wq : w ∈ K q := hqeq ▸ (mem_inter.mp hw).2
  obtain ⟨_, _, unique⟩ := (h.2.2 _ _ hvw).1
    ((h.2.1 p hp).1 vp) ((h.2.1 p hp).1 wp) ((h.2.2 _ _ hvw).2 p hp vp wp)
  exact hpq ((unique p ⟨hp, vp, wp⟩).trans (unique q ⟨hq, vq, wq⟩).symm)

private def allMatches : Finset Block :=
  {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,14},{7,12},{11,15}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,12},{7,13},{11,15}},{{5,14},{6,15},{7,11},{12,13}},{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem all_matches : enumerate02 4 remaining = allMatches := by
  decide

private def cases1 : Finset Block := {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,14},{7,12},{11,15}},{{5,13},{6,15},{7,12},{11,14}}}
private def cases2 : Finset Block := {{{5,14},{6,12},{7,13},{11,15}}}
private def cases3 : Finset Block := {{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}}}

private def Chosen (b : Block) : Prop :=
  b ∈ cases1 ∨ b ∈ cases2 ∨ b ∈ cases3

private instance (b : Block) : Decidable (Chosen b) := by
  unfold Chosen
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem classify :
    ∀ b ∈ allMatches, ∀ Q ∈ qCases, (({star 0, star 2} ∪ b) ∩ Q).card ≤ 1 → Chosen b := by
  let : ∀ b : Block, Decidable (∀ Q ∈ qCases, (({star 0, star 2} ∪ b) ∩ Q).card ≤ 1 →
      Chosen b) := fun _ => Finset.decidableDforallFinset
  let : Decidable (∀ b ∈ allMatches, ∀ Q ∈ qCases, (({star 0, star 2} ∪ b) ∩ Q).card ≤ 1 →
      Chosen b) := Finset.decidableDforallFinset
  decide

private def Child (bs : Finset Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧ (∃ Q ∈ qCases, Has P K Q) ∧
    (∃ b ∈ group3, Has P K ({star 4, star 5} ∪ b)) ∧
    (∃ b ∈ bs, Has P K ({star 0, star 2} ∪ b))

def H1 : Prop := Child cases1
def H2 : Prop := Child cases2
def H3 : Prop := Child cases3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  show ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧ (∃ Q ∈ qCases, Has P K Q) ∧
    (∃ b ∈ group3, Has P K ({star 4, star 5} ∪ b))
  rintro ⟨P, K, h, ht1, ht2, hq, hb⟩
  obtain ⟨b, hcard, hm, hpin⟩ := matching02 h
  have hmem : b ∈ allMatches := by
    rw [← all_matches]
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hcard
    exact enumerate_complete 4 remaining b hsub hsize hm.1 hm.2
  have excl : ∀ Q ∈ qCases, star 2 ∉ Q := by
    let : Decidable (∀ Q ∈ qCases, star 2 ∉ Q) := Finset.decidableDforallFinset
    decide
  obtain ⟨Q, hQ, hqpin⟩ := hq
  have bound := overlap_bound h hpin hqpin (excl Q hQ)
  rcases classify b hmem Q hQ bound with hc | hc | hc
  · exact h1 ⟨P, K, h, ht1, ht2, ⟨Q, hQ, hqpin⟩, hb, b, hc, hpin⟩
  · exact h2 ⟨P, K, h, ht1, ht2, ⟨Q, hQ, hqpin⟩, hb, b, hc, hpin⟩
  · exact h3 ⟨P, K, h, ht1, ht2, ⟨Q, hQ, hqpin⟩, hb, b, hc, hpin⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
