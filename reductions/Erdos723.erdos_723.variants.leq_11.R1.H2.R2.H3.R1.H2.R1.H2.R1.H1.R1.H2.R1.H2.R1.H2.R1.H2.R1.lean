import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Narrow the possible rows using the prescribed heavy-line intersection data. -/

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean
-- The four remaining heavy pairs have forced exterior points. For each pair,
-- the row covering one designated coordinate has two choices after exclusion
-- of rows already meeting the first heavy line at the pinned 0–1 point.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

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

private def rows : Block :=
  (univ.image star) ∪ ((univ.filter good).image edge)

private def shape (hs : Finset Heavy) (ms : Finset (Coord × Coord)) : Block :=
  hs.image star ∪ ms.image edge

private def Cover (P : Finset Pt) (K : Pt → Block) : Prop :=
  P.card = 95 ∧
  (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : Coord, ∃ v ∈ K p, i ∈ v) ∧
  ∀ v w : Foot, v ≠ w →
    (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)

private def Has (P : Finset Pt) (K : Pt → Block) (b : Block) : Prop :=
  ∃ p ∈ P, K p = b

private def triple1 : Block := shape {2,4,7} {(1,5),(2,7)}
private def triple2 : Block := shape {3,5,6} {(0,4),(3,6)}
private def qShape (ms : Finset (Coord × Coord)) : Block := shape {0,1} ms
private def qCases : Finset Block :=
  {qShape {(8,13),(9,15),(10,12),(11,14)}}
private def group2 : Finset Block := {{{2,4},{3,8},{5,15},{10,12}},{{2,5},{3,8},{4,15},{10,12}},{{2,8},{3,5},{4,15},{10,12}}}
private def Child (bs : Finset Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧
    (∃ Q ∈ qCases, Has P K Q) ∧
    (∃ b ∈ bs, Has P K ({star 4, star 5} ∪ b))

private def pinnedQ : Block := qShape {(8,13),(9,15),(10,12),(11,14)}

private def atPair (P : Finset Pt) (K : Pt → Block) (a b : Heavy) (opts : Block) : Prop :=
  ∃ p ∈ P, star a ∈ K p ∧ star b ∈ K p ∧ ∃ v ∈ K p, v ∈ opts

private def RowCheck (a b : Heavy) (i : Coord) (opts : Block) : Prop :=
  ∀ v ∈ rows, i ∈ v → Disjoint v (star a) → Disjoint v (star b) →
    v ∉ pinnedQ → v ∈ opts

private instance (a b : Heavy) (i : Coord) (opts : Block) :
    Decidable (RowCheck a b i opts) := by
  unfold RowCheck
  exact Finset.decidableDforallFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma pairOptions {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    (hq : Has P K pinnedQ) (a b : Heavy) (i : Coord) (opts : Block)
    (hne : star a ≠ star b) (har : star a ∈ rows) (hbr : star b ∈ rows)
    (hd : Disjoint (star a) (star b)) (haQ : star a ∈ pinnedQ) (hbQ : star b ∉ pinnedQ)
    (hia : i ∉ star a) (hib : i ∉ star b) (hcheck : RowCheck a b i opts) :
    atPair P K a b opts := by
  obtain ⟨p, ⟨hp, ha, hb⟩, _⟩ := (h.2.2 _ _ hne).1 har hbr hd
  obtain ⟨v, hv, hi⟩ := (h.2.1 p hp).2 i
  have hva : v ≠ star a := fun e => hia (e ▸ hi)
  have hvb : v ≠ star b := fun e => hib (e ▸ hi)
  have hvr : v ∈ rows := (h.2.1 p hp).1 hv
  have hvaD := (h.2.2 _ _ hva).2 p hp hv ha
  have hvbD := (h.2.2 _ _ hvb).2 p hp hv hb
  have hvQ : v ∉ pinnedQ := by
    intro hvQ
    obtain ⟨q, hq, hqe⟩ := hq
    obtain ⟨_, _, hu⟩ := (h.2.2 _ _ hva).1 hvr har hvaD
    have hvq : v ∈ K q := by rw [hqe]; exact hvQ
    have haq : star a ∈ K q := by rw [hqe]; exact haQ
    have hpq : p = q := (hu p ⟨hp, hv, ha⟩).trans (hu q ⟨hq, hvq, haq⟩).symm
    apply hbQ
    rw [hpq, hqe] at hb
    exact hb
  exact ⟨p, hp, ha, hb, v, hv, hcheck v hvr hi hvaD hvbD hvQ⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma allPairOptions {P : Finset Pt} {K : Pt → Block}
    (h : Cover P K) (hq : Has P K pinnedQ) :
    atPair P K 0 2 {{7,11},{11,15}} ∧
    atPair P K 0 3 {{6,9},{9,13}} ∧
    atPair P K 1 6 {{0,14},{8,14}} ∧
    atPair P K 1 7 {{1,13},{9,13}} := by
  exact ⟨
    pairOptions h hq 0 2 11 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    pairOptions h hq 0 3 9 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    pairOptions h hq 1 6 14 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    pairOptions h hq 1 7 13 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def Refined (first : Foot) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧ Has P K pinnedQ ∧
    (∃ b ∈ group2, Has P K ({star 4, star 5} ∪ b)) ∧
    atPair P K 0 2 {first} ∧ atPair P K 0 3 {{6,9},{9,13}} ∧
    atPair P K 1 6 {{0,14},{8,14}} ∧ atPair P K 1 7 {{1,13},{9,13}}

def H1 : Prop := Refined {7,11}

def H2 : Prop := Refined {11,15}

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  change Child group2
  unfold Child
  rintro ⟨P, K, hcover, ht1, ht2, ⟨Q, hQ, hpQ⟩, hb⟩
  change Q ∈ ({pinnedQ} : Finset Block) at hQ
  have heq : Q = pinnedQ := mem_singleton.mp hQ
  subst Q
  obtain ⟨h02, h03, h16, h17⟩ := allPairOptions hcover hpQ
  obtain ⟨p, hp, h0, h2', v, hv, hvopt⟩ := h02
  rcases mem_insert.mp hvopt with hveq | hveq
  · exact h1 ⟨P, K, hcover, ht1, ht2, hpQ, hb,
      ⟨p, hp, h0, h2', v, hv, mem_singleton.mpr hveq⟩, h03, h16, h17⟩
  · exact h2 ⟨P, K, hcover, ht1, ht2, hpQ, hb,
      ⟨p, hp, h0, h2', v, hv, hveq⟩, h03, h16, h17⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
