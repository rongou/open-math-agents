import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Restrict the possible rows using the pinned block and heavy-line intersections. -/

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean
-- The four remaining heavy pairs have forced exterior points. For each pair,
-- the row covering one designated coordinate has two choices after exclusion
-- of rows already meeting the first heavy line at the pinned 0–1 point.
-- The points of 0–2 and 0–3 share exactly the row of heavy line 0.
-- Independently, the 0–1 and 4–5 pinned blocks share exactly {10,12}.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

-- Mirror the private data of the parent reduction by @denstu473.
-- The change in main checks the identification by definitional equality.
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

private def group1 : Finset Block := {{{2,4},{3,5},{8,15},{10,12}},{{2,5},{3,4},{8,15},{10,12}}}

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
    have hvq : v ∈ K q := (congrArg (fun B : Block => v ∈ B) hqe).mpr hvQ
    have haq : star a ∈ K q := (congrArg (fun B : Block => star a ∈ B) hqe).mpr haQ
    have hpq : p = q := (hu p ⟨hp, hv, ha⟩).trans (hu q ⟨hq, hvq, haq⟩).symm
    apply hbQ
    exact (congrArg (fun B : Block => star b ∈ B) ((congrArg K hpq).trans hqe)).mp hb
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
    pairOptions h hq 0 2 11 {{7,11},{11,15}} (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    pairOptions h hq 0 3 9 {{6,9},{9,13}} (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    pairOptions h hq 1 6 14 {{0,14},{8,14}} (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    pairOptions h hq 1 7 13 {{1,13},{9,13}} (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma intersection02_03 {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    (ha : star 0 ∈ K p) (hb : star 2 ∈ K p)
    (ha' : star 0 ∈ K q) (hc : star 3 ∈ K q) :
    K p ∩ K q = {star 0} := by
  have hpq : p ≠ q := by
    intro he
    have hx : ¬ Disjoint (star 2) (star 3) := by decide
    have hne : star 2 ≠ star 3 := by decide
    exact hx ((h.2.2 _ _ hne).2 q hq (he ▸ hb) hc)
  ext v
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hvp, hvq⟩
    by_contra hne
    obtain ⟨_, _, hu⟩ := (h.2.2 _ _ hne).1
      ((h.2.1 p hp).1 hvp) ((h.2.1 p hp).1 ha)
      ((h.2.2 _ _ hne).2 p hp hvp ha)
    exact hpq ((hu p ⟨hp, hvp, ha⟩).trans (hu q ⟨hq, hvq, ha'⟩).symm)
  · rintro rfl
    exact ⟨ha, ha'⟩

private def Linked (P : Finset Pt) (K : Pt → Block) (first : Foot) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P,
    star 0 ∈ K p ∧ star 2 ∈ K p ∧ first ∈ K p ∧
    star 0 ∈ K q ∧ star 3 ∈ K q ∧
    (∃ v ∈ K q, v ∈ ({{6,9},{9,13}} : Block)) ∧ K p ∩ K q = {star 0}

private def Anchors (P : Finset Pt) (K : Pt → Block) : Prop :=
  ∃ b ∈ group1, ∃ p ∈ P, ∃ q ∈ P,
    K p = pinnedQ ∧ K q = {star 4, star 5} ∪ b ∧
    K p ∩ K q = ({({10,12} : Foot)} : Block)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma joinAnchors {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    (hQ : Has P K pinnedQ) (h45 : ∃ b ∈ group1, Has P K ({star 4, star 5} ∪ b)) :
    Anchors P K := by
  obtain ⟨p, hp, hpQ⟩ := hQ
  obtain ⟨b, hb, q, hq, hq45⟩ := h45
  let e : Foot := {10,12}
  have heP : e ∈ K p := by
    rw [hpQ]
    change ({10,12} : Foot) ∈ pinnedQ
    decide
  have heb : e ∈ b := by
    have hn : ∀ b ∈ group1, ({10,12} : Foot) ∈ b := by
      let : Decidable (∀ b ∈ group1, ({10,12} : Foot) ∈ b) := Finset.decidableDforallFinset
      decide
    exact hn b hb
  have heQ : e ∈ K q := by rw [hq45]; exact Finset.mem_union_right _ heb
  have h0p : star 0 ∈ K p := by rw [hpQ]; decide
  have h4q : star 4 ∈ K q := by rw [hq45]; simp
  have hpq : p ≠ q := by
    intro hpq
    have hne : star 0 ≠ star 4 := by decide
    have hnd : ¬ Disjoint (star 0) (star 4) := by decide
    exact hnd ((h.2.2 _ _ hne).2 q hq (hpq ▸ h0p) h4q)
  refine ⟨b, hb, p, hp, q, hq, hpQ, hq45, ?_⟩
  change K p ∩ K q = {e}
  ext v
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hvP, hvQ⟩
    by_contra hne
    obtain ⟨_, _, hu⟩ := (h.2.2 _ _ hne).1
      ((h.2.1 p hp).1 hvP) ((h.2.1 p hp).1 heP)
      ((h.2.2 _ _ hne).2 p hp hvP heP)
    exact hpq ((hu p ⟨hp, hvP, heP⟩).trans (hu q ⟨hq, hvQ, heQ⟩).symm)
  · rintro rfl
    exact ⟨heP, heQ⟩

private def Refined (first : Foot) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧ Anchors P K ∧
    Linked P K first ∧
    atPair P K 1 6 {{0,14},{8,14}} ∧ atPair P K 1 7 {{1,13},{9,13}}

def H1 : Prop := Refined {7,11}

def H2 : Prop := Refined {11,15}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  change ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧
    (∃ Q ∈ ({pinnedQ} : Finset Block), Has P K Q) ∧
    (∃ b ∈ group1, Has P K ({star 4, star 5} ∪ b))
  rintro ⟨P, K, hcover, ht1, ht2, ⟨Q, hQ, hpQ⟩, hb⟩
  have heq : Q = pinnedQ := mem_singleton.mp hQ
  subst Q
  have hanchors := joinAnchors hcover hpQ hb
  obtain ⟨h02, h03, h16, h17⟩ := allPairOptions hcover hpQ
  obtain ⟨p, hp, h0, h2', v, hv, hvopt⟩ := h02
  obtain ⟨q, hq, h0', h3, w, hw, hwopt⟩ := h03
  have hlink := intersection02_03 hcover hp hq h0 h2' h0' h3
  have linked : Linked P K v := ⟨p, hp, q, hq, h0, h2', hv, h0', h3, ⟨w, hw, hwopt⟩, hlink⟩
  rcases mem_insert.mp hvopt with hveq | hveq
  · exact h1 ⟨P, K, hcover, ht1, ht2, hanchors,
      hveq ▸ linked, h16, h17⟩
  · exact h2 ⟨P, K, hcover, ht1, ht2, hanchors,
      (mem_singleton.mp hveq) ▸ linked, h16, h17⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
