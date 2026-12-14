import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Symmetry reduction for covers of the complete bipartite graph on eight vertices. -/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open Finset

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i, j), h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
private def star (a : Fin 8) : Finset P := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
private def C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star Subtype.val
private def pivotPoints : Finset P := {pt 0 4, pt 1 5}
private def pair (p : P) : Finset P := {pt 0 5, p}

private def Good (b : ↥C) (F : Finset Block) : Prop :=
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 5 ∧
  (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ Sum.inr b ∈ t)) ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
  (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
    ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t)

private def At (b : ↥C) (i j : Fin 8) (t : Block) : Prop :=
  t.card = 6 ∧ Sum.inr b ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t

private def group (b : ↥C) (F : Finset Block) (i j : Fin 8) : Prop :=
  ∃ t ∈ F, At b i j t

private def hasPair (b : ↥C) (F : Finset Block) (i j : Fin 8) (s : Finset P) : Prop :=
  ∃ t ∈ F, At b i j t ∧ ∃ c : ↥C, c.val = s ∧ Sum.inr c ∈ t

private lemma group_of_pair {b : ↥C} {F : Finset Block} {i j : Fin 8} {s : Finset P}
    (h : hasPair b F i j s) : group b F i j := by
  obtain ⟨t, ht, ha, _⟩ := h
  exact ⟨t, ht, ha⟩

private lemma row_subset (l : Row) : row l ⊆ S := by
  cases l with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_disjoint {b : ↥C} {F : Finset Block} (h : Good b F) {t : Block}
    (ht : t ∈ F) {l m : Row} (hl : l ∈ t) (hm : m ∈ t) (hne : l ≠ m) :
    Disjoint (row l) (row m) :=
  disjoint_left.mpr fun _ hp hq =>
    hne ((h.2.2.2.2.1 t ht _ (row_subset l hp)).unique ⟨hl, hp⟩ ⟨hm, hq⟩)

set_option synthInstance.maxSize 1024 in
private lemma pivot_choice {b : ↥C} {F : Finset Block} {i j : Fin 8}
    (hb : b.val = pivotPoints) (good : Good b F) (hg : group b F i j)
    (stars : ∀ a, pt 0 5 ∈ star a → star a ∩ pivotPoints ≠ ∅)
    {choices : Finset (Finset P)}
    (table : C.filter (fun s => pt 0 5 ∈ s ∧ s ∩ star i = ∅ ∧
      s ∩ star j = ∅ ∧ s ∩ pivotPoints = ∅) ⊆ choices) :
    ∃ s ∈ choices, hasPair b F i j s := by
  obtain ⟨t, ht, hAt⟩ := hg
  have ⟨_, hp, hi, hj⟩ := hAt
  obtain ⟨l, ⟨hl, he⟩, _⟩ := good.2.2.2.2.1 t ht (pt 0 5) (by decide)
  have hne : l ≠ Sum.inr b := by
    intro eq
    subst l
    change pt 0 5 ∈ b.val at he
    rw [hb] at he
    exact (by decide : pt 0 5 ∉ pivotPoints) he
  have dp := row_disjoint good ht hl hp hne
  change Disjoint (row l) b.val at dp
  rw [hb] at dp
  cases l with
  | inl a => exact (stars a he (disjoint_iff_inter_eq_empty.mp dp)).elim
  | inr c =>
    have di : Disjoint c.val (star i) := row_disjoint good ht hl hi (by simp)
    have dj : Disjoint c.val (star j) := row_disjoint good ht hl hj (by simp)
    exact ⟨c.val, table (mem_filter.mpr ⟨c.property, he, disjoint_iff_inter_eq_empty.mp di,
      disjoint_iff_inter_eq_empty.mp dj, disjoint_iff_inter_eq_empty.mp dp⟩),
      t, ht, hAt, c, rfl, hl⟩

private structure Move where
  vertices : Equiv.Perm (Fin 8)
  points : Equiv.Perm P
  support : S.map points.toEmbedding = S
  stars : ∀ a, (star a).map points.toEmbedding = star (vertices a)
  chords : C.map points.finsetCongr.toEmbedding = C
  pivot : pivotPoints.map points.toEmbedding = pivotPoints

private def Move.chord (m : Move) : Equiv.Perm ↥C :=
  m.points.finsetCongr.subtypeEquiv fun s => by
    conv_rhs => rw [← m.chords]
    exact (mem_map' m.points.finsetCongr.toEmbedding).symm

private def Move.line (m : Move) : Equiv.Perm Row := Equiv.sumCongr m.vertices m.chord
private def Move.block (m : Move) : Equiv.Perm Block := m.line.finsetCongr
private def Move.family (m : Move) (F : Finset Block) : Finset Block := F.map m.block.toEmbedding

private lemma Move.row_map (m : Move) (l : Row) : row (m.line l) = (row l).map m.points.toEmbedding := by
  cases l with
  | inl a => exact (m.stars a).symm
  | inr c => rfl

private lemma Move.mem_point (m : Move) (p : P) (s : Finset P) :
    m.points p ∈ s.map m.points.toEmbedding ↔ p ∈ s := mem_map' _
private lemma Move.mem_line (m : Move) (l : Row) (t : Block) :
    m.line l ∈ m.block t ↔ l ∈ t := mem_map' _
private lemma Move.mem_block (m : Move) (t : Block) (F : Finset Block) :
    m.block t ∈ m.family F ↔ t ∈ F := mem_map' _
private lemma Move.card_block (m : Move) (t : Block) : (m.block t).card = t.card := card_map _

private lemma Move.pivot_fixed (m : Move) {b : ↥C} (hb : b.val = pivotPoints) : m.chord b = b := by
  apply Subtype.ext
  change b.val.map m.points.toEmbedding = b.val
  rw [hb, m.pivot]

private lemma Move.good (m : Move) {b : ↥C} {F : Finset Block} (hb : b.val = pivotPoints)
    (h : Good b F) : Good b (m.family F) := by
  obtain ⟨h6, h7, h8, sizes, cover, inter, joins⟩ := h
  have count (k : ℕ) : ((m.family F).filter (fun t => t.card = k)).card =
      (F.filter (fun t => t.card = k)).card := by
    rw [Move.family, filter_map]
    simp only [card_map, Function.comp_apply, Equiv.toEmbedding_apply, Move.card_block]
  have pivot_mem (t : Block) : Sum.inr b ∈ m.block t ↔ Sum.inr b ∈ t := by
    have hp : m.line (Sum.inr b) = Sum.inr b := congrArg Sum.inr (m.pivot_fixed hb)
    simpa only [hp] using m.mem_line (Sum.inr b) t
  refine ⟨(count 6).trans h6, (count 7).trans h7, (count 8).trans h8, ?_, ?_, ?_, ?_⟩
  · intro t htf
    obtain ⟨u, rfl⟩ := m.block.surjective t
    rw [m.card_block, pivot_mem]
    exact sizes u ((m.mem_block u F).mp htf)
  · intro t htf p hp
    obtain ⟨u, rfl⟩ := m.block.surjective t
    obtain ⟨q, rfl⟩ := m.points.surjective p
    rw [← m.support, m.mem_point] at hp
    obtain ⟨r, ⟨hrt, hrq⟩, huniq⟩ := cover u ((m.mem_block u F).mp htf) q hp
    refine ⟨m.line r, ⟨(m.mem_line _ _).mpr hrt, ?_⟩, ?_⟩
    · rwa [m.row_map, m.mem_point]
    · intro l hl
      obtain ⟨r', rfl⟩ := m.line.surjective l
      rw [m.mem_line, m.row_map, m.mem_point] at hl
      exact congrArg m.line (huniq r' hl)
  · intro t ht u hu hne l hlt r hrt hlu hru
    obtain ⟨t', rfl⟩ := m.block.surjective t
    obtain ⟨u', rfl⟩ := m.block.surjective u
    obtain ⟨l', rfl⟩ := m.line.surjective l
    obtain ⟨r', rfl⟩ := m.line.surjective r
    exact congrArg m.line (inter t' ((m.mem_block _ _).mp ht) u' ((m.mem_block _ _).mp hu)
      (m.block.injective.ne_iff.mp hne) l' ((m.mem_line _ _).mp hlt) r' ((m.mem_line _ _).mp hrt)
      ((m.mem_line _ _).mp hlu) ((m.mem_line _ _).mp hru))
  · intro a l hne hd
    obtain ⟨a', rfl⟩ := m.vertices.surjective a
    obtain ⟨l', rfl⟩ := m.line.surjective l
    change m.line (Sum.inl a') ≠ m.line l' at hne
    rw [← m.stars a', m.row_map, disjoint_map] at hd
    obtain ⟨t, ⟨htf, hta, htl⟩, huniq⟩ := joins a' l' (m.line.injective.ne_iff.mp hne) hd
    refine ⟨m.block t, ⟨(m.mem_block _ _).mpr htf, (m.mem_line (Sum.inl a') _).mpr hta,
      (m.mem_line _ _).mpr htl⟩, ?_⟩
    intro u hu
    obtain ⟨v, rfl⟩ := m.block.surjective u
    change m.block v ∈ m.family F ∧ m.line (Sum.inl a') ∈ m.block v ∧
      m.line l' ∈ m.block v at hu
    rw [m.mem_block, m.mem_line, m.mem_line] at hu
    exact congrArg m.block (huniq v hu)

private lemma Move.at_block (m : Move) {b : ↥C} (hb : b.val = pivotPoints)
    (i j : Fin 8) (t : Block) :
    At b (m.vertices i) (m.vertices j) (m.block t) ↔ At b i j t := by
  have hp : m.line (Sum.inr b) = Sum.inr b := congrArg Sum.inr (m.pivot_fixed hb)
  change (m.block t).card = 6 ∧ Sum.inr b ∈ m.block t ∧
    m.line (Sum.inl i) ∈ m.block t ∧ m.line (Sum.inl j) ∈ m.block t ↔ _
  rw [← hp, m.card_block, m.mem_line, m.mem_line, m.mem_line]
  rfl

private lemma Move.group_map (m : Move) {b : ↥C} {F : Finset Block} (hb : b.val = pivotPoints)
    (i j : Fin 8) : group b (m.family F) (m.vertices i) (m.vertices j) ↔ group b F i j := by
  constructor
  · rintro ⟨t, ht, ha⟩
    obtain ⟨u, rfl⟩ := m.block.surjective t
    exact ⟨u, (m.mem_block _ _).mp ht, (m.at_block hb i j u).mp ha⟩
  · rintro ⟨t, ht, ha⟩
    exact ⟨m.block t, (m.mem_block _ _).mpr ht, (m.at_block hb i j t).mpr ha⟩

private lemma Move.pair_map (m : Move) {b : ↥C} {F : Finset Block} (hb : b.val = pivotPoints)
    {i j : Fin 8} {s : Finset P} (h : hasPair b F i j s) :
    hasPair b (m.family F) (m.vertices i) (m.vertices j) (s.map m.points.toEmbedding) := by
  obtain ⟨t, ht, ha, c, hc, hct⟩ := h
  refine ⟨m.block t, (m.mem_block _ _).mpr ht, (m.at_block hb i j t).mpr ha,
    m.chord c, ?_, (m.mem_line (Sum.inr c) _).mpr hct⟩
  change c.val.map m.points.toEmbedding = s.map m.points.toEmbedding
  rw [hc]

private lemma hasPair_comm {b : ↥C} {F : Finset Block} {i j : Fin 8} {s : Finset P} :
    hasPair b F i j s ↔ hasPair b F j i s := by
  constructor <;> rintro ⟨t, ht, ⟨hn, hp, hi, hj⟩, hc⟩
  all_goals exact ⟨t, ht, ⟨hn, hp, hj, hi⟩, hc⟩

private lemma group_comm {b : ↥C} {F : Finset Block} {i j : Fin 8} :
    group b F i j ↔ group b F j i := by
  constructor <;> rintro ⟨t, ht, hn, hp, hi, hj⟩
  all_goals exact ⟨t, ht, hn, hp, hj, hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 1024 in
private lemma right_choices {b : ↥C} {F : Finset Block} (hb : b.val = pivotPoints)
    (good : Good b F) (hg : group b F 6 7) :
    hasPair b F 6 7 (pair (pt 1 4)) ∨ hasPair b F 6 7 (pair (pt 2 4)) ∨
      hasPair b F 6 7 (pair (pt 3 4)) := by
  obtain ⟨s, hs, hpair⟩ := pivot_choice hb good hg (by decide)
    (choices := {(pair (pt 1 4)), (pair (pt 2 4)), (pair (pt 3 4))}) (by decide)
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact Or.inl hpair
  · exact Or.inr (Or.inl hpair)
  · exact Or.inr (Or.inr hpair)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def swap23 : Move where
  vertices := (Equiv.swap 2 3)
  points := (Equiv.swap (pt 2 4) (pt 3 4))
    |>.trans (Equiv.swap (pt 2 5) (pt 3 5))
    |>.trans (Equiv.swap (pt 2 6) (pt 3 6))
    |>.trans (Equiv.swap (pt 2 7) (pt 3 7))
  support := by decide
  stars := by decide
  chords := by decide
  pivot := by decide

def H1 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    let pivot : Fin 8 ⊕ ↥C := .inr b
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)),
    let group (i j : Fin 8) : Prop :=
      ∃ t ∈ F, t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t
    let hasPair (i j : Fin 8) (p q : P) : Prop :=
      ∃ t ∈ F, (t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t) ∧
        ∃ c : ↥C, c.val = {p, q} ∧ Sum.inr c ∈ t
    ((F.filter (fun t => t.card = 6)).card = 12 ∧
      (F.filter (fun t => t.card = 7)).card = 32 ∧
      (F.filter (fun t => t.card = 8)).card = 5 ∧
      (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
      (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
      (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
        ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t)) ∧
    ¬ group 2 3 ∧ group 6 7 ∧
    hasPair 6 7 (pt 0 5 (by decide)) (pt 1 4 (by decide))

def H2 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    let pivot : Fin 8 ⊕ ↥C := .inr b
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)),
    let group (i j : Fin 8) : Prop :=
      ∃ t ∈ F, t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t
    let hasPair (i j : Fin 8) (p q : P) : Prop :=
      ∃ t ∈ F, (t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t) ∧
        ∃ c : ↥C, c.val = {p, q} ∧ Sum.inr c ∈ t
    ((F.filter (fun t => t.card = 6)).card = 12 ∧
      (F.filter (fun t => t.card = 7)).card = 32 ∧
      (F.filter (fun t => t.card = 8)).card = 5 ∧
      (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
      (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
      (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
        ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t)) ∧
    ¬ group 2 3 ∧ group 6 7 ∧
    hasPair 6 7 (pt 0 5 (by decide)) (pt 2 4 (by decide))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro excludeZero excludeOther
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3
  dsimp only
  rintro ⟨b, hb, F, n6, n7, n8, sizes, cover, inter, joins, hl, hr⟩
  have good : Good b F := ⟨n6, n7, n8, sizes, cover, inter, joins⟩
  rcases right_choices hb good hr with h | h | h
  · exact excludeZero ⟨b, hb, F, good, hl, hr, h⟩
  · exact excludeOther ⟨b, hb, F, good, hl, hr, h⟩
  · have absent : ¬ group b (swap23.family F) 2 3 := by
      intro group'
      have rev := group_comm.mp group'
      change group b (swap23.family F) (swap23.vertices 2) (swap23.vertices 3) at rev
      exact hl ((swap23.group_map hb 2 3).mp rev)
    have mapped := swap23.pair_map hb h
    change hasPair b (swap23.family F) 6 7 (pair (pt 2 4)) at mapped
    exact excludeOther ⟨b, hb, _, swap23.good hb good, absent, group_of_pair mapped, mapped⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
