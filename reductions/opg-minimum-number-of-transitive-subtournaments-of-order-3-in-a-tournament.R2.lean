import OMAStatements.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

/-!
# Local exchanges in a maximum packing of transitive triples

Represent each transitive triple by its vertex set. For a block t of a
maximum packing P, delete t and consider every transitive replacement
that is compatible with the remaining packing, including t itself.

Any two replacements share a pair of vertices, since otherwise we can
insert both. We prove the clique dichotomy for these triples directly.
Either a fixed pair lies in every replacement, or all the replacements
lie on four vertices B. In the latter case every other packed triple
meets B in at most one vertex. Indeed a pair of B used elsewhere would
force the complementary pair into every replacement. Thus the four
vertices are completely free of other packed arcs. Two free arcs between
an external vertex and B must form a directed cycle with the internal
arc, or they would give a replacement not contained in B.

It remains to prove the numerical bound for the all-star case and for
the case with at least one such four-vertex configuration. The final
step converts the packing to the required ordered, arc-disjoint family.
-/

namespace OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament Finset

private theorem classify {V : Type} [DecidableEq V] (F : Finset V → Prop)
    (existsF : ∃ t, F t) (size : ∀ t, F t → t.card = 3)
    (pair : ∀ s t, F s → F t → 2 ≤ (s ∩ t).card)
    (nostar : ¬ ∃ e : Finset V, e.card = 2 ∧ ∀ t, F t → e ⊆ t) :
    ∃ B : Finset V, B.card = 4 ∧ ∀ t, F t → t ⊆ B := by
  obtain ⟨s, hs⟩ := existsF
  obtain ⟨t, ht, ne⟩ : ∃ t, F t ∧ t ≠ s := by
    by_contra! h
    obtain ⟨x, y, z, xy, _, _, e⟩ := card_eq_three.mp (size s hs)
    exact nostar ⟨{x,y}, card_pair xy, fun u hu => by rw [h u hu, e]; simp⟩
  let E := s ∩ t
  let B := s ∪ t
  have he : E.card = 2 := by
    have low := pair s t hs ht
    have sub : s ∩ t ⊆ s := inter_subset_left
    have hi : (s ∩ t).card < s.card := by
      by_contra! h
      have eq := eq_of_subset_of_card_le sub h
      exact ne (eq_of_subset_of_card_le (show s ⊆ t from eq ▸ inter_subset_right)
        (by rw [size _ ht, size _ hs])).symm
    unfold E
    rw [size _ hs] at hi
    omega
  have hb : B.card = 4 := by
    unfold B
    unfold E at he
    have h := card_union_add_card_inter s t
    rw [size _ hs, size _ ht, he] at h
    omega
  have alt (u) (hu : F u) : u ⊆ B ∨ E ⊆ u := by
    by_cases h : u ⊆ B
    · exact Or.inl h
    right
    have lt : (u ∩ B).card < 3 := by
      rw [← size u hu]
      exact card_lt_card ⟨inter_subset_left, fun e => h (e.trans inter_subset_right)⟩
    have s1 : u ∩ s ⊆ u ∩ B :=
      fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩
    have t1 : u ∩ t ⊆ u ∩ B :=
      fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_right _ (mem_inter.mp hx).2⟩
    have te := eq_of_subset_of_card_le t1 (by have := pair u t hu ht; omega)
    have e : u ∩ s ⊆ E := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp (te.symm ▸ (s1 hx) : x ∈ u ∩ t)).2⟩
    have eq := eq_of_subset_of_card_le e (he.le.trans (pair u s hu hs))
    exact eq ▸ inter_subset_left
  obtain ⟨v, hv, miss⟩ : ∃ v, F v ∧ ¬ E ⊆ v := by
    by_contra! h
    exact nostar ⟨E, he, h⟩
  have vb := (alt v hv).resolve_right miss
  refine ⟨B, hb, fun u hu => ?_⟩
  rcases alt u hu with h | h
  · exact h
  by_contra outside
  have ev : (u ∩ v) ⊆ E := by
    by_contra nh
    have sub : E ∪ (u ∩ v) ⊆ u := union_subset h inter_subset_left
    have lt : E.card < (E ∪ (u ∩ v)).card :=
      card_lt_card ⟨subset_union_left, fun g => nh (subset_union_right.trans g)⟩
    have eq := eq_of_subset_of_card_le sub (by rw [size _ hu]; omega)
    have eb : E ⊆ B := (show E ⊆ s from inter_subset_left).trans subset_union_left
    have ub : u ⊆ B := eq ▸ union_subset eb (inter_subset_right.trans vb)
    exact outside ub
  have eq := eq_of_subset_of_card_le ev (he.le.trans (pair u v hu hv))
  exact (miss (eq ▸ inter_subset_right)).elim

private theorem cleanBlock {V : Type} [DecidableEq V] (F : Finset V → Prop)
    (existsF : ∃ t, F t) (size : ∀ t, F t → t.card = 3)
    (nostar : ¬ ∃ e : Finset V, e.card = 2 ∧ ∀ t, F t → e ⊆ t)
    (B : Finset V) (hb : B.card = 4) (sub : ∀ t, F t → t ⊆ B)
    (w : Finset V) (avoid : ∀ t, F t → (t ∩ w).card ≤ 1) :
    (B ∩ w).card ≤ 1 := by
  by_contra! h
  have up : (B \ w).card ≤ 2 := by
    have := card_sdiff_add_card_inter B w
    omega
  have eq (t) (ht : F t) : t \ w = B \ w := by
    have le : t \ w ⊆ B \ w := by
      intro x hx
      exact mem_sdiff.mpr ⟨sub t ht (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have sz := size t ht
    have hit := avoid t ht
    have cnt := card_sdiff_add_card_inter t w
    exact eq_of_subset_of_card_le le (by omega)
  obtain ⟨t, ht⟩ := existsF
  apply nostar
  refine ⟨B \ w, ?_, fun u hu => ?_⟩
  · have cnt := card_sdiff_add_card_inter t w
    rw [eq t ht, size t ht] at cnt
    have hit := avoid t ht
    omega
  · rw [← eq u hu]
    exact sdiff_subset

private theorem exchange {V : Type} [DecidableEq V] (T : Finset V → Prop)
    (size : ∀ u, T u → u.card = 3) (P : Finset (Finset V))
    (ok : ∀ u ∈ P, T u)
    (sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1)
    (opt : ∀ Q : Finset (Finset V), (∀ u ∈ Q, T u) →
      (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (u ∩ v).card ≤ 1) → Q.card ≤ P.card)
    (t : Finset V) (ht : t ∈ P)
    (a b : Finset V) (ha : T a) (hb : T b)
    (da : ∀ u ∈ P.erase t, (a ∩ u).card ≤ 1)
    (db : ∀ u ∈ P.erase t, (b ∩ u).card ≤ 1) :
    2 ≤ (a ∩ b).card := by
  by_contra! lt
  have ne : a ≠ b := by
    rintro rfl
    simp [size a ha] at lt
  have na : a ∉ P.erase t := fun h => by
    have := da a h
    simp [size a ha] at this
  have nb : b ∉ P.erase t := fun h => by
    have := db b h
    simp [size b hb] at this
  have add (Q : Finset (Finset V)) (x : Finset V)
      (hq : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (u ∩ v).card ≤ 1)
      (hx : ∀ u ∈ Q, (x ∩ u).card ≤ 1) :
      ∀ u ∈ insert x Q, ∀ v ∈ insert x Q, u ≠ v → (u ∩ v).card ≤ 1 := by
    intro u hu v hv h
    rcases mem_insert.mp hu with eu | hu' <;> rcases mem_insert.mp hv with ev | hv'
    · exact (h (eu.trans ev.symm)).elim
    · rw [eu]; exact hx _ hv'
    · rw [ev, inter_comm]; exact hx _ hu'
    · exact hq _ hu' _ hv' h
  have h := opt (insert a (insert b (P.erase t))) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ha
    rcases mem_insert.mp hu with rfl | hu
    · exact hb
    exact ok _ (mem_of_mem_erase hu)) (by
      apply add
      · apply add _ _ _ db
        exact fun _ hu _ hv => sep _ (mem_of_mem_erase hu) _ (mem_of_mem_erase hv)
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · omega
        · exact da _ hu)
  rw [card_insert_of_notMem (by simp [ne, na]), card_insert_of_notMem nb,
    card_erase_of_mem ht] at h
  omega

private theorem toPacking {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hg : IsTournament G)
    (P : Finset (Finset V))
    (ok : ∀ U ∈ P, ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U)
    (sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1)
    (cnt : Fintype.card V * Fintype.card V ≤ 6 * P.card + 3 * Fintype.card V) :
    ∃ t : Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ →
        V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  let m := ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊
  have bound : m ≤ Fintype.card P := by
    rw [Fintype.card_coe]
    apply Nat.ceil_le.mpr
    have q : (Fintype.card V : ℚ) * Fintype.card V ≤
        6 * (P.card : ℚ) + 3 * Fintype.card V := by exact_mod_cast cnt
    linarith
  let e : Fin m ↪ ↥P := (Fin.castLEEmb bound).trans (Fintype.equivFin P).symm.toEmbedding
  choose t tt eq using fun i => ok (e i).val (e i).property
  have endpoints (i) (p : V × V) (hp : p ∈ arcs (t i)) :
      G.Adj p.1 p.2 ∧ p.1 ∈ (e i).val ∧ p.2 ∈ (e i).val := by
    rw [← eq i]
    obtain ⟨h₁, h₂, h₃⟩ := tt i
    simp only [arcs, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [h₁, h₂, h₃]
  refine ⟨t, tt, ?_⟩
  intro i j ne
  apply disjoint_left.mpr
  intro p pi pj
  obtain ⟨h, ai, bi⟩ := endpoints i p pi
  obtain ⟨_, aj, bj⟩ := endpoints j p pj
  have dif : (e i).val ≠ (e j).val := fun he => ne (e.injective (Subtype.ext he))
  have small := sep _ (e i).property _ (e j).property dif
  have same := card_le_one_iff.mp small (mem_inter.mpr ⟨ai, aj⟩) (mem_inter.mpr ⟨bi, bj⟩)
  exact hg.1 p.2 (same ▸ h)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
    let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
    ∀ P : Finset (Finset V), Pack P → (∀ Q, Pack Q → Q.card ≤ P.card) →
    let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
    let Star := fun t => ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u
    (∀ t ∈ P, Star t) →
    Fintype.card V * Fintype.card V ≤ 6 * P.card + 3 * Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
    let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
    ∀ P : Finset (Finset V), Pack P → (∀ Q, Pack Q → Q.card ≤ P.card) →
    let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
    let Star := fun t => ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u
    (∃ t ∈ P, ¬ Star t) →
    (∀ t ∈ P, ¬ Star t → ∃ B : Finset V, B.card = 4 ∧
      (∀ u, F t u → u ⊆ B) ∧ (∀ w ∈ P.erase t, (B ∩ w).card ≤ 1) ∧
      ∀ x ∉ B, ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
        (∀ w ∈ P.erase t, x ∈ w → a ∉ w ∧ b ∉ w) →
        (G.Adj x a ∧ G.Adj a b ∧ G.Adj b x) ∨ (G.Adj x b ∧ G.Adj b a ∧ G.Adj a x)) →
    Fintype.card V * Fintype.card V ≤ 6 * P.card + 3 * Fintype.card V

theorem main : H1 → H2 → type_of% @OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament.main := by
  classical
  intro h₁ h₂ V _ _ G hg
  let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
  have sz (u) (hu : T u) : u.card = 3 := by
    obtain ⟨⟨a,b,c⟩, ⟨h, k, l⟩, rfl⟩ := hu
    exact card_eq_three.mpr ⟨a, b, c, fun e => hg.1 b (e ▸ (h : G.Adj a b)),
      fun e => hg.1 c (e ▸ (l : G.Adj a c)), fun e => hg.1 c (e ▸ (k : G.Adj b c)), rfl⟩
  let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
  let L := univ.filter Pack
  have hn : L.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Pack]⟩⟩
  obtain ⟨P, hp, hm⟩ := exists_max_image L Finset.card hn
  have ok : Pack P := (mem_filter.mp hp).2
  have opt (Q) (hq : Pack Q) : Q.card ≤ P.card :=
    hm Q (mem_filter.mpr ⟨mem_univ _, hq⟩)
  let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
  let Star := fun t => ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u
  apply toPacking G hg P ok.1 ok.2
  by_cases allStar : ∀ t ∈ P, Star t
  · exact h₁ V G hg P ok opt allStar
  push Not at allStar
  apply h₂ V G hg P ok opt allStar
  intro t ht bad
  have ht' : F t t := by
    refine ⟨ok.1 t ht, ?_⟩
    intro w hw
    exact ok.2 t ht w (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm
  have fsz (u) (hu : F t u) : u.card = 3 := sz u hu.1
  have pair (a b) (ha : F t a) (hb : F t b) : 2 ≤ (a ∩ b).card :=
    exchange T sz P ok.1 ok.2 (fun Q oq dq => opt Q ⟨oq, dq⟩) t ht a b ha.1 hb.1 ha.2 hb.2
  obtain ⟨B, hb, sub⟩ := classify (F t) ⟨t, ht'⟩ fsz pair bad
  have clean (w) (hw : w ∈ P.erase t) : (B ∩ w).card ≤ 1 :=
    cleanBlock (F t) ⟨t, ht'⟩ fsz bad B hb sub w (fun _ hu => hu.2 w hw)
  refine ⟨B, hb, sub, clean, ?_⟩
  intro x hx a ha b hb' ne free
  have xa : x ≠ a := fun e => hx (e.symm ▸ ha)
  have xb : x ≠ b := fun e => hx (e.symm ▸ hb')
  have avoid (w) (hw : w ∈ P.erase t) : (({x,a,b} : Finset V) ∩ w).card ≤ 1 := by
    by_cases h : x ∈ w
    · have h₁ := (free w hw h).1
      have h₂ := (free w hw h).2
      have ss : ({x,a,b} : Finset V) ∩ w ⊆ {x} := by
        intro y hy
        obtain ⟨hy, yw⟩ := mem_inter.mp hy
        simp only [mem_insert, mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl <;> first | rfl | contradiction
      exact (card_le_card ss).trans (by simp)
    · apply le_trans _ (clean w hw)
      apply card_le_card
      intro y hy
      obtain ⟨hy, yw⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨?_, yw⟩
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> first | assumption | contradiction
  have no : ¬ T {x,a,b} := fun yes =>
    hx (sub _ ⟨yes, avoid⟩ (by simp))
  have orient (u v) (h : u ≠ v) : G.Adj u v ∨ G.Adj v u :=
    or_iff_not_imp_right.mpr (hg.2 u v h).mpr
  rcases orient x a xa with hxa | hax <;>
    rcases orient x b xb with hxb | hbx <;>
    rcases orient a b ne with hab | hba
  · exact (no ⟨(x,a,b), ⟨hxa, hab, hxb⟩, rfl⟩).elim
  · exact (no ⟨(x,b,a), ⟨hxb, hba, hxa⟩, by ext; simp; tauto⟩).elim
  · exact Or.inl ⟨hxa, hab, hbx⟩
  · exact (no ⟨(b,x,a), ⟨hbx, hxa, hba⟩, by ext; simp; tauto⟩).elim
  · exact (no ⟨(a,x,b), ⟨hax, hxb, hab⟩, by ext; simp; tauto⟩).elim
  · exact Or.inr ⟨hxb, hba, hax⟩
  · exact (no ⟨(a,b,x), ⟨hab, hbx, hax⟩, by ext; simp; tauto⟩).elim
  · exact (no ⟨(b,a,x), ⟨hba, hax, hbx⟩, by ext; simp; tauto⟩).elim

end OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2
