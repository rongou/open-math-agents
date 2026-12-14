import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1

/-!
Two marked edges that share no cycle lie in different cycle classes.
Splicing two cycles that share an edge proves that every cycle stays inside a
single class. Forests then factor as independent choices on either side.
AI agents by Baris Ari
-/

namespace ForestCycles

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Between distinct vertices of a cycle there is a simple arc carrying any specified edge. -/
private lemma cycle_arc {o a b : V} {c : G.Walk o o} (hc : c.IsCycle)
    (ha : a ∈ c.support) (hb : b ∈ c.support) (hne : a ≠ b) {e : Sym2 V} (he : e ∈ c.edges) :
    ∃ p : G.Walk a b, p.IsPath ∧ e ∈ p.edges ∧ p.support ⊆ c.support ∧ p.edges ⊆ c.edges := by
  classical
  let r := c.rotate a ha
  have hb' : b ∈ r.support := (c.mem_support_rotate_iff a ha).2 hb
  let p := r.takeUntil b hb'
  let q := r.dropUntil b hb'
  have hjoin : p.append q = r := Walk.take_spec r hb'
  have hc' : (p.append q).IsCycle := hjoin ▸ hc.rotate ha
  have parts (x) : x ∈ p.edges ∨ x ∈ q.edges ↔ x ∈ c.edges := by
    rw [← List.mem_append, ← Walk.edges_append, hjoin]
    exact (c.rotate_edges a ha).perm.mem_iff
  rcases (parts e).2 he with hp | hq
  · exact ⟨p, hc'.isPath_of_append_left (Walk.not_nil_of_ne hne.symm), hp,
      fun _ hx => (c.mem_support_rotate_iff a ha).1 (r.support_takeUntil_subset_support hb' hx),
      fun _ hx => (parts _).1 (Or.inl hx)⟩
  · refine ⟨q.reverse, (hc'.isPath_of_append_right (Walk.not_nil_of_ne hne)).reverse,
      by simpa using hq, ?_, ?_⟩
    · exact fun _ hx => (c.mem_support_rotate_iff a ha).1
        (r.support_dropUntil_subset_support hb' (by simpa using hx))
    · exact fun _ hx => (parts _).1 (Or.inr (by simpa using hx))

/-- Trim a marked path until its only vertices in the region are its endpoints. -/
private lemma trim_arc {S : Set V} {f : Sym2 V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∈ S) (hp : p.IsPath) (hf : f ∈ p.edges) :
    ∃ (u v : V) (q : G.Walk u v), u ∈ S ∧ v ∈ S ∧ q.IsPath ∧ f ∈ q.edges ∧
      ∀ x ∈ q.support, x ∈ S → x = u ∨ x = v := by
  classical
  by_cases! h : ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b
  · exact ⟨a, b, p, ha, hb, hp, hf, h⟩
  obtain ⟨x, hx, hS, hxa, hxb⟩ := h
  have hsplit : f ∈ (p.takeUntil x hx).edges ∨ f ∈ (p.dropUntil x hx).edges := by
    simpa only [← List.mem_append, ← Walk.edges_append, Walk.take_spec] using hf
  rcases hsplit with hl | hr
  · have := Walk.length_takeUntil_lt_length hx hxb
    exact trim_arc (p.takeUntil x hx) ha hS (hp.takeUntil hx) hl
  · have := Walk.length_dropUntil_lt_length hx hxa
    exact trim_arc (p.dropUntil x hx) hS hb (hp.dropUntil hx) hr
termination_by p.length
decreasing_by all_goals assumption

/-- Joining the outside and inside arcs gives a cycle carrying both marked edges. -/
private lemma join_arcs {a b : V} {S : Set V} {p : G.Walk a b} {q : G.Walk b a}
    {e f : Sym2 V} (hp : p.IsPath) (hq : q.IsPath)
    (hpe : e ∈ p.edges) (hqf : f ∈ q.edges) (hpf : f ∉ p.edges)
    (hpS : ∀ x ∈ p.support, x ∈ S)
    (hqS : ∀ x ∈ q.support, x ∈ S → x = b ∨ x = a) :
    ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ e ∈ w.edges ∧ f ∈ w.edges := by
  have start_not_tail {u v : V} {r : G.Walk u v} (hr : r.IsPath) : u ∉ r.support.tail :=
    (List.nodup_cons.mp (r.cons_tail_support.symm ▸ hr.support_nodup)).1
  have disj : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro x hxp hxq
    rcases hqS x (List.mem_of_mem_tail hxq) (hpS x (List.mem_of_mem_tail hxp)) with rfl | rfl
    · exact start_not_tail hq hxq
    · exact start_not_tail hp hxp
  have hl : 1 < p.length ∨ 1 < q.length := by
    by_contra! h
    have eq := Walk.eq_of_length_le_one h.1 (by simpa using h.2 : q.reverse.length ≤ 1)
    apply hpf
    rw [eq, Walk.edges_reverse, List.mem_reverse]
    exact hqf
  exact ⟨a, p.append q, hp.isCycle_append hq disj hl,
    by simp [Walk.edges_append, hpe], by simp [Walk.edges_append, hqf]⟩

/-- Two cycles sharing an edge admit a common cycle through any edge from each. -/
theorem splice {o o' : V} {c : G.Walk o o} {d : G.Walk o' o'}
    (hc : c.IsCycle) (hd : d.IsCycle) {e f g : Sym2 V}
    (he : e ∈ c.edges) (hf : f ∈ d.edges) (hgc : g ∈ c.edges) (hgd : g ∈ d.edges) :
    ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ e ∈ w.edges ∧ f ∈ w.edges := by
  classical
  by_cases hfc : f ∈ c.edges
  · exact ⟨o, c, hc, he, hfc⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective g
  have hne := (c.adj_of_mem_edges hgc).ne
  obtain ⟨r, hr, hfr, _, _⟩ := cycle_arc hd
    (d.fst_mem_support_of_mem_edges hgd) (d.snd_mem_support_of_mem_edges hgd) hne hf
  let S : Set V := {x | x ∈ c.support}
  obtain ⟨a, b, q, ha, hb, hq, hfq, hqS⟩ := trim_arc (S := S) r
    (c.fst_mem_support_of_mem_edges hgc) (c.snd_mem_support_of_mem_edges hgc) hr hfr
  have hab : b ≠ a := by
    rintro rfl
    simp only [Walk.edges_eq_nil.mpr (Walk.isPath_iff_nil.mp hq), List.not_mem_nil] at hfq
  obtain ⟨p, hp, hep, hpS, hpc⟩ := cycle_arc hc hb ha hab he
  exact join_arcs hp hq hep hfq (fun h => hfc (hpc h)) hpS hqS

end ForestCycles

namespace ForestPartition
open SimpleGraph

/-- Forests in a prescribed edge region, with all marked edges present. -/
abbrev Forests {V : Type} (A S : Set (Sym2 V)) :=
  {F : Set (Sym2 V) // F ⊆ A ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}

/-- If no cycle crosses an edge partition, forests are independent choices on its two sides. -/
def splitForests {V : Type} (G : SimpleGraph V) (A S : Set (Sym2 V))
    (cycleSide : ∀ v (p : G.Walk v v), p.IsCycle →
      (∀ e ∈ p.edges, e ∈ A) ∨ (∀ e ∈ p.edges, e ∉ A)) :
    Forests G.edgeSet S ≃
      Forests (G.edgeSet ∩ A) (S ∩ A) × Forests (G.edgeSet \ A) (S \ A) where
  toFun F :=
    (⟨F.val ∩ A, Set.inter_subset_inter_left _ F.property.1,
      F.property.2.1.anti (fromEdgeSet_mono Set.inter_subset_left),
      Set.inter_subset_inter_left _ F.property.2.2⟩,
     ⟨F.val \ A, Set.sdiff_subset_sdiff_left F.property.1,
      F.property.2.1.anti (fromEdgeSet_mono Set.sdiff_subset),
      Set.sdiff_subset_sdiff_left F.property.2.2⟩)
  invFun P := by
    classical
    obtain ⟨⟨F, hFA, hF, hFS⟩, ⟨H, hHA, hH, hHS⟩⟩ := P
    have hsub : F ∪ H ⊆ G.edgeSet :=
      Set.union_subset (hFA.trans Set.inter_subset_left) (hHA.trans Set.sdiff_subset)
    refine ⟨F ∪ H, hsub, ?_, ?_⟩
    · intro v p hp
      have mem (e) (he : e ∈ p.edges) := p.edges_subset_edgeSet he
      simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_union] at mem
      have forbid {T : Set (Sym2 V)} (hT : (fromEdgeSet T).IsAcyclic)
          (h : ∀ e ∈ p.edges, e ∈ T) : False := by
        have ht (e) (he : e ∈ p.edges) : e ∈ (fromEdgeSet T).edgeSet := by
          rw [edgeSet_fromEdgeSet]
          exact ⟨h e he, (mem e he).2⟩
        exact hT (p.transfer _ ht) (hp.transfer ht)
      have hG (e) (he : e ∈ p.edges) := hsub (mem e he).1
      have side := cycleSide v (p.transfer G hG) (hp.transfer hG)
      simp only [Walk.edges_transfer] at side
      rcases side with left | right
      · exact forbid hF fun e he => (mem e he).1.resolve_right fun h => (hHA h).2 (left e he)
      · exact forbid hH fun e he => (mem e he).1.resolve_left fun h => right e he (hFA h).2
    · intro e he
      by_cases h : e ∈ A
      · exact Or.inl (hFS ⟨he, h⟩)
      · exact Or.inr (hHS ⟨he, h⟩)
  left_inv F := Subtype.ext (Set.inter_union_sdiff _ _)
  right_inv P := by
    classical
    obtain ⟨⟨F, hFA, _, _⟩, ⟨H, hHA, _, _⟩⟩ := P
    apply Prod.ext <;> apply Subtype.ext <;> ext e
    all_goals
      have hf : e ∈ F → e ∈ A := fun h => (hFA h).2
      have hh : e ∈ H → e ∉ A := fun h => (hHA h).2
      first | change (e ∈ F ∨ e ∈ H) ∧ e ∈ A ↔ e ∈ F | change (e ∈ F ∨ e ∈ H) ∧ e ∉ A ↔ e ∈ H
      tauto

/-- Edges in different regions have independent inclusion counts. -/
theorem forest_count_mul_eq {V : Type} (G : SimpleGraph V)
    (A : Set (Sym2 V)) {e f : Sym2 V} (he : e ∈ A) (hf : f ∉ A)
    (cycleSide : ∀ v (p : G.Walk v v), p.IsCycle →
      (∀ x ∈ p.edges, x ∈ A) ∨ (∀ x ∈ p.edges, x ∉ A)) :
    Nat.card (Forests G.edgeSet {e, f}) * Nat.card (Forests G.edgeSet ∅) =
      Nat.card (Forests G.edgeSet {e}) * Nat.card (Forests G.edgeSet {f}) := by
  have factor (S : Set (Sym2 V)) :
      Nat.card (Forests G.edgeSet S) =
        Nat.card (Forests (G.edgeSet ∩ A) (S ∩ A)) *
          Nat.card (Forests (G.edgeSet \ A) (S \ A)) :=
    (Nat.card_congr (splitForests G A S cycleSide)).trans (Nat.card_prod _ _)
  rw [factor {e, f}, factor ∅, factor {e}, factor {f}]
  simp [Set.sdiff_eq, Set.insert_inter_of_mem he,
    Set.insert_inter_of_notMem (show e ∉ Aᶜ from fun h => h he), he, hf]
  ac_rfl

end ForestPartition

/-- Separate the cycle class of the first marked edge from the second. -/
theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1.H2 := by
  classical
  intro V _ G e f _ _ hne _ _ hnone
  let A : Set (Sym2 V) := {g | g = e ∨
    ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ e ∈ w.edges ∧ g ∈ w.edges}
  have he : e ∈ A := Or.inl rfl
  have hf : f ∉ A := fun h => h.elim (fun eq => hne eq.symm) hnone
  have hside (v : V) (p : G.Walk v v) (hp : p.IsCycle) :
      (∀ x ∈ p.edges, x ∈ A) ∨ (∀ x ∈ p.edges, x ∉ A) := by
    by_cases hc : ∃ g ∈ p.edges, g ∈ A
    · left
      obtain ⟨g, hg, (rfl | ⟨u, q, hq, heq, hgq⟩)⟩ := hc
      · exact fun x hx => Or.inr ⟨v, p, hp, hg, hx⟩
      · exact fun x hx => Or.inr (ForestCycles.splice hq hp heq hx hgq hg)
    · right
      exact fun x hx hA => hc ⟨x, hx, hA⟩
  exact (ForestPartition.forest_count_mul_eq G A he hf hside).le
