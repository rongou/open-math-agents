import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1

-- Reduction opg-strong-edge-colouring-conjecture.R1.H2.R2 of step opg-strong-edge-colouring-conjecture.R1.H2
-- Credit: @Eloitor

namespace OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2

open OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph

variable {V : Type} [Fintype V] {m : ℕ}

/-- The twenty-colour problem on graphs with no separating clique on their support.
The set T must touch every nonisolated vertex. Each of its edges must see at least
twenty other edges of T. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 4 →
    (∀ A B : Set V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      G.IsClique (A ∪ B)ᶜ → (A ∩ G.support).Nonempty → (B ∩ G.support).Nonempty → False) →
    (∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧
      (∀ v ∈ G.support, ∃ w, s(v,w) ∈ T) ∧
      ∀ v w, s(v,w) ∈ T →
        20 ≤ (T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
          (fun y => G.incidenceFinset y))).card) →
    ∃ c : G.edgeSet → Fin 20, IsStrongEdgeColouring G c

/-- Higher maximum degrees with the same structural restrictions, using the
appropriate integer palette for each parity. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ G.maxDegree →
    let d := G.maxDegree
    let m := if Even d then 5 * d ^ 2 / 4 else (5 * d ^ 2 + 1 - 2 * d) / 4
    (∀ A B : Set V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      G.IsClique (A ∪ B)ᶜ → (A ∩ G.support).Nonempty → (B ∩ G.support).Nonempty → False) →
    (∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧
      (∀ v ∈ G.support, ∃ w, s(v,w) ∈ T) ∧
      ∀ v w, s(v,w) ∈ T →
        m ≤ (T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
          (fun y => G.incidenceFinset y))).card) →
    ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c

variable [DecidableEq V]

/-- The neighbour cover of @mht77, specialized to no excluded vertices. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/opg-strong-edge-colouring-conjecture.R2.H1.lean#L98-L126 (via LTS Wiki)
lemma cover (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {f : Sym2 V} (hf : f ∈ G.edgeSet) (hne : f ≠ s(u, v))
    (hconf : ∃ x ∈ s(u, v), ∃ y ∈ f, x = y ∨ G.Adj x y) :
    ∃ y ∈ ((G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u), y ∈ f := by
  have hu : ∀ w, G.Adj u w → w ≠ v → w ∈ f → ∃ y ∈ ((G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u), y ∈ f := by
    intro w huw hwv hwf
    refine ⟨w, Finset.mem_union_left _ ?_, hwf⟩
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hwv, huw⟩
  have hv : ∀ w, G.Adj v w → w ≠ u → w ∈ f → ∃ y ∈ ((G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u), y ∈ f := by
    intro w hvw hwu hwf
    refine ⟨w, Finset.mem_union_right _ ?_, hwf⟩
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hwu, hvw⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hconf
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hy
  have hyz : G.Adj y z := hf
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · rcases hxy with rfl | hadj
    · exact hu z hyz (fun h => hne (by rw [h])) (Sym2.mem_mk_right _ _)
    · by_cases hyv : y = v
      · subst hyv
        exact hv z hyz (fun h => hne (by rw [h, Sym2.eq_swap])) (Sym2.mem_mk_right _ _)
      · exact hu y hadj hyv (Sym2.mem_mk_left _ _)
  · rcases hxy with rfl | hadj
    · exact hv z hyz (fun h => hne (by rw [h, Sym2.eq_swap])) (Sym2.mem_mk_right _ _)
    · by_cases hyu : y = u
      · subst hyu
        exact hu z hyz (fun h => hne (by rw [h])) (Sym2.mem_mk_right _ _)
      · exact hv y hadj hyu (Sym2.mem_mk_left _ _)

/-- Count a union of stars by the number of possible centres. -/
lemma star_count (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    (T.biUnion (fun y => G.incidenceFinset y)).card ≤ T.card * G.maxDegree := by
  calc
    _ ≤ ∑ y ∈ T, (G.incidenceFinset y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ T, G.maxDegree := Finset.sum_le_sum fun y _ => by
      rw [G.card_incidenceFinset_eq_degree]
      exact G.degree_le_maxDegree y
    _ = _ := by simp

/-- Minimize the set to be coloured while keeping the conflict relation fixed.
Every edge left has at least m conflicts within T. Minimality of G itself then
forces T to meet every vertex of positive degree. -/
lemma critical (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 0 < m)
    (ih : ∀ H : SimpleGraph V, H < G → ∃ c : H.edgeSet → Fin m, IsStrongEdgeColouring H c)
    (bad : ¬ ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c) :
    ∃ T : Finset (Sym2 V), T.Nonempty ∧ T ⊆ G.edgeFinset ∧
      (∀ v ∈ G.support, ∃ w, s(v,w) ∈ T) ∧
      ∀ v w, s(v,w) ∈ T →
        m ≤ (T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
          (fun y => G.incidenceFinset y))).card := by
  classical
  let ok (T : Finset (Sym2 V)) := ∃ c : Sym2 V → Fin m,
    ∀ e ∈ T, ∀ f ∈ T, e ≠ f → c e = c f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y
  let L := G.edgeFinset.powerset.filter (fun T => ¬ ok T)
  have hL : L.Nonempty := by
    refine ⟨G.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, ?_⟩⟩
    rintro ⟨c, hc⟩
    exact bad ⟨fun e => c e, fun e f hne =>
      hc e (mem_edgeFinset.mpr e.2) f (mem_edgeFinset.mpr f.2)
        (fun h => hne (Subtype.ext h))⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image L Finset.card hL
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hs
  have nonempty : T.Nonempty := by
    by_contra he
    exact hn ⟨fun _ => ⟨0, hm⟩, fun e h => (he ⟨e, h⟩).elim⟩
  refine ⟨T, nonempty, sub, ?_, ?_⟩
  · intro v hv
    by_contra hmiss
    obtain ⟨w, hw⟩ := G.mem_support.mp hv
    have hlt : G.deleteIncidenceSet v < G := by
      refine lt_of_le_not_ge (G.deleteIncidenceSet_le v) (fun h => ?_)
      exact (deleteIncidenceSet_adj.mp (h hw)).2.1 rfl
    obtain ⟨c, hc⟩ := ih _ hlt
    have avoid : ∀ e ∈ T, v ∉ e := by
      intro e he hx
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx
      exact hmiss ⟨z, he⟩
    have mem : ∀ e ∈ T, e ∈ (G.deleteIncidenceSet v).edgeSet := by
      intro e he
      rw [edgeSet_deleteIncidenceSet]
      exact ⟨mem_edgeFinset.mp (sub he), fun h => avoid e he h.2⟩
    apply hn
    refine ⟨fun e => if he : e ∈ (G.deleteIncidenceSet v).edgeSet then c ⟨e, he⟩
      else ⟨0, hm⟩, ?_⟩
    intro e he f hf hne heq x hx y hy
    simp only [dif_pos (mem e he), dif_pos (mem f hf)] at heq
    have r := hc ⟨e, mem e he⟩ ⟨f, mem f hf⟩ (fun h => hne (congrArg Subtype.val h)) heq x hx y hy
    exact ⟨r.1, fun hxy => r.2 (deleteIncidenceSet_adj.mpr
      ⟨hxy, fun h => avoid e he (h ▸ hx), fun h => avoid f hf (h ▸ hy)⟩)⟩
  · intro v w ha
    let a := s(v,w)
    let U := T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
      (fun y => G.incidenceFinset y))
    by_contra! hU
    have hdel : ok (T.erase a) := by
      by_contra hd
      have h := hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a T).trans sub), hd⟩)
      exact (Finset.card_erase_lt_of_mem (show a ∈ T from ha)).not_ge h
    obtain ⟨c, hc⟩ := hdel
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (U.image c).card < (Finset.univ : Finset (Fin m)).card by
        simpa using lt_of_le_of_lt (Finset.card_image_le (s := U) (f := c)) (show U.card < m from hU))
    have safe : ∀ f ∈ T, f ≠ a → k = c f →
        ∀ x ∈ a, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y := by
      intro f hf hfa heq x hx y hy
      apply not_or.mp
      intro hxy
      obtain ⟨z, hz, hzf⟩ := cover G (mem_edgeFinset.mp (sub hf)) hfa ⟨x, hx, y, hy, hxy⟩
      exact hk (Finset.mem_image.mpr ⟨f, Finset.mem_inter.mpr ⟨hf, Finset.mem_biUnion.mpr
        ⟨z, hz, (G.mem_incidenceFinset z f).mpr ⟨mem_edgeFinset.mp (sub hf), hzf⟩⟩⟩, heq.symm⟩)
    apply hn
    refine ⟨Function.update c a k, ?_⟩
    intro e he f hf hne heq x hx y hy
    by_cases h₁ : e = a
    · subst e
      rw [Function.update_self, Function.update_of_ne hne.symm] at heq
      exact safe f hf hne.symm heq x hx y hy
    by_cases h₂ : f = a
    · subst f
      rw [Function.update_self, Function.update_of_ne hne] at heq
      obtain ⟨hxy, hn'⟩ := safe e he hne heq.symm y hy x hx
      exact ⟨hxy.symm, fun h => hn' h.symm⟩
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂] at heq
    exact hc e (Finset.mem_erase.mpr ⟨h₁, he⟩) f (Finset.mem_erase.mpr ⟨h₂, hf⟩) hne heq x hx y hy

/-- In a graph separated by a clique K, delete the edges internal to one side A.
Any conflict lost by deleting a joining edge has both edges touching K, so those
edges must already have different colours. -/
lemma paint_side (G : SimpleGraph V) (A K : Set V) (hk : G.IsClique K)
    (hdis : ∀ x ∈ K, x ∉ A)
    (hclose : ∀ x ∈ A, ∀ y, G.Adj x y → y ∉ A → y ∈ K)
    (ha : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y)
    (hm : 0 < m)
    (ih : ∀ H : SimpleGraph V, H < G → ∃ c : H.edgeSet → Fin m, IsStrongEdgeColouring H c) :
    ∃ c : Sym2 V → Fin m, ∀ e ∈ G.edgeSet, (¬ ∀ z ∈ e, z ∈ A) →
      ∀ f ∈ G.edgeSet, (¬ ∀ z ∈ f, z ∈ A) → e ≠ f → c e = c f →
      ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  let X : Set (Sym2 V) := {e | ∀ z ∈ e, z ∈ A}
  let H := G.deleteEdges X
  have hlt : H < G := by
    obtain ⟨x, hx, y, hy, hxy⟩ := ha
    refine lt_of_le_not_ge (G.deleteEdges_le X) (fun h => ?_)
    apply (deleteEdges_adj.mp (h hxy)).2
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have touch : ∀ e ∈ G.edgeSet, e ∉ X → ∀ x ∈ e, x ∈ A → ∃ z ∈ e, z ∈ K := by
    intro e he heX x hx hxa
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    refine ⟨y, Sym2.mem_mk_right _ _, hclose x hxa y he ?_⟩
    intro hya
    apply heX
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  obtain ⟨c, hc⟩ := ih H hlt
  refine ⟨fun e => if he : e ∈ H.edgeSet then c ⟨e, he⟩ else ⟨0, hm⟩, ?_⟩
  intro e he hA f hf hB hne heq x hx y hy
  have ea : e ∈ H.edgeSet := by rw [show H = G.deleteEdges X from rfl, edgeSet_deleteEdges]; exact ⟨he,hA⟩
  have fa : f ∈ H.edgeSet := by rw [show H = G.deleteEdges X from rfl, edgeSet_deleteEdges]; exact ⟨hf,hB⟩
  simp only [dif_pos ea, dif_pos fa] at heq
  have r := hc ⟨e, ea⟩ ⟨f, fa⟩ (fun h => hne (congrArg Subtype.val h)) heq
  refine ⟨(r x hx y hy).1, fun hxy => ?_⟩
  by_cases h : s(x, y) ∈ X
  · obtain ⟨z, hz, hzk⟩ := touch e he hA x hx (h x (Sym2.mem_mk_left _ _))
    obtain ⟨w, hw, hwk⟩ := touch f hf hB y hy (h y (Sym2.mem_mk_right _ _))
    have r' := r z hz w hw
    exact r'.2 (deleteEdges_adj.mpr ⟨hk hzk hwk r'.1,
      fun h' => hdis z hzk (h' z (Sym2.mem_mk_left _ _))⟩)
  · exact (r x hx y hy).2 (deleteEdges_adj.mpr ⟨hxy, h⟩)

/-- Two colourings of the common edges can be aligned because the common edges
all meet the separating clique. -/
lemma glue (G : SimpleGraph V) (A B : Set V)
    (hd : Disjoint A B) (hab : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hk : G.IsClique (A ∪ B)ᶜ)
    (ha : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y) (hb : ∃ x ∈ B, ∃ y ∈ B, G.Adj x y)
    (hm : 0 < m)
    (ih : ∀ H : SimpleGraph V, H < G → ∃ c : H.edgeSet → Fin m, IsStrongEdgeColouring H c) :
    ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c := by
  classical
  obtain ⟨a, hA⟩ := paint_side G A _ hk (fun _ hx h => hx (.inl h))
    (fun x hx y hxy hy h => h.elim hy (fun hy' => hab x hx y hy' hxy)) ha hm ih
  obtain ⟨b, hB⟩ := paint_side G B _ hk (fun _ hx h => hx (.inr h))
    (fun x hx y hxy hy h => h.elim (fun hy' => hab y hy' x hx hxy.symm) hy) hb hm ih
  let X : Set (Sym2 V) := {e | ∀ z ∈ e, z ∈ A}
  let Y : Set (Sym2 V) := {e | ∀ z ∈ e, z ∈ B}
  let T : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ e ∉ X ∧ e ∉ Y}
  have meet : ∀ e : T, ∃ x ∈ e.val, x ∈ (A ∪ B)ᶜ := by
    rintro ⟨e, he, hx, hy⟩
    change ∃ x ∈ e, x ∈ (A ∪ B)ᶜ
    induction e using Sym2.ind with
    | _ v w =>
      have hvw : G.Adj v w := he
      by_cases hv : v ∈ A ∪ B
      · by_cases hw : w ∈ A ∪ B
        · exfalso
          rcases hv with hva | hvb <;> rcases hw with hwa | hwb
          · apply hx
            intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          · exact hab v hva w hwb hvw
          · exact hab w hwa v hvb hvw.symm
          · apply hy
            intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        · exact ⟨w, Sym2.mem_mk_right _ _, hw⟩
      · exact ⟨v, Sym2.mem_mk_left _ _, hv⟩
  have inj (c : Sym2 V → Fin m)
      (hc : ∀ e f : T, e.val ≠ f.val → c e.val = c f.val →
        ∀ x ∈ e.val, ∀ y ∈ f.val, x ≠ y ∧ ¬ G.Adj x y) :
      Function.Injective (fun e : T => c e.val) := by
    intro e f hef
    apply Subtype.ext
    by_contra hne
    obtain ⟨x, hx, hxk⟩ := meet e
    obtain ⟨y, hy, hyk⟩ := meet f
    have r := hc e f hne hef x hx y hy
    exact r.2 (hk hxk hyk r.1)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair _ _
    (inj b (fun e f => hB e e.2.1 e.2.2.2 f f.2.1 f.2.2.2))
    (inj a (fun e f => hA e e.2.1 e.2.2.1 f f.2.1 f.2.2.1))
  let c : G.edgeSet → Fin m := fun e => if e.val ∈ X then p (b e) else a e
  have ca (e : G.edgeSet) (he : e.val ∉ X) : c e = a e := if_neg he
  have cb (e : G.edgeSet) (he : e.val ∉ Y) : c e = p (b e) := by
    by_cases h : e.val ∈ X
    · exact if_pos h
    · exact (ca e h).trans (hp ⟨e, e.2, h, he⟩).symm
  have apart (e f : Sym2 V) (he : e ∈ X) (hf : f ∈ Y) (x : V) (hx : x ∈ e)
      (y : V) (hy : y ∈ f) : x ≠ y ∧ ¬ G.Adj x y :=
    ⟨fun h => Set.disjoint_left.mp hd (he x hx) (h.symm ▸ hf y hy), hab x (he x hx) y (hf y hy)⟩
  refine ⟨c, ?_⟩
  intro e f hne heq x hx y hy
  have hval : e.val ≠ f.val := fun h => hne (Subtype.ext h)
  by_cases he : e.val ∉ X ∧ f.val ∉ X
  · rw [ca e he.1, ca f he.2] at heq
    exact hA e e.2 he.1 f f.2 he.2 hval heq x hx y hy
  by_cases hf : e.val ∉ Y ∧ f.val ∉ Y
  · rw [cb e hf.1, cb f hf.2] at heq
    exact hB e e.2 hf.1 f f.2 hf.2 hval (p.injective heq) x hx y hy
  rw [← not_or, not_not] at he hf
  rcases he with ex | fx <;> rcases hf with ey | fy
  · exact (Set.disjoint_left.mp hd (ex x hx) (ey x hx)).elim
  · exact apart e f ex fy x hx y hy
  · have r := apart f e fx ey y hy x hx
    exact ⟨r.1.symm, fun h => r.2 h.symm⟩
  · exact (Set.disjoint_left.mp hd (fx y hy) (fy y hy)).elim

/-- If every nonisolated vertex has an incident edge with more than Δ² conflicts,
no such vertex can have a clique as its entire neighbourhood. Thus both sides of
a clique separator contain internal edges, even if only assumed to meet the support. -/
lemma side_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbig : ∀ v ∈ G.support, ∃ w, G.Adj v w ∧
      G.maxDegree < ((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).card)
    (A K : Set V) (hk : G.IsClique K)
    (hclose : ∀ x ∈ A, ∀ y, G.Adj x y → y ∉ A → y ∈ K)
    (ha : (A ∩ G.support).Nonempty) : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y := by
  obtain ⟨v, hva, hv⟩ := ha
  obtain ⟨w, hvw, hw⟩ := hbig v hv
  by_contra hn
  have within : ∀ z, G.Adj v z → z ∈ K :=
    fun z hz => hclose v hva z hz (fun h => hn ⟨v, hva, z, h, hz⟩)
  have incl : (G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v ⊆
      G.neighborFinset w := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨hne, hvz⟩ := Finset.mem_erase.mp h
      exact (G.mem_neighborFinset w z).mpr
        (hk (within w hvw) (within z ((G.mem_neighborFinset v z).mp hvz)) hne.symm)
    · exact (Finset.mem_erase.mp h).2
  exact hw.not_ge ((Finset.card_le_card incl).trans (G.degree_le_maxDegree w))

lemma palette_large (d : ℕ) (hd : 4 ≤ d) :
    d ^ 2 < (if Even d then 5 * d ^ 2 / 4 else (5 * d ^ 2 + 1 - 2 * d) / 4) := by
  have : 4 * (d ^ 2 + 1) + 2 * d ≤ 5 * d ^ 2 + 1 := by nlinarith
  split <;> omega

lemma palette_mono {a b : ℕ} (h : a ≤ b) :
    (if Even a then 5 * a ^ 2 / 4 else (5 * a ^ 2 + 1 - 2 * a) / 4) ≤
    (if Even b then 5 * b ^ 2 / 4 else (5 * b ^ 2 + 1 - 2 * b) / 4) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have : 5 * a ^ 2 + 2 * b ≤ 5 * b ^ 2 := by nlinarith
  split <;> split <;> omega

/-- Induct on the graph with a fixed ambient palette. The smaller graphs can
have maximum degree below four, where the conflict count alone suffices. -/
lemma bounded (h1 : H1) (h2 : H2) (D : ℕ) (hD : 4 ≤ D)
    (hm : m = if Even D then 5 * D ^ 2 / 4 else (5 * D ^ 2 + 1 - 2 * D) / 4)
    (G : SimpleGraph V) : ∀ [DecidableRel G.Adj], G.maxDegree ≤ D →
    ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c := by
  classical
  have large : D ^ 2 < m := hm.symm ▸ palette_large D hD
  have pos : 0 < m := by omega
  have twenty : 20 ≤ m := by
    have h := palette_mono hD
    rw [hm]
    exact le_trans (by decide : 20 ≤ (if Even 4 then 5 * 4 ^ 2 / 4 else
      (5 * 4 ^ 2 + 1 - 2 * 4) / 4)) h
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    intro inst hG
    have sub : ∀ H : SimpleGraph V, H < G →
        ∃ c : H.edgeSet → Fin m, IsStrongEdgeColouring H c := by
      intro H hlt
      exact ih H hlt ((maxDegree_mono hlt.le).trans hG)
    by_contra bad
    obtain ⟨T, hne, ht, hmeet, hcount⟩ := critical G pos sub bad
    have count (v w : V) (he : s(v,w) ∈ T) :
        m ≤ ((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).card *
          G.maxDegree :=
      (hcount v w he).trans ((Finset.card_le_card Finset.inter_subset_right).trans
        (star_count G _))
    have four : 4 ≤ G.maxDegree := by
      by_contra! h
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ v w =>
        have bound (x y : V) : ((G.neighborFinset x).erase y).card ≤ 3 :=
          Finset.card_erase_le.trans ((G.degree_le_maxDegree x).trans (by omega))
        have hcard := (Finset.card_union_le _ _).trans
          (Nat.add_le_add (bound v w) (bound w v))
        have hlow := (count v w he).trans (Nat.mul_le_mul hcard (show G.maxDegree ≤ 3 by omega))
        omega
    have big : ∀ v ∈ G.support, ∃ w, G.Adj v w ∧
        G.maxDegree < ((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).card := by
      intro v hv
      obtain ⟨w, hw⟩ := hmeet v hv
      refine ⟨w, mem_edgeFinset.mp (ht hw), ?_⟩
      by_contra! h
      apply large.not_ge
      rw [sq]
      exact (count v w hw).trans (Nat.mul_le_mul (h.trans hG) hG)
    have atom : ∀ A B : Set V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
        G.IsClique (A ∪ B)ᶜ → (A ∩ G.support).Nonempty → (B ∩ G.support).Nonempty → False := by
      intro A B hd hab hk ha hb
      have ea := side_edge G big A _ hk
        (fun x hx y hxy hy h => h.elim hy (fun hy' => hab x hx y hy' hxy)) ha
      have eb := side_edge G big B _ hk
        (fun x hx y hxy hy h => h.elim (fun hy' => hab y hy' x hx hxy.symm) hy) hb
      exact bad (glue G A B hd hab hk ea eb pos sub)
    have widen (k : ℕ) (hk : k ≤ m)
        (hc : ∃ c : G.edgeSet → Fin k, IsStrongEdgeColouring G c) : False := by
      obtain ⟨c, hc⟩ := hc
      exact bad ⟨fun e => Fin.castLE hk (c e),
        fun e f hne heq => hc e f hne (Fin.castLE_injective hk heq)⟩
    rcases four.eq_or_lt with h | h
    · exact widen 20 twenty (h1 V G h.symm atom
        ⟨T, ht, hmeet, fun v w he => twenty.trans (hcount v w he)⟩)
    · have hle := palette_mono hG
      rw [← hm] at hle
      exact widen _ hle (h2 V G h atom
        ⟨T, ht, hmeet, fun v w he => hle.trans (hcount v w he)⟩)

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R1.H2 := by
  classical
  intro h1 h2 V _ G _ hd
  let d := G.maxDegree
  let k := if Even d then 5 * d ^ 2 / 4 else (5 * d ^ 2 + 1 - 2 * d) / 4
  obtain ⟨c, hc⟩ := bounded (m := k) h1 h2 d hd rfl G le_rfl
  refine ⟨k, c, hc, ?_, ?_⟩
  · intro he
    dsimp [k, d]
    rw [if_pos he]
    omega
  · intro ho
    dsimp [k, d]
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
    have : 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1 := by nlinarith
    omega

end OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2
