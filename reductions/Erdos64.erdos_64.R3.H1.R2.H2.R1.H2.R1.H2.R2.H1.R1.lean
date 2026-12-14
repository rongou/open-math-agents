import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2

-- Reduction Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.R2.H1.R1 of step Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.R2.H1
-- Credit: @mrnavrc

/-! The factor case has a quantitative first-return theorem allowing two
degree defects. For the remaining case, extend the prescribed healthy
hexagon to a maximal disjoint packing. Its uncovered part has at most
58 vertices and girth at least ten. The bipartite Moore bound proves
that every nonempty induced subgraph of that part has a vertex of
degree at most two.

The sphere identities used below are from the merged ancestor reduction,
namespace SmallCycles. The factor theorem is formalized separately in
the source published on the root board, note 703519. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1

open SimpleGraph Function Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles

/-- A depth-four expansion contains at least 31 vertices of the root color. -/
private theorem color_lower_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) (deg : ∀ v, 3≤G.degree v)
    (short : ∀ w (p : G.Walk w w), p.IsCycle → 8<p.length) (x : V) :
    31 ≤ (univ.filter (fun z => c z=c x)).card := by
  classical
  let S (i : ℕ) := univ.filter (fun z => G.dist x z=i)
  have grow (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : 2*(S i).card≤(S (i+1)).card := by
    have layers := sphereRecurrence G conn c x i lo (fun w p hp => by have := short w p hp; omega)
    have term := Finset.sum_le_sum (s:=S i) (f:=fun _ => 3) (fun z _ => deg z)
    simp only [sum_const,smul_eq_mul] at term
    change (S (i+1)).card + (S i).card = ∑ z ∈ S i, G.degree z at layers
    omega
  have one : S 1=G.neighborFinset x := by ext z; simp [S]
  have start : 3≤(S 1).card := by rw [one,card_neighborFinset_eq_degree]; exact deg x
  have two := grow 1 (by decide) (by decide)
  have three := grow 2 (by decide) (by decide)
  have four := grow 3 (by decide) (by decide)
  change 2*(S 1).card ≤ (S 2).card at two
  change 2*(S 2).card ≤ (S 3).card at three
  change 2*(S 3).card ≤ (S 4).card at four
  have zero : 1≤(S 0).card := card_pos.mpr ⟨x,by simp [S]⟩
  have dis {i j : ℕ} (h : i≠j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro v vi vj
    exact h ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)
  have cover : S 0 ∪ S 2 ∪ S 4 ⊆ univ.filter (fun z => c z=c x) := by
    intro z hz
    have ev : Even (G.dist x z) := by
      simp only [S,mem_union,mem_filter,mem_univ,true_and] at hz
      rcases hz with (h|h)|h <;> rw [h] <;> decide
    exact mem_filter.mpr ⟨mem_univ _,((evenDistIff c (conn x z)).mp ev).symm⟩
  have bound := card_le_card cover
  have last : Disjoint (S 0 ∪ S 2) (S 4) := Finset.disjoint_union_left.mpr ⟨dis (by decide),dis (by decide)⟩
  rw [card_union_of_disjoint last,card_union_of_disjoint (dis (by decide : 0≠2))] at bound
  omega

/-- Minimum degree three in a nonempty bipartite graph of girth at least
ten needs at least 62 vertices, also for disconnected or irregular graphs. -/
private theorem moore_bound {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring Bool) (deg : ∀ v, 3≤G.degree v)
    (short : ∀ w (p : G.Walk w w), p.IsCycle → 8<p.length) : 62≤Fintype.card V := by
  classical
  let x := Classical.arbitrary V
  let comp := G.connectedComponentMk x
  let includeV : (G.induce comp.supp) ↪g G := Embedding.induce comp.supp
  let D : (G.induce comp.supp).Coloring Bool := c.comp includeV.toHom
  have hd (v : comp.supp) : 3 ≤ (G.induce comp.supp).degree v := by
    have eq : (G.induce comp.supp).degree v=G.degree v.val :=
      degree_induce_of_neighborSet_subset fun _ h => comp.mem_supp_of_adj_mem_supp v.property h
    change 3 ≤ (G.induce comp.supp).degree v
    rw [eq]; exact deg v.val
  have hs (w : comp.supp) (p : (G.induce comp.supp).Walk w w) (hp : p.IsCycle) : 8<p.length := by
    have h := short _ (p.map includeV.toHom) (hp.map includeV.injective)
    simpa using h
  let a : comp.supp := ⟨x,ConnectedComponent.connectedComponentMk_mem⟩
  have pos : 0 < ((G.induce comp.supp).neighborFinset a).card := by rw [card_neighborFinset_eq_degree]; have := hd a; omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp pos
  have diff := D.valid (((G.induce comp.supp).mem_neighborFinset ..).mp hb)
  have lower := color_lower_bound (G.induce comp.supp) comp.connected_toSimpleGraph D hd hs
  have dis : Disjoint (univ.filter (fun v => D v=D a)) (univ.filter (fun v => D v=D b)) := by
    apply Finset.disjoint_left.mpr
    intro v ha h
    exact diff ((mem_filter.mp ha).2.symm.trans (mem_filter.mp h).2)
  have sum := card_le_univ ((univ.filter (fun v => D v=D a)) ∪ (univ.filter (fun v => D v=D b)))
  rw [card_union_of_disjoint dis] at sum
  have cap : Fintype.card comp.supp ≤ Fintype.card V := Fintype.card_le_of_injective _ Subtype.val_injective
  have A := lower a; have B := lower b
  omega

/-- Put a disjoint hexagon before an existing ordered family of hexagons. -/
private theorem enlarge_packing {V : Type} {q : ℕ} (R : Fin q × Fin 6 ↪ V) (f : Fin 6 ↪ V)
    (apart : ∀ i, f i ∉ Set.range R) :
    ∃ F : Fin (q+1) × Fin 6 ↪ V,
      (∀ i, F (0,i)=f i) ∧ ∀ j i, F (j.succ,i)=R (j,i) := by
  let g (v : Fin (q+1) × Fin 6) : V := Fin.cases (f v.2) (fun r => R (r,v.2)) v.1
  have inj : Injective g := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact Prod.ext rfl (f.injective e)
      | succ b => exact (apart i ⟨(b,j),e.symm⟩).elim
    | succ a =>
      cases b using Fin.cases with
      | zero => exact (apart j ⟨(a,i),e⟩).elim
      | succ b =>
        have eq : (a,i)=(b,j) := R.injective e
        exact congrArg (fun z : Fin q × Fin 6 => (z.1.succ,z.2)) eq
  exact ⟨⟨g,inj⟩,fun _ => rfl,fun _ _ => rfl⟩

/-- A packing containing the designated hexagon can be made maximal; the
uncovered part then contains no additional hexagon. -/
private theorem maximal_packing {V : Type} [Fintype V] (G : SimpleGraph V)
    (f : cycleGraph 6 ↪g G) :
    ∃ q : ℕ, ∃ R : Fin q × Fin 6 ↪ V,
      (∀ j (i : Fin 6), G.Adj (R (j,i)) (R (j,i+1))) ∧
      (∃ j, ∀ i, R (j,i)=f i) ∧
      ¬∃ g : Fin 6 ↪ V, (∀ i, G.Adj (g i) (g (i+1))) ∧ ∀ i, g i ∉ Set.range R := by
  classical
  let Pack (q : ℕ) := ∃ R : Fin q × Fin 6 ↪ V,
    (∀ j (i : Fin 6), G.Adj (R (j,i)) (R (j,i+1))) ∧ (∃ j, ∀ i, R (j,i)=f i)
  have cap {q : ℕ} (P : Pack q) : q ≤ Fintype.card V := by
    obtain ⟨R,_⟩ := P
    have order := Fintype.card_le_of_embedding R
    simp only [Fintype.card_prod,Fintype.card_fin] at order
    omega
  have start : Pack 1 := by
    let R : Fin 1 × Fin 6 ↪ V := ⟨fun x => f x.2,fun _ _ h => Prod.ext (Subsingleton.elim ..) (f.injective h)⟩
    exact ⟨R,fun _ i => f.toHom.map_rel' (cycleGraph_adj.mpr (.inr (by simp))),0,fun _ => rfl⟩
  let q := Nat.findGreatest Pack (Fintype.card V)
  obtain ⟨R,ring,root,keep⟩ := (Nat.findGreatest_spec (cap start) start : Pack q)
  refine ⟨q,R,ring,⟨root,keep⟩,?_⟩
  rintro ⟨g,edges,apart⟩
  obtain ⟨F,zero,succ⟩ := enlarge_packing R g apart
  have bigger : Pack (q+1) := by
    refine ⟨F,?_,root.succ,fun i => (succ root i).trans (keep i)⟩
    intro j i
    cases j using Fin.cases with
    | zero => simpa only [zero] using edges i
    | succ r => simpa only [succ] using ring r i
  exact Nat.findGreatest_is_greatest (show q<q+1 by omega) (cap bigger) bigger

/-- Every nonempty induced subgraph of the uncovered part has a vertex
of degree at most two. This is the degeneracy property used in H2. -/
private theorem residual_degeneracy {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) {q : ℕ}
    (R : Fin q × Fin 6 ↪ V) (root : Fin q)
    (maximal : ¬∃ g : Fin 6 ↪ V, (∀ i, G.Adj (g i) (g (i+1))) ∧ ∀ i, g i ∉ Set.range R)
    (U : Finset V) (occupied : U.Nonempty) (apart : ∀ x ∈ U, x ∉ Set.range R) :
    ∃ x : U, (G.induce (U : Set V)).degree x ≤ 2 := by
  classical
  let H := G.induce (U : Set V)
  let inc : H ↪g G := Embedding.induce _
  let D : H.Coloring Bool := c.comp inc.toHom
  let frame : Fin 6 ↪ V := ⟨fun i => R (root,i),fun _ _ h => congrArg Prod.snd (R.injective h)⟩
  have dis : Disjoint U (univ.map frame) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i,_,eq⟩ := mem_map.mp h
    exact apart x hx ⟨(root,i),eq⟩
  have size := card_le_univ (U ∪ univ.map frame)
  rw [card_union_of_disjoint dis,card_map,card_univ,Fintype.card_fin] at size
  have short (w : U) (p : H.Walk w w) (hp : p.IsCycle) : 8 < p.length := by
    by_contra! le
    have ev := (D.even_length_iff_congr p).mpr Iff.rfl
    obtain ⟨k,hk⟩ := ev
    have lo := hp.three_le_length
    have poss : p.length=4 ∨ p.length=6 ∨ p.length=8 := by omega
    have copy (n : ℕ) (hn : p.length=n) : cycleGraph n ⊑ H :=
      (cycleGraph_isContained_iff (by omega : 2<n)).mpr ⟨w,p,hp,hn⟩
    rcases poss with h|h|h
    · exact no4 ((copy 4 h).trans ⟨inc.toCopy⟩)
    · obtain ⟨g⟩ := copy 6 h
      let F := g.toEmbedding.trans inc.toEmbedding
      exact maximal ⟨F,fun i => inc.toHom.map_rel' (g.toHom.map_rel' (cycleGraph_adj.mpr (.inr (by simp)))),
        fun i => apart (F i) (g i).property⟩
    · exact no8 ((copy 8 h).trans ⟨inc.toCopy⟩)
  by_contra! dense
  have : Nonempty U := by obtain ⟨x,hx⟩ := occupied; exact ⟨⟨x,hx⟩⟩
  have bound := moore_bound H D dense short
  have count : Fintype.card (U : Set V)=U.card := by simp
  rw [count] at bound
  omega

/-- A quantitative factor theorem independent of the size bound, the marked
hexagon, the two terminal colors, and all of the retraction hypotheses. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (_c : G.Coloring Bool)
    (s t : V) (q : ℕ) (e : (Fin q × Fin 6) ≃ V),
    0 < q → (∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) →
    (∀ r (i : Fin 6), G.Adj (e (r,i)) (e (r,i+1))) →
    ∃ k : ℕ, 2 ≤ k ∧ 2^k ≤ 5*q ∧ cycleGraph (2^k) ⊑ G

/-- The unresolved case has a marked maximal hexagon packing with a nonempty
2-degenerate remainder. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    Fintype.card V ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) → (J.induce {v | v ≠ s}).Connected →
    c s = c t → (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) →
    (∀ y, y ∉ Set.range f → ∀ i j, J.Adj y (f i) → J.Adj y (f j) → i = j) →
    (∃ r : J →g cycleGraph 6, (∀ i : Fin 6, r (f i) = i) ∧
      (∀ x, r x = 3 ↔ x = f 3) ∧ (∀ x, r x = 4 ↔ x = f 4)) →
    (let U : Set V := {x | ∃ i, ∃ p : J.Walk x (f i), p.length ≤ 3}
     ∃ r : J.induce U →g cycleGraph 6, (∀ i : Fin 6, r ⟨f i, ⟨i,Walk.nil,by simp⟩⟩ = i) ∧
       ∀ (x : U) (i : Fin 6) (p : J.Walk x.val (f i)),
         (∀ k (q : J.Walk x.val (f k)), p.length ≤ q.length) →
         r x = if Even p.length then i else if i.val % 2 = 0 then i+1 else i-1) →
    (∀ (x : V) (d : ℕ), d ≤ 3 → (∀ k (p : J.Walk x (f k)), d ≤ p.length) →
      ∀ (i j : Fin 6) (p : J.Walk x (f i)) (q : J.Walk x (f j)), p.length = d → q.length = d → i = j) →
    (∀ (i j : Fin 6) (p : J.Walk (f i) (f j)), p.IsPath →
      (∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) → p.length + (j-i).val ≠ 32) →
    ((univ.filter (fun v => c v = c s)).card < 32 ∨ (univ.filter (fun v => c v ≠ c s)).card < 32) →
    ∀ (q : ℕ) (R : Fin q × Fin 6 ↪ V),
      (∀ j (i : Fin 6), J.Adj (R (j,i)) (R (j,i+1))) →
      (∃ j, ∀ i, R (j,i)=f i) → (∃ x, x ∉ Set.range R) →
      (¬∃ g : Fin 6 ↪ V, (∀ i, J.Adj (g i) (g (i+1))) ∧ ∀ i, g i ∉ Set.range R) →
      (∀ U : Finset V, U.Nonempty → (∀ x ∈ U, x ∉ Set.range R) →
        ∃ x : U, (J.induce (U : Set V)).degree x ≤ 2) →
      cycleGraph 32 ⊑ J

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro factor residual V fin J dec s t c f small st ds dt floor conn same no4 no8 no16
    healthy attach retract localMap proj ear thin
  obtain ⟨q,R,rings,⟨root,keep⟩,maximal⟩ := maximal_packing J f
  by_cases full : Surjective R
  · let e : (Fin q × Fin 6) ≃ V := Equiv.ofBijective R ⟨R.injective,full⟩
    obtain ⟨k,hk,bound,cyc⟩ := factor V J c s t q e (by have := root.isLt; omega) floor rings
    have size := Fintype.card_congr e
    simp only [Fintype.card_prod,Fintype.card_fin] at size
    have exp : k<6 := by
      by_contra! high
      have large : (2 : ℕ)^6 ≤ 2^k := Nat.pow_le_pow_right (by decide) high
      omega
    have poss : k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases poss with rfl|rfl|rfl|rfl
    · exact (no4 cyc).elim
    · exact (no8 cyc).elim
    · exact (no16 cyc).elim
    · exact cyc
  · have missed : ∃ x, x ∉ Set.range R := by simpa [Surjective,Set.mem_range] using full
    exact residual V J s t c f small st ds dt floor conn same no4 no8 no16 healthy attach retract
      localMap proj ear thin q R rings ⟨root,keep⟩ missed maximal
      (residual_degeneracy J c small no4 no8 R root maximal)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1
