import FormalConjectures.ErdosProblems.«60»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-
Erdős Problem 60, the two-copy variant. A unique four-cycle one edge above
the extremal number is equivalent to a pair of maximum C4-free graphs on
the same labeled vertices differing by the exchange of two incident edges.
The existence of such exchanges at arbitrarily large orders remains open.
Source: https://www.erdosproblems.com/60
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R5
open Filter SimpleGraph Finset
open scoped BigOperators

private abbrev C := cycleGraph 4

private theorem edge_image {V : Type*} {G : SimpleGraph V} (c : C.Copy G) (u v : V) :
    c.toSubgraph.Adj u v ↔ ∃ i j, C.Adj i j ∧ c i=u ∧ c j=v := by
  simp [Copy.toSubgraph,Subgraph.map_adj,Relation.Map]

private def cut {V : Type*} (G : SimpleGraph V) (u v : V) := G.deleteEdges {s(u,v)}

private theorem cut_adj {V : Type*} (G : SimpleGraph V) (u v x z : V) :
    (cut G u v).Adj x z ↔ G.Adj x z ∧ s(x,z)≠s(u,v) := by simp [cut]

private theorem cut_free_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    C.Free (cut G u v) ↔ ∀ c : C.Copy G,c.toSubgraph.Adj u v := by
  constructor
  · intro free c
    by_contra missed
    apply free
    refine ⟨⟨⟨c,?_⟩,c.injective⟩⟩
    intro i j ij
    refine (cut_adj ..).mpr ⟨c.toHom.map_adj ij,?_⟩
    intro e
    have a : c.toSubgraph.Adj (c i) (c j) := (edge_image ..).mpr ⟨i,j,ij,rfl,rfl⟩
    have member : s(c i,c j) ∈ c.toSubgraph.edgeSet := a
    rw [e] at member
    exact missed member
  · rintro all ⟨d⟩
    let c : C.Copy G := ⟨⟨d,fun ij => ((cut_adj ..).mp (d.toHom.map_adj ij)).1⟩,d.injective⟩
    obtain ⟨i,j,ij,h1,h2⟩ := (edge_image ..).mp (all c)
    change d i=u at h1
    change d j=v at h2
    have edge := d.toHom.map_adj ij
    change (cut G u v).Adj (d i) (d j) at edge
    rw [h1,h2] at edge
    exact ((cut_adj ..).mp edge).2 rfl

private theorem one_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.copyCount C ≤ 1 ↔ ∀ a b : C.Copy G,a.toSubgraph=b.toSubgraph := by
  classical
  rw [copyCount_eq_card_image_copyToSubgraph,card_le_one]
  constructor
  · intro h a b
    exact h _ (mem_image_of_mem _ (mem_univ a)) _ (mem_image_of_mem _ (mem_univ b))
  · intro h x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact h a b

private theorem actual_count {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {S : G.Subgraph | Nonempty (S.coe ≃g C)}.ncard=G.copyCount C := by
  classical
  rw [Set.ncard_eq_toFinset_card',copyCount]
  congr 1
  ext S
  simp only [Set.mem_toFinset,Set.mem_ofPred_eq,mem_filter_univ]
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ => ⟨e.symm⟩⟩

private theorem cut_count {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (e : G.Adj u v) :
    (cut G u v).edgeSet.ncard+1=G.edgeSet.ncard := by
  classical
  have eq : (cut G u v).edgeFinset=G.edgeFinset.erase s(u,v) := by
    ext p
    induction p using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_edgeFinset,mem_erase,mem_edgeSet,cut_adj]
      tauto
  have h : s(u,v) ∈ G.edgeFinset := by simpa using e
  have A : (cut G u v).edgeSet.ncard=(cut G u v).edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have B : G.edgeSet.ncard=G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [A,B,eq,card_erase_add_one h]

private theorem join_cuts {V : Type*} (G : SimpleGraph V) {u v w : V} (vw : v≠w) :
    cut G u v ⊔ cut G u w=G := by
  have edges : s(u,v)≠s(u,w) := by simp [vw]; exact fun h t => vw (t.trans h)
  ext x z
  change ((cut G u v).Adj x z ∨ (cut G u w).Adj x z) ↔ G.Adj x z
  rw [cut_adj,cut_adj]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    by_cases d : s(x,z)=s(u,v)
    · exact Or.inr ⟨h,fun e => edges (d.symm.trans e)⟩
    · exact Or.inl ⟨h,d⟩

private def side {V : Type*} (u v w y x z : V) : Prop :=
  ((x=u ∨ x=y) ∧ (z=v ∨ z=w)) ∨ ((z=u ∨ z=y) ∧ (x=v ∨ x=w))

private theorem square_model : ∀ (i j k : Fin 4), C.Adj i j → C.Adj i k → j≠k →
    i+2≠i ∧ C.Adj j (i+2) ∧ C.Adj k (i+2) ∧
    (∀ a : Fin 4,a=i ∨ a=j ∨ a=k ∨ a=i+2) ∧
    (∀ a b : Fin 4,C.Adj a b ↔ side i j k (i+2) a b) := by
  unfold side; decide

private theorem copy_verts {V : Type*} {G : SimpleGraph V} (c : C.Copy G) (x : V) :
    x ∈ c.toSubgraph.verts ↔ ∃ a : Fin 4,c a=x := by
  simp [Copy.toSubgraph,Subgraph.map_verts]

private theorem frame {V : Type*} {G : SimpleGraph V} (c : C.Copy G) {u v w : V}
    (uv : c.toSubgraph.Adj u v) (uw : c.toSubgraph.Adj u w) (vw : v≠w) :
    ∃ y : V, y≠u ∧ G.Adj v y ∧ G.Adj w y ∧
      (∀ x, x ∈ c.toSubgraph.verts ↔ x=u ∨ x=v ∨ x=w ∨ x=y) ∧
      (∀ x z,c.toSubgraph.Adj x z ↔ side u v w y x z) := by
  obtain ⟨i,j,ij,iu,jv⟩ := (edge_image ..).mp uv
  obtain ⟨i',k,ik,i'u,kw⟩ := (edge_image ..).mp uw
  have ii := c.injective (i'u.trans iu.symm)
  subst i'
  subst u
  subst v
  subst w
  have jk : j≠k := fun eq => vw (congrArg c eq)
  obtain ⟨diff,jy,ky,verts,edges⟩ := square_model i j k ij ik jk
  refine ⟨c (i+2),fun eq => diff (c.injective eq),c.toHom.map_adj jy,c.toHom.map_adj ky,?_,?_⟩
  · intro x
    rw [copy_verts]
    constructor
    · rintro ⟨a,rfl⟩
      rcases verts a with rfl|rfl|rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  · intro x z
    rw [edge_image]
    constructor
    · rintro ⟨a,b,ab,rfl,rfl⟩
      have same (r s : Fin 4) : c r=c s ↔ r=s := ⟨fun e => c.injective e,congrArg c⟩
      simpa only [side,same] using (edges a b).mp ab
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
      all_goals first
        | exact ⟨_,_,ij,rfl,rfl⟩ | exact ⟨_,_,ij.symm,rfl,rfl⟩
        | exact ⟨_,_,ik,rfl,rfl⟩ | exact ⟨_,_,ik.symm,rfl,rfl⟩
        | exact ⟨_,_,jy,rfl,rfl⟩ | exact ⟨_,_,jy.symm,rfl,rfl⟩
        | exact ⟨_,_,ky,rfl,rfl⟩ | exact ⟨_,_,ky.symm,rfl,rfl⟩

private theorem common_unique {V : Type*} {F : SimpleGraph V} (free : C.Free F)
    {a b c d : V} (ac : a≠c) (ab : F.Adj a b) (cb : F.Adj c b)
    (ad : F.Adj a d) (cd : F.Adj c d) : b=d := by
  by_contra bd
  apply free
  let f : Fin 4 → V := ![a,b,c,d]
  have inj : Function.Injective f := by
    have ab' := ab.ne
    have cb' := cb.ne
    have ad' := ad.ne
    have cd' := cd.ne
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [f] at eq ⊢ <;> simp_all
  refine ⟨⟨⟨f,?_⟩,inj⟩⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | exact absurd e (by decide)
    | simpa [f] using ab | simpa [f] using cb | simpa [f] using ad | simpa [f] using cd
    | simpa [f] using ab.symm | simpa [f] using cb.symm | simpa [f] using ad.symm | simpa [f] using cd.symm

/-- If deleting either of two incident edges destroys every four-cycle,
the graph had at most one four-cycle: their opposite vertex is unique. -/
theorem unique_from_cuts {V : Type*} [Fintype V] (G : SimpleGraph V) {u v w : V}
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : v≠w)
    (left : C.Free (cut G u v)) (right : C.Free (cut G u w)) : G.copyCount C ≤ 1 := by
  apply (one_iff G).mpr
  intro c d
  have ce := (cut_free_iff G u v).mp left
  have we := (cut_free_iff G u w).mp right
  obtain ⟨y,yu,vy,wy,v1,a1⟩ := frame c (ce c) (we c) vw
  obtain ⟨z,zu,vz,wz,v2,a2⟩ := frame d (ce d) (we d) vw
  have retain {x t : V} (xt : G.Adj x t) (xu : x≠u) (tu : t≠u) : (cut G u v).Adj x t := by
    apply (cut_adj ..).mpr
    refine ⟨xt,?_⟩
    simp [xu,tu]
  have yz := common_unique left vw (retain vy uv.ne.symm yu) (retain wy uw.ne.symm yu)
    (retain vz uv.ne.symm zu) (retain wz uw.ne.symm zu)
  subst z
  apply Subgraph.ext
  · exact Set.ext fun x => (v1 x).trans (v2 x).symm
  · funext x t
    exact propext ((a1 x t).trans (a2 x t).symm)

private def extreme {n : ℕ} (F : SimpleGraph (Fin n)) :=
  C.Free F ∧ F.edgeSet.ncard=extremalNumber n C

private theorem free_upper {n : ℕ} {F : SimpleGraph (Fin n)} (free : C.Free F) :
    F.edgeSet.ncard≤extremalNumber n C := by
  classical
  have h := card_edgeFinset_le_extremalNumber free
  rw [Fintype.card_fin] at h
  exact (Set.ncard_eq_toFinset_card' F.edgeSet).le.trans h

/-- Every edge in the unique cycle of a graph above the extremal number
can be deleted to obtain a maximum C4-free graph on the same vertices. -/
theorem single_deletion {n : ℕ} (G : SimpleGraph (Fin n)) (aboveExtremum : extremalNumber n C<G.edgeSet.ncard)
    (few : G.copyCount C≤1) (c : C.Copy G) {u v : Fin n} (edge : c.toSubgraph.Adj u v) :
    extreme (cut G u v) := by
  have free := (cut_free_iff G u v).mpr (fun d => by rw [(one_iff G).mp few d c]; exact edge)
  have upper := free_upper free
  have count := cut_count G (c.toSubgraph.adj_sub edge)
  exact ⟨free,by omega⟩


private noncomputable def exchangesIn {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n × Fin n) := by
  classical
  exact univ.filter fun t => t.2.1≠t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧
    extreme (cut G t.1 t.2.1) ∧ extreme (cut G t.1 t.2.2)

private def wedges : Finset (Fin 4 × Fin 4 × Fin 4) :=
  univ.filter fun t => t.2.1≠t.2.2 ∧ C.Adj t.1 t.2.1 ∧ C.Adj t.1 t.2.2

/-- A labelled one-cycle counterexample gives exactly eight ordered incident
edge exchanges: four choices of center and two choices of edge order. No
graph above the extremal threshold with more copies gives an exchange. -/
theorem exchange_multiplicity {n : ℕ} (G : SimpleGraph (Fin n)) (aboveExtremum : extremalNumber n C<G.edgeSet.ncard) :
    (exchangesIn G).card=if G.copyCount C=1 then 8 else 0 := by
  classical
  by_cases single : G.copyCount C=1
  · rw [if_pos single]
    obtain ⟨c⟩ := copyCount_pos.mp (show 0<G.copyCount C by omega)
    let f := fun t : Fin 4 × Fin 4 × Fin 4 => (c t.1,c t.2.1,c t.2.2)
    have inj : Function.Injective f := by
      rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ eq
      have l : i=i' := c.injective (congrArg Prod.fst eq)
      have m : j=j' := c.injective (congrArg (fun z : Fin n × Fin n × Fin n => z.2.1) eq)
      have r : k=k' := c.injective (congrArg (fun z : Fin n × Fin n × Fin n => z.2.2) eq)
      simp [l,m,r]
    have pick : wedges.image f=exchangesIn G := by
      ext z
      obtain ⟨u,v,w⟩ := z
      constructor
      · intro hit
        obtain ⟨⟨i,j,k⟩,good,eq⟩ := mem_image.mp hit
        change (c i,c j,c k)=(u,v,w) at eq
        obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
        obtain ⟨jk,ij,ik⟩ := (mem_filter.mp good).2
        have a : c.toSubgraph.Adj (c i) (c j) := (edge_image ..).mpr ⟨i,j,ij,rfl,rfl⟩
        have b : c.toSubgraph.Adj (c i) (c k) := (edge_image ..).mpr ⟨i,k,ik,rfl,rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,fun e => jk (c.injective e),c.toHom.map_adj ij,c.toHom.map_adj ik,
          single_deletion G aboveExtremum (by omega) c a,single_deletion G aboveExtremum (by omega) c b⟩
      · intro hit
        obtain ⟨vw,_,_,eu,ew⟩ := (mem_filter.mp hit).2
        obtain ⟨i,j,ij,iu,jv⟩ := (edge_image ..).mp ((cut_free_iff G u v).mp eu.1 c)
        obtain ⟨i',k,ik,i'u,kw⟩ := (edge_image ..).mp ((cut_free_iff G u w).mp ew.1 c)
        have same : i'=i := c.injective (i'u.trans iu.symm)
        subst i'
        have jk : j≠k := fun h => vw (jv.symm.trans ((congrArg c h).trans kw))
        exact mem_image.mpr ⟨⟨i,j,k⟩,mem_filter.mpr ⟨mem_univ _,jk,ij,ik⟩,by simp [f,iu,jv,kw]⟩
    rw [←pick,card_image_of_injective _ inj]
    decide
  · rw [if_neg single,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,v,w⟩ hit
    obtain ⟨vw,uv,uw,ef,ek⟩ := (mem_filter.mp hit).2
    have atMost := unique_from_cuts G uv uw vw ef.1 ek.1
    have notFree : ¬C.Free G := fun h => (not_lt_of_ge (free_upper h)) aboveExtremum
    have positive : 0<G.copyCount C := Nat.pos_of_ne_zero (fun h => notFree (copyCount_eq_zero.mp h))
    omega

private def exchange (n : ℕ) : Prop := ∃ (F K : SimpleGraph (Fin n)) (u v w : Fin n),
    extreme F ∧ extreme K ∧ v≠w ∧ K.Adj u v ∧ F.Adj u w ∧
    F=cut (F ⊔ K) u v ∧ K=cut (F ⊔ K) u w

/-- A counterexample contains adjacent edges whose separate deletions
give two extremal graphs. -/
def H1 : Prop := ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), extremalNumber n C<G.edgeSet.ncard →
  G.copyCount C≤1 → ∃ u v w : Fin n, v≠w ∧ G.Adj u v ∧ G.Adj u w ∧ extreme (cut G u v) ∧ extreme (cut G u w)

theorem H1_holds : H1 := by
  intro n G aboveExtremum few
  have pos : 0<G.copyCount C := by
    by_contra! h
    have free := copyCount_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact (not_lt_of_ge (free_upper free)) aboveExtremum
  obtain ⟨c⟩ := copyCount_pos.mp pos
  have e1 : C.Adj 0 1 := by decide
  have e2 : C.Adj 0 3 := by decide
  have first : c.toSubgraph.Adj (c 0) (c 1) := (edge_image ..).mpr ⟨0,1,e1,rfl,rfl⟩
  have last : c.toSubgraph.Adj (c 0) (c 3) := (edge_image ..).mpr ⟨0,3,e2,rfl,rfl⟩
  exact ⟨c 0,c 1,c 3,fun e => (by decide : (1:Fin 4)≠3) (c.injective e),
    c.toHom.map_adj e1,c.toHom.map_adj e2,single_deletion G aboveExtremum few c first,single_deletion G aboveExtremum few c last⟩

/-- Eventually two maximum labeled C4-free graphs never differ by
exchanging just one edge for another incident to the same vertex. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ¬exchange n

theorem main : H1 → H2 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro structureLaw absent
  filter_upwards [absent] with n no
  intro G inst aboveExtremum
  classical
  rw [actual_count]
  by_contra! low
  have overSet : extremalNumber n C<G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card' G.edgeSet]; exact aboveExtremum
  obtain ⟨u,v,w,vw,uv,uw,ef,ek⟩ := structureLaw n G overSet (by omega)
  let F := cut G u v
  let K := cut G u w
  have join : F ⊔ K=G := join_cuts G vw
  apply no
  refine ⟨F,K,u,v,w,ef,ek,vw,?_,?_,?_,?_⟩
  · exact (cut_adj ..).mpr ⟨uv,by simp [vw]; exact fun h t => vw (t.trans h)⟩
  · exact (cut_adj ..).mpr ⟨uw,by simp [vw.symm]; exact fun h t => vw.symm (t.trans h)⟩
  · rw [join]
  · rw [join]

theorem equivalent : H2 ↔ type_of% @Erdos60.erdos_60.variants.two_copies := by
  refine ⟨main H1_holds,?_⟩
  intro full
  filter_upwards [full] with n large
  rintro ⟨F,K,u,v,w,ef,ek,vw,kv,fw,cutF,cutK⟩
  classical
  let G := F ⊔ K
  have uv : G.Adj u v := Or.inr kv
  have uw : G.Adj u w := Or.inl fw
  have lf : C.Free (cut G u v) := cutF ▸ ef.1
  have rt : C.Free (cut G u w) := cutK ▸ ek.1
  have upper := unique_from_cuts G uv uw vw lf rt
  have size := cut_count G uv
  change (cut G u v).edgeSet.ncard+1=G.edgeSet.ncard at size
  rw [←cutF,ef.2] at size
  have applyBound (J : SimpleGraph (Fin n)) (aboveExtremum : extremalNumber n C<J.edgeSet.ncard) : 2≤J.copyCount C := by
    let inst : DecidableRel J.Adj := Classical.decRel _
    have b : J.edgeSet.ncard=J.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    have two := @large J inst (by rw [←b]; exact aboveExtremum)
    rwa [actual_count] at two
  have two := applyBound G (by omega)
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R5
