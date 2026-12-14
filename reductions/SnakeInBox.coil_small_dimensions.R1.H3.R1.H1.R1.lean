import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1

/-!
# A five-direction prefix for long induced cycles in the seven-cube

The parent, by @steveDOTdigital, projects the two parity classes onto six-bit labels.
Its degree and cut conditions give a single induced cycle. Among the first
six transitions some four consecutive directions are distinct: otherwise
the directions repeat with period three, forcing the seventh vertex to
equal the first. Coordinate permutations, parity-sheet maps, translation
and rotation put that four-direction block at the start.

H1 is a finite question about 45 vertices of a path with that fixed start.
It asks for a window of five distinct directions. H2 concerns only cycles
that begin with five specified different directions. In the quotient their
labels are 0, 0, 1, 3, 7, 15; the first two belong to different sheets.

Kochut (1996) and Hood, Recoskie, Sawada and Wong (2015) use coordinate
symmetry in exhaustive searches. The latter's Q7 run is reported in Table 4,
doi:10.1007/s10878-013-9630-z. The prefix implications below are proved in Lean.
-/

-- Credit: @holoiii
namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1
open Finset

theorem no_closed {V W : Type*} [DecidableEq V] (E : Finset V) (O : Finset W)
    (R : V → W → Prop) [∀ v, DecidablePred (R v)] [∀ w, DecidablePred (fun v => R v w)]
    (deg : ∀ w ∈ O, (E.filter (fun v => R v w)).card = 2)
    (cut : ∀ A ⊆ E, A.Nonempty → (E \ A).Nonempty →
      2 ≤ (O.filter (fun w => (A.filter (fun v => R v w)).card = 1)).card)
    (A : Finset V) (sub : A ⊆ E) (hne : A.Nonempty) (small : A.card < E.card)
    (closed : ∀ a ∈ A, ∀ w ∈ O, R a w → ∀ v ∈ E, R v w → v ∈ A) : False := by
  have hc := cut A sub hne (sdiff_nonempty_of_card_lt_card small)
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (O.filter (fun w => (A.filter (fun v => R v w)).card=1)).card)
  obtain ⟨memO,one⟩ := mem_filter.mp hw
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (A.filter (fun v => R v w)).card)
  obtain ⟨memA,ra⟩ := mem_filter.mp ha
  have eq : A.filter (fun v => R v w) = E.filter (fun v => R v w) := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨closed a memA w memO ra v h.1 h.2,h.2⟩⟩
  rw [eq,deg w memO] at one
  omega

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

open SimpleGraph

/-- A finite connected two-regular simple graph admits a cyclic ordering
in which consecutive vertices are its only adjacent pairs. -/
theorem cycle_order {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (deg : ∀ v, G.degree v = 2) :
    ∃ k : ℕ, k = Fintype.card V ∧ ∃ e : Fin k ≃ V, ∀ i j : Fin k,
      G.Adj (e i) (e j) ↔ Nat.dist i.val j.val = 1 ∨ Nat.dist i.val j.val = k - 1 := by
  classical
  have hn (v : V) : (G.neighborSet v).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree, deg]
  have cyc : G.IsCycles := fun {v} _ => hn v
  let v := Classical.choice conn.nonempty
  obtain ⟨p, hp, hsv⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (v := v) (by rfl)
    (Set.nonempty_of_ncard_ne_zero (by rw [hn]; decide))
  have included (w : V) : w ∈ p.toSubgraph.verts := by
    rw [hsv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact conn w v
  have three := hp.three_le_length
  have eqIndex {a b : ℕ} (ha : a < p.length) (hb : b < p.length)
      (h : p.getVert a = p.getVert b) : a = b :=
    hp.getVert_injOn' (show a ≤ p.length - 1 by omega)
      (show b ≤ p.length - 1 by omega) h
  let f (i : Fin p.length) := p.getVert i
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Fin.ext (eqIndex a.isLt b.isLt h)
    · intro w
      obtain ⟨i,hi,hi'⟩ := Walk.mem_support_iff_exists_getVert.mp
        (p.mem_verts_toSubgraph.mp (included w))
      rcases lt_or_eq_of_le hi' with lt | rfl
      · exact ⟨⟨i, lt⟩, hi⟩
      · exact ⟨⟨0, by omega⟩, (by simpa [f] using hi)⟩
  let e := Equiv.ofBijective f bij
  refine ⟨p.length, by simpa using Fintype.card_congr e, e, ?_⟩
  intro i j
  change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
  rw [← hp.adj_toSubgraph_iff_of_isCycles cyc (included _) _, p.toSubgraph_adj_iff]
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  have eqIndex' {a b : ℕ} (ha : a ≤ p.length) (hb : b < p.length)
      (h : p.getVert a = p.getVert b) : a = b ∨ (a = p.length ∧ b = 0) := by
    rcases lt_or_eq_of_le ha with lt | rfl
    · exact Or.inl (eqIndex lt hb h)
    · refine Or.inr ⟨rfl, eqIndex hb (by omega : 0 < p.length) ?_⟩
      simpa using h.symm
  have hi := i.isLt
  have hj := j.isLt
  unfold Nat.dist
  constructor
  · rintro ⟨t,h,ht⟩
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have a := eqIndex ht hi h1
      have b := eqIndex' (by omega : t+1 ≤ p.length) hj h2
      omega
    · have a := eqIndex' (by omega : t+1 ≤ p.length) hi h2
      have b := eqIndex ht hj h1
      omega
  · rintro (h | h)
    · by_cases hij : i.val < j.val
      · have s : i.val+1 = j.val := by omega
        exact ⟨i.val, Or.inl ⟨rfl, congrArg p.getVert s⟩, hi⟩
      · have s : j.val+1 = i.val := by omega
        exact ⟨j.val, Or.inr ⟨rfl, congrArg p.getVert s⟩, hj⟩
    · have g : p.getVert ((p.length-1)+1) = p.getVert 0 := by
        rw [show p.length-1+1=p.length by omega]
        simp
      rcases (show (i.val = 0 ∧ j.val = p.length-1) ∨
          (j.val = 0 ∧ i.val = p.length-1) by omega) with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨p.length-1, Or.inr ⟨congrArg p.getVert b.symm, a ▸ g⟩, by omega⟩
      · exact ⟨p.length-1, Or.inl ⟨congrArg p.getVert b.symm, a ▸ g⟩, by omega⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

theorem incidence_graph {V W : Type*} [DecidableEq V] [DecidableEq W] (E : Finset V)
    (O : Finset W) (R : V → W → Prop) [∀ v, DecidablePred (R v)]
    [∀ w, DecidablePred (fun v => R v w)] (a : V) (ha : a ∈ E)
    (degE : ∀ v ∈ E, (O.filter (R v)).card=2)
    (degO : ∀ w ∈ O, (E.filter (fun v => R v w)).card=2)
    (cut : ∀ A ⊆ E, A.Nonempty → (E \ A).Nonempty →
      2 ≤ (O.filter (fun w => (A.filter (fun v => R v w)).card=1)).card) :
    ∃ G : SimpleGraph (E ⊕ O), G.Connected ∧ (∀ v, G.degree v = 2) ∧
      (∀ v v' : E, ¬G.Adj (.inl v) (.inl v')) ∧ (∀ w w' : O, ¬G.Adj (.inr w) (.inr w')) ∧
      (∀ (v : E) (w : O), G.Adj (.inl v) (.inr w) ↔ R v.val w.val) := by
  let G : SimpleGraph (E ⊕ O) :=
    { Adj := fun u v => match u,v with
          | .inl l,.inr r => R l.val r.val
          | .inr r,.inl l => R l.val r.val
          | _,_ => False
      symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
      loopless := ⟨by intro u; cases u <;> exact id⟩ }
  have hleft (v : E) : G.degree (.inl v) = 2 := by
    rw [← degE v v.property, ← card_neighborFinset_eq_degree]
    symm
    apply card_bij (fun (w : W) (h : w ∈ O.filter (R v.val)) =>
      (Sum.inr (⟨w,(mem_filter.mp h).1⟩ : O) : E ⊕ O))
    · intro w h; exact (G.mem_neighborFinset _ _).2 (mem_filter.mp h).2
    · intro _ _ _ _ h; exact congrArg Subtype.val (Sum.inr.inj h)
    · intro w h
      cases w with
      | inl b => exact False.elim ((G.mem_neighborFinset _ _).mp h)
      | inr b => exact ⟨b.val, mem_filter.mpr ⟨b.property, (G.mem_neighborFinset _ _).mp h⟩, rfl⟩
  have hright (w : O) : G.degree (.inr w) = 2 := by
    rw [← degO w w.property, ← card_neighborFinset_eq_degree]
    symm
    apply card_bij (fun (v : V) (h : v ∈ E.filter (fun x => R x w.val)) =>
      (Sum.inl (⟨v,(mem_filter.mp h).1⟩ : E) : E ⊕ O))
    · intro v h; exact (G.mem_neighborFinset _ _).2 (mem_filter.mp h).2
    · intro _ _ _ _ h; exact congrArg Subtype.val (Sum.inl.inj h)
    · intro v h
      cases v with
      | inl b => exact ⟨b.val, mem_filter.mpr ⟨b.property, (G.mem_neighborFinset _ _).mp h⟩, rfl⟩
      | inr b => exact False.elim ((G.mem_neighborFinset _ _).mp h)
  let s : E ⊕ O := .inl ⟨a,ha⟩
  have allL (v : E) : G.Reachable s (.inl v) := by
    by_contra hn
    let A := E.filter fun z => ∃ hz : z ∈ E, G.Reachable s (.inl ⟨z,hz⟩)
    have haA : a ∈ A := mem_filter.mpr ⟨ha, ha, .refl s⟩
    have nvA : v.val ∉ A := fun h => hn (mem_filter.mp h).2.choose_spec
    apply no_closed E O R degO cut A (filter_subset _ _) ⟨a,haA⟩
    · exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => nvA (h.symm.subset v.property)⟩)
    · intro x hx w hw hxw z hz hzw
      obtain ⟨hE,⟨_,h⟩⟩ := mem_filter.mp hx
      have step1 : G.Adj (.inl ⟨x,hE⟩) (.inr ⟨w,hw⟩) := hxw
      have step2 : G.Adj (.inr ⟨w,hw⟩) (.inl ⟨z,hz⟩) := hzw
      exact mem_filter.mpr ⟨hz,hz,(h.trans step1.reachable).trans step2.reachable⟩
  have conn : G.Connected := by
    apply (G.connected_iff_exists_forall_reachable).mpr
    refine ⟨s,?_⟩
    intro w
    cases w with
    | inl v => exact allL v
    | inr w =>
      have pos : 0 < (E.filter (fun v => R v w.val)).card := by rw [degO w w.property]; decide
      obtain ⟨v,hv⟩ := card_pos.mp pos
      obtain ⟨hv,hR⟩ := mem_filter.mp hv
      have adj : G.Adj (.inl ⟨v,hv⟩) (.inr w) := hR
      exact (allL _).trans adj.reachable
  exact ⟨G,conn,(by rintro (v|w); exact hleft v; exact hright w),
    (fun _ _ => id),(fun _ _ => id),(fun _ _ => Iff.rfl)⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

theorem incidence_order (E O : Finset (BitVec 6)) :
    let R := fun a b : BitVec 6 => (a ^^^ b).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)
    0 ∈ E → 25 ≤ E.card → (∀ v ∈ E, (O.filter (R v)).card=2) →
    (∀ w ∈ O, (E.filter (R w)).card=2) →
    (∀ A ⊆ E, A.Nonempty → (E \ A).Nonempty →
      2 ≤ (O.filter (fun w => (A.filter (R w)).card=1)).card) →
    ∃ G : SimpleGraph (E ⊕ O),
      (∀ v v' : E, ¬G.Adj (.inl v) (.inl v')) ∧ (∀ w w' : O, ¬G.Adj (.inr w) (.inr w')) ∧
      (∀ (v : E) (w : O), G.Adj (.inl v) (.inr w) ↔ R v.val w.val) ∧
      ∃ k : ℕ, 50 ≤ k ∧ Even k ∧ ∃ e : Fin k ≃ (E ⊕ O), ∀ i j : Fin k,
        G.Adj (e i) (e j) ↔ Nat.dist i.val j.val = 1 ∨ Nat.dist i.val j.val = k-1 := by
  intro R h0 size degE degO cut
  have symm (x y : BitVec 6) : R x y ↔ R y x := by dsimp [R]; rw [Nat.xor_comm]
  have rf (F : Finset (BitVec 6)) (w : BitVec 6) :
      F.filter (fun v => R v w) = F.filter (R w) := by ext v; simp only [mem_filter]; rw [symm v w]
  have degO' : ∀ w ∈ O, (E.filter (fun v => R v w)).card=2 := by simpa only [rf] using degO
  obtain ⟨G,conn,degree,ll,rr,lr⟩ := incidence_graph E O R 0 h0 degE degO' (by simpa only [rf] using cut)
  obtain ⟨k,hk,e,he⟩ := cycle_order G conn degree
  have sums : ∑ v ∈ E, (O.filter (R v)).card = ∑ w ∈ O, (E.filter (fun v => R v w)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have eq : E.card = O.card := by
    simpa [sum_congr rfl degE,sum_congr rfl degO'] using sums
  have hsize : k=E.card+E.card := by simpa only [Fintype.card_sum, Fintype.card_coe, ← eq] using hk
  exact ⟨G,ll,rr,lr,k,by omega,⟨E.card,hsize⟩,e,he⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-- Project the cyclic order of a bipartite incidence graph to its labels.
Equal labels on opposite sides need not represent the same vertex. -/
theorem project_order {V : Type*} [DecidableEq V] (E O : Finset V) (R : V → V → Prop)
    (symm : ∀ {x y}, R x y → R y x) (G : SimpleGraph (E ⊕ O))
    (ll : ∀ a b : E, ¬ G.Adj (.inl a) (.inl b))
    (rr : ∀ a b : O, ¬ G.Adj (.inr a) (.inr b))
    (lr : ∀ (a : E) (b : O), G.Adj (.inl a) (.inr b) ↔ R a.val b.val)
    {k : ℕ} (hk : 50 ≤ k) (_evenK : Even k) (e : Fin k ≃ (E ⊕ O))
    (order : ∀ i j : Fin k, G.Adj (e i) (e j) ↔
      Nat.dist i.val j.val = 1 ∨ Nat.dist i.val j.val = k-1) :
    ∃ p : ℕ → V, Function.Periodic p k ∧
      (∃ offset : ℕ, offset < 2 ∧ ∀ i : Fin k,
        if (offset+i.val)%2=0 then p i.val∈E else p i.val∈O) ∧
      (∀ i j : Fin k, i.val%2=j.val%2 → p i.val=p j.val → i=j) ∧
      (∀ i j : Fin k, i.val%2≠j.val%2 → (R (p i.val) (p j.val) ↔
        Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=k-1)) := by
  let side : E ⊕ O → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let label : E ⊕ O → V := Sum.elim Subtype.val Subtype.val
  have bound (x : E ⊕ O) : side x < 2 := by cases x <;> simp [side]
  have opposite {x y : E ⊕ O} (a : G.Adj x y) : side x ≠ side y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (ll _ _ a).elim
      | inr y => simp [side]
    | inr x =>
      cases y with
      | inr y => exact (rr _ _ a).elim
      | inl y => simp [side]
  let offset := side (e ⟨0, by omega⟩)
  have start : offset < 2 := bound _
  have alternate (n : ℕ) (hn : n < k) : side (e ⟨n,hn⟩) = (offset+n)%2 := by
    induction n with
    | zero => simp [offset, Nat.mod_eq_of_lt start]
    | succ n ih =>
      have lo : n < k := by omega
      have was := ih lo
      have other := opposite ((order ⟨n,lo⟩ ⟨n+1,hn⟩).mpr (Or.inl (by simp [Nat.dist])))
      have a := bound (e ⟨n,lo⟩)
      have b := bound (e ⟨n+1,hn⟩)
      omega
  let p (t : ℕ) := label (e ⟨t%k, Nat.mod_lt _ (by omega)⟩)
  have val (i : Fin k) : p i.val = label (e i) := by simp [p, Nat.mod_eq_of_lt i.isLt]
  refine ⟨p, ?_, ⟨offset,start,?_⟩, ?_, ?_⟩
  · intro n
    simp [p]
  · intro i
    rw [val, ← alternate i.val i.isLt]
    cases e i with
    | inl x => exact x.property
    | inr x => exact x.property
  · intro i j h he
    have si := alternate i.val i.isLt
    have sj := alternate j.val j.isLt
    change side (e i) = _ at si
    change side (e j) = _ at sj
    have ss : side (e i) = side (e j) := by omega
    rw [val,val] at he
    apply e.injective
    have sameLabel (x y : E ⊕ O) (hs : side x = side y) (hl : label x = label y) : x = y := by
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext hl)
        | inr y => simp [side] at hs
      | inr x =>
        cases y with
        | inr y => exact congrArg Sum.inr (Subtype.ext hl)
        | inl y => simp [side] at hs
    exact sameLabel _ _ ss he
  · intro i j h
    have si := alternate i.val i.isLt
    have sj := alternate j.val j.isLt
    change side (e i) = _ at si
    change side (e j) = _ at sj
    have ss : side (e i) ≠ side (e j) := by omega
    rw [val,val,← order]
    have otherLabel (x y : E ⊕ O) (hs : side x ≠ side y) : R (label x) (label y) ↔ G.Adj x y := by
      cases x with
      | inl x =>
        cases y with
        | inl y => exact (hs rfl).elim
        | inr y => exact (lr x y).symm
      | inr x =>
        cases y with
        | inr y => exact (hs rfl).elim
        | inl y => exact ⟨fun a => ((lr y x).mpr (symm a)).symm,
                           fun a => symm ((lr y x).mp a.symm)⟩
    exact otherLabel _ _ ss

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

open Finset

/-- Degree two and the cut condition put all selected parity labels on one cycle.
Two labels on opposite sides can coincide as six-bit words. -/
theorem projected_cycle (E O : Finset (BitVec 6)) :
    let R := fun a b : BitVec 6 => (a ^^^ b).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)
    0 ∈ E → 25 ≤ E.card → (∀ v ∈ E, (O.filter (R v)).card=2) →
    (∀ w ∈ O, (E.filter (R w)).card=2) →
    (∀ A ⊆ E, A.Nonempty → (E \ A).Nonempty →
      2 ≤ (O.filter (fun w => (A.filter (R w)).card=1)).card) →
    ∃ k : ℕ, 50≤k ∧ Even k ∧ ∃ p : ℕ→BitVec 6, Function.Periodic p k ∧
      (∃ offset : ℕ, offset < 2 ∧ ∀ i : Fin k,
        if (offset+i.val)%2=0 then p i.val∈E else p i.val∈O) ∧
      (∀ i j : Fin k, i.val%2=j.val%2 → p i.val=p j.val → i=j) ∧
      (∀ i j : Fin k, i.val%2≠j.val%2 → (R (p i.val) (p j.val) ↔
        Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=k-1)) := by
  intro R h0 size degE degO cut
  obtain ⟨G,ll,rr,lr,k,hk,he,e,hord⟩ := incidence_order E O h0 size degE degO cut
  exact ⟨k,hk,he,project_order E O R (by intro x y; dsimp [R]; rw [Nat.xor_comm]; exact id) G ll rr lr hk he e hord⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-- Six consecutive edge labels on a chordless cube path contain four
distinct consecutive labels if the path's endpoints are different. -/
theorem windows_four {p0 p1 p2 p3 p4 p5 p6 : BitVec 6} (C : BitVec 6 → Prop)
    (outside : p0 ≠ p6)
    (two : p0 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p5 ∧ p4 ≠ p6)
    (edges : C (p1 ^^^ p2) ∧ C (p2 ^^^ p3) ∧ C (p3 ^^^ p4) ∧ C (p4 ^^^ p5))
    (noChord : ¬ C (p0 ^^^ p3) ∧ ¬ C (p1 ^^^ p4) ∧ ¬ C (p2 ^^^ p5) ∧ ¬ C (p3 ^^^ p6)) :
    [p0 ^^^ p1, p1 ^^^ p2, p2 ^^^ p3, p3 ^^^ p4].Nodup ∨
      [p1 ^^^ p2, p2 ^^^ p3, p3 ^^^ p4, p4 ^^^ p5].Nodup ∨
      [p2 ^^^ p3, p3 ^^^ p4, p4 ^^^ p5, p5 ^^^ p6].Nodup := by
  have chain (a b c : BitVec 6) : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := calc
    _ = a ^^^ ((b ^^^ b) ^^^ c) := by ac_rfl
    _ = _ := by simp
  have triple (a b c d : BitVec 6) :
      (a ^^^ b) ^^^ (b ^^^ c) ^^^ (c ^^^ d) = a ^^^ d := by rw [chain, chain]
  have adjacent {a b c : BitVec 6} (h : a ≠ c) : a ^^^ b ≠ b ^^^ c := by
    rw [BitVec.xor_comm b c, Ne, BitVec.xor_left_inj]
    exact h
  have skip {a b c d : BitVec 6} (h : ¬ C (a ^^^ d)) (hbc : C (b ^^^ c)) :
      a ^^^ b ≠ c ^^^ d := by
    intro eq
    apply h
    have cancel : a ^^^ d = b ^^^ c := calc
      _ = (a ^^^ b) ^^^ (b ^^^ c) ^^^ (c ^^^ d) := (triple ..).symm
      _ = ((c ^^^ d) ^^^ (c ^^^ d)) ^^^ (b ^^^ c) := by rw [eq]; ac_rfl
      _ = _ := by simp
    rwa [cancel]
  have four {a b c d : BitVec 6}
      (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
      [a,b,c,d].Nodup := by simp [ab, ac, ad, bc, bd, cd]
  obtain ⟨h02,h13,h24,h35,h46⟩ := two
  obtain ⟨c12,c23,c34,c45⟩ := edges
  obtain ⟨n03,n14,n25,n36⟩ := noChord
  by_cases h0 : p0 ^^^ p1 = p3 ^^^ p4
  · by_cases h1 : p1 ^^^ p2 = p4 ^^^ p5
    · by_cases h2 : p2 ^^^ p3 = p5 ^^^ p6
      · apply False.elim
        apply adjacent (b := p3) outside
        rw [← triple p0 p1 p2 p3, ← triple p3 p4 p5 p6, h0, h1, h2]
      · exact Or.inr (Or.inr (four (adjacent h24) (skip n25 c34) h2
          (adjacent h35) (skip n36 c45) (adjacent h46)))
    · exact Or.inr (Or.inl (four (adjacent h13) (skip n14 c23) h1
        (adjacent h24) (skip n25 c34) (adjacent h35)))
  · exact Or.inl (four (adjacent h02) (skip n03 c12) h0
      (adjacent h13) (skip n14 c23) (adjacent h24))

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace Q7Normalization

private theorem color_nat_iff (x : BitVec 6) :
    x.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) ↔
    (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16 ∨ x = 32) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, BitVec.toNat_eq]
  rfl

-- A transposition of two of the seven cube coordinates. On each parity side
-- the missing coordinate is determined by the parity of the other six.
set_option maxHeartbeats 5000000 in
theorem swapCubeColors (a b : BitVec 6)
    (ha : a.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (hb : b.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) :
    ∃ f g : Equiv.Perm (BitVec 6), f 0 = 0 ∧
      (∀ x y, (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) →
        f x ^^^ g y = Equiv.swap a b (x ^^^ y)) ∧
      (∀ x y, (f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) ↔
        (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) := by
  let bit (s : Bool) (x c : BitVec 6) : Bool :=
    if c == 0 then
      ((((((x.getLsbD 0 != x.getLsbD 1) != x.getLsbD 2) != x.getLsbD 3) !=
        x.getLsbD 4) != x.getLsbD 5) != s)
    else (x &&& c) != 0
  let T (s : Bool) (x : BitVec 6) := if bit s x a != bit s x b then x ^^^ a ^^^ b else x
  have ha' := (color_nat_iff a).1 ha
  have hb' := (color_nat_iff b).1 hb
  have invol (s : Bool) (x : BitVec 6) : T s (T s x) = x := by
    dsimp [T, bit]
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      clear ha hb <;> revert s x <;> decide +kernel
  let mk (s : Bool) : Equiv.Perm (BitVec 6) :=
    ⟨T s, T s, invol s, invol s⟩
  have h0 : mk false 0 = 0 := by
    change T false 0 = 0
    simp [T, bit]
  have hswap (x y : BitVec 6)
      (hc : (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) :
      mk false x ^^^ mk true y = Equiv.swap a b (x ^^^ y) := by
    let c := x ^^^ y
    have hc' := (color_nat_iff c).1 hc
    have hy : y = x ^^^ c := by simp [c]
    change T false x ^^^ T true y = Equiv.swap a b c
    rw [hy]
    dsimp only [T, bit]
    generalize c = d at hc' ⊢
    clear hy hc c y
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      clear ha hb <;> revert x <;> decide +kernel
  have hmem (x y : BitVec 6)
      (hc : (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) :
      (mk false x ^^^ mk true y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) := by
    rw [hswap _ _ hc, Equiv.swap_apply_def]
    split <;> first | assumption | split <;> assumption
  refine ⟨mk false, mk true, h0, hswap, fun x y => ⟨fun h => ?_, hmem x y⟩⟩
  exact (show T false (T false x) = x from invol false x) ▸
        (show T true (T true y) = y from invol true y) ▸ hmem (mk false x) (mk true y) h



theorem liftCubeColorPerm (σ : Equiv.Perm {c : BitVec 6 // BitVec.toNat c ∈ ({0,1,2,4,8,16,32} : Finset ℕ)}) :
    ∃ f g : Equiv.Perm (BitVec 6), f 0 = 0 ∧
      (∀ x y (c : {c : BitVec 6 // BitVec.toNat c ∈ ({0,1,2,4,8,16,32} : Finset ℕ)}), x ^^^ y = c.val → f x ^^^ g y = (σ c).val) ∧
      (∀ x y, (f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) ↔ (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) := by
  classical
  let _ : Finite (BitVec 6) := Finite.of_injective BitVec.toFin (fun _ _ => BitVec.eq_of_toFin_eq)
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨Equiv.refl _, Equiv.refl _, rfl, fun _ _ _ h => h, fun _ _ => Iff.rfl⟩
  | swap_mul σ a b _ ih =>
    obtain ⟨f,g,hzero,hcolor,hrel⟩ := ih
    obtain ⟨F,G,F0,Fcolor,Frel⟩ := swapCubeColors a.val b.val a.property b.property
    refine ⟨f.trans F,g.trans G, (congrArg F hzero).trans F0, ?_, fun x y => (Frel _ _).trans (hrel x y)⟩
    intro x y c hc
    have he := hcolor x y c hc
    have hm : (f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) := he ▸ (σ c).property
    simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, Fcolor _ _ hm, he]
    by_cases ha : σ c = a
    · simp [ha]
    by_cases hb : σ c = b
    · simp [hb]
    simp [Equiv.swap_apply_def, ha, hb, Subtype.val_inj]

-- A common translation followed by a relabelling of the seven coordinates.
theorem normalizeCubeColorLists (start : BitVec 6) (L T : List (BitVec 6))
    (hL : ∀ x ∈ L, x.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) (hT : ∀ x ∈ T, x.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (hLn : L.Nodup) (hTn : T.Nodup) (hlen : L.length = T.length) :
    ∃ f g : Equiv.Perm (BitVec 6), f start = 0 ∧
      (∀ x y, (f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) ↔ (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ∧
      (∀ i : Fin L.length, ∀ x y, x ^^^ y = L.get i → f x ^^^ g y = T.get (i.cast hlen)) := by
  classical
  let F (i : Fin L.length) : {c : BitVec 6 // BitVec.toNat c ∈ ({0,1,2,4,8,16,32} : Finset ℕ)} := ⟨L.get i, hL _ (L.get_mem i)⟩
  let G (i : Fin L.length) : {c : BitVec 6 // BitVec.toNat c ∈ ({0,1,2,4,8,16,32} : Finset ℕ)} := ⟨T.get (i.cast hlen), hT _ (T.get_mem _)⟩
  have hF : Function.Injective F := fun _ _ h => (List.nodup_iff_injective_get.1 hLn) (congrArg Subtype.val h)
  have hG : Function.Injective G := by
    intro i j hij
    have h := (List.nodup_iff_injective_get.1 hTn) (congrArg Subtype.val hij)
    exact Fin.ext (congrArg (fun k : Fin T.length => k.val) h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair F G hF hG
  obtain ⟨f,g,hzero,hedge,hrel⟩ := liftCubeColorPerm σ
  let τ : Equiv.Perm (BitVec 6) :=
    ⟨(· ^^^ start), (· ^^^ start), fun x => by simp,
       fun x => by simp⟩
  have ht (x y : BitVec 6) : τ x ^^^ τ y = x ^^^ y := by
    change (x ^^^ start) ^^^ (y ^^^ start) = _
    calc
      _ = (x ^^^ y) ^^^ (start ^^^ start) := by ac_rfl
      _ = _ := by simp
  refine ⟨τ.trans f, τ.trans g, ?_, ?_, ?_⟩
  · change f (start ^^^ start) = 0
    simpa using hzero
  · intro x y
    exact (hrel (τ x) (τ y)).trans (by rw [ht])
  · intro i x y he
    have hh := hedge (τ x) (τ y) (F i) ((ht x y).trans he)
    rw [hσ] at hh
    exact hh

private theorem cubeSolveLeft {u v c : BitVec 6} (h : u ^^^ v = c) : v = u ^^^ c := by
  rw [← h, ← BitVec.xor_assoc]
  simp

private theorem cubeSolveRight {u v c : BitVec 6} (h : u ^^^ v = c) : u = c ^^^ v := by
  rw [← h, BitVec.xor_assoc]
  simp


theorem normalizeFourColors (p0 p1 p2 p3 p4 : BitVec 6)
    (h0 : (p0 ^^^ p1).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h1 : (p1 ^^^ p2).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h2 : (p2 ^^^ p3).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h3 : (p3 ^^^ p4).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (hn : ([p0 ^^^ p1, p1 ^^^ p2, p2 ^^^ p3, p3 ^^^ p4] : List (BitVec 6)).Nodup) :
    ∃ f g : Equiv.Perm (BitVec 6),
      (∀ x y, (f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) ↔ (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ∧
      f p0 = 0 ∧ g p1 = 0 ∧ f p2 = 1 ∧ g p3 = 3 ∧ f p4 = 7 := by
  have hL : ∀ x ∈ ([p0 ^^^ p1, p1 ^^^ p2, p2 ^^^ p3, p3 ^^^ p4] : List (BitVec 6)), x.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨f,g,v0,hr,h⟩ := normalizeCubeColorLists p0 _ [0, 1, 2, 4] hL (by decide) hn (by decide) rfl
  have e0 : f p0 ^^^ g p1 = 0 := h 0 p0 p1 rfl
  have v1 := cubeSolveLeft e0
  rw [v0] at v1
  change g p1 = 0 at v1
  have e1 : f p2 ^^^ g p1 = 1 := h 1 p2 p1 (BitVec.xor_comm p2 p1)
  have v2 := cubeSolveRight e1
  rw [v1] at v2
  change f p2 = 1 at v2
  have e2 : f p2 ^^^ g p3 = 2 := h 2 p2 p3 rfl
  have v3 := cubeSolveLeft e2
  rw [v2] at v3
  change g p3 = 3 at v3
  have e3 : f p4 ^^^ g p3 = 4 := h 3 p4 p3 (BitVec.xor_comm p4 p3)
  have v4 := cubeSolveRight e3
  rw [v3] at v4
  change f p4 = 7 at v4
  exact ⟨f,g,hr,v0,v1,v2,v3,v4⟩

theorem normalizeFiveColors (p0 p1 p2 p3 p4 p5 : BitVec 6)
    (h0 : (p0 ^^^ p1).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h1 : (p1 ^^^ p2).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h2 : (p2 ^^^ p3).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h3 : (p3 ^^^ p4).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (h4 : (p4 ^^^ p5).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))
    (hn : ([p0 ^^^ p1, p1 ^^^ p2, p2 ^^^ p3, p3 ^^^ p4, p4 ^^^ p5] : List (BitVec 6)).Nodup) :
    ∃ f g : Equiv.Perm (BitVec 6),
      (∀ x y, (f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) ↔ (x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ∧
      f p0 = 0 ∧ g p1 = 0 ∧ f p2 = 1 ∧ g p3 = 3 ∧ f p4 = 7 ∧ g p5 = 15 := by
  have hL : ∀ x ∈ ([p0 ^^^ p1, p1 ^^^ p2, p2 ^^^ p3, p3 ^^^ p4, p4 ^^^ p5] : List (BitVec 6)), x.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨f,g,v0,hr,h⟩ := normalizeCubeColorLists p0 _ [0, 1, 2, 4, 8] hL (by decide) hn (by decide) rfl
  have e0 : f p0 ^^^ g p1 = 0 := h 0 p0 p1 rfl
  have v1 := cubeSolveLeft e0
  rw [v0] at v1
  change g p1 = 0 at v1
  have e1 : f p2 ^^^ g p1 = 1 := h 1 p2 p1 (BitVec.xor_comm p2 p1)
  have v2 := cubeSolveRight e1
  rw [v1] at v2
  change f p2 = 1 at v2
  have e2 : f p2 ^^^ g p3 = 2 := h 2 p2 p3 rfl
  have v3 := cubeSolveLeft e2
  rw [v2] at v3
  change g p3 = 3 at v3
  have e3 : f p4 ^^^ g p3 = 4 := h 3 p4 p3 (BitVec.xor_comm p4 p3)
  have v4 := cubeSolveRight e3
  rw [v3] at v4
  change f p4 = 7 at v4
  have e4 : f p4 ^^^ g p5 = 8 := h 4 p4 p5 rfl
  have v5 := cubeSolveLeft e4
  rw [v4] at v5
  change g p5 = 15 at v5
  exact ⟨f,g,hr,v0,v1,v2,v3,v4,v5⟩

end Q7Normalization

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

theorem periodic_remainder {V : Type*} {p : ℕ → V} {n : ℕ}
    (per : Function.Periodic p n) (j : ℕ) : p (j % n) = p j := by
  have h := per.nat_mul (j / n) (j % n)
  simpa only [Nat.mod_add_div, nsmul_eq_mul, Nat.cast_id, Nat.cast_ofNat, Nat.mul_comm] using h.symm

theorem cyclic_offset {n s t : ℕ} (hn : 0 < n) (ht : t < n) :
    let x := s % n
    let y := (s+t) % n
    (y = x ↔ t=0) ∧ ((Nat.dist x y = 1 ∨ Nat.dist x y=n-1) ↔ t=1 ∨ t=n-1) := by
  have hx : s%n<n := Nat.mod_lt _ hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt ht]
  by_cases hlt : s%n+t<n
  · rw [Nat.mod_eq_of_lt hlt]
    simp [Nat.dist]
  · have hpos : n ≤ s%n+t := by omega
    have hsmall : s%n+t-n<n := by omega
    rw [Nat.mod_eq_sub_mod hpos, Nat.mod_eq_of_lt hsmall]
    simp [Nat.dist]
    omega

theorem sequence_offsets (n : ℕ) (hn : 0 < n) (ev : Even n) (p : ℕ → BitVec 6)
    (per : Function.Periodic p n)
    (inj : ∀ i j : Fin n, i.val%2=j.val%2 → p i.val = p j.val → i=j)
    (arc : ∀ i j : Fin n, i.val%2≠j.val%2 →
      (((p i.val ^^^ p j.val).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔
      Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1)) :
    (∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0) ∧
    (∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) := by
  have hdiv : 2∣n := even_iff_two_dvd.mp ev
  have par (a : ℕ) : (a%n)%2=a%2 := Nat.mod_mod_of_dvd _ hdiv
  constructor
  · intro s t ht ht0 he
    have h₁ := periodic_remainder per s
    have h₂ := periodic_remainder per (s+t)
    have h₃ := inj ⟨s%n,Nat.mod_lt _ hn⟩ ⟨(s+t)%n,Nat.mod_lt _ hn⟩
      (by dsimp; rw [par,par,Nat.add_mod,ht0]; simp) (h₁.trans (he.trans h₂.symm))
    exact (cyclic_offset hn ht).1.mp (congrArg Fin.val h₃).symm
  · intro s t ht ht1
    have h₁ := periodic_remainder per s
    have h₂ := periodic_remainder per (s+t)
    rw [← h₁, ← h₂]
    have h₃ := arc ⟨s%n,Nat.mod_lt _ hn⟩ ⟨(s+t)%n,Nat.mod_lt _ hn⟩
      (by dsimp; rw [par,par,Nat.add_mod,ht1]; omega)
    exact h₃.trans (cyclic_offset hn ht).2

theorem transport_sequence (n : ℕ) (ev : Even n) (p : ℕ → BitVec 6)
    (per : Function.Periodic p n)
    (inj : ∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0)
    (arc : ∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1))
    (k : ℕ) (f g : Equiv.Perm (BitVec 6))
    (equiv : ∀ x y, ((f x ^^^ g y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔
      ((x ^^^ y).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ))) :
    let q := fun i : ℕ => if i%2=0 then f (p (k+i)) else g (p (k+i))
    Function.Periodic q n ∧
    (∀ s t : ℕ, t<n → t%2=0 → q s=q (s+t) → t=0) ∧
    (∀ s t : ℕ, t<n → t%2=1 →
      (((q s ^^^ q (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) := by
  dsimp only
  have hn : n%2=0 := Nat.even_iff.mp ev
  have symm (x y : BitVec 6) : x ^^^ y = y ^^^ x := BitVec.xor_comm _ _
  refine ⟨?_,?_,?_⟩
  · intro j
    have modadd : (j+n)%2=j%2 := by omega
    dsimp only
    rw [modadd, ← Nat.add_assoc, per]
  · intro s t ht ht0 he
    have modadd : (s+t)%2=s%2 := by omega
    rw [modadd] at he
    apply inj (k+s) t ht ht0
    rw [Nat.add_assoc]
    by_cases heven : s%2=0
    · exact f.injective (by simpa [heven] using he)
    · exact g.injective (by simpa [heven] using he)
  · intro s t ht ht1
    have out := arc (k+s) t ht ht1
    rw [Nat.add_assoc] at out
    by_cases heven : s%2=0
    · have hodd : (s+t)%2≠0 := by omega
      simp only [heven,hodd,if_true,if_false]
      exact (equiv _ _).trans out
    · have hzero : (s+t)%2=0 := by omega
      simp only [heven,hzero,if_true,if_false]
      rw [symm (g _), equiv, symm]
      exact out

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-- Every 45-vertex induced path with these first four directions has a
five-direction window. This is a finite short-path certificate. -/
def H1 : Prop :=
  let C := [0,1,2,4,8,16,32]
  ∀ p : ℕ → BitVec 6, p 0=0 → p 1=0 → p 2=1 → p 3=3 → p 4=7 →
    (∀ i<44, (p i ^^^ p (i+1)).toNat ∈ C) →
    (∀ i j, i<j → j≤44 → i%2=j%2 → p i≠p j) →
    (∀ i j, i+1<j → j≤44 → i%2≠j%2 → (p i ^^^ p j).toNat ∉ C) →
    ∃ i≤39, [p i ^^^ p (i+1),p (i+1) ^^^ p (i+2),p (i+2) ^^^ p (i+3),
      p (i+3) ^^^ p (i+4),p (i+4) ^^^ p (i+5)].Nodup

/-- A cycle with five different initial directions can be normalized to
the displayed six labels. The labels alternate between parity sheets. -/
def H2 : Prop :=
  ∀ n : ℕ, 50≤n → Even n → ∀ p : ℕ → BitVec 6, Function.Periodic p n →
    (∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0) →
    (∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) →
    p 0=0 → p 1=0 → p 2=1 → p 3=3 → p 4=7 → p 5=15 → False

theorem prefix_forces_five (h : H1) {n : ℕ} (hn : 50≤n) (p : ℕ → BitVec 6)
    (inj : ∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0)
    (arc : ∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1))
    (p0 : p 0=0) (p1 : p 1=0) (p2 : p 2=1) (p3 : p 3=3) (p4 : p 4=7) :
    ∃ i≤39, [p i ^^^ p (i+1),p (i+1) ^^^ p (i+2),p (i+2) ^^^ p (i+3),
      p (i+3) ^^^ p (i+4),p (i+4) ^^^ p (i+5)].Nodup := by
  refine h p p0 p1 p2 p3 p4 ?_ ?_ ?_
  · intro i _
    simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,
      or_false] using (arc i 1 (by omega) (by decide)).2 (Or.inl rfl)
  · intro i j hij hj he hEq
    have eq := inj i (j-i) (by omega) (by omega) (by simpa [Nat.add_sub_of_le hij.le] using hEq)
    omega
  · intro i j hij hj he edge
    have bad := (arc i (j-i) (by omega) (by omega)).mp (by
      simpa only [Nat.add_sub_of_le (by omega : i≤j),Finset.mem_insert,Finset.mem_singleton,
        List.mem_cons,List.not_mem_nil,or_false] using edge)
    omega

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

theorem exclude_cycle (h1 : H1) (h2 : H2) (n : ℕ) (hn : 50≤n) (ev : Even n)
    (p : ℕ → BitVec 6) (per : Function.Periodic p n)
    (inj : ∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0)
    (arc : ∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) :
    False := by
  let C (x : BitVec 6) := x.toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)
  let step (j : ℕ) := p j ^^^ p (j+1)
  have edge (i : ℕ) : C (step i) := (arc i 1 (by omega) (by decide)).2 (Or.inl rfl)
  have chord (i : ℕ) : ¬ C (p i ^^^ p (i+3)) := fun he => by
    have := (arc i 3 (by omega) (by decide)).1 he
    omega
  have diff (i t : ℕ) (ht : t=2 ∨ t=6) : p i≠p (i+t) := by
    intro he
    have := inj i t (by omega) (by omega) he
    omega
  have four := windows_four C (diff 0 6 (Or.inr rfl))
    ⟨diff 0 2 (Or.inl rfl),diff 1 2 (Or.inl rfl),diff 2 2 (Or.inl rfl),
      diff 3 2 (Or.inl rfl),diff 4 2 (Or.inl rfl)⟩
    ⟨edge 1,edge 2,edge 3,edge 4⟩ ⟨chord 0,chord 1,chord 2,chord 3⟩
  obtain ⟨j,distinct⟩ : ∃ j:ℕ, [step j,step (j+1),step (j+2),step (j+3)].Nodup := by
    rcases four with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨f,g,rel,v0,v1,v2,v3,v4⟩ := Q7Normalization.normalizeFourColors
    (p j) (p (j+1)) (p (j+2)) (p (j+3)) (p (j+4))
    (edge j) (edge (j+1)) (edge (j+2)) (edge (j+3)) distinct
  let q (i : ℕ) := if i%2=0 then f (p (j+i)) else g (p (j+i))
  obtain ⟨qper,qinj,qarc⟩ := transport_sequence n ev p per inj arc j f g rel
  obtain ⟨k,-,five⟩ := prefix_forces_five h1 hn q qinj qarc v0 v1 v2 v3 v4
  have qedge (i : ℕ) : C (q i ^^^ q (i+1)) :=
    (qarc i 1 (by omega) (by decide)).2 (Or.inl rfl)
  obtain ⟨f',g',rel',u0,u1,u2,u3,u4,u5⟩ := Q7Normalization.normalizeFiveColors
    (q k) (q (k+1)) (q (k+2)) (q (k+3)) (q (k+4)) (q (k+5))
    (qedge k) (qedge (k+1)) (qedge (k+2)) (qedge (k+3)) (qedge (k+4)) five
  let u (i : ℕ) := if i%2=0 then f' (q (k+i)) else g' (q (k+i))
  obtain ⟨uper,uinj,uarc⟩ := transport_sequence n ev q qper qinj qarc k f' g' rel'
  exact h2 n hn ev u uper uinj uarc u0 u1 u2 u3 u4 u5

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

theorem main : H1 → H2 → OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1.H1 := by
  classical
  intro h1 h2 E O zero card dE dO _ _
  by_contra h
  push Not at h
  obtain ⟨n,large,ev,p,per,_,inj,arc⟩ := projected_cycle E O zero card dE dO h
  obtain ⟨io,ao⟩ := sequence_offsets n (by omega) ev p per inj arc
  exact exclude_cycle h1 h2 n large ev p per io ao

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1
