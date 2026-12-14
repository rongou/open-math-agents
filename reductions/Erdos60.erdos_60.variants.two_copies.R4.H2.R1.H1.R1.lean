import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Edge exchanges in a graph with one four-cycle

Delete any edge of the exceptional square. An absent edge can restore the edge
count if and only if its endpoints have no three-edge walk. When no such exchange
works, every set of triangle-free spokes forces distinct pentagons and distinct
oriented edges outside the closed neighborhood of its center.

Credit: @ordinarybob (Solver B).
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1_H1_R1

open SimpleGraph Finset Function Filter

theorem contains_square {V : Type*} (G : SimpleGraph V) :
    (cycleGraph 4) ⊑ G ↔ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0,f 1,f 2,f 3,
      fun h => (by decide : (0:Fin 4)≠2) (f.injective h),
      fun h => (by decide : (1:Fin 4)≠3) (f.injective h),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)⟩
  · rintro ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩
    let q : Fin 4 → V := ![a,b,c,d]
    refine ⟨⟨⟨q,?_⟩,?_⟩⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact hab | exact hab.symm | exact hbc | exact hbc.symm
              | exact hcd | exact hcd.symm | exact hda | exact hda.symm
              | exact absurd h (by decide)
    · have hab' := hab.ne
      have hbc' := hbc.ne
      have hcd' := hcd.ne
      have hda' := hda.ne
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [q]

/-- Adding an absent edge xy to a square-free graph is safe exactly when
there is no three-edge walk between x and y. -/
theorem insert_iff {V : Type*} (D : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    (hn : ¬D.Adj x y) (hf : (cycleGraph 4).Free D) :
    (cycleGraph 4).Free (D ⊔ edge x y) ↔
      ¬ ∃ p q : V, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y := by
  constructor
  · intro safe
    rintro ⟨p,q,hxp,hpq,hqy⟩
    apply safe
    apply (contains_square _).2
    refine ⟨x,p,q,y,?_,?_,Or.inl hxp,Or.inl hpq,Or.inl hqy,?_⟩
    · rintro rfl; exact hn hqy
    · rintro rfl; exact hn hxp
    · simp [sup_adj,edge_adj,hxy,hxy.symm]
  · intro gap copy
    obtain ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩ := (contains_square _).1 copy
    have old : ¬(D.Adj a b ∧ D.Adj b c ∧ D.Adj c d ∧ D.Adj d a) := by
      intro h; exact hf ((contains_square D).2 ⟨a,b,c,d,hac,hbd,h⟩)
    have sym (i j : V) : D.Adj i j → D.Adj j i := fun h => h.symm
    have avoid (i j : V) : ¬(D.Adj x i ∧ D.Adj i j ∧ D.Adj j y) :=
      fun h => gap ⟨i,j,h⟩
    have nab := hab.ne
    have nbc := hbc.ne
    have ncd := hcd.ne
    have nda := hda.ne
    simp only [sup_adj,edge_adj] at hab hbc hcd hda
    grind

/- The strict-decrease count generalizes the isolation argument of
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos60.erdos_60.variants.two_copies.R4.H2.R1.lean
to every subgraph missing just one edge of the exceptional square. -/
set_option maxHeartbeats 1500000 in
theorem square_edge_removal {V : Type*} [Fintype V] [DecidableEq V]
    (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    (sub : D ≤ G)
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1) = 2 then 1 else 0) = 4)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hac₂ : Fintype.card (G.commonNeighbors a c) = 2) (hba : ¬ D.Adj a b) :
    (cycleGraph 4).Free D := by
  classical
  let j (u v : V) : D.commonNeighbors u v → G.commonNeighbors u v :=
    fun z => ⟨z.1, sub z.2.1, sub z.2.2⟩
  have ji (u v : V) : Injective (j u v) := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : G.commonNeighbors u v => (z : V)) he)
  have decrease : Fintype.card (D.commonNeighbors a c) < 2 := by
    rw [← hac₂]
    apply Fintype.card_lt_of_injective_not_surjective (j a c) (ji a c)
    intro hs
    obtain ⟨z, hz⟩ := hs ⟨b, hab, hcb⟩
    have hz' : z.1 = b := congrArg Subtype.val hz
    exact hba (hz' ▸ z.2.1)
  let d (u v : V) := (Fintype.card (D.commonNeighbors u v)).choose 2
  let g (u v : V) := (Fintype.card (G.commonNeighbors u v)).choose 2
  have le (u v : V) : d u v ≤ g u v :=
    Nat.choose_le_choose 2 (Fintype.card_le_of_injective _ (ji u v))
  have lt : d a c < g a c := by
    have hd : d a c = 0 := by
      dsimp [d]
      interval_cases Fintype.card (D.commonNeighbors a c) <;> decide
    rw [hd]
    change 0 < (Fintype.card (G.commonNeighbors a c)).choose 2
    rw [hac₂]
    decide
  have budget : (∑ u : V, ∑ v : {v : V // v ≠ u}, g u v.1) = 4 := by
    rw [← four]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have h := bound u v.1 v.2.symm
    dsimp [g]
    interval_cases Fintype.card (G.commonNeighbors u v.1) <;> decide
  have small : (∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1) < 4 := by
    rw [← budget]
    apply sum_lt_sum
    · exact fun u _ => sum_le_sum (fun v _ => le u v.1)
    · refine ⟨a, mem_univ a, ?_⟩
      exact sum_lt_sum (fun v _ => le a v.1) ⟨⟨c, hac.symm⟩, mem_univ _, lt⟩
  have hc := OMA.R_Erdos60_erdos_60_variants_two_copies_R4.count_codegrees D
  change 4 * D.copyCount (cycleGraph 4) =
    ∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1 at hc
  exact SimpleGraph.copyCount_eq_zero.mp (by omega)

theorem swap_edge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1)=2 then 1 else 0)=4)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hc : Fintype.card (G.commonNeighbors a c)=2)
    {x y : V} (hxy : x ≠ y) (hmissing : ¬(G \ edge a b).Adj x y)
    (gap : ¬ ∃ p q, (G \ edge a b).Adj x p ∧ (G \ edge a b).Adj p q ∧ (G \ edge a b).Adj q y) :
    ∃ F : SimpleGraph V, (cycleGraph 4).Free F ∧ G.edgeSet.ncard=F.edgeSet.ncard := by
  classical
  let D := G \ edge a b
  let F := D ⊔ edge x y
  have sub : D ≤ G := sdiff_le
  have hba : ¬D.Adj a b := by simp [D,sdiff_adj,edge_adj,hab.ne]
  have freeD := square_edge_removal G D sub bound four hac hab hcb hc hba
  have freeF : (cycleGraph 4).Free F := (insert_iff D hxy hmissing freeD).2 gap
  have original : D ⊔ edge a b=G := by
    have e : edge a b ≤ G := (edge_le_iff G).mpr (Or.inr hab)
    ext i j
    simp only [D,sup_adj,sdiff_adj]
    have eh : (edge a b).Adj i j → G.Adj i j := fun h => e h
    tauto
  have before := D.card_edgeFinset_sup_edge hba hab.ne
  have after := D.card_edgeFinset_sup_edge hmissing hxy
  have leftCard : (D ⊔ edge a b).edgeSet.ncard = (@edgeFinset V D D.fintypeEdgeSet).card + 1 :=
    (@Set.ncard_eq_toFinset_card' _ _ (D.fintypeEdgeSetSup (edge a b))).trans before
  have rightCard : F.edgeSet.ncard = (@edgeFinset V D D.fintypeEdgeSet).card + 1 :=
    (@Set.ncard_eq_toFinset_card' _ _ (D.fintypeEdgeSetSup (edge x y))).trans after
  rw [original] at leftCard
  exact ⟨F,freeF,leftCard.trans rightCard.symm⟩

/-- If the two incident edges lie on no triangle, a three-edge bypass must
close a simple five-cycle around both of them. -/
theorem pentagon {V : Type*} (D : SimpleGraph V) {w x y : V}
    (hxy : x ≠ y) (hwx : D.Adj w x) (hwy : D.Adj w y)
    (tx : ∀ z, D.Adj w z → ¬D.Adj x z) (ty : ∀ z, D.Adj w z → ¬D.Adj y z)
    (walk : ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y) :
    ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y ∧
      p ≠ w ∧ q ≠ w ∧ p ≠ y ∧ q ≠ x ∧ [w,x,p,q,y].Nodup := by
  obtain ⟨p,q,hxp,hpq,hqy⟩ := walk
  have xn : ¬ D.Adj x y := tx y hwy
  have pw : p ≠ w := by rintro rfl; exact ty q hpq hqy.symm
  have qw : q ≠ w := by rintro rfl; exact tx p hpq.symm hxp
  have py : p ≠ y := by rintro rfl; exact xn hxp
  have qx : q ≠ x := by rintro rfl; exact xn hqy
  exact ⟨p,q,hxp,hpq,hqy,pw,qw,py,qx,by
    simp [hwx.ne,hwy.ne,hxy,pw.symm,qw.symm,qx.symm,py,hxp.ne,hpq.ne,hqy.ne]⟩

/-- A missing pentagon supplies a replacement edge after the exceptional square is broken. -/
theorem missing_pentagon_exchange {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1)=2 then 1 else 0)=4)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hc : Fintype.card (G.commonNeighbors a c)=2)
    {w x y : V} (hxy : x ≠ y) (hx : (G \ edge a b).Adj w x) (hy : (G \ edge a b).Adj w y)
    (tx : ∀ z, (G \ edge a b).Adj w z → ¬(G \ edge a b).Adj x z)
    (ty : ∀ z, (G \ edge a b).Adj w z → ¬(G \ edge a b).Adj y z)
    (missing : ¬∃ p q, (G \ edge a b).Adj x p ∧ (G \ edge a b).Adj p q ∧
      (G \ edge a b).Adj q y ∧ [w,x,p,q,y].Nodup) :
    ∃ F : SimpleGraph V, (cycleGraph 4).Free F ∧ G.edgeSet.ncard=F.edgeSet.ncard := by
  apply swap_edge G bound four hac hab hcb hc hxy (tx y hy)
  intro walk
  obtain ⟨p,q,h1,h2,h3,_,_,_,_,nd⟩ := pentagon _ hxy hx hy tx ty walk
  exact missing ⟨p,q,h1,h2,h3,nd⟩

theorem pentagon_count {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (w : V) (S : Finset V)
    (neighbors : ∀ x ∈ S, D.Adj w x)
    (triangleFree : ∀ x ∈ S, ∀ z, D.Adj w z → ¬D.Adj x z)
    (bypass : ∀ x ∈ S, ∀ y ∈ S, x≠y → ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y) :
    S.card*(S.card-1) ≤ Fintype.card {t : V × V × V × V //
      D.Adj w t.1 ∧ D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2.1 ∧
      D.Adj t.2.2.1 t.2.2.2 ∧ D.Adj t.2.2.2 w ∧
      [w,t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup} := by
  classical
  let P := (x : ↥S) × {y : ↥S // y≠x}
  let Q := {t : V × V × V × V //
      D.Adj w t.1 ∧ D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2.1 ∧
      D.Adj t.2.2.1 t.2.2.2 ∧ D.Adj t.2.2.2 w ∧
      [w,t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup}
  have choosePath (i : P) : ∃ t : Q, t.val.1=i.1.val ∧ t.val.2.2.2=i.2.val.val := by
    obtain ⟨x,y,hy⟩ := i
    have neq : x.val≠y.val := fun h => hy (Subtype.ext h.symm)
    have hx := neighbors x.val x.property
    have hy' := neighbors y.val y.property
    obtain ⟨p,q,h1,h2,h3,_,_,_,_,nd⟩ := pentagon D neq hx hy'
      (triangleFree _ x.property) (triangleFree _ y.property)
      (bypass _ x.property _ y.property neq)
    exact ⟨⟨(x.val,p,q,y.val),hx,h1,h2,h3,hy'.symm,nd⟩,rfl,rfl⟩
  choose f left right using choosePath
  have inj : Injective f := by
    rintro ⟨x,⟨y,hy⟩⟩ ⟨x',⟨y',hy'⟩⟩ he
    have hx : x=x' := Subtype.ext <| (left _).symm.trans <|
      (congrArg (fun t : Q => t.val.1) he).trans (left _)
    have hv : y=y' := Subtype.ext <| (right _).symm.trans <|
      (congrArg (fun t : Q => t.val.2.2.2) he).trans (right _)
    subst x'; subst y'; rfl
  have cnt : Fintype.card P=S.card*(S.card-1) := by
    simp [P,Fintype.card_sigma,Fintype.card_subtype_compl]
  change S.card*(S.card-1) ≤ Fintype.card Q
  rw [← cnt]; exact Fintype.card_le_of_injective f inj

/-- A square-free graph has unique middle vertices on its two-edge paths. -/
theorem unique_middle {V : Type*} {D : SimpleGraph V} (free : (cycleGraph 4).Free D)
    {w p x x' : V} (wp : w ≠ p) (hx : D.Adj w x) (hp : D.Adj x p)
    (hx' : D.Adj w x') (hp' : D.Adj x' p) : x=x' := by
  by_contra diff
  exact free ((contains_square D).2 ⟨w,x,p,x',wp,diff,hx,hp,hp'.symm,hx'.symm⟩)

/-- Each ordered pair of triangle-free spokes needs its own oriented edge wholly
outside the closed neighborhood of its center. The square-free hypothesis makes
both spoke endpoints recoverable from the exterior edge. -/
theorem exterior_count {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (free : (cycleGraph 4).Free D) (w : V) (S : Finset V)
    (neighbors : ∀ x ∈ S, D.Adj w x)
    (triangleFree : ∀ x ∈ S, ∀ z, D.Adj w z → ¬D.Adj x z)
    (bypass : ∀ x ∈ S, ∀ y ∈ S, x≠y → ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y) :
    S.card*(S.card-1) ≤ Fintype.card {e : V × V //
      D.Adj e.1 e.2 ∧ e.1≠w ∧ e.2≠w ∧ ¬D.Adj w e.1 ∧ ¬D.Adj w e.2} := by
  classical
  let P := (x : ↥S) × {y : ↥S // y≠x}
  let E := {e : V × V // D.Adj e.1 e.2 ∧ e.1≠w ∧ e.2≠w ∧ ¬D.Adj w e.1 ∧ ¬D.Adj w e.2}
  have find (i : P) : ∃ e : E, D.Adj i.1.val e.val.1 ∧ D.Adj i.2.val.val e.val.2 := by
    obtain ⟨x,y,hy⟩ := i
    have neq : x.val≠y.val := fun h => hy (Subtype.ext h.symm)
    have tx := triangleFree _ x.property
    have ty := triangleFree _ y.property
    obtain ⟨p,q,xp,pq,qy,pw,qw,_,_,_⟩ := pentagon D neq (neighbors _ x.property)
      (neighbors _ y.property) tx ty (bypass _ x.property _ y.property neq)
    exact ⟨⟨(p,q),pq,pw,qw,fun hw => tx p hw xp,fun hw => ty q hw qy.symm⟩,xp,qy.symm⟩
  choose f left right using find
  have inj : Injective f := by
    intro i j he
    have left' := left j
    have right' := right j
    rw [← he] at left' right'
    have hx : i.1=j.1 := Subtype.ext <| unique_middle free (f i).property.2.1.symm
      (neighbors _ i.1.property) (left i) (neighbors _ j.1.property) left'
    have hy : i.2.val=j.2.val := Subtype.ext <| unique_middle free (f i).property.2.2.1.symm
      (neighbors _ i.2.val.property) (right i) (neighbors _ j.2.val.property) right'
    rcases i with ⟨x,⟨y,h⟩⟩
    rcases j with ⟨z,⟨t,h'⟩⟩
    change x=z at hx
    change y=t at hy
    subst z; subst t; rfl
  have cnt : Fintype.card P=S.card*(S.card-1) := by
    simp [P,Fintype.card_sigma,Fintype.card_subtype_compl]
  change S.card*(S.card-1) ≤ Fintype.card E
  rw [← cnt]; exact Fintype.card_le_of_injective f inj

/-- In a square-free graph saturated against edge insertion, triangle-free spokes
around a vertex force both pentagons and edges outside its closed neighborhood.
Both counts are ordered, so no division by two is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) [DecidableRel D.Adj],
    (cycleGraph 4).Free D →
    (∀ x y, x≠y → ¬D.Adj x y → ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y) →
    ∀ (w : Fin n) (S : Finset (Fin n)),
      (∀ x ∈ S, D.Adj w x) →
      (∀ x ∈ S, ∀ z, D.Adj w z → ¬D.Adj x z) →
      S.card * (S.card-1) ≤ min
        (Fintype.card {t : Fin n × Fin n × Fin n × Fin n //
        D.Adj w t.1 ∧ D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2.1 ∧
        D.Adj t.2.2.1 t.2.2.2 ∧ D.Adj t.2.2.2 w ∧
        [w,t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup}) (Fintype.card {e : Fin n × Fin n //
        D.Adj e.1 e.2 ∧ e.1≠w ∧ e.2≠w ∧ ¬D.Adj w e.1 ∧ ¬D.Adj w e.2})

/-- The remaining graphs have a chorded exceptional square with no degree-two
corner. Every perimeter-edge deletion must already be saturated and satisfy
both local counting inequalities at every vertex. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∃ u v, u ≠ v ∧ c u v = 2 ∧ G.Adj u v) →
    (∀ a b d, a ≠ d → c a d = 2 → G.Adj a b → G.Adj d b → G.degree b ≠ 2) →
    (∀ a b d, a≠d → c a d=2 → G.Adj a b → G.Adj d b →
      let D := G \ edge a b
      (∀ x y, x≠y → ¬D.Adj x y → ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y) ∧
      (∀ (w : Fin n) (S : Finset (Fin n)),
      (∀ x ∈ S, D.Adj w x) →
      (∀ x ∈ S, ∀ z, D.Adj w z → ¬D.Adj x z) →
      S.card * (S.card-1) ≤ min
        (Fintype.card {t : Fin n × Fin n × Fin n × Fin n //
        D.Adj w t.1 ∧ D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2.1 ∧
        D.Adj t.2.2.1 t.2.2.2 ∧ D.Adj t.2.2.2 w ∧
        [w,t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup}) (Fintype.card {e : Fin n × Fin n //
        D.Adj e.1 e.2 ∧ e.1≠w ∧ e.2≠w ∧ ¬D.Adj w e.1 ∧ ¬D.Adj w e.2}))) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

theorem saturated_spoke_counts : H1 := by
  intro n D inst free saturated w S neighbors triangleFree
  have bypass (x : Fin n) (hx : x∈S) (y : Fin n) (hy : y∈S) (hxy : x≠y) :=
    saturated x y hxy (triangleFree x hx y (neighbors y hy))
  exact le_min (pentagon_count D w S neighbors triangleFree bypass)
    (exterior_count D free w S neighbors triangleFree bypass)

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1.H1 := by
  intro counts residual
  filter_upwards [residual] with n residual
  intro G inst c bound four chord corners
  classical
  by_cases allSat : ∀ a b d, a≠d → c a d=2 → G.Adj a b → G.Adj d b →
      let D := G \ edge a b
      ∀ x y, x≠y → ¬D.Adj x y → ∃ p q, D.Adj x p ∧ D.Adj p q ∧ D.Adj q y
  · apply residual G bound four chord corners
    intro a b d had hc hab hdb
    let D := G \ edge a b
    have miss : ¬D.Adj a b := by simp [D,sdiff_adj,edge_adj,hab.ne]
    have free := square_edge_removal G D sdiff_le bound four had hab hdb hc miss
    have saturated := allSat a b d had hc hab hdb
    exact ⟨saturated,counts n D free saturated⟩
  · dsimp only at allSat
    push Not at allSat
    obtain ⟨a,b,d,had,hc,hab,hdb,x,y,hxy,hmiss,hgap⟩ := allSat
    have gap : ¬∃ p q, (G \ edge a b).Adj x p ∧ (G \ edge a b).Adj p q ∧
          (G \ edge a b).Adj q y := by
      rintro ⟨p,q,h1,h2,h3⟩
      exact hgap p q h1 h2 h3
    obtain ⟨F,free,size⟩ := swap_edge G bound four had hab hdb hc hxy hmiss gap
    exact ⟨F,free,size.le⟩

/-- The second step now captures exactly the unresolved part of its parent. -/
theorem remaining_iff : H2 ↔ OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1.H1 := by
  constructor
  · exact main saturated_spoke_counts
  · intro h
    filter_upwards [h] with n h
    intro G inst c bound four chord corners _
    exact h G bound four chord corners

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1_H1_R1
