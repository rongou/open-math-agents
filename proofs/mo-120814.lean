import OMAStatements.S_mo_120814
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open OMA.S_mo_120814

/-! A seven-valent vertex with a geodesic in the sense of Stricker, MO 120814. -/
namespace MO120814

abbrev Vertex := Fin 8

/-- The rim is 0,1,…,6, the hub is 7, and the four rim diagonals are
16, 26, 24 and 46. Each edge is listed once, with its smaller end first. -/
def edges : List (Vertex × Vertex) :=
  [(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (0,6),
   (0,7), (1,7), (2,7), (3,7), (4,7), (5,7), (6,7),
   (1,6), (2,6), (2,4), (4,6)]

def graph : SimpleGraph Vertex where
  Adj x y := (min x y, max x y) ∈ edges
  symm := ⟨fun x y h => by simpa only [min_comm y x, max_comm y x] using h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable ((min x y, max x y) ∈ edges))

theorem hub_degree : graph.degree 7 = 7 := by decide
theorem hub_geodesic : Geodesic graph 0 7 3 := by
  unfold Geodesic PreGeodesic
  decide

/-- A short connection using only vertices outside S. The endpoints are
required to be outside S by the caller. -/
private def short (S : Finset Vertex) (a b : Vertex) : Prop :=
  a = b ∨ graph.Adj a b ∨ ∃ x, x ∉ S ∧ graph.Adj a x ∧ graph.Adj x b

private instance (S : Finset Vertex) (a b : Vertex) : Decidable (short S a b) :=
  inferInstanceAs (Decidable (a = b ∨ graph.Adj a b ∨ ∃ x, x ∉ S ∧ graph.Adj a x ∧ graph.Adj x b))

abbrev remaining (S : Finset Vertex) : Set Vertex := (S : Set Vertex)ᶜ

private theorem short_reachable {S : Finset Vertex} (a b : remaining S)
    (h : short S a b) : (graph.induce (remaining S)).Reachable a b := by
  rcases h with eq | adj | ⟨x,hx,hax,hxb⟩
  · exact (Subtype.ext eq) ▸ .rfl
  · exact (SimpleGraph.induce_adj.mpr adj).reachable
  · let w : remaining S := ⟨x,hx⟩
    exact ((SimpleGraph.induce_adj (u:=a) (v:=w)).mpr hax).reachable.trans
      ((SimpleGraph.induce_adj (u:=w) (v:=b)).mpr hxb).reachable

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem survives_check : ∀ S : Finset Vertex, S.card ≤ 2 →
    ∀ x y : Vertex, x ∉ S → y ∉ S → ∃ w : Vertex, w ∉ S ∧ short S x w ∧ short S w y := by
  decide

set_option maxRecDepth 10000 in
private theorem any_left : ∀ T : Finset Vertex, T.card ≤ 2 → ∃ x : Vertex, x ∉ T := by
  decide

/-- Deleting any set of up to two vertices leaves a connected induced graph. -/
theorem connected_after_deletion (S : Finset Vertex) (hS : S.card ≤ 2) :
    (graph.induce (remaining S)).Connected := by
  obtain ⟨x,hx⟩ := any_left S hS
  have : Nonempty (remaining S) := ⟨⟨x,hx⟩⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨w,hw,hx,hy⟩ := survives_check S hS x y x.property y.property
  let z : remaining S := ⟨w,hw⟩
  exact (short_reachable x z hx).trans (short_reachable z y hy)

end MO120814

/-! Eight boundary vertices in a disk, and the shortest-path crossing obstruction. -/
namespace FourCore
abbrev Label := Fin 8

/-- The two inequalities follow from cutting two crossing shortest paths at an intersection. -/
structure MetricData where
  d : Label → Label → ℕ
  symm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  crossing : ∀ a b c e, a < b → b < c → c < e →
    d a b + d c e ≤ d a c + d b e ∧ d a e + d b c ≤ d a c + d b e

/-- Boundary metric obtained from a graph in a disk. The sole topological
hypothesis says that shortest paths between alternating endpoints have a common
point, recorded by their exact length decompositions. -/
def metricOfCrossingPaths {V : Type*} (v : Label → V) (dist : V → V → ℕ)
    (hsymm : ∀ x y, dist x y = dist y x)
    (htriangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (meet : ∀ a b c e : Label, a < b → b < c → c < e →
      ∃ p : V, dist (v a) (v c) = dist (v a) p + dist p (v c) ∧
        dist (v b) (v e) = dist (v b) p + dist p (v e)) : MetricData where
  d a b := dist (v a) (v b)
  symm a b := hsymm _ _
  triangle a b c := htriangle _ _ _
  crossing := by
    intro a b c e hab hbc hce
    obtain ⟨p,hac,hbe⟩ := meet a b c e hab hbc hce
    have hab' := htriangle (v a) p (v b)
    have hce' := htriangle (v c) p (v e)
    have hae' := htriangle (v a) p (v e)
    have hbc' := htriangle (v b) p (v c)
    rw [hsymm p (v b)] at hab'
    rw [hsymm (v c) p] at hce'
    constructor <;> omega

/-- The partners in four hypothetical geodesics are distant after the central
vertex is removed. Every pair from two different geodesics is close. -/
structure Matching (D : MetricData) where
  mate : Label → Label
  invol : Function.Involutive mate
  free : ∀ i, mate i ≠ i
  far : ∀ i, 3 ≤ D.d i (mate i)
  near : ∀ i j, j ≠ i → j ≠ mate i → D.d i j ≤ 2

namespace Matching
variable {D : MetricData} (M : Matching D)

private theorem separated {a b c e : Label} (hab : a < b) (hbc : b < c) (hce : c < e)
    (hp : M.mate a = b) (hq : M.mate c = e) : False := by
  have h := (D.crossing _ _ _ _ hab hbc hce).1
  have h1 := M.far a
  have h2 := M.far c
  rw [hp] at h1
  rw [hq] at h2
  have h3 := M.near a c (hab.trans hbc).ne' (by rw [hp]; grind)
  have hm : M.mate b = a := hp ▸ M.invol a
  have h4 := M.near b e (hbc.trans hce).ne' (by rw [hm]; grind)
  omega

private theorem nested {a b c e : Label} (hab : a < b) (hbc : b < c) (hce : c < e)
    (hp : M.mate a = e) (hq : M.mate b = c) : False := by
  have h := (D.crossing _ _ _ _ hab hbc hce).2
  have h1 := M.far a
  have h2 := M.far b
  rw [hp] at h1
  rw [hq] at h2
  have h3 := M.near a c (hab.trans hbc).ne' (by rw [hp]; grind)
  have h4 := M.near b e (hbc.trans hce).ne' (by rw [hq]; grind)
  omega

private theorem switches_sides {a b x y : Label} (hab : a < b)
    (hp : M.mate a = b) (hq : M.mate x = y) (hxa : x ≠ a) (hxb : x ≠ b) :
    (a < x ∧ x < b) ↔ ¬ (a < y ∧ y < b) := by
  have hq' : M.mate y = x := hq ▸ M.invol x
  have hp' : M.mate b = a := hp ▸ M.invol a
  have hya : y ≠ a := by intro h; rw [h] at hq'; exact hxb (hq'.symm.trans hp)
  have hyb : y ≠ b := by intro h; rw [h] at hq'; exact hxa (hq'.symm.trans hp')
  have hxy : x ≠ y := by intro h; exact M.free x (hq.trans h.symm)
  constructor
  · intro hx hy
    rcases lt_or_gt_of_ne hxy with h|h
    · exact M.nested hx.1 h hy.2 hp hq
    · exact M.nested hy.1 h hx.2 hp hq'
  · intro hy
    by_contra hx
    rcases lt_or_gt_of_ne hxy with h|h
    · rcases (show y < a ∨ b < x ∨ (x < a ∧ b < y) by grind) with H|H|H
      · exact M.separated h H hab hq hp
      · exact M.separated hab H h hp hq
      · exact M.nested H.1 hab H.2 hq hp
    · rcases (show x < a ∨ b < y ∨ (y < a ∧ b < x) by grind) with H|H|H
      · exact M.separated h H hab hq' hp
      · exact M.separated hab H h hp hq'
      · exact M.nested H.1 hab H.2 hq' hp

/-- Each pair separates the endpoints of each of the remaining three pairs. -/
theorem antipodal_of_lt {a b : Label} (hab : a < b) (hp : M.mate a = b) :
    (b : ℕ) = (a : ℕ) + 4 := by
  classical
  have link (x : Label) (hxa : x ≠ a) (hxb : x ≠ b) := M.switches_sides hab hp (x:=x) rfl hxa hxb
  have inva : M.mate b = a := hp ▸ M.invol a
  have hi (x : Label) (hx : x ∈ Finset.Ioo a b) : M.mate x ∈ (Finset.Icc a b)ᶜ := by
    obtain ⟨hax,hxb⟩ := Finset.mem_Ioo.mp hx
    have H := (link x hax.ne' hxb.ne).1 ⟨hax,hxb⟩
    have HA : M.mate x ≠ a := fun h => hxb.ne (M.invol.injective (h.trans inva.symm))
    have HB : M.mate x ≠ b := fun h => hax.ne' (M.invol.injective (h.trans hp.symm))
    rw [Finset.mem_compl,Finset.mem_Icc]
    grind
  have ho (x : Label) (hx : x ∈ (Finset.Icc a b)ᶜ) : M.mate x ∈ Finset.Ioo a b := by
    rw [Finset.mem_compl,Finset.mem_Icc] at hx
    have H := link (M.mate x)
      (by intro ha; have H := congrArg M.mate ha; rw [M.invol,hp] at H; grind)
      (by intro hb; have H := congrArg M.mate hb; rw [M.invol,inva] at H; grind)
    rw [M.invol] at H
    exact Finset.mem_Ioo.mpr (H.2 (by grind))
  have he : (Finset.Ioo a b).card = ((Finset.Icc a b)ᶜ).card :=
    Finset.card_bij' (fun x _ => M.mate x) (fun x _ => M.mate x) hi ho
      (fun x _ => M.invol x) (fun x _ => M.invol x)
  rw [Finset.card_compl,Fin.card_Icc,Fin.card_Ioo] at he
  have h8 : Fintype.card Label = 8 := Fintype.card_fin _
  omega

theorem antipodal (a : Label) :
    (M.mate a : ℕ) = (a : ℕ)+4 ∨ (a : ℕ) = (M.mate a : ℕ)+4 := by
  rcases lt_or_gt_of_ne (M.free a) with h|h
  · exact Or.inr (M.antipodal_of_lt h (M.invol a))
  · exact Or.inl (M.antipodal_of_lt h rfl)

end Matching

/-- Four geodesics through the same vertex cannot coexist in a planar boundary metric. -/
theorem no_four (D : MetricData) (M : Matching D) : False := by
  have hm (i : Label) : (M.mate i : ℕ) = (i : ℕ)+4 ∨ (i : ℕ) = (M.mate i : ℕ)+4 :=
    M.antipodal i
  have hmate0 : M.mate 0 = 4 := Fin.ext (by have := hm 0; omega)
  have hmate1 : M.mate 1 = 5 := Fin.ext (by have := hm 1; omega)
  have hmate2 : M.mate 2 = 6 := Fin.ext (by have := hm 2; omega)
  have hmate3 : M.mate 3 = 7 := Fin.ext (by have := hm 3; omega)
  have h04 := hmate0 ▸ M.far 0
  have h15 := hmate1 ▸ M.far 1
  have h37 := hmate3 ▸ M.far 3
  have h03 := M.near 0 3 (by decide) (by rw [hmate0]; decide)
  have h27 := M.near 2 7 (by decide) (by rw [hmate2]; decide)
  have h14 := M.near 1 4 (by decide) (by rw [hmate1]; decide)
  have h25 := M.near 2 5 (by decide) (by rw [hmate2]; decide)
  have h02 := (D.crossing 0 2 3 7 (by decide) (by decide) (by decide)).1
  have h24 := (D.crossing 1 2 4 5 (by decide) (by decide) (by decide)).2
  have htriangle := D.triangle 0 2 4
  omega

end FourCore

namespace MO120814

abbrev Remaining {V : Type*} (v : V) := {x : V // x ≠ v}

abbrev deleted {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph (Remaining v) := G.induce {x | x ≠ v}

theorem preGeodesic_reverse {V : Type*} {G : SimpleGraph V} {a b v : V}
    (h : PreGeodesic G a v b) : PreGeodesic G b v a := by
  obtain ⟨hn,hav,hvb,hnab,hu⟩ := h
  exact ⟨hn.symm,hvb.symm,hav.symm,fun h => hnab h.symm,
    fun w hb ha => hu w ha.symm hb.symm⟩

theorem geodesic_reverse {V : Type*} {G : SimpleGraph V} {a b v : V}
    (h : Geodesic G a v b) : Geodesic G b v a := by
  refine ⟨preGeodesic_reverse h.1,?_⟩
  intro w hw hwb hwa
  obtain ⟨ha,hb⟩ := h.2 w hw hwa hwb
  exact ⟨fun hh => hb (preGeodesic_reverse hh),fun hh => ha (preGeodesic_reverse hh)⟩

/-- The uniqueness of the length-two route through v says precisely that its
endpoints are more than two steps apart in the graph obtained by deleting v. -/
theorem preGeodesic_iff_deleted_distance {V : Type*} {G : SimpleGraph V} {v : V}
    (hconn : (deleted G v).Connected) (a b : Remaining v)
    (ha : G.Adj a v) (hb : G.Adj v b) :
    PreGeodesic G a v b ↔ 2 < (deleted G v).dist a b := by
  let H := deleted G v
  have hd : 2 < H.dist a b ↔ 2 < H.edist a b := by
    rw [← (hconn a b).coe_dist_eq_edist]
    exact_mod_cast Iff.rfl
  rw [hd,H.two_lt_edist_iff]
  constructor
  · rintro ⟨hn,_,_,hab,hu⟩
    refine ⟨fun h => hn (congrArg Subtype.val h),hab,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro w hw
    obtain ⟨haw,hbw⟩ := H.mem_commonNeighbors.mp hw
    exact w.property (hu w haw hbw.symm)
  · rintro ⟨hn,hab,hE⟩
    refine ⟨fun h => hn (Subtype.ext h),ha,hb,hab,?_⟩
    intro w haw hwb
    by_contra hw
    have hm : (⟨w,hw⟩ : Remaining v) ∈ H.commonNeighbors a b :=
      H.mem_commonNeighbors.mpr ⟨haw,hwb.symm⟩
    rw [hE] at hm
    exact hm

/-- Alternating shortest paths in the punctured graph have a common vertex. -/
def AlternatingMeet {W : Type*} (H : SimpleGraph W) (z : Fin 8 → W) : Prop :=
  ∀ a b c e : Fin 8, a < b → b < c → c < e →
    ∃ p : W, H.dist (z a) (z c) = H.dist (z a) p + H.dist p (z c) ∧
      H.dist (z b) (z e) = H.dist (z b) p + H.dist p (z e)

private abbrev swap : Equiv.Perm (Fin 8) := @finAddFlip 4 4

/-- Given any ordering π of the eight endpoint labels, the actual geodesics
induce an abstract matching for the deletion distances in that order. -/
theorem matchingOfFour {V : Type*} {G : SimpleGraph V} {v : V}
    (hconn : (deleted G v).Connected)
    (f : Fin 8 → Remaining v) (hf : Function.Injective f)
    (hgeo : ∀ i : Fin 4, Geodesic G (f (Fin.castAdd 4 i)) v (f (Fin.natAdd 4 i)))
    (π : Equiv.Perm (Fin 8)) (D : FourCore.MetricData)
    (hD : ∀ i j, D.d i j = (deleted G v).dist (f (π i)) (f (π j))) :
    Nonempty (FourCore.Matching D) := by
  have hs : Function.Involutive swap := by
    change ∀ i : Fin 8, swap (swap i) = i
    decide
  have hfree : ∀ i, swap i ≠ i := by decide
  have hg (i : Fin 8) : Geodesic G (f i) v (f (swap i)) := by
    refine Fin.addCases (m:=4) (n:=4) (fun a => ?_) (fun b => ?_) i
    · have H : ∀ k : Fin 4, swap (Fin.castAdd 4 k) = Fin.natAdd 4 k := by decide
      rw [H]; exact hgeo a
    · have H : ∀ k : Fin 4, swap (Fin.natAdd 4 k) = Fin.castAdd 4 k := by decide
      rw [H]; exact geodesic_reverse (hgeo b)
  have hadj (i : Fin 8) : G.Adj v (f i) := (hg i).1.2.1.symm
  let m := fun i => π.symm (swap (π i))
  have hpi (i) : π (m i) = swap (π i) := π.apply_symm_apply _
  have hiff (i j : Fin 8) := preGeodesic_iff_deleted_distance hconn
      (f (π i)) (f (π j)) (hadj _).symm (hadj _)
  refine ⟨⟨m,?_,?_,?_,?_⟩⟩
  · intro i
    dsimp only [m]
    rw [π.apply_symm_apply, hs, π.symm_apply_apply]
  · intro i hi
    exact hfree (π i) ((hpi i).symm.trans (congrArg π hi))
  · intro i
    rw [hD]
    apply (hiff i (m i)).1
    rw [hpi]
    exact (hg (π i)).1
  · intro i j hji hjm
    rw [hD]
    apply le_of_not_gt
    apply mt (hiff i j).2
    apply ((hg (π i)).2 (f (π j)) (hadj _) ?_ ?_).1
    · intro he
      exact hji (π.injective (hf (Subtype.ext he)))
    · intro he
      exact hjm (π.injective ((hf (Subtype.ext he)).trans (hpi i).symm))

/-- No four geodesics are possible whenever the neighbors, in their cyclic
boundary order, have the alternating shortest-path intersection property. -/
theorem no_four_of_boundary_order {V : Type*} {G : SimpleGraph V} {v : V}
    (hconn : (deleted G v).Connected)
    (horder : ∀ f : Fin 8 → Remaining v, Function.Injective f → (∀ i, G.Adj v (f i)) →
      ∃ π : Equiv.Perm (Fin 8), AlternatingMeet (deleted G v) (f ∘ π)) :
    ¬ FourThrough G v := by
  rintro ⟨g,hg,hgeo⟩
  have hadj (i : Fin 8) : G.Adj v (g i) := by
    refine Fin.addCases (m:=4) (n:=4) (fun a => ?_) (fun b => ?_) i
    · exact (hgeo a).1.2.1.symm
    · exact (hgeo b).1.2.2.1
  let f : Fin 8 → Remaining v := fun i => ⟨g i,(hadj i).ne'⟩
  have hf : Function.Injective f := fun i j h => hg (congrArg Subtype.val h)
  obtain ⟨π,hm⟩ := horder f hf hadj
  let H := deleted G v
  let D := FourCore.metricOfCrossingPaths (f ∘ π) H.dist
    (fun _ _ => H.dist_comm) (fun _ _ _ => hconn.dist_triangle) hm
  obtain ⟨M⟩ := matchingOfFour hconn f hf hgeo π D (fun _ _ => rfl)
  exact FourCore.no_four D M

end MO120814

namespace MO120814

/-- Jordan separation in purely graph-theoretic form: graph paths between
two alternating pairs of boundary vertices share a vertex. -/
def AlternatingPathsMeet {W : Type*} (H : SimpleGraph W) (z : Fin 8 → W) : Prop :=
  ∀ a b c e : Fin 8, a < b → b < c → c < e →
    ∀ (P : H.Walk (z a) (z c)) (Q : H.Walk (z b) (z e)),
      P.IsPath → Q.IsPath → ∃ x : W, x ∈ P.support ∧ x ∈ Q.support

private theorem shortest_split {W : Type*} {H : SimpleGraph W} (hc : H.Connected)
    {x y w : W} (p : H.Walk x y) (hp : p.length = H.dist x y) (hw : w ∈ p.support) :
    H.dist x y = H.dist x w + H.dist w y := by
  classical
  have h := congrArg SimpleGraph.Walk.length (p.take_spec hw)
  rw [SimpleGraph.Walk.length_append,hp] at h
  have h₁ := SimpleGraph.dist_le (p.takeUntil w hw)
  have h₂ := SimpleGraph.dist_le (p.dropUntil w hw)
  have h₃ : H.dist x y ≤ H.dist x w + H.dist w y := hc.dist_triangle
  omega

theorem alternatingMeet_of_paths {W : Type*} {H : SimpleGraph W} (hc : H.Connected)
    {z : Fin 8 → W} (h : AlternatingPathsMeet H z) : AlternatingMeet H z := by
  intro a b c e hab hbc hce
  obtain ⟨p,hp,hpd⟩ := hc.exists_path_of_dist (z a) (z c)
  obtain ⟨q,hq,hqd⟩ := hc.exists_path_of_dist (z b) (z e)
  obtain ⟨w,hpw,hqw⟩ := h a b c e hab hbc hce p q hp hq
  exact ⟨w,shortest_split hc p hpd hpw,shortest_split hc q hqd hqw⟩

theorem no_four_of_path_order {V : Type*} {G : SimpleGraph V} {v : V}
    (hconn : (deleted G v).Connected)
    (horder : ∀ f : Fin 8 → Remaining v, Function.Injective f → (∀ i, G.Adj v (f i)) →
      ∃ π : Equiv.Perm (Fin 8), AlternatingPathsMeet (deleted G v) (f ∘ π)) :
    ¬ FourThrough G v := by
  apply no_four_of_boundary_order hconn
  intro f hf h
  obtain ⟨π,hπ⟩ := horder f hf h
  exact ⟨π,alternatingMeet_of_paths hconn hπ⟩

end MO120814

namespace MO120814

/-- An arbitrary list of eight different incident vertices may be relabeled by
strictly increasing rotation rank. -/
theorem sort_incident {V : Type*} {G : SimpleGraph V} {v : V}
    (rank : Remaining v → ℕ)
    (hrank : ∀ a b : Remaining v, G.Adj v a → G.Adj v b → rank a = rank b → a = b)
    (f : Fin 8 → Remaining v) (hf : Function.Injective f) (h : ∀ i, G.Adj v (f i)) :
    ∃ π : Equiv.Perm (Fin 8), StrictMono (rank ∘ f ∘ π) := by
  let r : Fin 8 → ℕ := rank ∘ f
  let π := Tuple.sort r
  have hi : Function.Injective r := fun i j he => hf (hrank _ _ (h i) (h j) he)
  have hs := Tuple.monotone_sort r
  exact ⟨π,fun _ _ hab => lt_of_le_of_ne (hs hab.le)
    (fun he => hab.ne (π.injective (hi he)))⟩

/-- The graph-theoretic four-geodesic obstruction, with the precise local
topological input expressed solely as intersection of simple paths in rotation order. -/
theorem no_four_of_ranked_crossing {V : Type*} {G : SimpleGraph V} {v : V}
    (hconn : (deleted G v).Connected)
    (rank : Remaining v → ℕ)
    (hrank : ∀ a b : Remaining v, G.Adj v a → G.Adj v b → rank a = rank b → a = b)
    (meet : ∀ a b c e : Remaining v,
      G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v e →
      rank a < rank b → rank b < rank c → rank c < rank e →
      ∀ (P : (deleted G v).Walk a c) (Q : (deleted G v).Walk b e),
        P.IsPath → Q.IsPath → ∃ x, x ∈ P.support ∧ x ∈ Q.support) :
    ¬ FourThrough G v := by
  apply no_four_of_path_order hconn
  intro f hf h
  obtain ⟨π,hs⟩ := sort_incident rank hrank f hf h
  refine ⟨π,?_⟩
  intro a b c e hab hbc hce
  apply meet _ _ _ _ (h _) (h _) (h _) (h _) (hs hab) (hs hbc) (hs hce)

end MO120814

namespace MO120814
namespace EdgeBits
variable {V : Type*} [DecidableEq V]

private def delta (x a : V) : ZMod 2 := if x = a then 1 else 0

private def edge (a b x y : V) : ZMod 2 :=
  delta x a * delta y b + delta x b * delta y a

private theorem edge_symm (a b x y : V) : edge a b x y = edge a b y x := by
  unfold edge; ring

private theorem edge_supported {G : SimpleGraph V} {a b : V} (h : G.Adj a b)
    {x y : V} (hn : ¬G.Adj x y) : edge a b x y = 0 := by
  have h₁ : ¬(x=a ∧ y=b) := by rintro ⟨rfl,rfl⟩; exact hn h
  have h₂ : ¬(x=b ∧ y=a) := by rintro ⟨rfl,rfl⟩; exact hn h.symm
  by_cases hxa : x=a <;> by_cases hxb : x=b <;>
    by_cases hya : y=a <;> by_cases hyb : y=b <;> simp_all [edge,delta]

private theorem edge_sum [Fintype V] (a b x : V) :
    ∑ y, edge a b x y = delta x a + delta x b := by
  simp [edge,Finset.sum_add_distrib,delta]

/-- Mod-two incidence along the deleted walk. Each internal visit contributes
two to the row sum, including any repeated vertices of the walk. -/
private theorem deleted_walk_bits [Fintype V] {G : SimpleGraph V} {v : V}
    {a c : Remaining v} (P : (deleted G v).Walk a c) :
    ∃ D : V → V → ZMod 2, (∀ x y, D x y = D y x) ∧
      (∀ x y, ¬G.Adj x y → D x y = 0) ∧
      (∀ x, ∑ y, D x y = delta x (a:V) + delta x (c:V)) ∧
      ∀ x, (∀ t ∈ P.support, (t:V) ≠ x) → ∀ y, D x y = 0 := by
  induction P with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ _ => rfl,fun _ _ _ => rfl,?_,fun _ _ _ => rfl⟩
    intro x
    simp [CharTwo.add_self_eq_zero]
  | @cons a b c hab P ih =>
    obtain ⟨D,hs,hn,hr,ho⟩ := ih
    refine ⟨fun x y => edge (a:V) b x y + D x y,?_,?_,?_,?_⟩
    · intro x y; dsimp only; rw [edge_symm _ _ x y,hs x y]
    · intro x y h; dsimp only; rw [edge_supported (G:=G) (a:=(a:V)) (b:=(b:V)) hab h,hn _ _ h,zero_add]
    · intro x
      rw [Finset.sum_add_distrib,edge_sum,hr]
      abel_nf
      simp [show (2 : ZMod 2) = 0 by decide]
    · intro x hx y
      have ha := hx a (by simp)
      have hb := hx b (by simp [P.start_mem_support])
      have h : ∀ t ∈ P.support, (t:V) ≠ x := fun t ht => hx t (by simp [ht])
      simp [edge,delta,ha.symm,hb.symm,ho x h y]

end EdgeBits

/-- The closed walk consisting of P and the two spokes carries a mod-two
edge cycle. It is supported away from all other vertices of the deleted graph. -/
theorem cycle_bits {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    (a c : Remaining v) (_hac : a ≠ c) (ha : G.Adj v a) (hc : G.Adj v c)
    (P : (deleted G v).Walk a c) :
    ∃ B : V → V → ZMod 2, (∀ x y, B x y = B y x) ∧
      (∀ x y, ¬G.Adj x y → B x y = 0) ∧ (∀ x, ∑ y, B x y = 0) ∧
      (∀ u, B v u = (if u=(a:V) then 1 else 0) + (if u=(c:V) then 1 else 0)) ∧
      ∀ w : Remaining v, w ∉ P.support → ∀ u, B w u = 0 := by
  obtain ⟨D,hs,hn,hr,ho⟩ := EdgeBits.deleted_walk_bits P
  refine ⟨fun x y => D x y + EdgeBits.edge v a x y + EdgeBits.edge v c x y,?_,?_,?_,?_,?_⟩
  · intro x y; dsimp only; rw [hs x y,EdgeBits.edge_symm v a x y,EdgeBits.edge_symm v c x y]
  · intro x y h
    dsimp only
    rw [hn _ _ h,EdgeBits.edge_supported ha h,EdgeBits.edge_supported hc h]; simp
  · intro x
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hr,EdgeBits.edge_sum,EdgeBits.edge_sum]
    abel_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  · intro u
    have hv := ho v (fun t _ => t.property) u
    simp [EdgeBits.edge,EdgeBits.delta,hv,a.property.symm,c.property.symm]
  · intro w hw u
    have hh (t : Remaining v) (ht : t ∈ P.support) : (t:V) ≠ w :=
      fun he => hw (Subtype.ext he ▸ ht)
    have hwa : (w:V) ≠ a := fun he => hw (Subtype.ext he ▸ P.start_mem_support)
    have hwc : (w:V) ≠ c := fun he => hw (Subtype.ext he ▸ P.end_mem_support)
    simp [ho w hh u,EdgeBits.edge,EdgeBits.delta,w.property,hwa,hwc]

end MO120814

namespace MO120814
private theorem bit_same : ∀ a b : ZMod 2, a+b=0 → a=b := by decide
private theorem bit_impossible : ∀ i j k : ZMod 2, i+1+j=0 → i+k=0 → j=k → False := by decide

private theorem sum_spikes {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (a c : V) :
    (∑ w : V, if p w then
      (if w = a then (1 : ZMod 2) else 0) + (if w = c then 1 else 0) else 0) =
      (if p a then 1 else 0) + (if p c then 1 else 0) := by
  have he (w : V) : (if p w then
        (if w = a then (1 : ZMod 2) else 0) + (if w = c then 1 else 0) else 0) =
      (if w = a then (if p a then 1 else 0) else 0) +
      (if w = c then (if p c then 1 else 0) else 0) := by
    split_ifs <;> simp_all
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

private theorem transport {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {a c : Remaining v} (P : (deleted G v).Walk a c)
    (rank : V → V → ℕ) (B : V → V → ZMod 2) (s : V → ZMod 2)
    (outside : ∀ w : Remaining v, w ∉ P.support → ∀ u, B w u = 0)
    (face : ∀ x y, G.Adj x y → corner rank B s x y + corner rank B s y x = B x y)
    {b d : Remaining v} (Q : (deleted G v).Walk b d)
    (dis : ∀ x, x ∈ Q.support → x ∉ P.support) : s b = s d := by
  induction Q with
  | nil => rfl
  | @cons x y z hxy q ih =>
    have hx : x ∉ P.support := dis x (by simp)
    have hy : y ∉ P.support := dis y (by simp)
    have h := face x y hxy
    simp [corner,outside x hx,outside y hy] at h
    exact (bit_same _ _ h).trans (ih fun w hw => dis w (by simp [hw]))

theorem crossing_of_bits {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    (rank : V → V → ℕ) (a b c d : Remaining v)
    (hb : G.Adj v b) (hd : G.Adj v d)
    (hab : rank v a < rank v b) (hbc : rank v b < rank v c) (hcd : rank v c < rank v d)
    (P : (deleted G v).Walk a c) (Q : (deleted G v).Walk b d)
    (B : V → V → ZMod 2) (s : V → ZMod 2)
    (central : ∀ u, B v u = (if u = (a:V) then 1 else 0) + (if u = (c:V) then 1 else 0))
    (outside : ∀ w : Remaining v, w ∉ P.support → ∀ u, B w u = 0)
    (face : ∀ x y, G.Adj x y → corner rank B s x y + corner rank B s y x = B x y) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  by_contra hn
  have dis : ∀ x, x ∈ Q.support → x ∉ P.support := fun x hx hp => hn ⟨x,hp,hx⟩
  have hbo := dis b Q.start_mem_support
  have hdo := dis d Q.end_mem_support
  have onhub (u : V) : corner rank B s v u = s v +
      ((if rank v a ≤ rank v u then 1 else 0) + (if rank v c ≤ rank v u then 1 else 0)) := by
    unfold corner
    simp_rw [central]
    rw [sum_spikes (fun x => rank v x ≤ rank v u)]
  have hz : (1 : ZMod 2) + 1 = 0 := by decide
  have h1 := face b v hb.symm
  have h2 := face d v hd.symm
  rw [add_comm] at h1 h2
  rw [onhub] at h1 h2
  simp [corner,outside b hbo,hab.le,not_le.mpr hbc] at h1
  simp [corner,outside d hdo,(hab.trans (hbc.trans hcd)).le,hcd.le,hz] at h2
  exact bit_impossible _ _ _ h1 h2 (transport P rank B s outside face Q dis)
end MO120814

namespace MO120814
theorem no_four_spherical {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hconn : (deleted G v).Connected) (hs : Spherical G) : ¬ FourThrough G v := by
  classical
  obtain ⟨rank,hinj,hface⟩ := hs
  apply no_four_of_ranked_crossing hconn (fun x => rank v x)
      (fun a b ha hb he => Subtype.ext (hinj _ _ _ ha hb he))
  intro a b c d ha hb hc hd hab hbc hcd P Q _ _
  have hac : a ≠ c := by
    rintro rfl
    exact (lt_asymm hab hbc)
  obtain ⟨B,hs,hn,hr,hv,ho⟩ := cycle_bits a c hac ha hc P
  obtain ⟨s,he⟩ := hface B hs hn hr
  exact crossing_of_bits rank a b c d hb hd hab hbc hcd P Q B s hv ho he
end MO120814

namespace MO120814
namespace WitnessSurface

/-- Cyclic counterclockwise neighbor ranks from the integer-coordinate drawing. -/
def incidentRank : Vertex → Vertex → ℕ :=
  ![![9, 1, 9, 9, 9, 9, 0, 2], ![1, 9, 3, 9, 9, 9, 2, 0], ![9, 2, 9, 0, 4, 9, 3, 1], ![9, 9, 1, 9, 2, 9, 9, 0], ![9, 9, 2, 1, 9, 4, 3, 0], ![9, 9, 9, 9, 1, 9, 2, 0], ![5, 4, 3, 9, 2, 1, 9, 0], ![0, 1, 2, 3, 4, 5, 6, 9]]

abbrev Basis := Fin 11
/-- The nonspoke edges. Their associated fundamental cycles are triangles through 7. -/
def chord : Basis → Vertex × Vertex :=
  ![(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (0,6), (1,6), (2,6), (2,4), (4,6)]

def triangle (i : Basis) (x y : Vertex) : ZMod 2 :=
  let (a,b) := chord i
  if (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨ (x=a ∧ y=7) ∨ (x=7 ∧ y=a) ∨
      (x=b ∧ y=7) ∨ (x=7 ∧ y=b) then 1 else 0

/-- For the eight initial corners, the bit mask records the path from the
outer face in the dual tree of the eleven nonspoke edges. -/
def initial (i : Basis) (v : Vertex) : ZMod 2 :=
  if ((![0, 194, 960, 968, 1488, 1504, 0, 0] : Vertex → ℕ) v).testBit i then 1 else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem ranks_valid : ∀ v a b, graph.Adj v a → graph.Adj v b →
    incidentRank v a = incidentRank v b → a = b := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem triangle_laws : ∀ i : Basis,
    (∀ x, ∑ y, triangle i x y = 0) ∧
    (∀ x y, triangle i x y = triangle i y x) ∧
    (∀ x y, ¬graph.Adj x y → triangle i x y = 0) ∧
    (∀ j, triangle i (chord j).1 (chord j).2 = if j=i then 1 else 0) ∧
    (∀ x y, graph.Adj x y → corner incidentRank (triangle i) (initial i) x y +
      corner incidentRank (triangle i) (initial i) y x = triangle i x y) := by decide

private theorem chord_listing : ∀ x y : Vertex, x ≠ 7 → y ≠ 7 → graph.Adj x y →
    ∃ j, (x=(chord j).1 ∧ y=(chord j).2) ∨ (x=(chord j).2 ∧ y=(chord j).1) := by decide

private theorem corner_linear {V I : Type*} [Fintype V] [Fintype I]
    (r : V → V → ℕ) (t : I → V → V → ZMod 2)
    (s : I → V → ZMod 2) (c : I → ZMod 2) (x y : V) :
    corner r (fun v w => ∑ i, c i * t i v w) (fun v => ∑ i, c i * s i v) x y =
      ∑ i, c i * corner r (t i) (s i) x y := by
  classical
  simp only [corner, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  apply congrArg ((∑ i, c i * s i x) + ·)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : r x w ≤ r x y <;> simp [h]

/-- The star at vertex 7 is a primal spanning tree. A cycle is determined by
its values on the other eleven edges, since its even-degree condition at
each rim vertex fixes the only incident spoke. -/
theorem spherical_witness : Spherical graph := by
  classical
  refine ⟨incidentRank,ranks_valid,?_⟩
  intro B hsym hzero heven
  let c : Basis → ZMod 2 := fun i => B (chord i).1 (chord i).2
  let D : Vertex → Vertex → ZMod 2 := fun v w => ∑ i, c i * triangle i v w
  have dsym (x y : Vertex) : D x y = D y x := by
    simp only [D, (fun i => (triangle_laws i).2.1 x y)]
  have dvanish {x y : Vertex} (h : ¬graph.Adj x y) : D x y = 0 := by
    simp [D, fun i => (triangle_laws i).2.2.1 x y h]
  have dchord (j : Basis) : D (chord j).1 (chord j).2 = B (chord j).1 (chord j).2 := by
    simp [D, fun i => (triangle_laws i).2.2.2.1 j, c]
  have onrim {x y : Vertex} (hx : x ≠ 7) (hy : y ≠ 7) : D x y = B x y := by
    by_cases h : graph.Adj x y
    · obtain ⟨j, H|H⟩ := chord_listing x y hx hy h
      · rw [H.1,H.2]; exact dchord j
      · rw [dsym, hsym x y,H.1,H.2]; exact dchord j
    · rw [dvanish h,hzero x y h]
  have deven (x : Vertex) : ∑ y, D x y = 0 := by
    simp only [D]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,fun i => (triangle_laws i).1 x]
  have onstar (x : Vertex) (hx : x ≠ 7) : D x 7 = B x 7 := by
    have mo : (∑ y ∈ Finset.univ.erase (7:Vertex), D x y) =
        ∑ y ∈ Finset.univ.erase (7:Vertex), B x y :=
      Finset.sum_congr rfl (fun y hy => onrim hx (Finset.ne_of_mem_erase hy))
    have hD := Finset.sum_erase_add Finset.univ (fun y => D x y) (Finset.mem_univ (7 : Vertex))
    have hB := Finset.sum_erase_add Finset.univ (fun y => B x y) (Finset.mem_univ (7 : Vertex))
    rw [deven, mo] at hD
    rw [heven] at hB
    exact add_left_cancel (hD.trans hB.symm)
  have equal : B = D := by
    funext x y; symm
    by_cases hy : y=7
    · subst y; by_cases hx : x=7
      · subst x; simp [dvanish graph.irrefl,hzero 7 7 graph.irrefl]
      · exact onstar _ hx
    · by_cases hx : x=7
      · subst x; rw [dsym, hsym]; exact onstar _ hy
      · exact onrim hx hy
  refine ⟨fun v => ∑ i, c i * initial i v, ?_⟩
  intro x y hxy
  rw [equal]
  change corner incidentRank (fun v w => ∑ i, c i * triangle i v w) _ x y +
     corner incidentRank (fun v w => ∑ i, c i * triangle i v w) _ y x = _
  rw [corner_linear,corner_linear,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [← mul_add,(triangle_laws i).2.2.2.2 x y hxy])

end WitnessSurface
end MO120814

open MO120814

theorem OMA.solution : type_of% @OMA.S_mo_120814.main := by
  constructor
  · refine ⟨8, graph, 7, 0, 3, ⟨by decide, WitnessSurface.spherical_witness,
        connected_after_deletion⟩, ?_, hub_geodesic⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact hub_degree
  · intro n G v hG
    have hconn : (deleted G v).Connected := by
      have hset : ((({v} : Finset (Fin n)) : Set (Fin n))ᶜ) = {x | x ≠ v} := by
        ext x
        change x ∉ ({v} : Finset (Fin n)) ↔ x ≠ v
        rw [Finset.mem_singleton]
      have hc := hG.2.2 ({v} : Finset (Fin n)) (by simp)
      rw [hset] at hc
      exact hc
    exact no_four_spherical hconn hG.2.1
