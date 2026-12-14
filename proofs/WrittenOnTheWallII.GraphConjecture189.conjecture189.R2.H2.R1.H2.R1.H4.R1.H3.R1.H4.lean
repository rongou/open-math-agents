import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Graph 189. Separator and degree decomposition by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    ¬com A → ¬com B → let clean := fun (C : Finset V) => (∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x=2 ∨ G.dist q x=2) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2)
    (clean A ∨ clean B) → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    ¬com A → ¬com B → let clean := fun (C : Finset V) => (∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x=2 ∨ G.dist q x=2) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2)
    ¬clean A → ¬clean B → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro cleanCase dirtyCase
  dsimp only [OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H4]
  intro V _ _ _ G _ hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb
  let clean := fun (C : Finset V) => (∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x=2 ∨ G.dist q x=2) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2)
  by_cases ca : clean A
  · exact cleanCase G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb (Or.inl ca)
  by_cases cb : clean B
  · exact cleanCase G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb (Or.inr cb)
  exact dirtyCase G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb ca cb

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1


-- Portions adapted from merged proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H3.R1.H2.lean (Apache-2.0).
-- Metric arguments also adapted from merged proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H3.lean (Apache-2.0).
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
-- A distant separator vertex bounds the opposite side. When the larger side exceeds
-- that bound, two separator rows and two contact rows bound its size and noncontacts.
-- The resulting marked paths join into a path within the near-spanning degree bound.
-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end
-- Source module Graph189R1Metric
section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hle : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hseg := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le hle] at hseg
  have hfirst := dist_le (p.take i)
  have hlast := dist_le (p.drop j)
  rw [Walk.take_length] at hfirst
  rw [Walk.drop_length] at hlast
  have ht1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have ht2 := hc.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega
private def closedIndicator (n : ℕ) : ℕ := if n ≤ 1 then 1 else 0
private def evenIndicator (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0
lemma dist_le_one_count [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    (∑ y : V, (if G.dist x y ≤ 1 then 1 else 0 : ℕ)) = G.degree x + 1 := by
  classical
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h)
    · rintro (rfl | h)
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le
  rw [he,Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _), card_neighborFinset_eq_degree]
section Five
variable (hc : G.Connected) (v : ℕ → V)
variable (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hg in
lemma profile_bounds (y : V) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j-i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j-i) ∧ j-i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h₁ := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h₂ := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h₃ := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h₂
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h₃
  rw [hg i j hi hj] at h₁ h₂ h₃
  omega
private lemma sum_evenIndicator [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (x : V) :
    ∑ y : V, evenIndicator (G.dist x y) ≤ G.secondSmallestDegree + 1 := by
  classical
  simpa only [evenIndicator,distEven,Finset.card_filter,Nat.even_iff] using hb x
include hc hg in
lemma low_bad_left [DecidableRel G.Adj]
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1)
    (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) : G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_bounds hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hpoint (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) <
      E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,hx0,h1,h2,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B x y + B (v 3) y + B (v 5) y) (g := fun y => E 0 y + E 1 y + E 2 y)
    (fun y _ => hpoint y) ⟨v 0,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  omega
include hc hg in
lemma exists_bad [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0)) (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧
      G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  by_contra hno
  have hpoint (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := fun h => hno ⟨y,h⟩
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h0 := hg 0 2 (by decide) (by decide)
    have h3 := hg 2 3 (by decide) (by decide)
    have h5 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B 0 y + B 5 y) (g := fun y => E 2 y + E 3 y)
    (fun y _ => hpoint y) ⟨v 2,Finset.mem_univ _,hstrict⟩
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  omega
include hc hg in
lemma five_low [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs : ∀ i ∈ ([0,2,3,5] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i)) :
    ∃ x, G.degree x < G.secondSmallestDegree ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  obtain ⟨x,hnear,hx2,hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  refine ⟨x,?_,hx2,hx3⟩
  rcases hnear with hn | hn
  · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
end Five
lemma five_hits_low [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i) :
    ∃ i ∈ ([0,2,3,5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x,hx,_,_⟩ := five_low hc v hg hb hs
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5-i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
          dsimp only [w]
          rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
          omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra h
    have h' := degree_pair (G := G) y x h
    omega
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hdist : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h' : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hdist : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn,h2,h3⟩
      exact hyx (bad y hn h2 h3).symm
    dsimp only [B,E,I,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ => hp y)
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  have hI (a : V) : ∑ y : V, I a y = 1 := by simp [I]
  simp only [Finset.sum_add_distrib,hB,hI] at ht
  have he2 := he 2
  have he3 := he 3
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega
section FiveEndpoint
variable [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hb hg in
lemma no_triangle_at_low_middle (hs : G.degree (v 2) < G.secondSmallestDegree) (z : V) :
    ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
  rintro ⟨h1,h2,h3⟩
  let w (i : ℕ) := if i = 2 then z else v i
  have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
      G.dist (v i) z = if i ≤ 2 then 2-i else i-2 := by
    have h01 := profile_bounds hc v hg z 0 1 (by decide) (by decide)
    have h03 := profile_bounds hc v hg z 0 3 (by decide) (by decide)
    have h14 := profile_bounds hc v hg z 1 4 (by decide) (by decide)
    have h34 := profile_bounds hc v hg z 3 4 (by decide) (by decide)
    have h15 := profile_bounds hc v hg z 1 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg z 3 5 (by decide) (by decide)
    norm_num1 at h01 h03 h14 h34 h15 h35
    interval_cases i <;> norm_num1 <;> simp only [if_true,if_false] <;> omega
  have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
    by_cases hi2 : i = 2
    · subst i
      by_cases hj2 : j = 2
      · subst j
        simp
      · have h := hz j hj hj2
        rw [SimpleGraph.dist_comm] at h
        simp only [w,if_pos rfl,if_neg hj2]
        rw [h,if_neg (by omega)]
    · by_cases hj2 : j = 2
      · subst j
        simpa only [w,if_pos rfl,if_neg hi2,if_pos hij] using hz i (by omega) hi2
      · simpa only [w,if_neg hi2,if_neg hj2] using hg i j hij hj
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb w hw
  have hne : v 2 ≠ w i := by
    by_cases hi2 : i = 2
    · subst i
      simp only [w,if_pos rfl]
      intro he
      rw [he,SimpleGraph.dist_self] at h2
      omega
    · have hi5 : i ≤ 5 := by simp at hi; omega
      simp only [w,if_neg hi2]
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi5
        rw [he,SimpleGraph.dist_self] at hh
        omega
  have h := degree_pair (G := G) _ _ hne
  omega
private lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1+1 ∧ d1 ≤ d0+1) (h12 : d1 ≤ d2+1 ∧ d2 ≤ d1+1)
    (h23 : d2 ≤ d3+1 ∧ d3 ≤ d2+1) (h34 : d3 ≤ d4+1 ∧ d4 ≤ d3+1)
    (h45 : d4 ≤ d5+1 ∧ d5 ≤ d4+1) (h05 : 5 ≤ d0+d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3+t) (h5 : d5 ≤ t+1) :
    closedIndicator d0 + closedIndicator d1 + closedIndicator d3 + closedIndicator t ≤
      evenIndicator d2 + evenIndicator d3 + evenIndicator d4 + evenIndicator d5 := by
  unfold closedIndicator evenIndicator
  split_ifs <;> omega
include hc hg hb in
lemma bad_right_middle (hs2 : G.degree (v 2) < G.secondSmallestDegree)
    (hs : ∀ i ∈ ([0,1,3] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i))
    (x : V) (hx5 : G.dist (v 5) x ≤ 1) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hp (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤
      E 2 y + E 3 y + E 4 y + E 5 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h34 := profile_bounds hc v hg y 3 4 (by decide) (by decide)
    have h45 := profile_bounds hc v hg y 4 5 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    norm_num1 at h01 h12 h23 h34 h45 h05
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h3
    have h5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
    exact right_cost _ _ _ _ _ _ _ ⟨h01.1,h01.2.1⟩ ⟨h12.1,h12.2.1⟩
      ⟨h23.1,h23.2.1⟩ ⟨h34.1,h34.2.1⟩ ⟨h45.1,h45.2.1⟩ h05.2.2
      (no_triangle_at_low_middle hc hb v hg hs2 y) (by omega) (by omega)
  have hstrict : B (v 0) (v 5) + B (v 1) (v 5) + B (v 3) (v 5) + B x (v 5) <
      E 2 (v 5) + E 3 (v 5) + E 4 (v 5) + E 5 (v 5) := by
    have h0 := hg 0 5 (by decide) (by decide)
    have h1 := hg 1 5 (by decide) (by decide)
    have h2 := hg 2 5 (by decide) (by decide)
    have h3 := hg 3 5 (by decide) (by decide)
    have h4 := hg 4 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at hx5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h1,h2,h3,h4,hx5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B (v 0) y + B (v 1) y + B (v 3) y + B x y)
    (g := fun y => E 2 y + E 3 y + E 4 y + E 5 y)
    (fun y _ => hp y) ⟨v 5,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have hs0 := hs 0 (by decide)
  have hs1 := hs 1 (by decide)
  have hs3 := hs 3 (by decide)
  omega
include hc hg hb in
lemma middle_cannot_be_low (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  have hs (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi
        rw [he,SimpleGraph.dist_self] at hh
        omega
    exact (degree_pair _ _ hne).resolve_left (by omega)
  obtain ⟨x,hn,h2,h3⟩ := exists_bad hc v hg hb (hs 0 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  have hx : G.degree x < G.secondSmallestDegree := by
    rcases hn with h | h
    · exact low_bad_left hc v hg hb (hs 3 (by decide) (by decide)) (hs 5 (by decide) (by decide)) x h h2 h3
    · refine bad_right_middle hc hb v hg hs2 ?_ x h h3
      intro i hi
      simp at hi
      exact hs i (by omega) (by omega)
  have hne : v 2 ≠ x := by
    intro he
    rw [he,SimpleGraph.dist_self] at h2
    omega
  have h := degree_pair (G := G) _ _ hne
  omega
include hc hg hb in
lemma geodesic_five_endpoints :
    G.degree (v 0) < G.secondSmallestDegree ∨ G.degree (v 5) < G.secondSmallestDegree := by
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb v hg
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact (middle_cannot_be_low hc hb v hg hl).elim
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact (middle_cannot_be_low hc hb w hw hl).elim
  · exact Or.inr hl
end FiveEndpoint
lemma five_endpoints [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
      G.dist (p.getVert i) (p.getVert j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have h := geodesic_five_endpoints hc hb p.getVert hg
  rw [p.getVert_zero,p.getVert_of_length_le (by omega : p.length ≤ 5)] at h
  exact h
lemma diameter_le_five [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) : G.diam ≤ 5 := by
  have hb' : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using hb
  by_contra! h
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 6) :
      G.dist (v i) (v j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have vne (i j : ℕ) (hi : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he
    have h := hg i j hi.le hj
    rw [he,SimpleGraph.dist_self] at h
    omega
  have h05 := five_endpoints hc hb' _ _ (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb' _ _ (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) _ _ (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) _ _ (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) _ _ (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) _ _ (vne 5 6 (by decide) (by decide))
  omega
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end
-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end
-- Source module Graph189LayerCover
section
open SimpleGraph Finset
namespace Graph189LayerCover
variable {V : Type*} [Fintype V]
noncomputable def layer (G : SimpleGraph V) (z : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist z v = n)
@[simp] theorem in_layer {G : SimpleGraph V} {z y : V} {n : ℕ} :
    y ∈ layer G z n ↔ G.dist z y = n := by classical simp [layer]
private theorem minimal_cover (A B : Finset V) (R : V → V → Prop)
    (hc : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    ∃ T ⊆ A, (∀ b ∈ B, ∃ a ∈ T, R a b) ∧
      ∀ a ∈ T, ∃ b ∈ B, R a b ∧ ∀ a' ∈ T, a' ≠ a → ¬ R a' b := by
  classical
  let covers (S : Finset V) := ∀ b ∈ B, ∃ a ∈ S, R a b
  let family := A.powerset.filter covers
  have ha : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hc⟩
  obtain ⟨T,hT,hmin⟩ := family.exists_min_image Finset.card ⟨A,ha⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hT
  have hsub' := mem_powerset.mp hsub
  refine ⟨T,hsub',hcovers,?_⟩
  intro a haT
  have missing : ¬ covers (T.erase a) := by
    intro h
    have hs : T.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a T).trans hsub'),h⟩
    exact (not_le_of_gt (card_erase_lt_of_mem haT)) (hmin _ hs)
  change ¬ (∀ b ∈ B, ∃ a' ∈ T.erase a, R a' b) at missing
  push Not at missing
  obtain ⟨b,hb,hprivate⟩ := missing
  obtain ⟨x,hx,hxb⟩ := hcovers b hb
  have hxa : x = a := by
    by_contra h
    exact hprivate x (mem_erase.mpr ⟨h,hx⟩) hxb
  exact ⟨b,hb,hxa ▸ hxb,fun a' ha' hdiff => hprivate a' (mem_erase.mpr ⟨hdiff,ha'⟩)⟩
omit [Fintype V] in
private theorem predecessor {G : SimpleGraph V} {z y : V} {d : ℕ}
    (h : G.dist z y = d+1) : ∃ p, G.dist z p = d ∧ G.Adj p y := by
  have hr : G.dist y z = d+1 := by rwa [dist_comm]
  have hpos : G.Reachable y z := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hpos.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at h
  | cons hy tail =>
    rename_i p
    have hlen' : tail.length = d := by rw [Walk.length_cons,hr] at hlen; omega
    have hle : G.dist z p ≤ d := by rw [dist_comm]; exact hlen' ▸ G.dist_le tail
    have ht := hy.diff_dist_adj (u := z)
    exact ⟨p,by omega,hy.symm⟩
omit [Fintype V] in
private theorem dist_two {G : SimpleGraph V} {x y q : V}
    (hne : x ≠ y) (hna : ¬G.Adj x y) (h1 : G.Adj x q) (h2 : G.Adj q y) :
    G.dist x y = 2 := by
  let w : G.Walk x y := .cons h1 (.cons h2 .nil)
  have hlo := w.reachable.one_lt_dist_of_ne_of_not_adj hne hna
  have hhi : G.dist x y ≤ 2 := G.dist_le w
  omega
omit [Fintype V] in
private theorem second_step {G : SimpleGraph V} (hc : G.Connected) (z y : V)
    (h : 2 ≤ G.dist z y) : ∃ b, G.dist z b = 2 ∧ G.dist z y = 2 + G.dist b y := by
  generalize hd : G.dist z y = d at h ⊢
  induction d using Nat.strong_induction_on generalizing y with
  | h d ih =>
    by_cases e : d=2
    · exact ⟨y,hd.trans e,by simp [e]⟩
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      obtain ⟨p,hp,hpy⟩ := predecessor hd
      obtain ⟨b,hb,split⟩ := ih m (by omega) p hp (by omega)
      have up := hc.dist_triangle (u:=b) (v:=p) (w:=y)
      rw [dist_eq_one_iff_adj.mpr hpy] at up
      have low := hc.dist_triangle (u:=z) (v:=b) (w:=y)
      exact ⟨b,hb,by omega⟩
theorem order_of_cover (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ layer G z 2, ∃ a ∈ R, G.Adj a b) :
    ∃ t ≤ R.card, t ≤ k+1 ∧ Fintype.card V ≤ 1+G.degree z+k+t*(k+1-t) := by
  classical
  obtain ⟨T,hTR,hTc,hTp⟩ := minimal_cover R (layer G z 2) G.Adj covers
  let port (a : V) : V := if h : a ∈ T then (hTp a h).choose else z
  have hp (a : V) (h : a ∈ T) : G.dist z (port a) = 2 ∧ G.Adj a (port a) ∧
      ∀ a' ∈ T, a' ≠ a → ¬ G.Adj a' (port a) := by
    simpa [port,h] using (hTp a h).choose_spec
  have hA (a : V) (h : a ∈ T) : G.dist z a = 1 := dist_eq_one_iff_adj.mpr (arms a (hTR h))
  let evenSet (a : V) := (univ.filter (fun v => Even (G.dist a v))).erase a
  have quota (a : V) : (evenSet a).card ≤ k := by
    have self : a ∈ univ.filter (fun v => Even (G.dist a v)) := by simp
    have bound := cap a
    change (univ.filter (fun v => Even (G.dist a v))).card ≤ k+1 at bound
    unfold evenSet
    rw [card_erase_of_mem self]
    omega
  have evenMem {a v : V} (n : a ≠ v) (ev : Even (G.dist a v)) : v ∈ evenSet a :=
    mem_erase.mpr ⟨Ne.symm n, mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  let F := univ.filter (fun v => 3 ≤ G.dist z v ∧ ¬ Even (G.dist z v))
  let W (a : V) := F.filter (fun c => c ∈ evenSet a)
  have cov : F ⊆ T.biUnion W := by
    intro c hcF
    obtain ⟨far,odd⟩ := (mem_filter.mp hcF).2
    obtain ⟨b,hb,hsplit⟩ := second_step hc z c (by omega)
    obtain ⟨a,ha,hab⟩ := hTc b (in_layer.mpr hb)
    have upper := hc.dist_triangle (u:=a) (v:=b) (w:=c)
    rw [dist_eq_one_iff_adj.mpr hab] at upper
    have lower := hc.dist_triangle (u:=z) (v:=a) (w:=c)
    have unit := hA a ha
    have distinct : a ≠ c := by rintro rfl; omega
    have even : Even (G.dist a c) := by rw [Nat.even_iff] at odd ⊢; omega
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hcF,evenMem distinct even⟩⟩
  have row (a : V) (ha : a ∈ T) : (W a).card + T.card ≤ k+1 := by
    let f (j : V) := if G.Adj a j then port j else j
    have hzj (j : V) (hj : j ∈ T) : G.dist z (f j) ≤ 2 := by
      by_cases h : G.Adj a j <;> simp [f,h,(hp j hj).1,hA j hj]
    have finj : Set.InjOn f ↑(T.erase a) := by
      intro j hj l hl hEq
      obtain ⟨_,hjT⟩ := mem_erase.mp hj
      obtain ⟨_,hlT⟩ := mem_erase.mp hl
      by_cases hjA : G.Adj a j <;> by_cases hlA : G.Adj a l <;> simp [f,hjA,hlA] at hEq
      · by_contra hne
        exact (hp l hlT).2.2 j hjT hne (hEq ▸ (hp j hjT).2.1)
      · have h1 := (hp j hjT).1; have h2 := hA l hlT; rw [hEq] at h1; omega
      · have h1 := (hp l hlT).1; have h2 := hA j hjT; rw [hEq] at h2; omega
      · exact hEq
    let E := (T.erase a).image f
    have heq : E.card = (T.erase a).card := card_image_of_injOn finj
    have hdis : Disjoint (W a) E := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have h1 := (mem_filter.mp (mem_filter.mp hx).1).2.1
      have h2 := hzj j (mem_erase.mp hj).2
      omega
    have incl : W a ∪ E ⊆ evenSet a := by
      intro x hx
      rcases mem_union.mp hx with hw|he
      · exact (mem_filter.mp hw).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        suffices hd : G.dist a (f j) = 2 by
          apply evenMem _ (by simp [hd])
          intro eq
          rw [← eq, SimpleGraph.dist_self] at hd
          omega
        by_cases haj : G.Adj a j
        · simp only [f,if_pos haj]
          have hza := hA a ha
          have hzj' := (hp j hj).1
          apply dist_two _ ((hp j hj).2.2 a ha hne.symm) haj (hp j hj).2.1
          rintro heq'; rw [heq'] at hza; omega
        · simp only [f,if_neg haj]
          exact dist_two hne.symm haj (dist_eq_one_iff_adj.mp (hA a ha)).symm
            (dist_eq_one_iff_adj.mp (hA j hj))
    have hcount := (card_le_card incl).trans (quota a)
    rw [card_union_of_disjoint hdis,heq] at hcount
    have he := card_erase_add_one ha
    omega
  have hsize : T.card ≤ k+1 := by
    rcases T.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    · have := row a ha; omega
  have farCount : F.card ≤ T.card*(k+1-T.card) := by
    calc F.card ≤ (T.biUnion W).card := card_le_card cov
         _ ≤ ∑ a ∈ T, (W a).card := card_biUnion_le
         _ ≤ ∑ _ ∈ T, (k+1-T.card) := sum_le_sum (fun a ha => by have := row a ha; omega)
         _ = T.card*(k+1-T.card) := by simp
  have all : (univ : Finset V) ⊆ (({z} ∪ G.neighborFinset z) ∪ evenSet z) ∪ F := by
    intro v hv
    by_cases same : v = z
    · subst v; simp
    by_cases adj : G.Adj z v
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset z v).mpr adj)))
    by_cases e : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_right _ (evenMem (Ne.symm same) e))
    have pos := (hc z v).one_lt_dist_of_ne_of_not_adj (Ne.symm same) adj
    exact mem_union_right _ (mem_filter.mpr ⟨hv,by rw [Nat.even_iff] at e; omega, e⟩)
  have one := card_union_le ({z} : Finset V) (G.neighborFinset z)
  have two := card_union_le ({z} ∪ G.neighborFinset z) (evenSet z)
  have three := card_union_le (({z} ∪ G.neighborFinset z) ∪ evenSet z) F
  have hcard := card_le_card all
  rw [card_univ] at hcard
  simp only [card_singleton,G.card_neighborFinset_eq_degree] at one
  exact ⟨T.card,card_le_card hTR,hsize,by have h := quota z; omega⟩
end Graph189LayerCover
end
-- Source module Graph189LayerCutoff
section
open SimpleGraph Finset
namespace Graph189LayerCutoff
variable {V : Type*} [Fintype V]
private theorem row_mono {a t k : ℕ} (hta : t ≤ a) (ha : 2*a ≤ k+1) :
    t*(k+1-t) ≤ a*(k+1-a) := by
  have ht : t ≤ k+1 := by omega
  have hak : a ≤ k+1 := by omega
  have hsum : a+t ≤ k+1 := by omega
  have h : 0 ≤ (a-t : ℤ) * ((k:ℤ)+1-a-t) :=
    mul_nonneg (by omega) (by omega)
  zify [ht, hak]
  nlinarith
theorem order_of_small_cover (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ R, G.Adj a b)
    (hs : 2*R.card ≤ k+1) :
    Fintype.card V ≤ 1+G.degree z+k+R.card*(k+1-R.card) := by
  obtain ⟨t, hta, _, horder⟩ := Graph189LayerCover.order_of_cover G hc z k cap R arms covers
  exact horder.trans (Nat.add_le_add_left (row_mono hta hs) _)
theorem order_of_small_degree (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (hs : 2*G.degree z ≤ k+1) :
    Fintype.card V ≤ 1+G.degree z+k+G.degree z*(k+1-G.degree z) := by
  classical
  have covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ G.neighborFinset z, G.Adj a b := by
    intro b hb
    have two := Graph189LayerCover.in_layer.mp hb
    obtain ⟨walk, hlen⟩ := (hc b z).exists_walk_length_eq_dist
    have hdist : G.dist b z = 2 := by rwa [dist_comm]
    rw [hdist] at hlen
    cases walk with
    | nil => simp at hlen
    | cons e walk =>
      rename_i a
      have hlen' : walk.length = 1 := by rw [Walk.length_cons] at hlen; omega
      have hle : G.dist z a ≤ 1 := by rw [dist_comm]; exact hlen' ▸ G.dist_le walk
      have had := e.diff_dist_adj (u := z)
      exact ⟨a, (G.mem_neighborFinset z a).mpr (dist_eq_one_iff_adj.mp (by omega)), e.symm⟩
  simpa only [G.card_neighborFinset_eq_degree] using
    (order_of_small_cover G hc z k cap (G.neighborFinset z)
      (fun a ha => (G.mem_neighborFinset z a).mp ha) covers (by simpa using hs))
end Graph189LayerCutoff
end
-- Source module Graph189HallDeficiency
section
open Finset
namespace Graph189ExteriorGap
variable {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
theorem hall_at_least (neighbors : L → Finset R) (s : ℕ) (small : s ≤ Fintype.card L)
    (hall : ∀ T : Finset L, T.card ≤ (T.biUnion neighbors).card + (Fintype.card L-s)) :
    ∃ U : Finset L, s ≤ U.card ∧ ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let d := Fintype.card L-s
  let choices := fun u : L => (neighbors u).disjSum (Finset.univ : Finset (Fin d))
  have full (T : Finset L) : T.card ≤ (T.biUnion choices).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have eq : T.biUnion choices = (T.biUnion neighbors).disjSum (Finset.univ : Finset (Fin d)) := by
      ext k
      cases k with
      | inl x => simp [choices]
      | inr y =>
        simp [choices]
        exact ⟨u,hu⟩
    rw [eq,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
    exact hall T
  obtain ⟨f,hf,acceptable⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp full
  let U := (Finset.univ : Finset L).filter (fun u => ∃ r : R, f u = Sum.inl r)
  have real (u : U) : ∃ r : R, f u.val = Sum.inl r := (Finset.mem_filter.mp u.property).2
  let g := fun u : U => (real u).choose
  have hg (u : U) : f u.val = Sum.inl (g u) := (real u).choose_spec
  have gi : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (hg u).trans ((congrArg Sum.inl eq).trans (hg v).symm)
  let D := (Finset.univ : Finset L) \ U
  have dummy (u : D) : ∃ i : Fin d, f u.val = Sum.inr i := by
    cases eq : f u.val with
    | inr j => exact ⟨j,rfl⟩
    | inl r => exact ((Finset.mem_sdiff.mp u.property).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,r,eq⟩)).elim
  let index := fun u : D => (dummy u).choose
  have di : Function.Injective index := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (dummy u).choose_spec.trans ((congrArg Sum.inr eq).trans (dummy v).choose_spec.symm)
  have cap := Fintype.card_le_of_injective index di
  change Fintype.card D ≤ Fintype.card (Fin d) at cap
  simp only [Fintype.card_coe,Fintype.card_fin] at cap
  have part := Finset.card_sdiff_add_card_inter (Finset.univ : Finset L) U
  simp only [Finset.univ_inter,Finset.card_univ] at part
  change D.card+U.card=Fintype.card L at part
  refine ⟨U,by dsimp [d] at cap; omega,⟨g,gi⟩,?_⟩
  intro u
  have spec := acceptable u.val
  rw [hg] at spec
  simpa [choices] using spec
theorem hall_on_dense_vertices (neighbors : L → Finset R) (s : ℕ)
    (U : Finset L) (size : U.card=s) (degree : ∀ u∈U, s ≤ (neighbors u).card) :
    ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let links := fun u : U => neighbors u.val
  have h (T : Finset U) : T.card ≤ (T.biUnion links).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have subset : links u ⊆ T.biUnion links := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨u,hu,hz⟩
    have small : T.card ≤ U.card := by simpa using T.card_le_univ
    exact (small.trans (size.le.trans (degree u.val u.property))).trans (Finset.card_le_card subset)
  obtain ⟨f,hi,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' links).mp h
  exact ⟨⟨f,hi⟩,good⟩
end Graph189ExteriorGap
end
-- Source module Graph189TraceClosurePublic
section
section
namespace Graph189
open SimpleGraph Finset
private theorem append_chain {V : Type*} {G : SimpleGraph V} {L R : List V}
    {a b : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (ha : L.getLast? = some a) (hb : R.head? = some b) (h : G.Adj a b) :
    (L ++ R).IsChain G.Adj := by
  apply hl.append hr
  intro x hx y hy
  rw [ha] at hx
  rw [hb] at hy
  have hax : a = x := by simpa using hx
  have hby : b = y := by simpa using hy
  exact hax ▸ hby ▸ h
private theorem reverse_chain {V : Type*} {G : SimpleGraph V} {L : List V}
    (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ h => h.symm)
private theorem split_at_pair {V : Type*} (l : List V) (i : ℕ) (hi : i + 1 < l.length) :
    ∃ P Q, l = P ++ l[i]'(by omega) :: l[i + 1] :: Q := by
  refine ⟨l.take i, l.drop (i + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons (by omega : i < l.length), List.drop_eq_getElem_cons hi]
private theorem trace_of_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} (l : List V)
    (hn : l.Nodup) (hc : l.IsChain G.Adj) (hall : ∀ z : V, z ∈ l) (hne : l ≠ []) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let p := Walk.ofSupport l hne hc
  have hs : p.support = l := Walk.support_ofSupport hne hc
  exact ⟨_, _, p, (Walk.IsPath.mk' (by rwa [hs])).isHamiltonian_of_mem (fun z => by
    rw [hs]
    exact hall z)⟩
private theorem trace_of_permuted_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V} {l W : List V}
    (hn : l.Nodup) (hall : ∀ z : V, z ∈ l) (h : W.Perm l) (hc : W.IsChain G.Adj)
    (x : V) : ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hm (z : V) : z ∈ W := h.mem_iff.mpr (hall z)
  exact trace_of_list W (h.nodup_iff.mpr hn) hc hm (List.ne_nil_of_mem (hm x))
private theorem augmented_chain_excluding {V : Type*} {G : SimpleGraph V} {l : List V}
    {x y : V} (hc : l.IsChain (G ⊔ edge x y).Adj) (h : x ∉ l ∨ y ∉ l) :
    l.IsChain G.Adj := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b P Q he
  have ha : a ∈ l := by rw [he]; simp
  have hb : b ∈ l := by rw [he]; simp
  have hab := List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he
  rcases hab with hab | hab
  · exact hab
  · have hr := (edge_adj x y a b).mp hab
    rcases hr.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (h.elim (fun hn => hn ha) (fun hn => hn hb)).elim
    · exact (h.elim (fun hn => hn hb) (fun hn => hn ha)).elim
private theorem repair_left {V : Type*} {G : SimpleGraph V} {L R : List V}
    {x y u v : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (hxu : G.Adj x u) (hyv : G.Adj y v)
    {P Q : List V} (hcut : L = P ++ u :: v :: Q) :
    ∃ W : List V, W.Perm (L ++ R) ∧ W.IsChain G.Adj := by
  let L₁ := P ++ [u]
  let L₂ := v :: Q
  have hl12 : L = L₁ ++ L₂ := by simpa [L₁,L₂,List.append_assoc] using hcut
  have hl₁ : L₁.IsChain G.Adj := (hl12 ▸ hl).left_of_append
  have hl₂ : L₂.IsChain G.Adj := (hl12 ▸ hl).right_of_append
  have hx₂ : L₂.getLast? = some x := by
    rw [hl12, List.getLast?_append_of_ne_nil _ (by simp [L₂])] at hx
    exact hx
  have hv₂ : L₂.head? = some v := by simp [L₂]
  have hrevH : L₂.reverse.head? = some x := by rwa [List.head?_reverse]
  have hrevL : L₂.reverse.getLast? = some v := by rwa [List.getLast?_reverse]
  have hlast : L₁.getLast? = some u := by simp [L₁]
  refine ⟨L₁ ++ (L₂.reverse ++ R), ?_, ?_⟩
  · apply (((List.reverse_perm L₂).append_right R).append_left L₁).trans
    exact List.Perm.of_eq ((List.append_assoc L₁ L₂ R).symm.trans
      (congrArg (· ++ R) hl12.symm))
  · have hjoin := append_chain (reverse_chain hl₂) hr hrevL hy hyv.symm
    apply append_chain hl₁ hjoin hlast _ hxu.symm
    simp [hrevH]
private theorem repair_right {V : Type*} {G : SimpleGraph V} {L R : List V}
    {x y u v : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (hxu : G.Adj x u) (hyv : G.Adj y v)
    {P Q : List V} (hcut : R = P ++ u :: v :: Q) :
    ∃ W : List V, W.Perm (L ++ R) ∧ W.IsChain G.Adj := by
  have hy' : R.reverse.getLast? = some y := by rwa [List.getLast?_reverse]
  have hx' : L.reverse.head? = some x := by rwa [List.head?_reverse]
  have hcut' : R.reverse = Q.reverse ++ v :: u :: P.reverse := by
    rw [hcut]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  obtain ⟨W, hW, hc⟩ :=
    repair_left (reverse_chain hr) (reverse_chain hl) hy' hx' hyv hxu hcut'
  refine ⟨W, hW.trans ?_, hc⟩
  rw [← List.reverse_append]
  exact List.reverse_perm _
private theorem split_closure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hd : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (P Q : List V) (hn : (P ++ x :: y :: Q).Nodup)
    (hc : (P ++ x :: y :: Q).IsChain (G ⊔ edge x y).Adj)
    (hall : ∀ z : V, z ∈ P ++ x :: y :: Q) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let L := P ++ [x]
  let R := y :: Q
  let l := L ++ R
  have hLRe : l = P ++ x :: y :: Q := by simp [l,L,R,List.append_assoc]
  rw [← hLRe] at hn hc hall
  have hno_x : x ∉ R := by
    intro h
    exact (List.nodup_append.mp hn).2.2 x (by simp [L]) x h rfl
  have hno_y : y ∉ L := by
    intro h
    exact (List.nodup_append.mp hn).2.2 y h y (by simp [R]) rfl
  have hl := augmented_chain_excluding (x := x) (y := y) hc.left_of_append (Or.inr hno_y)
  have hr := augmented_chain_excluding (x := x) (y := y) hc.right_of_append (Or.inl hno_x)
  have hx : L.getLast? = some x := by simp [L]
  have hy : R.head? = some y := by simp [R]
  have hLe : L ≠ [] := by simp [L]
  have hRe : R ≠ [] := by simp [R]
  let s := L.head hLe
  let t := R.getLast hRe
  have hs : L.head? = some s := List.head?_eq_some_head hLe
  have ht : R.getLast? = some t := List.getLast?_eq_some_getLast hRe
  have hst : l.head? = some s := by simp [l,hs]
  have htt : l.getLast? = some t := by simp [l,ht]
  by_cases hxt : G.Adj x t
  · apply trace_of_permuted_chain hn hall ((List.reverse_perm R).append_left L) _ x
    apply append_chain hl (reverse_chain hr) hx _ hxt
    rwa [List.head?_reverse]
  by_cases hys : G.Adj y s
  · apply trace_of_permuted_chain hn hall ((List.reverse_perm L).append_right R) _ x
    apply append_chain (reverse_chain hl) hr _ hy hys.symm
    rwa [List.getLast?_reverse]
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hn]
    have he : l.toFinset = univ := by ext z; simp [hall]
    simp [he]
  let I := Fin (l.length - 1)
  let u (i : I) : V := l[i.val]'(by have := i.isLt; omega)
  let v (i : I) : V := l[i.val+1]'(by have := i.isLt; omega)
  let S : Finset I := univ.filter fun i => G.Adj x (u i)
  let T : Finset I := univ.filter fun i => G.Adj y (v i)
  have hS : G.degree x ≤ S.card := by
    have hsub : G.neighborFinset x ⊆ S.image u := by
      intro z hz
      have hzx := (mem_neighborFinset G x z).mp hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall z)
      have hjlt : j < l.length - 1 := by
        by_contra! hh
        have hj' : j + 1 = l.length := by omega
        have hz : l[j] = t := by
          have hlne : l ≠ [] := List.ne_nil_of_mem (hall x)
          have hget : l.getLast hlne = t := List.getLast_of_getLast?_eq_some htt
          rw [List.getLast_eq_getElem] at hget
          have he : j = l.length - 1 := by omega
          exact he ▸ hget
        exact hxt (hz ▸ hzx)
      refine mem_image.mpr ⟨⟨j,hjlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact hzx
    exact (card_le_card hsub).trans card_image_le
  have hT : G.degree y ≤ T.card := by
    have hsub : G.neighborFinset y ⊆ T.image v := by
      intro z hz
      have hzy := (mem_neighborFinset G y z).mp hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall z)
      have hj0 : 0 < j := by
        by_contra! hh
        have he : j = 0 := by omega
        have hlne : l ≠ [] := List.ne_nil_of_mem (hall x)
        have hget : l.head hlne = s := List.head_of_head?_eq_some hst
        rw [List.head_eq_getElem] at hget
        subst j
        exact hys (hget ▸ hzy)
      have hjlt : j - 1 < l.length - 1 := by omega
      let i : I := ⟨j - 1, hjlt⟩
      have hi : v i = l[j] := by
        change l[j - 1 + 1]'(by omega) = l[j]
        congr 1
        omega
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hzy⟩, hi⟩
    exact (card_le_card hsub).trans card_image_le
  have hpidx : P.length < l.length - 1 := by rw [hLRe]; simp
  let i₀ : I := ⟨P.length, hpidx⟩
  have hu₀ : u i₀ = x := by
    change (L ++ R)[P.length]'(by simp [L, R]) = x
    rw [List.getElem_append_left (by simp [L]), List.getElem_append_right le_rfl]
    simp
  have hv₀ : v i₀ = y := by
    change (L ++ R)[P.length + 1]'(by simp [L, R]) = y
    rw [List.getElem_append_right (by simp [L])]
    simp [L, R]
  have hout : i₀ ∉ S ∪ T := by
    simp [S,T,hu₀,hv₀]
  have hcap : (S ∪ T).card < l.length - 1 := by
    have hne : S ∪ T ≠ (univ : Finset I) := fun h => hout (h ▸ mem_univ _)
    have hh := card_lt_card (ssubset_univ_iff.mpr hne)
    simpa [I] using hh
  obtain ⟨i, hiS, hiT⟩ : ∃ i, i ∈ S ∧ i ∈ T := by
    by_contra! h
    have hdis : Disjoint S T := disjoint_left.mpr h
    have hcard := card_union_of_disjoint hdis
    omega
  have hxu : G.Adj x (u i) := (mem_filter.mp hiS).2
  have hyv : G.Adj y (v i) := (mem_filter.mp hiT).2
  have hin : i.val ≠ P.length := by
    intro h
    have hi0 : i = i₀ := Fin.ext h
    exact hout (mem_union_left _ (hi0 ▸ hiS))
  have hit := i.isLt
  have hLv : L.length = P.length + 1 := by simp [L]
  rcases lt_or_gt_of_ne hin with hbefore | hafter
  · have hixy : i.val + 1 < L.length := by omega
    obtain ⟨A,B,hAB⟩ := split_at_pair L i.val hixy
    have hu : u i = L[i.val]'(by omega) := List.getElem_append_left (by omega)
    have hv : v i = L[i.val+1] := List.getElem_append_left hixy
    rw [← hu, ← hv] at hAB
    obtain ⟨W, hw, hWc⟩ := repair_left hl hr hx hy hxu hyv hAB
    exact trace_of_permuted_chain hn hall hw hWc x
  · let j := i.val - L.length
    have hlen' : l.length = L.length + R.length := List.length_append
    have hj : j + 1 < R.length := by dsimp [j]; omega
    obtain ⟨A,B,hAB⟩ := split_at_pair R j hj
    have hu : u i = R[j]'(by omega) := List.getElem_append_right (by omega)
    have hv : v i = R[j+1] := by
      unfold v
      change (L ++ R)[i.val+1] = R[j+1]
      rw [List.getElem_append_right (by omega)]
      congr 1
      dsimp [j]
      omega
    rw [← hu, ← hv] at hAB
    obtain ⟨W, hw, hWc⟩ := repair_right hl hr hx hy hxu hyv hAB
    exact trace_of_permuted_chain hn hall hw hWc x
theorem traceable_of_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (_hne : x ≠ y) (_hxy : ¬ G.Adj x y)
    (hd : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (hpath : ∃ a b : V, ∃ p : (G ⊔ edge x y).Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a,b,p,hp⟩ := hpath
  let l := p.support
  have hn := hp.isPath.support_nodup
  have hall := hp.mem_support
  have hc := p.isChain_adj_support
  by_cases hG : l.IsChain G.Adj
  · exact trace_of_list l hn hG hall p.support_ne_nil
  obtain ⟨i, hi, hbad⟩ := List.exists_not_getElem_of_not_isChain hG
  obtain ⟨P,Q,he⟩ := split_at_pair l i hi
  have hu : (G ⊔ edge x y).Adj l[i] l[i+1] :=
    List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he
  rcases hu with h | h
  · exact (hbad h).elim
  have hh := (edge_adj x y _ _).mp h
  rcases hh.1 with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy] at he
    exact split_closure hd P Q (he ▸ hn) (he ▸ hc) (he ▸ hall)
  · rw [hx,hy] at he
    have hc' : l.IsChain (G ⊔ edge y x).Adj := by simpa only [edge_comm y x] using hc
    exact split_closure (by omega) P Q (he ▸ hn) (he ▸ hc') (he ▸ hall)
end Graph189
end
end
-- Source module Graph189ExteriorGap
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem gap_length_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  have rlen := longest r (Walk.IsPath.mk' (by rwa [rs]))
  have lhs := r.length_support
  have rhs := p.length_support
  rw [rs] at lhs
  rw [split] at rhs
  simp only [L,List.length_append] at lhs rhs
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ContactIntervals
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem prefix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := gap_length_of_detour p hp longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem suffix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := gap_length_of_detour p hp longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
theorem interval_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := gap_length_of_detour p hp longest _ _ _ split q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
end Graph189ExteriorGap
end
-- Source module Graph189MatchedOrder
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
def ExteriorRoute (p : G.Walk x y) (a b : V) (k : ℕ) : Prop :=
  ∃ q : G.Walk a b, q.IsPath ∧ List.Disjoint q.support p.support ∧ k ≤ q.support.length
theorem card_outside_add_path [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (W : Finset V) (outside : ∀ z∈W, z∉p.support) :
    W.card+p.support.length ≤ Fintype.card V := by
  have dis : Disjoint W p.support.toFinset := Finset.disjoint_left.mpr (by
    intro z hz h
    exact outside z hz (List.mem_toFinset.mp h))
  have bound := (W ∪ p.support.toFinset).card_le_univ
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup hp.support_nodup] at bound
  exact bound
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem route_of_induced_hamilton (p : G.Walk x y) (K : Finset V)
    (outside : ∀ z∈K, z∉p.support) {a b : K}
    {q : (G.induce (K : Set V)).Walk a b} (hq : q.IsHamiltonian) :
    ExteriorRoute p a.val b.val K.card := by
  let e := SimpleGraph.Embedding.induce (G := G) (K : Set V)
  let r := q.map e.toHom
  refine ⟨r, hq.isPath.map e.injective, ?_, ?_⟩
  · rw [List.disjoint_left]
    intro z hz hp
    change z∈(q.map e.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact outside w.val w.property hp
  · change K.card≤(q.map e.toHom).support.length
    rw [Walk.support_map,List.length_map,hq.length_support]
    simp
end Graph189ExteriorGap
end
-- Source module Graph189VertexMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem vertex_positions_equiv (p : G.Walk x y) (M : Finset V) (onPath : ∀ z∈M, z∈p.support) :
    ∃ marks : Finset (Fin p.support.length), ∃ e : marks ≃ M,
      ∀ i : marks, p.support[i.val.val]=(e i).val := by
  classical
  let pos (u : M) : Fin p.support.length :=
    ⟨p.support.idxOf u.val,List.idxOf_lt_length_iff.mpr (onPath u.val u.property)⟩
  have eval (u : M) : p.support[(pos u).val] = u.val := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (onPath u.val u.property))
  have inj : Function.Injective pos := by
    intro a b h
    apply Subtype.ext
    calc
      a.val = p.support[(pos a).val] := (eval a).symm
      _ = p.support[(pos b).val] := by rw [h]
      _ = b.val := eval b
  let marks := M.attach.image pos
  let embed (u : M) : marks := ⟨pos u, Finset.mem_image.mpr ⟨u,Finset.mem_attach _ _,rfl⟩⟩
  have bij : Function.Bijective embed := by
    constructor
    · intro a b eq
      exact inj (congrArg Subtype.val eq)
    · intro i
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp i.property
      exact ⟨u,Subtype.ext eq⟩
  let e := Equiv.ofBijective embed bij
  refine ⟨marks,e.symm,?_⟩
  intro i
  have posEq : pos (e.symm i)=i.val := congrArg Subtype.val (e.apply_symm_apply i)
  have value := eval (e.symm i)
  rwa [posEq] at value
end Graph189ExteriorGap
end
-- Source module Graph189BoundaryMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
private theorem closed_mem_end {W : Type*} {H : SimpleGraph W} {S : Set W} {a b : W}
    (closed : ∀ u∈S, ∀ v, H.Adj u v → v∈S) (walk : H.Walk a b) (ha : a∈S) : b∈S := by
  induction walk with
  | nil => exact ha
  | cons h q ih => exact ih (closed _ ha _ h)
omit [Fintype V] in
theorem matching_at_buffered_boundary (P K F : Finset V) (apart : Disjoint P K)
    (fP : Disjoint F P) (fK : Disjoint F K)
    (boundary : ∀ u∈K, ∀ v∉K, G.Adj u v → v∈P ∨ v∈F)
    {s : ℕ} (smallP : s ≤ P.card) (smallK : s ≤ K.card)
    (connected : ∀ cut : Finset V, cut.card < s+F.card → (G.induce {u : V | u∉cut}).Connected) :
    ∃ A : Finset V, A⊆P ∧ s ≤ A.card ∧ ∃ f : A ↪ K, ∀ u, G.Adj u.val (f u).val := by
  classical
  let links := fun u : P => K.attach.filter (fun v => G.Adj u.val v.val)
  have hall (T : Finset P) : T.card ≤ (T.biUnion links).card+(Fintype.card P-s) := by
    let A := T.image (fun u : P => u.val)
    let N := T.biUnion links
    let B := N.image (fun v : K => v.val)
    let base := (P \ A) ∪ B
    let cut := base ∪ F
    have aP : A⊆P := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact u.property
    have bK : B⊆K := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
      exact v.property
    have ca : A.card=T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have cb : B.card=N.card := Finset.card_image_of_injective _ Subtype.val_injective
    have tP : T.card ≤ P.card := by simpa using T.card_le_univ
    by_contra! bad
    change (T.biUnion links).card+(Fintype.card P-s) < T.card at bad
    change N.card+(Fintype.card P-s) < T.card at bad
    simp only [Fintype.card_coe] at bad
    have shortBase : base.card < s := by
      have bound := Finset.card_union_le (P \ A) B
      rw [Finset.card_sdiff_of_subset aP,ca,cb] at bound
      change ((P \ A) ∪ B).card < s
      omega
    have short : cut.card < s+F.card := (Finset.card_union_le base F).trans_lt (Nat.add_lt_add_right shortBase _)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (K \ B).card by
      rw [Finset.card_sdiff_of_subset bK,cb]
      omega)
    obtain ⟨vK,vB⟩ := Finset.mem_sdiff.mp hv
    have uA : u.val∈A := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have uSafe : u.val∉cut := by
      intro h
      rcases Finset.mem_union.mp h with core | barrier
      · rcases Finset.mem_union.mp core with h | h
        · exact (Finset.mem_sdiff.mp h).2 uA
        · exact Finset.disjoint_left.mp apart u.property (bK h)
      · exact Finset.disjoint_left.mp fP barrier u.property
    have vSafe : v∉cut := by
      intro h
      rcases Finset.mem_union.mp h with core | barrier
      · rcases Finset.mem_union.mp core with h | h
        · exact Finset.disjoint_left.mp apart (Finset.mem_sdiff.mp h).1 vK
        · exact vB h
      · exact Finset.disjoint_left.mp fK barrier vK
    let H := G.induce {z : V | z∉cut}
    let S : Set {z : V // z∉cut} := {z | z.val∈K}
    have closed : ∀ z∈S, ∀ w, H.Adj z w → w∈S := by
      intro z zk w edge
      change z.val∈K at zk
      change w.val∈K
      by_contra wk
      have ambient : G.Adj z.val w.val := edge
      have wp : w.val∈P := (boundary z.val zk w.val wk ambient).resolve_right
        (fun barrier => w.property (Finset.mem_union_right _ barrier))
      have wa : w.val∈A := by
        by_contra no
        exact w.property (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨wp,no⟩)))
      obtain ⟨t,ht,teq⟩ := Finset.mem_image.mp wa
      let zk' : K := ⟨z.val,zk⟩
      have hit : zk'∈N := Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _,show G.Adj t.val z.val by rw [teq]; exact ambient.symm⟩⟩
      exact z.property (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨zk',hit,rfl⟩)))
    obtain ⟨walk⟩ := (connected cut short).preconnected ⟨v,vSafe⟩ ⟨u.val,uSafe⟩
    have uk := closed_mem_end (S := S) closed walk (show (⟨v,vSafe⟩ : {z : V // z∉cut})∈S from vK)
    exact Finset.disjoint_left.mp apart u.property uk
  obtain ⟨U,wide,f,acceptable⟩ := hall_at_least links s (by simpa using smallP) hall
  let A := U.image (fun u : P => u.val)
  have fromA (z : A) : ∃ u : U, u.val.val=z.val := by
    obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨t,ht⟩,eq⟩
  let pick := fun z : A => (fromA z).choose
  have pickEq (z : A) : (pick z).val.val=z.val := (fromA z).choose_spec
  have pi : Function.Injective pick := by
    intro z w h
    apply Subtype.ext
    exact (pickEq z).symm.trans ((congrArg (fun u : U => u.val.val) h).trans (pickEq w))
  let assign := (⟨pick,pi⟩ : A ↪ U).trans f
  refine ⟨A,?_,?_,assign,?_⟩
  · intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    exact t.property
  · simpa [A,Finset.card_image_of_injective _ Subtype.val_injective] using wide
  · intro z
    have adj := (Finset.mem_filter.mp (acceptable (pick z))).2
    change G.Adj (pick z).val.val (assign z).val at adj
    rwa [pickEq] at adj
omit [Fintype V] in
theorem matching_at_component_boundary (P K : Finset V) (apart : Disjoint P K)
    (boundary : ∀ u∈K, ∀ v∉K, G.Adj u v → v∈P)
    {s : ℕ} (smallP : s ≤ P.card) (smallK : s ≤ K.card)
    (connected : ∀ cut : Finset V, cut.card < s → (G.induce {u : V | u∉cut}).Connected) :
    ∃ A : Finset V, A⊆P ∧ s ≤ A.card ∧ ∃ f : A ↪ K, ∀ u, G.Adj u.val (f u).val := by
  apply matching_at_buffered_boundary P K ∅ apart (by simp) (by simp)
    (fun u hu v hv e => Or.inl (boundary u hu v hv e)) smallP smallK
  simpa using connected
end Graph189ExteriorGap
end
-- Source module Graph189DistanceLayers
section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
end Graph189LowDegreeTwo
end
-- Source module Graph189FanCycle
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} {G : SimpleGraph V}
private def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b
private lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
private lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)
private lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    ∃ x, ∃ Q : G.Walk x x, Q.IsCycle ∧ Q.length = c.length := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_some_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega
private lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl
private lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
private theorem rotate_low {low : V} {first : V} {T : List V}
    (nd : (low :: first :: T).Nodup) (ch : (low :: first :: T).IsChain G.Adj)
    (maximal : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ (low :: first :: T).length)
    {w : V} (ew : G.Adj low w) (diff : w ≠ first) :
    ∃ L : List V, L.Perm (low :: first :: T) ∧ L.IsChain G.Adj ∧
      L.head? ≠ some low ∧ L.getLast? ≠ some low := by
  classical
  have mem : w ∈ T := by
    by_contra h
    have outside : w ∉ low :: first :: T := by simp [ew.ne.symm,diff,h]
    have ext := maximal (w :: low :: first :: T) (nd.cons outside)
      (List.IsChain.cons_of_ne_nil (by simp) ch ew.symm)
    simp at ext
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  let S := low :: first :: A
  let R := w :: B
  change (S ++ R).Nodup at nd
  change (S ++ R).IsChain _ at ch
  have rev : S.reverse.IsChain G.Adj := List.isChain_reverse.mpr
    (ch.left_of_append.imp fun _ _ e => e.symm)
  have chain : (S.reverse ++ R).IsChain G.Adj := by
    apply rev.append ch.right_of_append
    intro a ha b hb
    have av : low = a := by simpa [S] using ha
    have bv : w = b := by simpa [R] using hb
    exact av ▸ bv ▸ ew
  have outside : low ∉ (first :: A) ++ R := (List.nodup_cons.mp nd).1
  have head : (S.reverse ++ R).head? ≠ some low := by
    intro h
    rw [List.head?_append_of_ne_nil _ (by simp [S]),List.head?_reverse] at h
    have last : (first :: A).getLast? = some low := by simpa [S] using h
    exact outside (List.mem_append_left _ (List.mem_of_getLast? last))
  have last : (S.reverse ++ R).getLast? ≠ some low := by
    intro h
    have lastR : R.getLast? = some low := by simpa [R,List.getLast?_append] using h
    exact outside (List.mem_append_right _ (List.mem_of_getLast? lastR))
  exact ⟨_,(List.reverse_perm S).append_right R,chain,head,last⟩
variable [Fintype V] [DecidableEq V]
theorem longest_high_ends [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ 3 ≤ l.length ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low ∧
      ∀ t : List V, t.Nodup → t.IsChain G.Adj → t.length ≤ l.length := by
  classical
  have count : 1 < (G.neighborFinset low).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp count
  have ea := (G.mem_neighborFinset _ _).mp hu
  have eb := (G.mem_neighborFinset _ _).mp hv
  let Good := fun n => ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  have nd3 : [u,low,v].Nodup := by simp [ea.ne.symm,eb.ne,uv]
  have base : Good 3 := ⟨[u,low,v],nd3,by simpa using And.intro ea.symm eb,rfl⟩
  obtain ⟨L,nd,ch,sz⟩ := Nat.findGreatest_spec (by simpa using nd3.length_le_card) base
  have maximal (t : List V) (tn : t.Nodup) (tc : t.IsChain G.Adj) : t.length ≤ L.length := by
    rw [sz]; exact Nat.le_findGreatest tn.length_le_card (show Good t.length from ⟨t,tn,tc,rfl⟩)
  have three := maximal _ nd3 (show [u,low,v].IsChain G.Adj by simpa using And.intro ea.symm eb)
  change 3 ≤ L.length at three
  have orient (A : List V) (perm : A.Perm L) (ac : A.IsChain G.Adj) (head : A.head? = some low) :
      ∃ t : List V, t.Perm L ∧ t.IsChain G.Adj ∧ t.head? ≠ some low ∧ t.getLast? ≠ some low := by
    cases A with
    | nil => simp at head
    | cons a A =>
      have ae : a = low := by simpa using head
      subst a
      cases A with
      | nil => have e := perm.length_eq; simp at e; omega
      | cons b T =>
        have bound (t : List V) (ht : t.Nodup) (hc : t.IsChain G.Adj) := (maximal t ht hc).trans_eq perm.length_eq.symm
        have rotate (w : V) (hw : G.Adj low w) (dw : w ≠ b) :=
          rotate_low (perm.nodup_iff.mpr nd) ac bound hw dw
        obtain ⟨t,tt,tc,t0,t1⟩ := (show ∃ t : List V, t.Perm (low :: b :: T) ∧ t.IsChain G.Adj ∧
            t.head? ≠ some low ∧ t.getLast? ≠ some low from by
          by_cases e : u = b
          · exact rotate v eb (fun h => uv (e.trans h.symm))
          exact rotate u ea e)
        exact ⟨t,tt.trans perm,tc,t0,t1⟩
  obtain ⟨l,perm,chain,h0,h1⟩ : ∃ l : List V, l.Perm L ∧ l.IsChain G.Adj ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low := by
    by_cases h0 : L.head? = some low
    · exact orient L (.refl _) ch h0
    by_cases h1 : L.getLast? = some low
    · exact orient L.reverse (List.reverse_perm _) (List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)) (by simpa using h1)
    exact ⟨L,.refl _,ch,h0,h1⟩
  exact ⟨l,perm.nodup_iff.mpr nd,chain,three.trans_eq perm.length_eq.symm,h0,h1,
    fun t tn tc => (maximal t tn tc).trans_eq perm.length_eq.symm⟩
def leftMarks [DecidableRel G.Adj] (l : List V) (x : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj x (l.getD (j+1) x))
def rightMarks [DecidableRel G.Adj] (l : List V) (x y : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj (l.getD j x) y)
theorem endpoint_marks [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length) :
    G.degree (l.head hl_ne) ≤ (leftMarks (G:=G) l (l.head hl_ne)).card ∧
    G.degree (l.getLast hl_ne) ≤ (rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)).card := by
  classical
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  exact ⟨hS,hT⟩
theorem spanning_of_common_mark [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj) (h3 : 3 ≤ l.length)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length)
    (conn : G.Preconnected) {j : ℕ} (hjS : j ∈ leftMarks (G:=G) l (l.head hl_ne))
    (hjT : j ∈ rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  let n := Fintype.card V
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj q0 (l.getD (j+1) q0)) at hjS
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj (l.getD j q0) z) at hjT
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  have hall : ∀ w, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := conn q0 w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
    have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (d.snd :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (d.snd :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro y hy
      rw [hc'h] at hy
      simp at hy
      subst hy
      exact (d.adj).symm
    have := hmax _ hnd' hch'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hmn' : m = n := by
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, Finset.card_univ] at h2
    dsimp [m,n]
    omega
  obtain ⟨a,Q,hQ,size⟩ := cycle_of_list c hcnd hcyc (by rw [hperm.length_eq]; exact h3)
  exact ⟨a,Q,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hQ,size.trans (hperm.length_eq.trans hmn')⟩⟩
theorem small_cycle [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low)
    (conn : G.Preconnected) (high : ∀ v, v ≠ low → Fintype.card V ≤ 2 * G.degree v) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  obtain ⟨l,hlnd,hlch,h3,head,last,hmax⟩ := longest_high_ends low atLeastTwo
  let n := Fintype.card V
  have hl_ne : l ≠ [] := by rintro rfl; simp at h3
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  let S := leftMarks (G:=G) l q0
  let T := rightMarks (G:=G) l q0 z
  obtain ⟨hS,hT⟩ := endpoint_marks hl_ne hlnd hlch hmax
  change G.degree q0 ≤ S.card at hS
  change G.degree z ≤ T.card at hT
  have hmn : m ≤ Fintype.card V := hlnd.length_le_card
  have hdq := high q0 (fun eq => head ((List.head?_eq_some_head hl_ne).trans (congrArg some eq)))
  have hdz := high z (fun eq => last ((List.getLast?_eq_some_getLast hl_ne).trans (congrArg some eq)))
  obtain ⟨j, hjS, hjT⟩ : ∃ j, j ∈ S ∧ j ∈ T := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr hcon
    have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    change m ≤ Fintype.card V at hmn
    omega
  exact spanning_of_common_mark hl_ne hlnd hlch h3 hmax conn hjS hjT
end Graph189FanCycle
end
-- Source module Graph189TerminalLeafClosure
section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*}
def terminalAdj (G : SimpleGraph V) (u v : V) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl a, .inr leaf => a = (if leaf then v else u)
  | .inr leaf, .inl a => a = (if leaf then v else u)
  | .inr _, .inr _ => False
def terminalLeaves (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Bool) where
  Adj := terminalAdj G u v
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro a
    cases a with
    | inl a => exact G.irrefl
    | inr l => exact id
instance terminalDecidable (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    DecidableRel (terminalLeaves G u v).Adj := by
  intro a b
  cases a <;> cases b <;> simp only [terminalLeaves,terminalAdj] <;> infer_instance
theorem core_degree_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V) : G.degree z ≤ (terminalLeaves G u v).degree (.inl z) := by
  classical
  have inc : (G.neighborFinset z).image (Sum.inl : V → V ⊕ Bool) ⊆
      (terminalLeaves G u v).neighborFinset (.inl z) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    simp only [SimpleGraph.mem_neighborFinset] at hc ⊢
    exact hc
  have h := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)] at h
  exact h
theorem terminalLeaves_sup_edge (G : SimpleGraph V) (u v a b : V) :
    terminalLeaves (G ⊔ edge a b) u v =
      terminalLeaves G u v ⊔ edge (.inl a) (.inl b) := by
  ext x y
  cases x <;> cases y <;> simp [terminalLeaves,terminalAdj,SimpleGraph.edge_adj]
theorem leaf_traceable_of_core_edge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v a b : V) (hne : a≠b) (hab : ¬G.Adj a b)
    (degree : Fintype.card V + 1 ≤ G.degree a + G.degree b)
    (path : ∃ x y, ∃ p : (terminalLeaves (G ⊔ edge a b) u v).Walk x y, p.IsHamiltonian) :
    ∃ x y, ∃ p : (terminalLeaves G u v).Walk x y, p.IsHamiltonian := by
  rw [terminalLeaves_sup_edge] at path
  apply Graph189.traceable_of_sup_edge (G := terminalLeaves G u v) (x := .inl a) (y := .inl b)
  · exact fun h => hne (Sum.inl.inj h)
  · exact hab
  · have ha := core_degree_le G u v a
    have hb := core_degree_le G u v b
    simp only [Fintype.card_sum, Fintype.card_bool]
    omega
  · exact path
end Graph189TerminalLeafClosure
end
-- Source module Graph189LeafEndpoints
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} {G : SimpleGraph V} {u v : V}
theorem neighbor_of_leaf {y : V ⊕ Bool} {l : Bool}
    (h : (terminalLeaves G u v).Adj y (.inr l)) :
    y = .inl (if l then v else u) := by
  cases y with
  | inl y => exact congrArg Sum.inl h
  | inr y => exact False.elim h
theorem leaf_not_interior {a b : V ⊕ Bool} (p : (terminalLeaves G u v).Walk a b)
    (hp : p.IsPath) {i : ℕ} (hpos : 0 < i) (hbefore : i < p.length)
    {l : Bool} (atLeaf : p.getVert i = .inr l) : False := by
  have hi : i-1+1=i := by omega
  have left := p.adj_getVert_succ (i := i-1) (by omega)
  rw [hi,atLeaf] at left
  have right := (p.adj_getVert_succ hbefore).symm
  rw [atLeaf] at right
  have same : p.getVert (i-1) = p.getVert (i+1) :=
    (neighbor_of_leaf left).trans (neighbor_of_leaf right).symm
  have bad : i-1=i+1 := hp.getVert_injOn
      (show i-1 ≤ p.length by omega) (show i+1 ≤ p.length by omega) same
  omega
theorem hamiltonian_leaf_at_end [DecidableEq V] {a b : V ⊕ Bool}
    (p : (terminalLeaves G u v).Walk a b) (hp : p.IsHamiltonian) (l : Bool) :
    a = .inr l ∨ b = .inr l := by
  obtain ⟨i,hi⟩ := hp.getVert_surjective (Sum.inr l)
  by_cases hz : i=0
  · left
    simpa [hz] using hi
  by_cases small : i < p.length
  · exact False.elim (leaf_not_interior p hp.isPath (i := i) (Nat.pos_of_ne_zero hz) small hi)
  · right
    rwa [p.getVert_of_length_le (by omega)] at hi
end Graph189TerminalLeafClosure
end
-- Source module Graph189LeafStrip
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
private theorem strip_oriented
    (p : (terminalLeaves G u v).Walk (.inr false) (.inr true)) (hp : p.IsHamiltonian) :
    ∃ q : G.Walk u v, q.IsHamiltonian := by
  have nonnil : ¬p.Nil := Walk.not_nil_of_ne (by simp)
  have first : p.snd = .inl u := neighbor_of_leaf (p.adj_snd nonnil).symm
  have qnn : ¬p.tail.Nil := Walk.not_nil_of_ne (by rw [first]; simp)
  have last : p.tail.penultimate = .inl v := neighbor_of_leaf (p.tail.adj_penultimate qnn)
  let t := p.tail.dropLast
  have parts : (.inr false) :: (t.support ++ [.inr true]) = p.support := by
    rw [show t.support ++ [.inr true] = p.tail.support from Walk.support_dropLast_concat qnn]
    exact Walk.cons_support_tail nonnil
  have nd := hp.isPath.support_nodup
  rw [←parts] at nd
  have ndf := List.nodup_cons.mp nd
  have core : ∀ z∈t.support, ∃ w : V, z = Sum.inl w := by
    intro z hz
    cases z with
    | inl w => exact ⟨w,rfl⟩
    | inr l =>
      cases l
      · exact (ndf.1 (List.mem_append_left _ hz)).elim
      · exact (List.disjoint_left.mp ndf.2.disjoint hz (by simp)).elim
  let project : V ⊕ Bool → V := Sum.elim id (fun l => if l then v else u)
  let L := t.support.map project
  have hn : L ≠ [] := by simp [L, t.support_ne_nil]
  have chain : L.IsChain G.Adj := by
    apply (List.isChain_map project).2
    apply t.isChain_adj_support.imp_of_mem_imp
    intro a b ha hb hab
    obtain ⟨i,rfl⟩ := core a ha
    obtain ⟨j,rfl⟩ := core b hb
    exact hab
  have nodup : L.Nodup := by
    apply List.Nodup.map_on _ ndf.2.of_append_left
    intro a ha b hb h
    obtain ⟨i,rfl⟩ := core a ha
    obtain ⟨j,rfl⟩ := core b hb
    exact congrArg Sum.inl h
  have all (w : V) : w ∈ L := by
    have hw := hp.mem_support (.inl w)
    rw [←parts] at hw
    have hmem : Sum.inl w ∈ t.support := by simpa using hw
    exact List.mem_map.mpr ⟨.inl w,hmem,rfl⟩
  let q := Walk.ofSupport L hn chain
  have qs : q.support = L := Walk.support_ofSupport hn chain
  have qh : q.IsHamiltonian := (Walk.IsPath.mk' (by rwa [qs])).isHamiltonian_of_mem
    (fun w => by rw [qs]; exact all w)
  have hstart : L.head hn = u := by
    simp [L,List.head_map,t,project,first]
  have hfinish : L.getLast hn = v := by
    simp [L,List.getLast_map,t,project,last]
  exact ⟨q.copy hstart hfinish, fun w => by simpa [Walk.support_copy] using qh w⟩
theorem prescribed_of_leaf_traceable
    (path : ∃ x y, ∃ p : (terminalLeaves G u v).Walk x y, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨x,y,p,hp⟩ := path
  rcases hamiltonian_leaf_at_end p hp false with hx | hy
  · subst x
    rcases hamiltonian_leaf_at_end p hp true with hf | hy
    · simp at hf
    · subst y
      exact strip_oriented p hp
  · subst y
    rcases hamiltonian_leaf_at_end p hp true with hx | hf
    · subst x
      apply strip_oriented p.reverse
      intro w
      simpa using hp w
    · simp at hf
end Graph189TerminalLeafClosure
end
-- Source module Graph189PrescribedClosure
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
def oldEmbedding (G : SimpleGraph V) (u v : V) : G →g terminalLeaves G u v where
  toFun := Sum.inl
  map_rel' := fun h => h
theorem leaf_traceable_of_prescribed {p : G.Walk u v} (hp : p.IsHamiltonian) :
    ∃ x y, ∃ q : (terminalLeaves G u v).Walk x y, q.IsHamiltonian := by
  let h₁ : (terminalLeaves G u v).Adj (.inr false) (.inl u) := rfl
  let h₂ : (terminalLeaves G u v).Adj (.inl v) (.inr true) := rfl
  let q := Walk.cons h₁ ((p.map (oldEmbedding G u v)).concat h₂)
  have qs : q.support = Sum.inr false :: (p.support.map Sum.inl ++ [Sum.inr true]) := by
    simp [q,oldEmbedding]
    intro a ha
    rfl
  have mapped : (p.support.map (Sum.inl : V → V⊕Bool)).Nodup :=
    hp.isPath.support_nodup.map (fun _ _ h => Sum.inl.inj h)
  have nd : q.support.Nodup := by
    rw [qs]
    simp [List.nodup_append',mapped]
  refine ⟨_,_,q,(Walk.IsPath.mk' nd).isHamiltonian_of_mem ?_⟩
  intro w
  rw [qs]
  cases w with
  | inl z => simp [hp.mem_support z]
  | inr l => cases l <;> simp
theorem prescribed_of_sup_edge [Fintype V] [DecidableRel G.Adj] {a b : V}
    (distinct : a≠b) (missing : ¬G.Adj a b)
    (degree : Fintype.card V+1 ≤ G.degree a+G.degree b)
    (path : ∃ p : (G⊔edge a b).Walk u v, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨p,hp⟩ := path
  exact prescribed_of_leaf_traceable (leaf_traceable_of_core_edge G u v a b distinct missing degree
    (leaf_traceable_of_prescribed hp))
end Graph189TerminalLeafClosure
end
-- Source module Graph189PrescribedBatch
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prescribed_of_supergraph {G H : SimpleGraph V} [DecidableRel G.Adj] (incl : G ≤ H)
    (degree : ∀ a b, H.Adj a b → ¬G.Adj a b → Fintype.card V+1 ≤ G.degree a+G.degree b)
    {u v : V} (path : ∃ p : H.Walk u v, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  suffices all : ∀ J : SimpleGraph V, G ≤ J → J ≤ H → ∃ p : J.Walk u v, p.IsHamiltonian by
    exact all G le_rfl incl
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
    intro lower upper
    by_cases eq : J=H
    · subst J
      exact path
    have missing : ∃ a b, H.Adj a b ∧ ¬J.Adj a b := by
      by_contra! all
      exact eq (le_antisymm upper fun a b hab => all a b hab)
    obtain ⟨a,b,hab,hnot⟩ := missing
    have hEdge : edge a b ≤ H := by
      intro i j hij
      obtain ⟨h,_⟩ := (edge_adj a b i j).mp hij
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hab
      · exact hab.symm
    have strict : J < J⊔edge a b := by
      apply lt_of_le_of_ne le_sup_left
      intro same
      have key : (J⊔edge a b).Adj a b := Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab.ne⟩)
      exact hnot (same.symm ▸ key)
    apply prescribed_of_sup_edge hab.ne hnot _ (ih _ strict (lower.trans le_sup_left) (sup_le upper hEdge))
    exact (degree _ _ hab (fun h => hnot (lower h))).trans
      (Nat.add_le_add (degree_le_of_le (v := a) lower) (degree_le_of_le (v := b) lower))
theorem complete_prescribed (u v : V) (hne : u ≠ v) :
    ∃ p : (⊤ : SimpleGraph V).Walk u v, p.IsHamiltonian := by
  classical
  let M := ((Finset.univ.erase u).erase v).toList
  let L := u :: (M ++ [v])
  have nd : L.Nodup := by
    simp [L,M,List.nodup_append',Finset.nodup_toList,hne]
  have chain : L.IsChain (⊤ : SimpleGraph V).Adj := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y A B eq
    apply (top_adj _ _).mpr
    intro same
    subst y
    rw [eq] at nd
    have tail := nd.of_append_right
    exact (List.nodup_cons.mp tail).1 (by simp)
  have hn : L ≠ [] := by simp [L]
  let p := Walk.ofSupport L hn chain
  have ps : p.support = L := Walk.support_ofSupport hn chain
  have ph : p.IsHamiltonian := (Walk.IsPath.mk' (by rwa [ps])).isHamiltonian_of_mem (by
    intro z
    rw [ps]
    by_cases hzu : z=u
    · simp [L,hzu]
    by_cases hzv : z=v <;> simp [L,M,hzu,hzv])
  have hs : L.head hn = u := by simp [L]
  have he : L.getLast hn = v := by simp [L]
  exact ⟨p.copy hs he, fun z => by simpa [Walk.support_copy] using ph z⟩
end Graph189TerminalLeafClosure
end
-- Source module Graph189ProtectedIntervals
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem splice_support (p : G.Walk x y) (hp : p.IsPath)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ r.support = A ++ q.support ++ B := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  exact ⟨_,_,r,Walk.IsPath.mk' (by rwa [rs]),rs⟩
private theorem kept_gap (p : G.Walk x y) (hp : p.IsPath) (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support →
      r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (kept : p.support[t.val] ∈ A ∨ p.support[t.val] ∈ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_support p hp A J B split q hq disjoint left right
  have member : p.support[t.val] ∈ r.support := by
    rw [rs]
    rcases kept with h | h <;> simp [h]
  have cmp := longest r hr member
  have pr := p.length_support
  have qr := r.length_support
  rw [split] at pr
  rw [rs] at qr
  simp only [List.length_append] at pr qr
  omega
private theorem mem_kept_suffix {L : List V} {t i : Fin L.length} (hi : i ≤ t) :
    L[t.val] ∈ L.drop i.val := by
  apply List.mem_drop_iff_getElem.mpr
  have le : i.val ≤ t.val := hi
  exact ⟨t.val-i.val,by have := t.isLt; omega,by simp [Nat.add_sub_of_le le]⟩
private theorem mem_kept_prefix {L : List V} {t i : Fin L.length} (hi : t ≤ i) :
    L[t.val] ∈ L.take (i.val+1) := by
  apply List.mem_take_iff_getElem.mpr
  exact ⟨t.val,lt_min (by change t.val ≤ i.val at hi; omega) t.isLt,rfl⟩
theorem protected_prefix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (hi : i ≤ t) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := kept_gap p hp t longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (Or.inr (mem_kept_suffix hi)) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem protected_suffix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (ht : t ≤ i) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := kept_gap p hp t longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (Or.inl (mem_kept_prefix ht)) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have ilt := i.isLt
  omega
theorem protected_interval_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (ht : j ≤ t ∨ t ≤ i) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := kept_gap p hp t longest _ _ _ split (ht.elim (fun h => Or.inr (mem_kept_suffix h))
    (fun h => Or.inl (mem_kept_prefix h))) q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorSpacing
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem omitted_contact_internal (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i : Fin p.support.length) (contact : G.Adj p.support[i.val] a) :
    0 < i.val ∧ i.val + 1 < p.support.length := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  have h₁ := prefix_of_detour p hp longest i q hq hd contact.symm
  have h₂ := suffix_of_detour p hp longest i q hq hd contact
  simp only [q,Walk.support_nil,List.length_singleton] at h₁ h₂
  omega
theorem omitted_contact_spacing (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] a) :
    i.val+2 ≤ j.val := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  exact interval_of_detour p hp longest i j ordered q hq hd first second.symm
theorem adjacent_omitted_contact_spacing (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] b) :
    i.val+3 ≤ j.val := by
  let q : G.Walk a b := Walk.cons ab Walk.nil
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,ab.ne])
  have hd : List.Disjoint q.support p.support := by
    rw [List.disjoint_left]
    intro z hz h
    rcases (show z=a ∨ z=b by simpa [q] using hz) with rfl | rfl
    · exact ha h
    · exact hb h
  exact interval_of_detour p hp longest i j ordered q hq hd first second.symm
end Graph189ExteriorGap
end
-- Source module Graph189ContactColumns
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
def crossIndices (A B : Finset ℕ) : Finset ℕ :=
  (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) ∪ (B \ A)
private theorem card_crossIndices (A B : Finset ℕ) (positive : ∀ i∈A, 0 < i)
    (separated : ∀ i∈A, ∀ j∈B, i=j ∨ i+3 ≤ j ∨ j+3 ≤ i) :
    (crossIndices A B).card = A.card+B.card := by
  have dis₁ : Disjoint (A.image (fun i => i-1)) ((A∩B).image (fun i => i+1)) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hw
    have := positive i hi
    rcases separated i hi j (Finset.mem_inter.mp hj).2 with h | h | h <;> omega
  have dis₂ : Disjoint (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    have hb := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := positive i hi
      rcases separated i hi t hb with h | h | h <;> omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      rcases separated i (Finset.mem_inter.mp hi).1 t hb with h | h | h <;> omega
  have inj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj heq
    change i-1=j-1 at heq
    have := positive i hi
    have := positive j hj
    omega
  have cover : (B \ A) ∪ (A∩B) = B := by ext t; simp; tauto
  have dis : Disjoint (B \ A) (A∩B) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have hc := Finset.card_union_of_disjoint dis
  rw [cover] at hc
  rw [crossIndices,Finset.card_union_of_disjoint dis₂,Finset.card_union_of_disjoint dis₁,
    Finset.card_image_of_injOn inj,Finset.card_image_of_injective _
      (show Function.Injective (fun i : ℕ => i+1) by intro i j h; change i+1=j+1 at h; omega)]
  omega
noncomputable def contactPositions (p : G.Walk x y) (a : V) : Finset ℕ := by
  classical
  exact (Finset.range p.support.length).filter (fun i => G.Adj (p.getVert i) a)
theorem mem_contactPositions (p : G.Walk x y) (a : V) (i : ℕ) :
    i∈contactPositions p a ↔ i < p.support.length ∧ G.Adj (p.getVert i) a := by
  classical
  simp [contactPositions]
theorem get_at (p : G.Walk x y) {i : ℕ} (hi : i < p.support.length) :
    p.support[i] = p.getVert i := (p.getVert_eq_support_getElem (by
      have := p.length_support
      omega)).symm
theorem two_step_metric {a b z : V} (different : a≠b) (missing : ¬G.Adj a b)
    (az : G.Adj a z) (bz : G.Adj b z) : G.dist a b = 2 := by
  have h := SimpleGraph.edist_eq_two_iff.mpr ⟨different,missing,⟨z,az,bz⟩⟩
  simp [SimpleGraph.dist,h]
theorem cross_position_witnesses [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    let A := contactPositions p a
    let B := contactPositions p b
    (crossIndices A B).card=A.card+B.card ∧
    (∀ i∈crossIndices A B, i < p.support.length ∧ G.dist a (p.getVert i)=2) := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  have inside (i : ℕ) (h : i∈A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨hi,hc⟩ := (mem_contactPositions p a i).mp h
    exact omitted_contact_internal p hp longest ha ⟨i,hi⟩ (by simpa [get_at] using hc)
  have own (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  have separate (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈B) : i=j ∨ i+3 ≤ j ∨ j+3 ≤ i := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p b j).mp hj
    rcases lt_trichotomy i j with lt | same | gt
    · exact Or.inr (Or.inl (adjacent_omitted_contact_spacing p hp longest ha hb ab
        ⟨i,ri⟩ ⟨j,rj⟩ lt (by simpa [get_at] using ci) (by simpa [get_at] using cj)))
    · exact Or.inl same
    · exact Or.inr (Or.inr (adjacent_omitted_contact_spacing p hp longest hb ha ab.symm
        ⟨j,rj⟩ ⟨i,ri⟩ gt (by simpa [get_at] using cj) (by simpa [get_at] using ci)))
  have shell (i : ℕ) (hi : i∈crossIndices A B) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    have different (j : ℕ) : a≠p.getVert j := fun eq => ha (eq ▸ p.getVert_mem_support j)
    have ls := p.length_support
    have via (i j : ℕ) (hpi : i < p.support.length) (hj : j∈A) (no : i∉A)
        (ij : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i)=2 := by
      have hc := ((mem_contactPositions p a j).mp hj).2
      exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hpi,h.symm⟩)) hc.symm ij
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨pos,back⟩ := inside j hj
        have inrange : j-1 < p.support.length := by omega
        refine ⟨inrange,via (j-1) j inrange hj (fun hi => ?_) ?_⟩
        · have aux := own (j-1) j hi hj (by omega)
          omega
        · have edge := p.adj_getVert_succ (i := j-1) (by omega)
          rwa [show j-1+1=j by omega] at edge
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have jA := (Finset.mem_inter.mp hj).1
        obtain ⟨_,back⟩ := inside j jA
        refine ⟨back,via (j+1) j back jA (fun hi => ?_) ?_⟩
        · have aux := own j (j+1) jA hi (by omega)
          omega
        · exact (p.adj_getVert_succ (i := j) (by omega)).symm
    · obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ri,ci⟩ := (mem_contactPositions p b i).mp hB
      exact ⟨ri,two_step_metric (different _) (fun h => hA ((mem_contactPositions p a i).mpr ⟨ri,h.symm⟩)) ab ci⟩
  exact ⟨card_crossIndices A B (fun i h => (inside i h).1) separate,shell⟩
theorem cross_positions_le_path_shell [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    (contactPositions p a).card + (contactPositions p b).card ≤
      (p.support.toFinset.filter (fun z => G.dist a z=2)).card := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  obtain ⟨count,shell⟩ := cross_position_witnesses p hp longest ha hb ab
  change (crossIndices A B).card=A.card+B.card at count
  have inj : Set.InjOn p.getVert ((crossIndices A B : Finset ℕ) : Set ℕ) := by
    intro i hi j hj same
    exact hp.getVert_injOn (by change i ≤ p.length; have := (shell i hi).1; have := p.length_support; omega)
      (by change j ≤ p.length; have := (shell j hj).1; have := p.length_support; omega) same
  have incl : (crossIndices A B).image p.getVert ⊆ p.support.toFinset.filter (fun z => G.dist a z=2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),(shell i hi).2⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj,count] at bound
  exact bound
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorDegree
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem contact_card_neighbors (p : G.Walk x y) (hp : p.IsPath) (a : V) :
    (contactPositions p a).card = (G.neighborFinset a ∩ p.support.toFinset).card := by
  classical
  have inj : Set.InjOn p.getVert ((contactPositions p a : Finset ℕ) : Set ℕ) := by
    intro i hi j hj h
    have il := ((mem_contactPositions p a i).mp hi).1
    have jl := ((mem_contactPositions p a j).mp hj).1
    have ls := p.length_support
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) h
  have eq : (contactPositions p a).image p.getVert = G.neighborFinset a ∩ p.support.toFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      have nb := ((mem_contactPositions p a i).mp hi).2.symm
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a _).mpr nb,List.mem_toFinset.mpr (p.getVert_mem_support i)⟩
    · intro hz
      obtain ⟨hadj,hm⟩ := Finset.mem_inter.mp hz
      have hza := ((G.mem_neighborFinset a z).mp hadj).symm
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
      have eql : p.getVert i=z := (get_at p hi).symm.trans he
      exact Finset.mem_image.mpr ⟨i,(mem_contactPositions p a i).mpr ⟨hi,eql ▸ hza⟩,eql⟩
  rw [←eq,Finset.card_image_of_injOn inj]
theorem exterior_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+1+((G.neighborFinset b \ p.support.toFinset) ∩ G.neighborFinset a).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let D := B \ P
  let C := D ∩ A
  let X := (D.erase a) \ A
  let Q := P.filter (fun z => G.dist a z=2)
  have acol := cross_positions_le_path_shell p hp longest ha hb ab
  rw [contact_card_neighbors p hp a,contact_card_neighbors p hp b] at acol
  change (A∩P).card+(B∩P).card ≤ Q.card at acol
  have ain : a∈D := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,
    fun h => ha (List.mem_toFinset.mp h)⟩
  have inter : (D.erase a) ∩ A = C := by
    ext z
    simp only [C,Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hd⟩,hA⟩
      exact ⟨hd,hA⟩
    · rintro ⟨hd,hA⟩
      exact ⟨⟨fun eq => G.irrefl (eq ▸ (G.mem_neighborFinset a z).mp hA),hd⟩,hA⟩
  have part₁ := Finset.card_sdiff_add_card_inter B P
  have part₂ := Finset.card_erase_add_one ain
  have part₃ := Finset.card_sdiff_add_card_inter (D.erase a) A
  rw [inter] at part₃
  change X.card+C.card=(D.erase a).card at part₃
  have shell (z : V) (hz : z∈X) : G.dist a z=2 := by
    obtain ⟨hD,hA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hD
    have hzB := (Finset.mem_sdiff.mp hd).1
    exact two_step_metric ne.symm (fun hadj => hA ((G.mem_neighborFinset a z).mpr hadj)) ab
      ((G.mem_neighborFinset b z).mp hzB).symm
  have dis : Disjoint Q X := Finset.disjoint_left.mpr (by
    intro z hQ hX
    have dm := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).2
    exact (Finset.mem_sdiff.mp dm).2 (Finset.mem_filter.mp hQ).1)
  have incl : Q ∪ X ⊆ Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact shell z h
  have total := (Finset.card_le_card incl).trans quota
  rw [Finset.card_union_of_disjoint dis] at total
  change D.card+(B∩P).card=B.card at part₁
  change (A∩P).card+B.card ≤ k+1+C.card
  omega
theorem cross_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let C := (B \ P) ∩ A
  have bound := exterior_contact_degree p hp longest ha hb ab quota
  change (A∩P).card+G.degree b ≤ k+1+C.card at bound
  have absent : b∉C := by
    intro h
    have nb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp nb)
  have share : insert b C ⊆ A \ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,
        fun h => hb (List.mem_toFinset.mp h)⟩
    · obtain ⟨hD,hA⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨hA,(Finset.mem_sdiff.mp hD).2⟩
  have count := Finset.card_le_card share
  rw [Finset.card_insert_of_notMem absent] at count
  change (A∩P).card+G.degree b ≤ k+(A \ P).card
  omega
theorem half_degree_outside_longest (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree b) :
    G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card := by
  have cross := cross_contact_degree p hp longest ha hb ab quota
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change (G.neighborFinset a).card ≤ 2*(G.neighborFinset a \ p.support.toFinset).card
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorDegreeCycle
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
noncomputable def exactTwo {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist x v = 2)
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189ExteriorPopulation
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem degree_induce_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = ((G.neighborFinset x.val).filter (fun v => v ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have same : ((G.induce S).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((G.induce S).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨he,hs⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hs⟩,((G.induce S).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp he),rfl⟩
  have card := congrArg Finset.card same
  rwa [card_map,(G.induce S).card_neighborFinset_eq_degree] at card
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189TwoCutSingleton
section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoCutSingleton
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem joined {a b c d : V} (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath) (edge : G.Adj b c)
    (apart : List.Disjoint p.support q.support) :
    ∃ r : G.Walk a d, r.IsPath ∧ r.support=p.support++q.support := by
  let r := p.append (.cons edge q)
  have eq : r.support=p.support++q.support := by simp [r,Walk.support_append]
  exact ⟨r,Walk.IsPath.mk' (eq ▸ hp.support_nodup.append hq.support_nodup apart),eq⟩
end Graph189TwoCutSingleton
end
-- Source module Graph189MarkedCycleEntry
section
open SimpleGraph Finset
namespace Graph189MarkedCycleEntry
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem enter (hc : G.Connected) (z : V) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (close : G.Adj b a) : ∃y, ∃q : G.Walk z y, q.IsPath ∧ p.support.length ≤ q.support.length := by
  classical
  let W := p.support.toFinset
  obtain ⟨v,vW,nearest⟩ := W.exists_min_image (G.dist z) ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨t,len⟩ := (hc z v).exists_walk_length_eq_dist
  have tp := t.isPath_of_length_eq_dist len
  have only {w : V} (wt : w∈t.support) (ww : w∈W) : w=v := by
    by_contra ne
    have positive : 0<(t.dropUntil w wt).length := Nat.pos_of_ne_zero (fun h =>
      ne (Walk.length_eq_zero_iff.mp h).eq)
    have lower := G.dist_le (t.takeUntil w wt)
    have cmp := nearest w ww
    have split := congrArg Walk.length (Walk.take_spec t wt)
    rw [Walk.length_append] at split
    omega
  let C := p.cons close
  have vC : v∈C.support := List.mem_cons_of_mem _ (List.mem_toFinset.mp vW)
  let R := C.rotate v vC
  have live : ¬R.Nil := by
    intro bad
    have zero := bad.length_eq_zero
    rw [show R=C.rotate v vC from rfl,C.length_rotate] at zero
    simp [C] at zero
  let r := R.tail.reverse
  have perm : r.support.Perm p.support := by
    rw [show r=R.tail.reverse from rfl,Walk.support_reverse]
    apply (List.reverse_perm _).trans
    rw [R.support_tail_of_not_nil live]
    exact (C.support_rotate v vC).perm
  have rp := Walk.IsPath.mk' (p:=r) (perm.nodup_iff.mpr hp.support_nodup)
  have noStart : v∉r.support.tail := by
    have h := rp.support_nodup
    rw [←r.cons_tail_support] at h
    exact (List.nodup_cons.mp h).1
  let q := t.append r
  refine ⟨_,q,Walk.IsPath.mk' ?_,?_⟩
  · rw [show q=t.append r from rfl,Walk.support_append]
    apply List.nodup_append.mpr
    refine ⟨tp.support_nodup,rp.support_nodup.tail,?_⟩
    intro x xt y yr hxy
    subst y
    have xW : x∈W := List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_of_mem_tail yr))
    exact noStart ((only xt xW) ▸ yr)
  · rw [show q=t.append r from rfl,Walk.support_append,List.length_append,List.length_tail,perm.length_eq]
    have := t.length_support
    omega
end Graph189MarkedCycleEntry
end
-- Source module Graph189MarkedRotation
section
open SimpleGraph Finset
namespace Graph189MarkedRotation
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem jump {a b : V} (p : G.Walk a b) (hp : p.IsPath) {i j : ℕ}
    (order : i ≤ j) (valid : j+1 ≤ p.length) (pivot : G.Adj a (p.getVert (j+1))) :
    ∃ q : G.Walk (p.getVert i) b, q.IsPath ∧ q.support.length+(j-i)=p.support.length := by
  let l := (p.take i).reverse
  let r := p.drop (j+1)
  have disj : List.Disjoint l.support r.support := by
    have nd := hp.support_nodup
    have nd' : (p.support.take (i+1)++p.support.drop (i+1)).Nodup := by simpa using nd
    apply List.disjoint_left.mpr
    intro v vl vr
    have hl : v∈p.support.take (i+1) := by simpa [l,Walk.support_take] using vl
    have hr : v∈p.support.drop (j+1) := by
      simpa [r,Walk.drop_support_eq_support_drop_min,Nat.min_eq_left valid] using vr
    exact List.disjoint_left.mp nd'.disjoint hl ((List.drop_sublist_drop_left _ (by omega : i+1 ≤ j+1)).subset hr)
  obtain ⟨q,hq,qs⟩ := Graph189TwoCutSingleton.joined l (hp.take i).reverse r (hp.drop _) pivot disj
  refine ⟨q,hq,?_⟩
  rw [qs,List.length_append,Walk.length_support,Walk.length_support,Walk.length_support]
  have hl : l.length=i := by simp [l,Walk.take_length,Nat.min_eq_left (show i ≤ p.length by omega)]
  have hr : r.length=p.length-(j+1) := Walk.drop_length _ _
  omega
private def pivots {a b : V} (p : G.Walk a b) : Finset V := by
  classical
  exact ((range p.length).filter (fun j => G.Adj a (p.getVert (j+1)))).image p.getVert
private theorem enough {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ q : G.Walk x y,q.IsPath → q.length ≤ p.length) :
    G.degree a≤(pivots p).card := by
  classical
  let N := G.neighborFinset a
  let idx (v : V) := p.support.idxOf v
  let pred (v : V) := p.getVert (idx v-1)
  have loc (v : V) (hv : v∈N) : 0 < idx v ∧ idx v ≤ p.length ∧ p.getVert (idx v)=v := by
    have e := (G.mem_neighborFinset _ _).mp hv
    have valid : idx v < p.support.length := List.idxOf_lt_length_iff.mpr (by
      by_contra outside
      have bound := longest (p.cons e.symm) (Walk.IsPath.mk' (by simp [outside,hp.support_nodup]))
      simp at bound)
    have eq := (Graph189ExteriorGap.get_at p valid).symm.trans (List.getElem_idxOf valid)
    refine ⟨?_,by have h := p.length_support; omega,eq⟩
    by_contra! no
    rw [show idx v=0 by omega,Walk.getVert_zero] at eq
    exact e.ne eq
  have inj : Set.InjOn pred (N:Set V) := by
    intro x hx y hy eq
    obtain ⟨i,lo,a⟩ := loc x hx
    obtain ⟨j,hi,b⟩ := loc y hy
    have l := hp.getVert_injOn (show idx x-1 ≤ p.length by omega) (show idx y-1 ≤ p.length by omega) eq
    exact a.symm.trans ((congrArg p.getVert (show idx x=idx y by omega)).trans b)
  have inc : N.image pred⊆pivots p := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨i,lo,eq⟩ := loc v hv
    apply mem_image.mpr
    refine ⟨idx v-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,rfl⟩
    rw [show idx v-1+1=idx v by omega,eq]
    exact (G.mem_neighborFinset _ _).mp hv
  have count := card_le_card inc
  rw [card_image_of_injOn inj] at count
  exact count
theorem from_longest_with {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length)
    (P : Finset V) {loss : ℕ} (near : Fintype.card V ≤ p.support.length+loss)
    (room : Fintype.card V < G.degree a+G.degree b+P.card)
    (openCycle : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → G.Adj v u →
      Fintype.card V ≤ q.support.length+(loss+1) →
      ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+(loss+1)) :
    ∃x∈P, ∃y, ∃q : G.Walk x y,q.IsPath ∧ Fintype.card V ≤ q.support.length+(loss+1) := by
  classical
  by_contra no
  have misses {x y : V} (s : G.Walk x y) (hs : s.IsPath)
      (len : p.support.length=s.support.length) : Disjoint (pivots s) P := by
    apply Finset.disjoint_left.mpr
    intro v hv vP
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨jr,e⟩ := mem_filter.mp hj
    have valid := mem_range.mp jr
    obtain ⟨r,hr,eq⟩ := jump s hs (le_rfl : j ≤ j) (by omega) e
    exact no ⟨_,vP,_,r,hr,by omega⟩
  have rev : p.support.length=p.reverse.support.length := by simp
  have c₁ := enough p hp longest
  have c₂ := enough p.reverse hp.reverse (fun q hq => by simpa using longest q hq)
  have meet : ¬ Disjoint (pivots p) (pivots p.reverse) := by
    intro dis
    have inc : pivots p∪pivots p.reverse⊆univ\P := by
      intro x hx
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with h|h
      · exact Finset.disjoint_left.mp (misses p hp rfl) h
      · exact Finset.disjoint_left.mp (misses p.reverse hp.reverse rev) h
    have count := card_le_card inc
    rw [card_union_of_disjoint dis,card_sdiff_of_subset (subset_univ P),card_univ] at count
    have cap := card_le_univ P
    omega
  obtain ⟨v,left,right⟩ := Finset.not_disjoint_iff.mp meet
  obtain ⟨j,jh,jv⟩ := mem_image.mp left
  obtain ⟨i,ih,iv⟩ := mem_image.mp right
  obtain ⟨jr,first⟩ := mem_filter.mp jh
  obtain ⟨ir,last⟩ := mem_filter.mp ih
  rw [Walk.length_reverse] at ir
  have jl := mem_range.mp jr
  have il := mem_range.mp ir
  rw [Walk.getVert_reverse] at iv last
  have same : p.length-i=j := hp.getVert_injOn (by change p.length-i ≤ p.length; omega)
    (by change j ≤ p.length; omega) (iv.trans jv.symm)
  have step : 0 < j := by omega
  rw [show p.length-(i+1)=j-1 by omega] at last
  obtain ⟨q,hq,cost⟩ := jump p hp (show j-1 ≤ j by omega) (by omega) first
  have long : Fintype.card V ≤ q.support.length+(loss+1) := by omega
  exact no (openCycle q hq last long)
end Graph189MarkedRotation
end
-- Source module Graph189MarkedHighEnds
section
open SimpleGraph Finset
namespace Graph189MarkedHighEnds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem marked_with_bonus (hc : G.Connected) (z : V) {d : ℕ} (low : 2 ≤ G.degree z)
    (high : ∀v,v≠z → d ≤ G.degree v) (P : Finset V) (marks : P.Nonempty)
    (bonus : ℕ) (one : bonus≤1) (strong : ∀v,v≠z → v∉P → d+bonus ≤ G.degree v)
    (room : ∀a b : V,a≠z → b≠z → a∉P → b∉P → Fintype.card V < G.degree a+G.degree b+P.card) :
    ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+(min (Fintype.card V-2*d) (max 1 (Fintype.card V-(2*d+bonus)))) := by
  classical
  obtain ⟨u,um⟩ := marks
  by_cases small : Fintype.card V≤2*d
  · obtain ⟨a,C,hC⟩ := Graph189FanCycle.small_cycle z low hc.preconnected (fun v ne => by have := high v ne; omega)
    let Q := C.rotate u (hC.mem_support u)
    have hQ : Q.IsHamiltonianCycle := hC.rotate (hC.mem_support u)
    have len := Q.length_dropLast_add_one hQ.isCycle.not_nil
    have eq := hQ.length_eq
    exact ⟨u,um,_,Q.dropLast,hQ.isCycle.isPath_dropLast,by rw [Walk.length_support]; omega⟩
  obtain ⟨L,nd,chain,three,first,last,maximal⟩ := Graph189FanCycle.longest_high_ends z low
  have ne : L≠[] := by rintro rfl; simp at three
  let p := Walk.ofSupport L ne chain
  have ps : p.support=L := Walk.support_ofSupport ne chain
  have hp : p.IsPath := Walk.IsPath.mk' (by rwa [ps])
  have start := high (L.head ne) (fun eq => first ((List.head?_eq_some_head ne).trans (congrArg some eq)))
  have finish := high (L.getLast ne) (fun eq => last ((List.getLast?_eq_some_getLast ne).trans (congrArg some eq)))
  have longest {a b : V} (r : G.Walk a b) (hr : r.IsPath) : r.length ≤ p.length := by
    have cmp := maximal r.support hr.support_nodup r.isChain_adj_support
    have left := p.length_support
    rw [ps] at left
    have right := r.length_support
    omega
  let allowable := min (Fintype.card V-2*d) (max 1 (Fintype.card V-(2*d+bonus)))
  change ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+allowable
  have span (short : L.length < Fintype.card V) := (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.lemma4 hc L ne nd chain maximal short (by omega)).2.2.1
  let loss := Fintype.card V-(2*d+1)
  have near : Fintype.card V ≤ p.support.length+loss := by
    rw [ps]
    dsimp [loss]
    by_cases all : L.length < Fintype.card V
    · have sum := span all
      omega
    omega
  have best : loss ≤ allowable := by dsimp [loss,allowable]; omega
  by_cases headMark : L.head ne∈P
  · exact ⟨_,headMark,_,p,hp,by omega⟩
  by_cases tailMark : L.getLast ne∈P
  · exact ⟨_,tailMark,_,p.reverse,hp.reverse,by simpa using (show Fintype.card V ≤ p.support.length+allowable by omega)⟩
  have near' : Fintype.card V ≤ p.support.length+(allowable-1) := by
    rw [ps]
    by_cases full : L.length < Fintype.card V
    · have sa := strong _ (fun eq => first ((List.head?_eq_some_head ne).trans (congrArg some eq))) headMark
      have sb := strong _ (fun eq => last ((List.getLast?_eq_some_getLast ne).trans (congrArg some eq))) tailMark
      have deg := span full
      dsimp [allowable]; omega
    omega
  have bound := Graph189MarkedRotation.from_longest_with p hp longest P near'  (room _ _
    (fun eq => first ((List.head?_eq_some_head ne).trans (congrArg some eq)))
    (fun eq => last ((List.getLast?_eq_some_getLast ne).trans (congrArg some eq))) headMark tailMark) (fun r hr close enough => by
      obtain ⟨v,t,ht,len⟩ := Graph189MarkedCycleEntry.enter hc u r hr close
      exact ⟨u,um,v,t,ht,by omega⟩)
  have cost : allowable-1+1=allowable := by dsimp [allowable]; omega
  rwa [cost] at bound
end Graph189MarkedHighEnds
end
-- Source module Graph189DenseSideRoute
section
open SimpleGraph Finset
namespace Graph189DenseSideRoute
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Route (G : SimpleGraph V) (W : Finset V) (u : V) (loss : ℕ) : Prop :=
  ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ G.Adj u a ∧ (∀ v∈p.support, v∈W) ∧
    W.card ≤ p.support.length+loss
end Graph189DenseSideRoute
end
-- Source module Graph189PortLabels
section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
end Graph189PortLabels
end
-- Source module Graph189PortDifference
section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [DecidableRel G.Adj] in
theorem even_cover (R Y : Finset V) (k : ℕ) (dis : Disjoint R Y)
    (cap : ∀ a, G.distEven a ≤ k+1)
    (cover : ∀ v ∈ Y, ∃ a ∈ R, Even (G.dist a v)) : Y.card ≤ R.card*k := by
  classical
  let E (a : V) := (univ.filter (fun y => Even (G.dist a y))).erase a
  have count (a : V) : (E a).card ≤ k := by
    have self : a ∈ univ.filter (fun y => Even (G.dist a y)) := by simp
    have c := card_erase_of_mem self
    have ca := cap a
    change (univ.filter (fun y => Even (G.dist a y))).card ≤ k+1 at ca
    dsimp [E]; omega
  have incl : Y ⊆ R.biUnion E := by
    intro y hy
    obtain ⟨a,ha,he⟩ := cover y hy
    exact mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨fun eq => (Finset.disjoint_left.mp dis ha) (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  calc Y.card ≤ (R.biUnion E).card := card_le_card incl
       _ ≤ ∑ a ∈ R, (E a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ R, k := Finset.sum_le_sum (fun a _ => count a)
       _ = _ := by simp
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
end Graph189PortDifference
end
-- Source module Graph189TwofoldCover
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
theorem outside_quota {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1)
    (Y : Finset V) {u : V} (outside : u ∉ Y) :
    (Y.filter (fun y => Even (G.dist u y))).card ≤ k := by
  classical
  let E := univ.filter (fun y => Even (G.dist u y))
  have su : u ∈ E := by simp [E]
  have incl : Y.filter (fun y => Even (G.dist u y)) ⊆ E.erase u := by
    intro y hy
    obtain ⟨ym,ye⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ ym),mem_filter.mpr ⟨mem_univ _,ye⟩⟩
  have h := card_le_card incl
  have he := card_erase_add_one su
  have hcap : E.card ≤ k+1 := cap u
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
end Graph189TwofoldCover
end
-- Source module Graph189BalancedSideRoutes
section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189BalancedSideRoutes
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem retained_at (W T : Finset V) (a : W)
    (exit : ∀y,G.Adj a.val y → y∉W → y∈T) :
    G.degree a.val≤(G.induce (W:Set V)).degree a+T.card := by
  classical
  let N := (G.neighborFinset a.val).filter (fun y => y∈(W:Set V))
  have sub : G.neighborFinset a.val⊆N∪T := by
    intro y h
    by_cases wy : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨h,wy⟩)
    · exact mem_union_right _ (exit y ((G.mem_neighborFinset _ _).mp h) wy)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at count
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact count
end Graph189BalancedSideRoutes
end
-- Source module Graph189BoundaryDebit
section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end
-- Source module Graph189ThirdLayer
section
namespace Graph189ThirdLayer
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def layer (G : SimpleGraph V) (z : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist z v = n)
@[simp] theorem in_layer {G : SimpleGraph V} {z y : V} {n : ℕ} :
    y ∈ layer G z n ↔ G.dist z y = n := by classical simp [layer]
private theorem minimal_cover (A B : Finset V) (R : V → V → Prop)
    (hc : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    ∃ T ⊆ A, (∀ b ∈ B, ∃ a ∈ T, R a b) ∧
      ∀ a ∈ T, ∃ b ∈ B, R a b ∧ ∀ a' ∈ T, a' ≠ a → ¬ R a' b := by
  classical
  let covers (S : Finset V) := ∀ b ∈ B, ∃ a ∈ S, R a b
  let family := A.powerset.filter covers
  have ha : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hc⟩
  obtain ⟨T,hT,hmin⟩ := family.exists_min_image Finset.card ⟨A,ha⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hT
  have hsub' := mem_powerset.mp hsub
  refine ⟨T,hsub',hcovers,?_⟩
  intro a haT
  have missing : ¬ covers (T.erase a) := by
    intro h
    have hs : T.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a T).trans hsub'),h⟩
    exact (not_le_of_gt (card_erase_lt_of_mem haT)) (hmin _ hs)
  change ¬ (∀ b ∈ B, ∃ a' ∈ T.erase a, R a' b) at missing
  push Not at missing
  obtain ⟨b,hb,hprivate⟩ := missing
  obtain ⟨x,hx,hxb⟩ := hcovers b hb
  have hxa : x = a := by
    by_contra h
    exact hprivate x (mem_erase.mpr ⟨h,hx⟩) hxb
  exact ⟨b,hb,hxa ▸ hxb,fun a' ha' hdiff => hprivate a' (mem_erase.mpr ⟨hdiff,ha'⟩)⟩
omit [Fintype V] in
private theorem predecessor {G : SimpleGraph V} {z y : V} {d : ℕ}
    (h : G.dist z y = d+1) : ∃ p, G.dist z p = d ∧ G.Adj p y := by
  have hr : G.dist y z = d+1 := by rwa [dist_comm]
  have hpos : G.Reachable y z := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hpos.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at h
  | cons hy tail =>
    rename_i p
    have hlen' : tail.length = d := by rw [Walk.length_cons,hr] at hlen; omega
    have hle : G.dist z p ≤ d := by rw [dist_comm]; exact hlen' ▸ G.dist_le tail
    have ht := hy.diff_dist_adj (u := z)
    exact ⟨p,by omega,hy.symm⟩
omit [Fintype V] in
private theorem dist_two {G : SimpleGraph V} {x y q : V}
    (hne : x ≠ y) (hna : ¬G.Adj x y) (h1 : G.Adj x q) (h2 : G.Adj q y) :
    G.dist x y = 2 := by
  let w : G.Walk x y := .cons h1 (.cons h2 .nil)
  have hlo := w.reachable.one_lt_dist_of_ne_of_not_adj hne hna
  have hhi : G.dist x y ≤ 2 := G.dist_le w
  omega
theorem third_layer_product (G : SimpleGraph V) (z : V) (k : ℕ)
    (cap : ∀ a ∈ layer G z 1, (layer G a 2).card ≤ k) :
    ∃ t ≤ (layer G z 1).card, t ≤ k+1 ∧
      (layer G z 3).card ≤ t * (k+1-t) := by
  classical
  have coverB : ∀ b ∈ layer G z 2, ∃ a ∈ layer G z 1, G.Adj a b := by
    intro b hb
    obtain ⟨a,ha,hab⟩ := predecessor (d := 1) (in_layer.mp hb)
    exact ⟨a,in_layer.mpr ha,hab⟩
  obtain ⟨T,hTA,hTc,hTp⟩ := minimal_cover (layer G z 1) (layer G z 2) G.Adj coverB
  let port (a : V) : V := if h : a ∈ T then (hTp a h).choose else z
  have hp (a : V) (h : a ∈ T) : G.dist z (port a) = 2 ∧ G.Adj a (port a) ∧
      ∀ a' ∈ T, a' ≠ a → ¬G.Adj a' (port a) := by
    simpa [port,h] using (hTp a h).choose_spec
  have hA (a : V) (h : a ∈ T) : G.dist z a = 1 := in_layer.mp (hTA h)
  let W (a : V) := (layer G z 3).filter (fun c => G.dist a c = 2)
  have cov : layer G z 3 ⊆ T.biUnion W := by
    intro c hc
    have hc' := in_layer.mp hc
    obtain ⟨b,hb,hbc⟩ := predecessor (d := 2) hc'
    obtain ⟨a,ha,hab⟩ := hTc b (in_layer.mpr hb)
    have hd := hA a ha
    have hne : a ≠ c := by rintro rfl; omega
    have hn : ¬G.Adj a c := by intro he; have := he.diff_dist_adj (u := z); omega
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hc,dist_two hne hn hab hbc⟩⟩
  have row (a : V) (ha : a ∈ T) : (W a).card + T.card ≤ k+1 := by
    let f (j : V) := if G.Adj a j then port j else j
    have hzj (j : V) (hj : j ∈ T) : G.dist z (f j) ≤ 2 := by
      by_cases h : G.Adj a j <;> simp [f,h,(hp j hj).1,hA j hj]
    have finj : Set.InjOn f ↑(T.erase a) := by
      intro j hj l hl hEq
      obtain ⟨_,hjT⟩ := mem_erase.mp hj
      obtain ⟨_,hlT⟩ := mem_erase.mp hl
      by_cases hjA : G.Adj a j <;> by_cases hlA : G.Adj a l <;> simp [f,hjA,hlA] at hEq
      · by_contra hne
        exact (hp l hlT).2.2 j hjT hne (hEq ▸ (hp j hjT).2.1)
      · have h1 := (hp j hjT).1; have h2 := hA l hlT; rw [hEq] at h1; omega
      · have h1 := (hp l hlT).1; have h2 := hA j hjT; rw [hEq] at h2; omega
      · exact hEq
    let E := (T.erase a).image f
    have heq : E.card = (T.erase a).card := card_image_of_injOn finj
    have hdis : Disjoint (W a) E := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have h1 := in_layer.mp (mem_filter.mp hx).1
      have h2 := hzj j (mem_erase.mp hj).2
      omega
    have incl : W a ∪ E ⊆ layer G a 2 := by
      intro x hx
      rcases mem_union.mp hx with hw|he
      · exact in_layer.mpr (mem_filter.mp hw).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        apply in_layer.mpr
        by_cases haj : G.Adj a j
        · simp only [f,if_pos haj]
          have hza := hA a ha
          have hzj' := (hp j hj).1
          apply dist_two _ ((hp j hj).2.2 a ha hne.symm) haj (hp j hj).2.1
          rintro heq'; rw [heq'] at hza; omega
        · simp only [f,if_neg haj]
          exact dist_two hne.symm haj (dist_eq_one_iff_adj.mp (hA a ha)).symm
            (dist_eq_one_iff_adj.mp (hA j hj))
    have hcount := (card_le_card incl).trans (cap a (hTA ha))
    rw [card_union_of_disjoint hdis,heq] at hcount
    have he := card_erase_add_one ha
    omega
  have hsize : T.card ≤ k+1 := by
    rcases T.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    · have := row a ha; omega
  refine ⟨T.card,card_le_card hTA,hsize,?_⟩
  calc (layer G z 3).card ≤ (T.biUnion W).card := card_le_card cov
       _ ≤ ∑ a ∈ T, (W a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ T, (k+1-T.card) := sum_le_sum (fun a ha => by have := row a ha; omega)
       _ = T.card*(k+1-T.card) := by simp
theorem third_layer_quadratic (G : SimpleGraph V) (z : V) (k : ℕ)
    (cap : ∀ a ∈ layer G z 1, (layer G a 2).card ≤ k) :
    (layer G z 3).card ≤ (k+1)^2/4 := by
  obtain ⟨t,_,ht,hc⟩ := third_layer_product G z k cap
  apply hc.trans
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  have h := four_mul_le_sq_add t (k+1-t)
  have hs : t+(k+1-t)=k+1 := by omega
  simpa [hs,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
theorem order_quadratic (G : SimpleGraph V) (connected : G.Connected) (z : V) (k : ℕ)
    (diam : ∀ v, G.dist z v ≤ 5)
    (rootCap : (layer G z 2).card+(layer G z 4).card ≤ k)
    (anchorCap : ∀ a ∈ layer G z 1, (layer G a 2).card+(layer G z 5).card ≤ k) :
    Fintype.card V ≤ 1+(layer G z 1).card+k+(k+1)^2/4 := by
  classical
  let A := layer G z 1
  let B := layer G z 2
  let C := layer G z 3
  let D := layer G z 4
  let F := layer G z 5
  have charged : C.card+F.card ≤ (k+1)^2/4 := by
    by_cases hf : F.card=0
    · rw [hf,Nat.add_zero]
      apply third_layer_quadratic
      intro a ha
      have h := anchorCap a ha
      change (layer G a 2).card+F.card ≤ k at h
      omega
    · obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hf)
      obtain ⟨d,hd,_⟩ := predecessor (d := 4) (in_layer.mp hy)
      obtain ⟨c,hc,_⟩ := predecessor (d := 3) hd
      obtain ⟨b,hb,_⟩ := predecessor (d := 2) hc
      obtain ⟨a,ha,_⟩ := predecessor (d := 1) hb
      have hac := anchorCap a (in_layer.mpr ha)
      change (layer G a 2).card+F.card ≤ k at hac
      have hk : F.card ≤ k := by omega
      obtain ⟨t,_,ht,hsize⟩ := third_layer_product G z (k-F.card) (by
        intro a ha
        have hp := anchorCap a ha
        change (layer G a 2).card+F.card ≤ k at hp
        omega)
      change C.card ≤ _ at hsize
      have hC : 0 < C.card := card_pos.mpr ⟨c,in_layer.mpr hc⟩
      have htpos : 0 < t := by
        by_contra! h
        have hz : t=0 := by omega
        rw [hz,Nat.zero_mul] at hsize
        omega
      have hsum : k+1-t=(k-F.card+1-t)+F.card := by omega
      have hmul := Nat.le_mul_of_pos_left F.card htpos
      have cp : C.card+F.card ≤ t*(k+1-t) := by rw [hsum,Nat.mul_add]; omega
      apply cp.trans
      apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
      have h := four_mul_le_sq_add t (k+1-t)
      have hs : t+(k+1-t)=k+1 := by omega
      simpa [hs,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have cov : (univ : Finset V) ⊆ insert z (A ∪ B ∪ C ∪ D ∪ F) := by
    intro v _
    have hd := diam v
    have cases : G.dist z v=0 ∨ G.dist z v=1 ∨ G.dist z v=2 ∨
      G.dist z v=3 ∨ G.dist z v=4 ∨ G.dist z v=5 := by omega
    rcases cases with h|h|h|h|h|h
    · have he := connected.dist_eq_zero_iff.mp h; simp [he]
    all_goals simp [A,B,C,D,F,h]
  have cb := card_le_card cov
  rw [card_univ] at cb
  have h0 := card_insert_le z (A∪B∪C∪D∪F)
  have h1 := card_union_le A B
  have h2 := card_union_le (A∪B) C
  have h3 := card_union_le (A∪B∪C) D
  have h4 := card_union_le (A∪B∪C∪D) F
  change B.card+D.card ≤ k at rootCap
  change Fintype.card V ≤ 1+A.card+k+(k+1)^2/4
  omega
end Graph189ThirdLayer
end
-- Source module Graph189OrderBound
section
open SimpleGraph Finset Graph189ThirdLayer
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrderBound
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem even_budget (x : V) (A B : Finset V) {k : ℕ}
    (cap : G.distEven x ≤ 1 + k) (hA : ∀ v∈A, G.dist x v=2)
    (hB : ∀ v∈B, G.dist x v=4) : A.card+B.card ≤ k := by
  classical
  have hab : Disjoint A B := Finset.disjoint_left.mpr (by
    intro v ha hb
    have h1 := hA v ha
    have h2 := hB v hb
    omega)
  have hx : x ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with ha|hb
    · simpa using hA x ha
    · simpa using hB x hb
  have hsub : insert x (A ∪ B) ⊆ univ.filter (fun v => Even (G.dist x v)) := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|hw
    · simp
    · rcases mem_union.mp hw with ha|hb
      · rw [hA v ha]; decide
      · rw [hB v hb]; decide
  have hs := card_le_card hsub
  rw [card_insert_of_notMem hx,card_union_of_disjoint hab] at hs
  change (univ.filter (fun v => Even (G.dist x v))).card≤1+k at cap
  omega
theorem order_le (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree) :
    Fintype.card V ≤ 1+G.minDegree+G.secondSmallestDegree+(G.secondSmallestDegree+1)^2/4 := by
  classical
  let k := G.secondSmallestDegree
  have cap (v : V) : G.distEven v ≤ 1+k :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa [k,Nat.add_comm] using cap v
  have bd := diameter_le_five hc cap
  have distances (u v : V) : G.dist u v ≤ 5 :=
    (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)).trans bd
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (v : V) (hv : v≠z) : k ≤ G.degree v := by
    rcases degree_pair (G := G) v z hv with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree v)
  have rootCap : (layer G z 2).card+(layer G z 4).card ≤ k :=
    even_budget z _ _ (cap z) (fun _ h => in_layer.mp h) (fun _ h => in_layer.mp h)
  have armCap (a : V) (ha : a∈layer G z 1) :
      (layer G a 2).card+(layer G z 5).card ≤ k := by
    apply even_budget a _ _ (cap a) (fun _ h => in_layer.mp h)
    intro y hy
    have h1 := in_layer.mp ha
    have h5 := in_layer.mp hy
    have ha' := high a (by rintro rfl; simp at h1)
    have hy' := high y (by rintro rfl; simp at h5)
    have ht := hc.dist_triangle (u := z) (v := a) (w := y)
    have hu := distances a y
    have hnot : G.dist a y ≠ 5 := by
      intro he
      rcases five_endpoints hc cap' a y he with h|h <;> change G.secondSmallestDegree ≤ _ at ha' hy' <;> omega
    omega
  have h := order_quadratic G hc z k (distances z) rootCap armCap
  have hset : layer G z 1 = G.neighborFinset z := by
    ext v
    simp [dist_eq_one_iff_adj]
  rw [hset] at h
  change Fintype.card V≤1+G.degree z+k+(k+1)^2/4 at h
  simpa [k,← hz] using h
end Graph189OrderBound
end
-- Source module Graph189SingleExteriorShift
section
namespace Graph189ExteriorGap
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem single_positions_lt_path_shell (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (touch : (contactPositions p a).Nonempty) :
    (contactPositions p a).card + 1 ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  let m := A.max' touch
  have hm : m ∈ A := Finset.max'_mem _ _
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact omitted_contact_internal p hp longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let W := insert (m+1) B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_insert.mp hi with rfl|h
    · have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have maxoutside : m+1 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have lim : i ≤ m := Finset.le_max' _ _ hi
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = insert (m+1) B from rfl,card_insert_of_notMem maxoutside,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj] at count
  exact count
end Graph189ExteriorGap
end
-- Source module Graph189ThreeRegularMinimum
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189ThreeRegularMinimum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem longest_path (z : V) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧
      ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length := by
  classical
  let Good (n : ℕ) := ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧ p.length = n
  have base : Good 0 := ⟨z,z,.nil,by simp,rfl⟩
  obtain ⟨x,y,p,hp,hlen⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨x,y,p,hp,?_⟩
  intro u v r hr
  rw [hlen]
  have card := hr.support_nodup.length_le_card
  have size := r.length_support
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,rfl⟩)
end Graph189ThreeRegularMinimum
end
-- Source module Graph189HighExteriorDegree
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem adjacent_ambient_degree_sum (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    G.degree a + G.degree b ≤ k+2*(G.neighborFinset a \ p.support.toFinset).card := by
  have cross := cross_contact_degree p hp longest ha hb ab quota
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change (G.neighborFinset a).card + G.degree b ≤ k+2*(G.neighborFinset a \ p.support.toFinset).card
  omega
theorem nonisolated_exterior_half (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a∉p.support) (nonisolated : (G.neighborFinset a \ p.support.toFinset).Nonempty)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree a) (minimum : ∀ v : V, 3 ≤ G.degree v)
    (uniqueLow : ∀ u v : V, G.degree u < k → G.degree v < k → u=v) :
    (∃ b : V, b∉p.support ∧ G.Adj a b ∧ k ≤ G.degree b) ∧
      G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card := by
  let E := G.neighborFinset a \ p.support.toFinset
  have member (z : V) (hz : z∈E) : z∉p.support ∧ G.Adj a z :=
    ⟨fun h => (Finset.mem_sdiff.mp hz).2 (List.mem_toFinset.mpr h),
      (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz).1⟩
  obtain ⟨w,hw⟩ := nonisolated
  obtain ⟨hwo,aw⟩ := member w hw
  have sum := adjacent_ambient_degree_sum p hp longest ha hwo aw quota
  have card : 1 < E.card := by
    change G.degree a + G.degree w ≤ k + 2*E.card at sum
    have := minimum w
    omega
  obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp card
  have good : ∃ b∈E, k ≤ G.degree b := by
    by_cases highS : k ≤ G.degree s
    · exact ⟨s,hs,highS⟩
    · refine ⟨t,ht,?_⟩
      by_contra! lowT
      exact ne (uniqueLow s t (by omega) lowT)
  obtain ⟨b,hb,highB⟩ := good
  obtain ⟨off,adj⟩ := member b hb
  exact ⟨⟨b,off,adj,highB⟩,half_degree_outside_longest p hp longest ha off adj quota highB⟩
end Graph189ExteriorGap
end
-- Source module Graph189MidpointExchange
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
private theorem replace_position (p : G.Walk x y) (hp : p.IsPath) (A B : List V)
    (mid a : V) (split : p.support=A++mid::B) (outside : a∉p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj a z) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ q.length=p.length ∧
      q.support.toFinset=insert a (p.support.toFinset.erase mid) := by
  have nd := hp.support_nodup
  have chain := p.isChain_adj_support
  rw [split] at nd chain outside
  have ndA := nd.of_append_left
  have ndMB := nd.of_append_right
  have ndB := (List.nodup_cons.mp ndMB).2
  have midB := (List.nodup_cons.mp ndMB).1
  have midA : mid∉A := fun h => List.disjoint_left.mp nd.disjoint h (by simp)
  have aA : a∉A := fun h => outside (List.mem_append_left _ h)
  have aB : a∉B := fun h => outside (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  let L := A++a::B
  have fresh : L.Nodup := by
    refine List.Nodup.append ndA (List.nodup_cons.mpr ⟨aB,ndB⟩) ?_
    rw [List.disjoint_left]
    intro z hz hz'
    rcases List.mem_cons.mp hz' with rfl | inB
    · exact aA hz
    · exact List.disjoint_left.mp nd.disjoint hz (List.mem_cons_of_mem _ inB)
  have rightChain : (a::B).IsChain G.Adj := chain.right_of_append.of_cons.cons right
  have adjacent : L.IsChain G.Adj := by
    apply chain.left_of_append.append rightChain
    intro z hz w hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have hn : L≠[] := by simp [L]
  let q := Walk.ofSupport L hn adjacent
  have qs : q.support=L := Walk.support_ofSupport hn adjacent
  refine ⟨_,_,q,Walk.IsPath.mk' (by rwa [qs]),?_,?_⟩
  · have ql := q.length_support
    have pl := p.length_support
    rw [qs] at ql
    rw [split] at pl
    simp only [L,List.length_append,List.length_cons] at ql pl
    omega
  · ext z
    simp only [qs,split,L,List.mem_toFinset,Finset.mem_insert,Finset.mem_erase,List.mem_append,List.mem_cons]
    by_cases eq : z=mid
    · subst z
      simp [midA,midB]
    · simp [eq]
      tauto
theorem swap_contact_midpoint (p : G.Walk x y) (hp : p.IsPath) {a : V} (outside : a∉p.support)
    (i : ℕ) (lastValid : i+2 < p.support.length)
    (left : G.Adj (p.getVert i) a) (right : G.Adj (p.getVert (i+2)) a) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ q.length=p.length ∧
      q.support.toFinset=insert a (p.support.toFinset.erase (p.getVert (i+1))) := by
  let L := p.support
  let A := L.take (i+1)
  let B := L.drop (i+2)
  have mid : i+1 < L.length := by dsimp [L]; omega
  have first : i < L.length := by dsimp [L]; omega
  have pl : L=A++L[i+1]::B := by
    change L=L.take (i+1)++L[i+1]::L.drop (i+2)
    rw [←List.drop_eq_getElem_cons mid,List.take_append_drop]
  have lastA : A.getLast?=some L[i] :=
    (congrArg List.getLast? (List.take_succ_eq_append_getElem first)).trans List.getLast?_concat
  have firstB : B.head?=some L[i+2] := by simp [B,List.head?_drop]
  have changed := replace_position p hp A B L[i+1] a pl outside (by
    intro z hz
    rw [lastA] at hz
    have eq : L[i]=z := by simpa using hz
    exact eq ▸ (by simpa [L,get_at] using left)) (by
    intro z hz
    rw [firstB] at hz
    have eq : L[i+2]=z := by simpa using hz
    exact eq ▸ (by simpa [L,get_at] using right.symm))
  simpa [L,get_at] using changed
end Graph189ExteriorGap
end
-- Source module Graph189OptimalExterior
section
open SimpleGraph Finset
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
structure Partition (G : SimpleGraph V) (U : Finset V) (F : V → Finset V) : Prop where
  cover : ∀v,v∈U ↔ ∃i,v∈F i
  separate : ∀i j,i≠j → Disjoint (F i) (F j)
  connected : ∀i,(G.induce (F i:Set V)).Preconnected
def score (F : V → Finset V) : ℕ := ∑i,(F i).card^2
private theorem singleton_parts (G : SimpleGraph V) (U : Finset V) :
    Partition G U (fun i => if i∈U then {i} else ∅) := by
  classical
  constructor
  · intro v
    constructor
    · intro hv
      exact ⟨v,by simp [hv]⟩
    rintro ⟨i,hi⟩
    split_ifs at hi with h
    · simpa [(mem_singleton.mp hi)] using h
    simp at hi
  · intro i j ne
    split_ifs <;> simp_all
  · intro i a b
    have ha := a.property
    have hb := b.property
    have eq : a=b := by
      apply Subtype.ext
      split_ifs at ha hb with h <;> simp_all
    subst b
    exact Reachable.refl _
variable [Nonempty V]
theorem exists_optimal (G : SimpleGraph V) :
    ∃a b,∃p : G.Walk a b,∃F : V→Finset V,p.IsPath ∧
    (∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length) ∧
    Partition G p.support.toFinsetᶜ F ∧
    ∀{u v},∀q : G.Walk u v,q.IsPath → q.length=p.length →
      ∀K : V→Finset V,Partition G q.support.toFinsetᶜ K → score K ≤ score F := by
  classical
  obtain ⟨a,b,p,hp,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) (Classical.arbitrary V)
  let good := (univ : Finset (V→Finset V)).filter (fun F =>
    ∃u v,∃q : G.Walk u v,q.IsPath ∧ q.length=p.length ∧ Partition G q.support.toFinsetᶜ F)
  have non : good.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,a,b,p,hp,rfl,singleton_parts G _⟩⟩
  obtain ⟨F,fg,maximal⟩ := good.exists_max_image score non
  obtain ⟨u,v,q,hq,len,part⟩ := (mem_filter.mp fg).2
  refine ⟨u,v,q,F,hq,fun r hr => (longest r hr).trans_eq len.symm,part,?_⟩
  intro a' b' r hr same K data
  exact maximal K (mem_filter.mpr ⟨mem_univ _,a',b',r,hr,same.trans len,data⟩)
omit [Nonempty V] in
private theorem insert_connected {U : Finset V} {x y : V}
    (conn : (G.induce (U:Set V)).Preconnected) (hy : y∈U) (edge : G.Adj x y) :
    (G.induce (insert x U:Set V)).Preconnected := by
  classical
  let T : Set V := insert x U
  let base : T := ⟨y,Set.mem_insert_of_mem _ hy⟩
  have toBase (a : T) : (G.induce T).Reachable a base := by
    rcases (Set.mem_insert_iff.mp a.property) with head|inside
    · exact (show (G.induce T).Adj a base by change G.Adj a.val y; rwa [head]).reachable
    · exact (conn ⟨a,inside⟩ ⟨y,hy⟩).map (G.induceHomOfLE (show (U:Set V)⊆T from Set.subset_insert _ _)).toHom
  intro a b
  exact (toBase a).trans (toBase b).symm
omit [Nonempty V] in
theorem exchange {F : V→Finset V} {U : Finset V} (part : Partition G U F)
    {i j x y z : V} (diff : i≠j) (xi : x∈F i) (outside : y∉U) (zj : z∈F j) (edge : G.Adj y z)
    (noncut : (G.induce ((F i).erase x:Set V)).Preconnected) (order : (F i).card≤(F j).card) :
    ∃K : V→Finset V,Partition G (insert y (U.erase x)) K ∧ score F < score K := by
  classical
  let K (l : V) := if l=i then (F i).erase x else if l=j then insert y (F j) else F l
  have old {v l : V} (h : v∈F l) : v∈U := (part.cover v).mpr ⟨l,h⟩
  have yoff (l : V) : y∉F l := fun h => outside (old h)
  have unique {l l' v : V} (h : v∈F l) (h' : v∈F l') : l=l' := by
    by_contra ne
    exact disjoint_left.mp (part.separate l l' ne) h h'
  have km (l v : V) : v∈K l ↔ (v≠x ∧ v∈F l) ∨ (l=j ∧ v=y) := by
    by_cases li : l=i
    · subst l; simp [K,diff]
    by_cases lj : l=j
    · subst l
      have no : x∉F j := fun h => diff (unique xi h)
      simp [K,li]
      grind
    have no : x∉F l := fun h => li (unique h xi)
    simp [K,li,lj]
    grind
  refine ⟨K,⟨?_,?_,?_⟩,?_⟩
  · intro v
    simp only [mem_insert,mem_erase,km,part.cover]
    grind
  · intro l l' ne
    apply Finset.disjoint_left.mpr
    intro v h h'
    rcases (km l v).mp h with ⟨_,h⟩|⟨lj,vy⟩ <;> rcases (km l' v).mp h' with ⟨_,h'⟩|⟨lj',vy'⟩
    · exact ne (unique h h')
    · exact outside (vy' ▸ old h)
    · exact outside (vy ▸ old h')
    · exact ne (lj.trans lj'.symm)
  · intro l
    by_cases li : l=i
    · rw [show K l = (F i).erase x by simp [K,li]]
      exact noncut
    by_cases lj : l=j
    · rw [show K l = insert y (F j) by simp [K,lj,diff.symm],coe_insert]
      exact insert_connected (part.connected j) zj edge
    rw [show K l = F l by simp [K,li,lj]]
    exact part.connected l
  · let S := (univ.erase i).erase j
    have jin : j∈univ.erase i := mem_erase.mpr ⟨diff.symm,mem_univ _⟩
    have sums (T : V→Finset V) : (∑l∈S,(T l).card^2)+(T j).card^2+(T i).card^2=score T := by
      rw [show (∑l∈S,(T l).card^2)+(T j).card^2=∑l∈univ.erase i,(T l).card^2 from
        sum_erase_add _ (fun l => (T l).card^2) jin]
      exact sum_erase_add _ (fun l => (T l).card^2) (mem_univ _)
    have remain : (∑l∈S,(K l).card^2)=∑l∈S,(F l).card^2 := by
      apply sum_congr rfl
      intro l hl
      simp [K,(mem_erase.mp (mem_erase.mp hl).2).1,(mem_erase.mp hl).1]
    have iCard : (K i).card+1=(F i).card := by simpa [K] using card_erase_add_one xi
    have jCard : (K j).card=(F j).card+1 := by simp [K,diff.symm,yoff j]
    rw [←sums K,←sums F,remain,jCard,←iCard]
    rw [←iCard] at order
    nlinarith
end Graph189OptimalExterior
end
-- Source module Graph189ExteriorHalf
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem high_exterior_half (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a∉p.support) {k : ℕ}
    (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree a) (minimum : ∀ v : V, 3 ≤ G.degree v)
    (uniqueLow : ∀ u v : V, G.degree u < k → G.degree v < k → u=v) :
    (∃ b : V, b∉p.support ∧ G.Adj a b ∧ k ≤ G.degree b) ∧
      G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  apply nonisolated_exterior_half p hp longest ha _ quota high minimum uniqueLow
  by_contra! empty
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [empty,Finset.card_empty,zero_add] at parts
  have num := contact_card_neighbors p hp a
  have min := minimum a
  change 3 ≤ (G.neighborFinset a).card at min
  have touch : (contactPositions p a).Nonempty := Finset.card_pos.mp (by omega)
  have shift := single_positions_lt_path_shell p hp longest ha touch
  have sub : p.support.toFinset.filter (fun z => G.dist a z=2) ⊆
      Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  have size := (Finset.card_le_card sub).trans quota
  change k ≤ (G.neighborFinset a).card at high
  omega
end Graph189ExteriorGap
end
-- Source module Graph189OptimalMidpoint
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_next_contact {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length)
    {F : V→Finset V} (part : Partition G p.support.toFinsetᶜ F)
    {i x w : V} (xi : x∈F i) (wi : w∈F i) {t : ℕ} (valid : t+1 < p.support.length)
    (left : G.Adj (p.getVert t) x) : ¬G.Adj w (p.getVert (t+1)) := by
  classical
  intro edge
  obtain ⟨s,hs⟩ := (part.connected i ⟨x,xi⟩ ⟨w,wi⟩).exists_isPath
  let emb := (Embedding.induce (G:=G) (F i : Set V)).toHom
  let r : G.Walk x w := s.map emb
  have path : r.IsPath := hs.map Subtype.val_injective
  have dis : List.Disjoint r.support p.support := by
    rw [List.disjoint_left]
    intro z hz on
    rw [show r.support=s.support.map emb from Walk.support_map _ _] at hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact (mem_compl.mp ((part.cover _).mpr ⟨i,v.property⟩)) (List.mem_toFinset.mpr on)
  have gap := interval_of_detour p hp longest ⟨t,by omega⟩ ⟨t+1,valid⟩
    (by change t < t+1; omega) r path dis (by simpa only [get_at] using left)
    (by simpa only [get_at] using edge)
  change t+1+r.support.length ≤ t+1 at gap
  have len := r.length_support
  omega
theorem midpoint_low {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length)
    {F : V→Finset V} (part : Partition G p.support.toFinsetᶜ F)
    (optimal : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length=p.length →
      ∀K : V→Finset V,Partition G q.support.toFinsetᶜ K → score K ≤ score F)
    {i x : V} (xi : x∈F i) (noncut : (G.induce ((F i).erase x:Set V)).Preconnected)
    {k : ℕ} (least : ∀j,(∃v∈F j,k ≤ G.degree v) → (F i).card≤(F j).card)
    {t : ℕ} (valid : t+2 < p.support.length)
    (left : G.Adj (p.getVert t) x) (right : G.Adj (p.getVert (t+2)) x)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    G.degree (p.getVert (t+1)) < k := by
  classical
  by_contra! high
  let y := p.getVert (t+1)
  have yon : y∈p.support.toFinset := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have xoff := mem_compl.mp ((part.cover _).mpr ⟨i,xi⟩)
  have ne : x≠y := fun e => xoff (e ▸ yon)
  obtain ⟨u,v,q,hq,len,swap⟩ := swap_contact_midpoint p hp
    (fun h => xoff (List.mem_toFinset.mpr h)) t valid left right
  have newU : q.support.toFinsetᶜ=insert y (p.support.toFinsetᶜ.erase x) := by
    ext z
    rw [swap]
    simp only [mem_compl,mem_insert,mem_erase]
    change (¬(z=x ∨ z≠y ∧ z∈p.support.toFinset)) ↔ z=y ∨ z≠x ∧ z∉p.support.toFinset
    grind
  have yoff : y∉q.support := by
    have h : y∈q.support.toFinsetᶜ := newU ▸ mem_insert_self _ _
    exact fun hy => (mem_compl.mp h) (List.mem_toFinset.mpr hy)
  obtain ⟨⟨z,zo,edge,zh⟩,_⟩ := high_exterior_half q hq
    (fun r hr => (longest r hr).trans_eq len.symm) yoff (quota _) high minimum uniqueLow
  have zout : z∈q.support.toFinsetᶜ := mem_compl.mpr (fun h => zo (List.mem_toFinset.mp h))
  rw [newU] at zout
  have old := (mem_erase.mp ((mem_insert.mp zout).resolve_left edge.ne.symm)).2
  obtain ⟨j,zj⟩ := (part.cover z).mp old
  have diff : i≠j := by
    rintro rfl
    exact no_next_contact p hp longest part xi zj (by omega) left edge.symm
  obtain ⟨K,data,increase⟩ := exchange part diff xi (fun h => mem_compl.mp h yon)
    zj edge noncut (least j ⟨z,zj,zh⟩)
  exact (Nat.not_lt_of_ge (optimal q hq len K (newU ▸ data))) increase
end Graph189OptimalExterior
end
-- Source module Graph189OptimalComponents
section
open SimpleGraph Finset
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem same_part {U : Finset V} {F : V→Finset V} (part : Partition G U F)
    (best : ∀K : V→Finset V,Partition G U K → score K ≤ score F)
    {i j x y : V} (xi : x∈F i) (yj : y∈F j) (edge : G.Adj x y) : i=j := by
  classical
  by_contra different
  have diff : i≠j := different
  let K (l : V) := if l=i then ∅ else if l=j then F i ∪ F j else F l
  have ki : K i=∅ := by simp [K]
  have kj : K j=F i∪F j := by simp [K,diff.symm]
  have other {l : V} (li : l≠i) (lj : l≠j) : K l=F l := by simp [K,li,lj]
  have unique {l l' v : V} (h : v∈F l) (h' : v∈F l') : l=l' := by
    by_contra ne
    exact Finset.disjoint_left.mp (part.separate l l' ne) h h'
  let dest (l : V) := if l=i then j else l
  have transfer {v l : V} (m : v∈F l) : v∈K (dest l) := by
    by_cases li : l=i
    · subst l; simpa [dest,kj] using (mem_union_left (F j) m)
    by_cases lj : l=j
    · subst l; simpa [dest,diff.symm,kj] using (mem_union_right (F i) m)
    simpa [dest,li,other li lj] using m
  have origin {v l : V} (m : v∈K l) : ∃t,v∈F t ∧ dest t=l := by
    by_cases li : l=i
    · subst l; simp [ki] at m
    by_cases lj : l=j
    · subst l; rw [kj] at m
      rcases mem_union.mp m with h|h
      · exact ⟨i,h,by simp [dest]⟩
      · exact ⟨j,h,by simp [dest,diff.symm]⟩
    exact ⟨l,other li lj ▸ m,by simp [dest,li]⟩
  have next : Partition G U K := by
    constructor
    · intro v
      rw [part.cover]
      constructor
      · rintro ⟨l,m⟩; exact ⟨dest l,transfer m⟩
      rintro ⟨l,m⟩
      obtain ⟨t,ht,_⟩ := origin m
      exact ⟨t,ht⟩
    · intro l l' ne
      apply Finset.disjoint_left.mpr
      intro v vl vl'
      obtain ⟨t,vt,tl⟩ := origin vl
      obtain ⟨s,vs,sl⟩ := origin vl'
      exact ne (tl.symm.trans ((congrArg dest (unique vt vs)).trans sl))
    · intro l
      by_cases li : l=i
      · subst l; rw [ki]; intro z; exact False.elim (notMem_empty _ z.property)
      by_cases lj : l=j
      · subst l
        rw [kj,coe_union]
        exact (G.connected_induce_union (part.connected i) (part.connected j) xi yj edge).preconnected
      rw [other li lj]; exact part.connected l
  let S := (univ.erase i).erase j
  have jin : j∈univ.erase i := mem_erase.mpr ⟨diff.symm,mem_univ _⟩
  have sums (T : V→Finset V) : (∑l∈S,(T l).card^2)+(T j).card^2+(T i).card^2=score T := by
    rw [show (∑l∈S,(T l).card^2)+(T j).card^2=∑l∈univ.erase i,(T l).card^2 from
      sum_erase_add _ (fun l => (T l).card^2) jin]
    exact sum_erase_add _ (fun l => (T l).card^2) (mem_univ _)
  have rem : (∑l∈S,(K l).card^2)=∑l∈S,(F l).card^2 := by
    apply sum_congr rfl
    intro l hl
    rw [other (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1]
  have bound := best K next
  rw [←sums K,←sums F,rem,ki,kj,card_union_of_disjoint (part.separate _ _ diff),card_empty] at bound
  have positive := Nat.mul_pos (card_pos.mpr ⟨x,xi⟩) (card_pos.mpr ⟨y,yj⟩)
  nlinarith
end Graph189OptimalExterior
end
-- Source module Graph189ConeNontrivial
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem deletion_gap {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (w : V) {x y : {u : V | u ≠ w}} (p : (G.induce {u : V | u ≠ w}).Walk x y)
    (hp : p.IsPath)
    (gap : ∀ a b, ∀ r : G.Walk a b, r.IsPath → r.support.length + 3 < Fintype.card V) :
    3 ≤ (univ.filter (fun v => v ∉ p.support)).card := by
  classical
  let S := {u : V | u ≠ w}
  let f := (Embedding.induce (G:=G) S).toHom
  have qpath := (Walk.isPath_map_iff_of_injective (p:=p) (f:=f) Subtype.val_injective).mpr hp
  have big := gap _ _ (p.map f) qpath
  rw [Walk.support_map,List.length_map] at big
  have part := card_filter_add_card_filter_not (s:=(univ : Finset S)) (p:=fun v => v ∈ p.support)
  have first : (univ.filter (fun v : S => v ∈ p.support)) = p.support.toFinset := by
    ext t
    simp
  rw [first,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at part
  have sz : Fintype.card S = Fintype.card V - 1 := by
    change Fintype.card {u : V // ¬u = w} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl (fun u : V => u = w),Fintype.card_subtype_eq]
  calc
    3 ≤ ((univ : Finset S).filter (fun t : S => ¬t ∈ p.support)).card := by omega
    _ = _ := by congr 1
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189DoubleExteriorShift
section
namespace Graph189ExteriorGap
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem double_positions_le_path_shell (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (wide : ∀ i∈contactPositions p a, ∀ j∈contactPositions p a, i < j → i+3 ≤ j) :
    2 * (contactPositions p a).card ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact omitted_contact_internal p hp longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let F := A.image (fun i => i+1)
  let W := F ∪ B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have disjoint : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,ei⟩ := mem_image.mp hv
    obtain ⟨j,hj,ej⟩ := mem_image.mp hw
    have := (internal j hj).1
    change i+1=v at ei
    change j-1=v at ej
    have := wide i hi j hj (by omega)
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = F ∪ B from rfl,card_union_of_disjoint disjoint,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj,
    show F = A.image (fun i => i+1) from rfl,card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) by
      intro i j eq; change i+1=j+1 at eq; omega)] at count
  change 2*A.card ≤ _
  omega
end Graph189ExteriorGap
end
-- Source module Graph189HighMinimumGap
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
private theorem exact_quota {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V) {k : ℕ} (cap : G.distEven a ≤ k+1) :
    (exactTwo G a).card ≤ k := by
  classical
  let T := exactTwo G a
  have missing : a ∉ T := by
    intro h
    have two : G.dist a a=2 := (mem_filter.mp h).2
    simp at two
  have cover : insert a T ⊆ univ.filter (fun z => Even (G.dist a z)) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · simp
    · rw [show G.dist a v=2 from (mem_filter.mp h).2]; decide
  have sz := card_le_card cover
  rw [card_insert_of_notMem missing] at sz
  change T.card+1 ≤ G.distEven a at sz
  change T.card ≤ k
  omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem no_high_off_almost_longest {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ p.length)
    (near : Fintype.card V ≤ p.support.length+3)
    (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v, 3 ≤ G.degree v) {x : V} (hx : x ∉ p.support) :
    G.degree x < G.secondSmallestDegree := by
  classical
  by_contra! hi
  have uq (a b : V) (ha : G.degree a < G.secondSmallestDegree) (hb : G.degree b < G.secondSmallestDegree) :
      a=b := by
    by_contra h
    exact (degree_pair (G:=G) a b h).elim (fun h => by omega) (fun h => by omega)
  obtain ⟨_,half⟩ := high_exterior_half p hp longest hx (exact_quota x (cap x)) hi minimum uq
  let T := univ \ p.support.toFinset
  have sz : T.card + p.support.length = Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at h
  have xin : x ∈ T := mem_sdiff.mpr ⟨mem_univ _,fun h => hx (List.mem_toFinset.mp h)⟩
  have sub : G.neighborFinset x \ p.support.toFinset ⊆ T.erase x := by
    intro y hy
    obtain ⟨edge,off⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp edge).ne.symm,mem_sdiff.mpr ⟨mem_univ _,off⟩⟩
  have bound := card_le_card sub
  have one := card_erase_add_one xin
  omega
theorem near_longest_has_hamiltonian_low_deletion {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ p.length)
    (near : Fintype.card V ≤ p.support.length+3)
    (notTrace : ¬ ∃ x y, ∃ q : G.Walk x y, q.IsHamiltonian)
    (k5 : 5 ≤ G.secondSmallestDegree) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v : V, 3 ≤ G.degree v) :
    ∃ z : V, G.degree z < G.secondSmallestDegree ∧
      ∃ x y, ∃ q : (G.induce {a : V | a ≠ z}).Walk x y, q.IsHamiltonian := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, a ∉ p.support := by
    by_contra! covers
    exact notTrace ⟨u,v,p,hp.isHamiltonian_of_mem covers⟩
  have low := no_high_off_almost_longest p hp longest near k5 cap minimum ha
  let S := {z : V | z ≠ a}
  have sub : ∀ x ∈ p.support, x ∈ S := fun z hz eq => ha (eq ▸ hz)
  let q := p.induce S sub
  let f := (Embedding.induce (G:=G) S).toHom
  have mapped : q.map f = p := Walk.map_induce p sub
  have path : q.IsPath := (Walk.isPath_map_iff_of_injective (f:=f) Subtype.val_injective).mp
    (by rw [mapped]; exact hp)
  refine ⟨a,low,_,_,q,path.isHamiltonian_of_mem ?_⟩
  intro z
  have belongs : z.val ∈ p.support := by
    by_contra off
    have zlow := no_high_off_almost_longest p hp longest near k5 cap minimum off
    exact (degree_pair (G:=G) z.val a z.property).elim (fun h => by omega) (fun h => by omega)
  have supp : List.map Subtype.val q.support = p.support := by
    calc
      List.map Subtype.val q.support = (q.map f).support := (Walk.support_map f q).symm
      _ = p.support := congrArg (fun r : G.Walk u v => r.support) mapped
  rw [←supp] at belongs
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp belongs
  exact (Subtype.ext eq : t = z) ▸ ht
theorem high_min_longest_gap {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ p.length)
    (notTrace : ¬ ∃ x y, ∃ q : G.Walk x y, q.IsHamiltonian)
    (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v, G.secondSmallestDegree < 2*G.degree v) :
    p.support.length+3 < Fintype.card V := by
  classical
  by_contra! near
  have three (v : V) : 3 ≤ G.degree v := by have := minimum v; omega
  obtain ⟨a,ha⟩ : ∃ a, a ∉ p.support := by
    by_contra! covers
    exact notTrace ⟨u,v,p,hp.isHamiltonian_of_mem covers⟩
  have low := no_high_off_almost_longest p hp longest near k5 cap three ha
  have solo (b : V) (hb : b ∉ p.support) : b=a := by
    by_contra h
    have bl := no_high_off_almost_longest p hp longest near k5 cap three hb
    exact (degree_pair (G:=G) b a h).elim (fun h => by omega) (fun h => by omega)
  have wide (i : ℕ) (hi : i ∈ contactPositions p a) (j : ℕ) (hj : j ∈ contactPositions p a)
      (ord : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨jr,jc⟩ := (mem_contactPositions p a j).mp hj
    have spaced := omitted_contact_spacing p hp longest ha ⟨i,ir⟩ ⟨j,jr⟩ ord
      (by simpa [get_at] using ic) (by simpa [get_at] using jc)
    by_contra! bad
    have eq : j=i+2 := by change i+2 ≤ j at spaced; omega
    obtain ⟨b,c,q,hq,len,supp⟩ := swap_contact_midpoint p hp ha i (eq ▸ jr) ic (eq ▸ jc)
    have md : p.getVert (i+1) ≠ a := fun e => ha (e ▸ p.getVert_mem_support _)
    have off : p.getVert (i+1) ∉ q.support := by
      intro h
      have on := List.mem_toFinset.mpr h
      rw [supp] at on
      exact (mem_insert.mp on).elim md (fun j => (mem_erase.mp j).1 rfl)
    have longest' : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ q.length := by
      intro x y r hr
      rw [len]
      exact longest r hr
    have near' : Fintype.card V ≤ q.support.length+3 := by
      rw [q.length_support,len,←p.length_support]
      exact near
    have midlow := no_high_off_almost_longest q hq longest' near' k5 cap three off
    have different : p.getVert (i+1) ≠ a := fun e => ha (e ▸ p.getVert_mem_support _)
    exact (degree_pair (G:=G) (p.getVert (i+1)) a different).elim (fun h => by omega) (fun h => by omega)
  have costs := double_positions_le_path_shell p hp longest ha wide
  rw [contact_card_neighbors p hp a] at costs
  have sub : G.neighborFinset a ⊆ p.support.toFinset := by
    intro b hb
    apply List.mem_toFinset.mpr
    by_contra absent
    exact ((G.mem_neighborFinset a b).mp hb).ne (solo b absent).symm
  rw [inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree] at costs
  have bound : p.support.toFinset.filter (fun v => G.dist a v = 2) ⊆ exactTwo G a :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have quota := (card_le_card bound).trans (exact_quota a (cap a))
  have := minimum a
  omega
private theorem exists_longest_from_vertex {W : Type*} [Fintype W] {G : SimpleGraph W} (a : W) :
    ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧
      ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → q.length ≤ p.length := by
  classical
  let Good (m : ℕ) := ∃ x y, ∃ q : G.Walk x y, q.IsPath ∧ q.length=m
  have base : Good 0 := ⟨a,a,.nil,by simp,rfl⟩
  obtain ⟨x,y,p,hp,sz⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card W)) base
  have maximal {i j} (q : G.Walk i j) (hq : q.IsPath) : q.length ≤ p.length := by
    rw [sz]
    have len := q.length_support
    have bound := hq.support_nodup.length_le_card
    exact Nat.le_findGreatest (by omega) (show Good q.length from ⟨i,j,q,hq,rfl⟩)
  exact ⟨x,y,p,hp,maximal⟩
theorem high_min_all_paths_gap
    (notTrace : ¬ ∃ x y, ∃ q : G.Walk x y, q.IsHamiltonian)
    (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v, G.secondSmallestDegree < 2*G.degree v) :
    ∀ a b, ∀ r : G.Walk a b, r.IsPath → r.support.length+3 < Fintype.card V := by
  classical
  intro a b r hr
  obtain ⟨x,y,p,hp,maximal⟩ := exists_longest_from_vertex (G:=G) a
  have upper := high_min_longest_gap p hp maximal notTrace k5 cap minimum
  have le := maximal r hr
  have l1 := r.length_support
  have l2 := p.length_support
  omega
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189RootedSplice
section
namespace Graph189RootedSplice
open SimpleGraph Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem splice_path (p : G.Walk x y) (hp : p.IsPath)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ r.support = A ++ q.support ++ B := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  exact ⟨_,_,r,Walk.IsPath.mk' (by rwa [rs]),rs⟩
theorem rooted_gap (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root ∈ p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length ∨ root ∈ J := by
  classical
  obtain ⟨u,v,r,hr,rs⟩ := splice_path p hp A J B split q hq disjoint left right
  by_cases kept : root∈J
  · exact Or.inr kept
  · have member : root∈r.support := by
      rw [rs]
      rw [split] at on
      simp only [List.mem_append] at on ⊢
      tauto
    have max := longest r hr member
    have lhs := r.length_support
    have rhs := p.length_support
    rw [rs] at lhs
    rw [split] at rhs
    simp only [List.length_append] at lhs rhs
    exact Or.inl (by omega)
theorem rooted_interval (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val ∨
      root ∈ (p.support.drop (i.val+1)).take (j.val-(i.val+1)) := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := rooted_gap p hp on longest _ _ _ split q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  rcases bound with yes|no
  · exact Or.inl (by omega)
  · exact Or.inr no
theorem rooted_contact_internal (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root ∈ p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (off : a∉p.support) (i : ℕ) (ri : i < p.support.length) (edge : G.Adj (p.getVert i) a) :
    0 < i ∧ i+1 < p.support.length := by
  classical
  have ext (A B : List V) (split : p.support=A++[]++B)
      (lc : ∀ z∈A.getLast?, G.Adj z a) (rc : ∀ z∈B.head?, G.Adj a z) : False := by
    have s := rooted_gap p hp on longest A [] B split (Walk.nil : G.Walk a a) (by simp)
      (by simpa [List.disjoint_left] using off) lc rc
    simp at s
  constructor
  · by_contra! bad
    obtain rfl : i=0 := by omega
    apply ext [] p.support (by simp) (by simp)
    intro z hz
    rw [List.head?_eq_some_head p.support_ne_nil,p.head_support] at hz
    have eq : x=z := by simpa using hz
    simpa [←eq] using edge.symm
  · by_contra! bad
    have il : i=p.length := by have := p.length_support; omega
    apply ext p.support [] (by simp) ?_ (by simp)
    intro z hz
    rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support] at hz
    have eq : y=z := by simpa using hz
    simpa [il,←eq] using edge
theorem rooted_short_detour (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root ∈ p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {i j : ℕ} (ri : i < p.support.length) (rj : j < p.support.length) (lt : i < j)
    (q : G.Walk a b) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
    (first : G.Adj (p.getVert i) a) (last : G.Adj b (p.getVert j)) :
    i+1+q.support.length ≤ j ∨ (i+2 ≤ j ∧ (j=i+2 → root=p.getVert (i+1))) := by
  have h := rooted_interval p hp on longest ⟨i,ri⟩ ⟨j,rj⟩ lt q hq dis
    (by simpa [get_at] using first) (by simpa [get_at] using last)
  rcases h with yes|exception
  · exact Or.inl yes
  · change root ∈ (p.support.drop (i+1)).take (j-(i+1)) at exception
    have greater : i+2 ≤ j := by
      by_contra! bad
      have zero : j-(i+1)=0 := by omega
      simp [zero] at exception
    refine Or.inr ⟨greater,?_⟩
    intro h
    have one : j-(i+1)=1 := by omega
    rw [one] at exception
    have valid : i+1 < p.support.length := by omega
    have take : (p.support.drop (i+1)).take 1=[p.support[i+1]] := by
      simpa [List.head?_drop, List.getElem?_eq_getElem valid] using (List.take_one (l:=p.support.drop (i+1)))
    simpa [take, get_at] using exception
end Graph189RootedSplice
end
-- Source module Graph189RootedColumns
section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
private theorem card_cross_rooted (A B : Finset ℕ) (r : ℕ) (positive : ∀ i∈A, 0 < i)
    (separated : ∀ i∈A, ∀ j∈B, i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨
      (i+2=j ∧ i+1=r) ∨ (j+2=i ∧ j+1=r)) :
    A.card+B.card ≤ (crossIndices A B).card+1 := by
  have ov : (A.image (fun i => i-1)) ∩ ((A∩B).image (fun i => i+1)) ⊆ {r} := by
    intro t ht
    obtain ⟨ht,hw⟩ := Finset.mem_inter.mp ht
    apply Finset.mem_singleton.mpr
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hw
    have := positive i hi
    rcases separated i hi j (Finset.mem_inter.mp hj).2 with h | h | h | ⟨h,w⟩ | ⟨h,w⟩ <;> omega
  have dis₂ : Disjoint (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    have hb := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := positive i hi
      rcases separated i hi t hb with h | h | h | ⟨h,w⟩ | ⟨h,w⟩ <;> omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      rcases separated i (Finset.mem_inter.mp hi).1 t hb with h | h | h | ⟨h,w⟩ | ⟨h,w⟩ <;> omega
  have inj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj heq
    change i-1=j-1 at heq
    have := positive i hi
    have := positive j hj
    omega
  have cover : (B \ A) ∪ (A∩B) = B := by ext t; simp; tauto
  have dis : Disjoint (B \ A) (A∩B) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have hc := Finset.card_union_of_disjoint dis
  rw [cover] at hc
  have upper : ((A.image (fun i => i-1)) ∩ ((A∩B).image (fun i => i+1))).card ≤ 1 := by
    simpa using Finset.card_le_card ov
  have sum := Finset.card_union_add_card_inter (A.image (fun i => i-1)) ((A∩B).image (fun i => i+1))
  rw [Finset.card_image_of_injOn inj,Finset.card_image_of_injective _
    (show Function.Injective (fun i : ℕ => i+1) by intro i j h; change i+1=j+1 at h; omega)] at sum
  rw [crossIndices,Finset.card_union_of_disjoint dis₂]
  omega
private theorem own_spacing (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (off : a∉p.support) {i j : ℕ} (hi : i∈contactPositions p a) (hj : j∈contactPositions p a)
    (lt : i < j) : i+2 ≤ j := by
  obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
  obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
  have h := rooted_short_detour p hp on longest ri rj lt (Walk.nil : G.Walk a a) (by simp)
    (by simpa [List.disjoint_left] using off) ci cj.symm
  rcases h with yes|no
  · change i+1+1 ≤ j at yes
    omega
  · exact no.1
private theorem cross_spacing (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) {i j : ℕ}
    (hi : i∈contactPositions p a) (hj : j∈contactPositions p b) (lt : i < j) :
    i+3 ≤ j ∨ (i+2=j ∧ root=p.getVert (i+1)) := by
  obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
  obtain ⟨rj,cj⟩ := (mem_contactPositions p b j).mp hj
  let q : G.Walk a b := Walk.cons ab Walk.nil
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,ab.ne])
  have dis : List.Disjoint q.support p.support := by
    rw [List.disjoint_left]
    intro z hz h
    rcases (show z=a ∨ z=b by simpa [q] using hz) with rfl|rfl
    · exact ha h
    · exact hb h
  rcases rooted_short_detour p hp on longest ri rj lt q hq dis ci cj.symm with ok|exception
  · exact Or.inl (by simpa [q] using ok)
  · by_cases h : i+3 ≤ j
    · exact Or.inl h
    · have low := exception.1
      have eq : i+2=j := by omega
      exact Or.inr ⟨eq,exception.2 eq.symm⟩
theorem rooted_cross_positions [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    (contactPositions p a).card + (contactPositions p b).card ≤
      (p.support.toFinset.filter (fun z => G.dist a z=2)).card+1 := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  have inside (i : ℕ) (h : i∈A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨hi,hc⟩ := (mem_contactPositions p a i).mp h
    exact rooted_contact_internal p hp on longest ha i hi hc
  have own (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j :=
    own_spacing p hp on longest ha hi hj lt
  obtain ⟨index,valid,eqRoot⟩ := List.mem_iff_getElem.mp on
  have pinned : p.getVert index=root := (get_at p valid).symm.trans eqRoot
  have atRoot (i : ℕ) (range : i < p.support.length) (hi : root=p.getVert i) : i=index :=
    hp.getVert_injOn (by change i ≤ p.length; have := p.length_support; omega)
      (by change index ≤ p.length; have := p.length_support; omega) (hi.symm.trans pinned.symm)
  have separate (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈B) : i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨
      (i+2=j ∧ i+1=index) ∨ (j+2=i ∧ j+1=index) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · rcases cross_spacing p hp on longest ha hb ab hi hj lt with h|⟨h,rootAt⟩
      · exact Or.inr (Or.inl h)
      · have limit := ((mem_contactPositions p b j).mp hj).1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,atRoot _ (by omega) rootAt⟩)))
    · exact Or.inl eq
    · rcases cross_spacing p hp on longest hb ha ab.symm hj hi gt with h|⟨h,rootAt⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · have limit := ((mem_contactPositions p a i).mp hi).1
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,atRoot _ (by omega) rootAt⟩)))
  have shell (i : ℕ) (hi : i∈crossIndices A B) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    have different (j : ℕ) : a≠p.getVert j := fun eq => ha (eq ▸ p.getVert_mem_support j)
    have ls := p.length_support
    have via (i j : ℕ) (hpi : i < p.support.length) (hj : j∈A) (no : i∉A)
        (ij : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i)=2 := by
      have hc := ((mem_contactPositions p a j).mp hj).2
      exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hpi,h.symm⟩)) hc.symm ij
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨pos,back⟩ := inside j hj
        have inrange : j-1 < p.support.length := by omega
        refine ⟨inrange,via (j-1) j inrange hj (fun hi => ?_) ?_⟩
        · have aux := own (j-1) j hi hj (by omega)
          omega
        · have edge := p.adj_getVert_succ (i := j-1) (by omega)
          rwa [show j-1+1=j by omega] at edge
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have jA := (Finset.mem_inter.mp hj).1
        obtain ⟨_,back⟩ := inside j jA
        refine ⟨back,via (j+1) j back jA (fun hi => ?_) ?_⟩
        · have aux := own j (j+1) jA hi (by omega)
          omega
        · exact (p.adj_getVert_succ (i := j) (by omega)).symm
    · obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ri,ci⟩ := (mem_contactPositions p b i).mp hB
      exact ⟨ri,two_step_metric (different _) (fun h => hA ((mem_contactPositions p a i).mpr ⟨ri,h.symm⟩)) ab ci⟩
  have inj : Set.InjOn p.getVert ((crossIndices A B : Finset ℕ) : Set ℕ) := by
    intro i hi j hj same
    exact hp.getVert_injOn (by change i ≤ p.length; have := (shell i hi).1; have := p.length_support; omega)
      (by change j ≤ p.length; have := (shell j hj).1; have := p.length_support; omega) same
  have incl : (crossIndices A B).image p.getVert ⊆ p.support.toFinset.filter (fun z => G.dist a z=2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),(shell i hi).2⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bound
  exact (card_cross_rooted A B index (fun i h => (inside i h).1) separate).trans (by omega)
theorem rooted_single_shift [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (touch : (contactPositions p a).Nonempty) :
    (contactPositions p a).card + 1 ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  let m := A.max' touch
  have hm : m ∈ A := Finset.max'_mem _ _
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact rooted_contact_internal p hp on longest ha i ri ci
  have spaced (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j :=
    own_spacing p hp on longest ha hi hj lt
  let B := A.image (fun i => i-1)
  let W := insert (m+1) B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_insert.mp hi with rfl|h
    · have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have maxoutside : m+1 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have lim : i ≤ m := Finset.le_max' _ _ hi
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = insert (m+1) B from rfl,card_insert_of_notMem maxoutside,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj] at count
  exact count
end Graph189RootedSplice
end
-- Source module Graph189RootedOmission
section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
private theorem rooted_contact_degree_raw (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+2+((G.neighborFinset b \ p.support.toFinset) ∩ G.neighborFinset a).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let D := B \ P
  let C := D ∩ A
  let X := (D.erase a) \ A
  let Q := P.filter (fun z => G.dist a z=2)
  have acol := rooted_cross_positions p hp on longest ha hb ab
  rw [contact_card_neighbors p hp a,contact_card_neighbors p hp b] at acol
  change (A∩P).card+(B∩P).card ≤ Q.card+1 at acol
  have ain : a∈D := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,
    fun h => ha (List.mem_toFinset.mp h)⟩
  have inter : (D.erase a) ∩ A = C := by
    ext z
    simp only [C,Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hd⟩,hA⟩
      exact ⟨hd,hA⟩
    · rintro ⟨hd,hA⟩
      exact ⟨⟨fun eq => G.irrefl (eq ▸ (G.mem_neighborFinset a z).mp hA),hd⟩,hA⟩
  have part₁ := Finset.card_sdiff_add_card_inter B P
  have part₂ := Finset.card_erase_add_one ain
  have part₃ := Finset.card_sdiff_add_card_inter (D.erase a) A
  rw [inter] at part₃
  change X.card+C.card=(D.erase a).card at part₃
  have shell (z : V) (hz : z∈X) : G.dist a z=2 := by
    obtain ⟨hD,hA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hD
    have hzB := (Finset.mem_sdiff.mp hd).1
    exact two_step_metric ne.symm (fun hadj => hA ((G.mem_neighborFinset a z).mpr hadj)) ab
      ((G.mem_neighborFinset b z).mp hzB).symm
  have dis : Disjoint Q X := Finset.disjoint_left.mpr (by
    intro z hQ hX
    have dm := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).2
    exact (Finset.mem_sdiff.mp dm).2 (Finset.mem_filter.mp hQ).1)
  have incl : Q ∪ X ⊆ Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact shell z h
  have total := (Finset.card_le_card incl).trans quota
  rw [Finset.card_union_of_disjoint dis] at total
  change D.card+(B∩P).card=B.card at part₁
  change (A∩P).card+B.card ≤ k+2+C.card
  omega
theorem rooted_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+1+(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let C := (B \ P) ∩ A
  have bound := rooted_contact_degree_raw p hp on longest ha hb ab quota
  change (A∩P).card+G.degree b ≤ k+2+C.card at bound
  have absent : b∉C := by
    intro h
    have nb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp nb)
  have share : insert b C ⊆ A \ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,
        fun h => hb (List.mem_toFinset.mp h)⟩
    · obtain ⟨hD,hA⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨hA,(Finset.mem_sdiff.mp hD).2⟩
  have count := Finset.card_le_card share
  rw [Finset.card_insert_of_notMem absent] at count
  change (A∩P).card+G.degree b ≤ k+1+(A \ P).card
  omega
private theorem exact_quota {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V) {k : ℕ} (cap : G.distEven a ≤ k+1) :
    (exactTwo G a).card ≤ k := by
  classical
  let T := exactTwo G a
  have missing : a ∉ T := by
    intro h
    have two : G.dist a a=2 := (mem_filter.mp h).2
    simp at two
  have cover : insert a T ⊆ univ.filter (fun z => Even (G.dist a z)) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · simp
    · rw [show G.dist a v=2 from (mem_filter.mp h).2]; decide
  have sz := card_le_card cover
  rw [card_insert_of_notMem missing] at sz
  change T.card+1 ≤ G.distEven a at sz
  change T.card ≤ k
  omega
theorem rooted_half_exterior [Nontrivial V] (root : V) (least : G.degree root=G.minDegree)
    (p : G.Walk x y) (hp : p.IsPath) (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (off : a∉p.support) (positive : 1 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) :
    G.secondSmallestDegree/2 ≤ (G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let k := G.secondSmallestDegree
  have high (b : V) (hb : b ∉ p.support) : k ≤ G.degree b := by
    have different : b≠root := fun h => hb (h ▸ on)
    rcases degree_pair (G:=G) b root different with h|h
    · exact h
    · rw [least] at h
      exact h.trans (G.minDegree_le_degree b)
  have quota : (exactTwo G a).card ≤ k := exact_quota a (cap a)
  have neighbors := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [G.card_neighborFinset_eq_degree] at neighbors
  have ha := high a off
  have existsEdge : ∃ b, G.Adj a b ∧ b∉p.support := by
    by_contra! allOn
    have inside : G.neighborFinset a ⊆ p.support.toFinset := fun b hb =>
      List.mem_toFinset.mpr (allOn b ((G.mem_neighborFinset _ _).mp hb))
    have counts := contact_card_neighbors p hp a
    rw [Finset.inter_eq_left.mpr inside,G.card_neighborFinset_eq_degree] at counts
    have pos : (contactPositions p a).Nonempty := Finset.card_pos.mp (by rw [counts]; omega)
    have charge := rooted_single_shift p hp on longest off pos
    have sub : p.support.toFinset.filter (fun v => G.dist a v=2) ⊆ exactTwo G a :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    rw [counts] at charge
    have := (Finset.card_le_card sub).trans quota
    omega
  obtain ⟨b,ab,out⟩ := existsEdge
  have bound := rooted_contact_degree p hp on longest off out ab (k:=k) quota
  have hb := high b out
  change k/2 ≤ _
  omega
theorem rooted_omission [Nontrivial V] (root : V) (least : G.degree root = G.minDegree)
    (notTrace : ¬ ∃ a b, ∃ q : G.Walk a b, q.IsHamiltonian)
    (positive : 1 ≤ G.secondSmallestDegree) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (p : G.Walk x y) (hp : p.IsPath) (on : root∈p.support) :
    p.support.length+G.secondSmallestDegree/2+1 ≤ Fintype.card V := by
  classical
  let Good (m : ℕ) := ∃ a b, ∃ q : G.Walk a b, q.IsPath ∧ root∈q.support ∧ q.length=m
  have base : Good 0 := ⟨root,root,.nil,by simp,by simp,rfl⟩
  obtain ⟨u,v,q,hq,kept,len⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  have longest {u v} (r : G.Walk u v) (hr : r.IsPath) (inside : root∈r.support) : r.length ≤ q.length := by
    rw [len]
    have h := r.length_support
    have bound := hr.support_nodup.length_le_card
    exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,inside,rfl⟩)
  obtain ⟨a,ha⟩ : ∃ a, a∉q.support := by
    by_contra! allIn
    exact notTrace ⟨u,v,q,hq.isHamiltonian_of_mem allIn⟩
  have half := rooted_half_exterior root least q hq kept longest ha positive cap
  let W := G.neighborFinset a \ q.support.toFinset
  have no : a∉W := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
  have new := card_outside_add_path q hq (insert a W) (by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact ha
    · exact fun hv => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv))
  rw [card_insert_of_notMem no] at new
  change G.secondSmallestDegree/2 ≤ W.card at half
  have max := longest p hp on
  have qlen := q.length_support
  have plen := p.length_support
  omega
end Graph189RootedSplice
end
-- Source module Graph189SmallMinimumOrder
section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
private theorem singleton_gap (p : G.Walk x y) (hp : p.IsPath) {z : V} (off : z∉p.support)
    (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (A J B : List V) (split : p.support=A++J++B) (left : ∀ t∈A.getLast?, G.Adj t z)
    (right : ∀ t∈B.head?, G.Adj z t) : m ≤ J.length := by
  obtain ⟨u,v,r,hr,supp⟩ := splice_path p hp A J B split (Walk.nil : G.Walk z z) (by simp)
    (by simpa [List.disjoint_left] using off) left right
  have contains : z∈r.support := by simp [supp]
  have gap := miss r hr contains
  rw [supp] at gap
  rw [split] at size
  simp only [Walk.support_nil,List.length_append,List.length_singleton] at gap size
  omega
private theorem singleton_prefix (p : G.Walk x y) (hp : p.IsPath)
    {z : V} (off : z∉p.support) (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (i : Fin p.support.length)
    (contact : G.Adj z p.support[i.val]) : m ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := singleton_gap p hp off size miss [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
private theorem singleton_suffix (p : G.Walk x y) (hp : p.IsPath)
    {z : V} (off : z∉p.support) (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (i : Fin p.support.length)
    (contact : G.Adj p.support[i.val] z) : i.val + 1 + m ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := singleton_gap p hp off size miss (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
private theorem singleton_interval (p : G.Walk x y) (hp : p.IsPath)
    {z : V} (off : z∉p.support) (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (i j : Fin p.support.length) (hij : i < j)
    (left : G.Adj p.support[i.val] z) (right : G.Adj z p.support[j.val]) :
    i.val+1+m ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := singleton_gap p hp off size miss _ _ _ split (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
variable [DecidableEq V] [DecidableRel G.Adj]
theorem order_of_rooted_gap (z : V) (positive : 1 ≤ G.degree z) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    {u v : {t : V | t≠z}} (q : (G.induce {t : V | t≠z}).Walk u v) (hq : q.IsHamiltonian) :
    (G.degree z+1)*(m+1) ≤ Fintype.card V := by
  classical
  let S := {t : V | t≠z}
  let f := (Embedding.induce (G:=G) S).toHom
  let p := q.map f
  have hp : p.IsPath := hq.isPath.map Subtype.val_injective
  have supp : p.support=List.map Subtype.val q.support := Walk.support_map f q
  have outside : z ∉ p.support := by
    rw [supp]
    rintro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    exact a.property e
  have on (a : V) (ha : a≠z) : a∈p.support := by
    rw [supp]
    exact List.mem_map.mpr ⟨⟨a,ha⟩,hq.mem_support _,rfl⟩
  have eq : insert z p.support.toFinset=univ := by
    ext a
    simp only [mem_insert, List.mem_toFinset, mem_univ, iff_true]
    exact em (a=z) |>.imp_right (on a)
  have size : p.support.length+1 = Fintype.card V := by
    have c := congrArg Finset.card eq
    rwa [card_insert_of_notMem (fun h => outside (List.mem_toFinset.mp h)),
      List.toFinset_card_of_nodup hp.support_nodup,card_univ] at c
  have sub : G.neighborFinset z ⊆ p.support.toFinset := fun a ha =>
    List.mem_toFinset.mpr (on a ((G.mem_neighborFinset z a).mp ha).ne.symm)
  let A := contactPositions p z
  have count : A.card=G.degree z := by
    rw [show A=contactPositions p z from rfl,contact_card_neighbors p hp z,inter_eq_left.mpr sub,
      G.card_neighborFinset_eq_degree]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le positive
  have same : A.card=d+1 := by omega
  let mark := A.orderEmbOfFin same
  have contact (i : Fin (d+1)) : mark i < p.support.length ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem same i)
  have first := singleton_prefix p hp outside size miss ⟨mark 0,(contact 0).1⟩
    (by simpa [get_at] using (contact 0).2.symm)
  have last := singleton_suffix p hp outside size miss ⟨mark (Fin.last d),(contact _).1⟩
    (by simpa [get_at] using (contact (Fin.last d)).2)
  have span (i : Fin (d+1)) : m+i.val*(m+1) ≤ mark i := by
    induction i using Fin.induction with
    | zero => simpa using first
    | succ i ih =>
      have gap := singleton_interval p hp outside size miss
        ⟨mark i.castSucc,(contact _).1⟩ ⟨mark i.succ,(contact _).1⟩ (mark.strictMono i.castSucc_lt_succ)
        (by simpa [get_at] using (contact i.castSucc).2)
        (by simpa [get_at] using (contact i.succ).2.symm)
      change mark i.castSucc+1+m ≤ mark i.succ at gap
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have bound := span (Fin.last d)
  simp only [Fin.val_last] at bound
  change mark (Fin.last d)+1+m ≤ p.support.length at last
  have eqd : G.degree z+1=d+2 := by omega
  rw [eqd]
  nlinarith
end Graph189RootedSplice
end
-- Source module Graph189TwoTightGaps
section
namespace Graph189RootedSplice
private theorem accumulate (f : Nat→Nat) (a t step : Nat)
    (rise : ∀ i, a ≤ i → i < a+t → f i+step ≤ f (i+1)) :
    f a+t*step ≤ f (a+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have past := ih (fun i lo hi => rise i lo (by omega))
    have last := rise (a+t) (by omega) (by omega)
    rw [Nat.succ_mul]
    change _ ≤ f (a+t+1)
    omega
theorem two_tight_gaps {d m : Nat} (f : Nat → Nat) (positive : 1 ≤ m)
    (lengths : ∀ i : Fin (d+1), m ≤ f (i.val+1)-f i.val-1)
    (ending : f (d+1)≤(d+1)*m+2*d) :
    ∃ i j : Fin (d+1), i < j ∧ f (i.val+1)-f i.val-1=m ∧ f (j.val+1)-f j.val-1=m := by
  let gap (i : Fin (d+1)) := f (i.val+1)-f i.val-1
  have strict (i : Nat) (hi : i < d+1) (more : gap ⟨i,hi⟩≠m) :
      f i+(m+2) ≤ f (i+1) := by
    have low := lengths ⟨i,hi⟩
    change m ≤ f (i+1)-f i-1 at low
    change f (i+1)-f i-1≠m at more
    omega
  have expand : (d+1)*(m+2)=(d+1)*m+2*d+2 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_two,Nat.two_mul]
    omega
  have first : ∃ i : Fin (d+1), gap i=m := by
    apply Classical.byContradiction
    intro noFirst
    have all (i : Fin (d+1)) : gap i ≠ m := fun eq => noFirst ⟨i,eq⟩
    have bound := accumulate f 0 (d+1) (m+2) (fun i _ hi => strict i (by omega) (all _))
    simp only [Nat.zero_add] at bound
    omega
  obtain ⟨i,hi⟩ := first
  have other : ∃ j : Fin (d+1), j≠i ∧ gap j=m := by
    apply Classical.byContradiction
    intro none
    have away (j : Nat) (hj : j < d+1) (ji : j≠i.val) : gap ⟨j,hj⟩≠m := by
      intro eq
      exact none ⟨⟨j,hj⟩,fun same => ji (congrArg Fin.val same),eq⟩
    have left := accumulate f 0 i.val (m+2)
      (fun j _ hj => strict j (by omega) (away j (by omega) (by omega)))
    simp only [Nat.zero_add] at left
    have mid : f i.val+(m+1) ≤ f (i.val+1) := by
      have low := lengths i
      omega
    have right := accumulate f (i.val+1) (d-i.val) (m+2)
      (fun j lo hj => strict j (by omega) (away j (by omega) (by omega)))
    have endEq : i.val+1+(d-i.val)=d+1 := by omega
    rw [endEq] at right
    have sumEq : i.val*(m+2)+(d-i.val)*(m+2)=d*(m+2) := by
      rw [← Nat.add_mul,show i.val+(d-i.val)=d by omega]
    have lastEq : d*(m+2)+(m+1)=(d+1)*m+2*d+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_two,Nat.two_mul]
      omega
    omega
  obtain ⟨j,ji,hj⟩ := other
  by_cases less : j < i
  · exact ⟨j,i,less,hj,hi⟩
  · have diff : j.val≠i.val := fun eq => ji (Fin.ext eq)
    exact ⟨i,j,by change i.val < j.val; change ¬j.val < i.val at less; omega,hi,hj⟩
end Graph189RootedSplice
end
-- Source module Graph189NearFinal
section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap Graph189ExteriorDegreeCycle Graph189LayerCover
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem hamilton_connected_rooted_exterior (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z)
    (half : 2*G.degree z ≤ G.secondSmallestDegree) (cap : ∀ a, G.distEven a ≤ G.secondSmallestDegree+1)
    {u v : {b : V | b≠z}} (r : (G.induce {b : V | b≠z}).Walk u v) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    U.card ≤ G.secondSmallestDegree+1-G.degree z ∧
    ∀ a b : U, a≠b → ∃ p : (G.induce (U : Set V)).Walk a b, p.IsHamiltonian := by
  classical
  intro U
  let k := G.secondSmallestDegree
  let d := G.degree z
  have equal : U.card+q.support.length=Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have miss {i j} (p : G.Walk i j) (hp : p.IsPath) (hz : z∈p.support) :
       p.support.length+U.card ≤ Fintype.card V := by
    have h := longest p hp hz
    have p1 := p.length_support
    have q1 := q.length_support
    omega
  have lower := order_of_rooted_gap z (by omega) miss r hr
  have upper := Graph189LayerCutoff.order_of_small_degree G connected z G.secondSmallestDegree cap (by omega)
  change (d+1)*(U.card+1) ≤ Fintype.card V at lower
  change Fintype.card V≤1+d+k+d*(k+1-d) at upper
  change 2*d ≤ k at half
  change 3 ≤ d at three
  have small : U.card ≤ k+1-d := by
    by_contra! large
    have lim : k+1-d+2 ≤ U.card+1 := by omega
    have count := (Nat.mul_le_mul_left (d+1) lim).trans lower
    have eq : k+1-d+d=k+1 := by omega
    nlinarith
  refine ⟨small,?_⟩
  intro a b ne
  let H := G.induce (U : Set V)
  have high (i : U) : k/2 ≤ H.degree i := by
    have out : i.val∉q.support := fun h => (mem_sdiff.mp i.property).2 (List.mem_toFinset.mpr h)
    have h := rooted_half_exterior z least q hq on longest out (by omega) cap
    have same : ((G.neighborFinset i.val).filter (fun w => w∈(U : Set V)))=G.neighborFinset i.val \ q.support.toFinset := by
      ext w
      simp [U]
    change _ ≤ (G.induce (U : Set V)).degree i
    rwa [degree_induce_filter,same]
  apply Graph189TerminalLeafClosure.prescribed_of_supergraph (le_top : H≤⊤) _ (Graph189TerminalLeafClosure.complete_prescribed a b ne)
  intro i j _ _
  have hi := high i
  have hj := high j
  have size : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  omega
theorem near_spanning_rooted_exterior (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (notTrace : ¬ ∃ a b, ∃ q : G.Walk a b, q.IsHamiltonian)
    (cap : ∀ a, G.distEven a ≤ G.secondSmallestDegree+1)
    {u v : {b : V | b≠z}} (r : (G.induce {b : V | b≠z}).Walk u v) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    2*G.degree z ≤ G.secondSmallestDegree ∧ U.card ≤ G.secondSmallestDegree+1-G.degree z ∧
    ∀ a b : U, a≠b → ∃ p : (G.induce (U : Set V)).Walk a b, p.IsHamiltonian := by
  classical
  have half : 2*G.degree z ≤ G.secondSmallestDegree := by
    by_contra! bad
    have high (u : V) : G.secondSmallestDegree<2*G.degree u := by
      have := G.minDegree_le_degree u
      omega
    have impossible := deletion_gap z r hr.isPath (high_min_all_paths_gap notTrace k5 cap high)
    simp [hr.mem_support] at impossible
  exact ⟨half,hamilton_connected_rooted_exterior connected z least three half cap r hr q hq on longest⟩
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
private theorem kept_gap (p : G.Walk x y) (hp : p.IsPath) {root : V}
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B) (kept : root∈A ∨ root∈B)
    (q : G.Walk a b) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_path p hp A J B split q hq dis left right
  have still : root∈r.support := by
    rw [rs]
    simp only [List.mem_append]
    tauto
  have bound := longest r hr still
  have rl := r.length_support
  have pl := p.length_support
  rw [rs] at rl
  rw [split] at pl
  simp only [List.length_append] at rl pl
  omega
private theorem in_take (L : List V) (r j : ℕ) (hr : r < L.length) (before : r < j) :
    L[r] ∈ L.take j :=
  List.mem_take_iff_getElem.mpr ⟨r,by omega,rfl⟩
private theorem in_drop (L : List V) (r j : ℕ) (hr : r < L.length) (after : j ≤ r) :
    L[r] ∈ L.drop j := by
  refine List.mem_drop_iff_getElem.mpr ⟨r-j,by omega,?_⟩
  simp [Nat.add_sub_of_le after]
private theorem kept_prefix (p : G.Walk x y) (hp : p.IsPath)
    (root : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[root.val]∈r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (side : i.val ≤ root.val) (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := kept_gap p hp longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (Or.inr (in_drop _ _ _ root.isLt side)) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
private theorem kept_suffix (p : G.Walk x y) (hp : p.IsPath)
    (root : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[root.val]∈r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (side : root.val≤ i.val) (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := kept_gap p hp longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (Or.inl (in_take _ _ _ root.isLt (by omega))) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
private theorem kept_interval (p : G.Walk x y) (hp : p.IsPath)
    (root : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[root.val]∈r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (side : root.val≤ i.val ∨ j.val ≤ root.val) (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := kept_gap p hp longest _ _ _ split
    (side.elim (fun h => Or.inl (in_take _ _ _ root.isLt (by omega))) (fun h => Or.inr (in_drop _ _ _ root.isLt h))) q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
private theorem pack_marks (A : Finset ℕ) (r n m : ℕ)
    (inRange : ∀ i∈A, i < n) (before : ∀ i∈A, i ≤ r → m≤ i)
    (after : ∀ i∈A, r < i → i+m < n)
    (apart : ∀ i∈A, ∀ j∈A, i < j → (j ≤ r ∨ r≤ i) → i+m < j) :
    A.card*(m+1) ≤ n := by
  let position (q : A × Fin (m+1)) := if q.1.val ≤ r then q.1.val-q.2.val else q.1.val+q.2.val
  have bound (q : A × Fin (m+1)) : position q < n := by
    have iq := inRange q.1 q.1.property
    have qt := q.2.isLt
    dsimp [position]
    split <;> rename_i side
    · omega
    · have last := after q.1 q.1.property (by omega)
      omega
  let f (q : A × Fin (m+1)) : Fin n := ⟨position q,bound q⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩ ⟨⟨j,hj⟩,⟨b,hb⟩⟩ eq
    have same := congrArg Fin.val eq
    change (if i ≤ r then i-a else i+a)=(if j ≤ r then j-b else j+b) at same
    have earlier (x y : ℕ) (hx : x∈A) (hy : y∈A) (lt : x < y) : (y ≤ r ∨ r ≤ x) → x+m < y :=
      apart x hx y hy lt
    by_cases l : i ≤ r <;> by_cases rr : j ≤ r <;> simp [l,rr] at same
    · have il := before i hi l
      have jl := before j hj rr
      have eqi : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · have := earlier i j hi hj h (Or.inl rr); omega
        · exact h
        · have := earlier j i hj hi h (Or.inl l); omega
      have eqt : a=b := by omega
      subst j; subst b; rfl
    · omega
    · omega
    · have eqi : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · have := earlier i j hi hj h (Or.inr (by omega)); omega
        · exact h
        · have := earlier j i hj hi h (Or.inr (by omega)); omega
      have eqt : a=b := by omega
      subst j; subst b; rfl
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj
theorem rooted_mark_order (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (A : Finset ℕ) (port : A → V) (inside : ∀ i : A, i.val < p.support.length)
    (attach : ∀ i : A, G.Adj (p.getVert i.val) (port i)) (m : ℕ)
    (routes : ∀ i j : A, i≠j → ExteriorRoute p (port i) (port j) m)
    (left : ∀ i : A, ∃ a, ExteriorRoute p a (port i) m)
    (right : ∀ i : A, ∃ b, ExteriorRoute p (port i) b m) :
    A.card*(m+1) ≤ p.support.length := by
  obtain ⟨r,valid,eq⟩ := List.mem_iff_getElem.mp on
  let R : Fin p.support.length := ⟨r,valid⟩
  have max {u v} (q : G.Walk u v) (hq : q.IsPath) (hr : p.support[R.val]∈q.support) :
      q.length ≤ p.length := longest q hq (eq ▸ hr)
  apply pack_marks A r _ _ (fun i hi => inside ⟨i,hi⟩)
  · intro i hi lr
    obtain ⟨a,q,hq,hd,sz⟩ := left ⟨i,hi⟩
    have h := kept_prefix p hp R max ⟨i,inside ⟨i,hi⟩⟩ q hq hd lr
      (by simpa [get_at] using (attach ⟨i,hi⟩).symm)
    exact sz.trans h
  · intro i hi lr
    obtain ⟨b,q,hq,hd,sz⟩ := right ⟨i,hi⟩
    have h := kept_suffix p hp R max ⟨i,inside ⟨i,hi⟩⟩ q hq hd (by exact lr.le)
      (by simpa [get_at] using attach ⟨i,hi⟩)
    change i+1+q.support.length ≤ p.support.length at h
    omega
  · intro i hi j hj lt side
    have neq : (⟨i,hi⟩ : A) ≠ ⟨j,hj⟩ := fun h => lt.ne (congrArg Subtype.val h)
    obtain ⟨q,hq,hd,sz⟩ := routes _ _ neq
    have h := kept_interval p hp R max ⟨i,inside ⟨i,hi⟩⟩ ⟨j,inside ⟨j,hj⟩⟩ lt q hq hd side.symm
      (by simpa [get_at] using attach ⟨i,hi⟩) (by simpa [get_at] using (attach ⟨j,hj⟩).symm)
    change i+1+q.support.length ≤ j at h
    omega
end Graph189RootedSplice
open SimpleGraph Finset
namespace Graph189RootedSplice
open Graph189ExteriorGap Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem rooted_matching_order {x y : V} (q : G.Walk x y) (hq : q.IsPath) {z : V} (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length)
    (U : Finset V) (out : ∀ w∈U, w∉q.support) (many : 1 < U.card)
    (HC : ∀ i j : U, i≠j → ∃ p : (G.induce (U : Set V)).Walk i j, p.IsHamiltonian)
    (A : Finset U) (f : A ↪ ℕ) (good : ∀ i, f i∈contactPositions q i.val.val) :
    U.card+A.card*(U.card+1) ≤ Fintype.card V := by
  classical
  let M := (univ : Finset A).map f
  have cnt : M.card=A.card := by simp [M]
  have repr (i : M) : ∃ w : A, f w=i.val := by
    obtain ⟨a,_,h⟩ := mem_map.mp i.property
    exact ⟨a,h⟩
  let w (i : M) := (repr i).choose
  have identify (i : M) : f (w i)=i.val := (repr i).choose_spec
  have edge (i : M) : i.val < q.support.length ∧ G.Adj (q.getVert i.val) (w i).val.val := by
    have pos := (mem_contactPositions q (w i).val.val _).mp (good (w i))
    rwa [identify] at pos
  have route (i j : U) (ne : i≠j) : ExteriorRoute q i.val j.val U.card := by
    obtain ⟨p,hp⟩ := HC i j ne
    exact route_of_induced_hamilton q U out hp
  have another (i : U) : ∃ j : U, j≠i := by
    obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp many
    by_cases eq : s=i.val
    · exact ⟨⟨t,ht⟩,fun h => ne (eq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨s,hs⟩,fun h => eq (congrArg Subtype.val h)⟩
  have packed := rooted_mark_order q hq on longest M (fun i => (w i).val.val) (fun i => (edge i).1)
    (fun i => (edge i).2) U.card (fun i j ne => route _ _ (by
      intro same
      have ww : w i=w j := Subtype.ext same
      exact ne (Subtype.ext ((identify i).symm.trans ((congrArg f ww).trans (identify j))))))
    (fun i => by obtain ⟨j,ne⟩ := another (w i).val; exact ⟨j.val,route _ _ ne⟩)
    (fun i => by obtain ⟨j,ne⟩ := another (w i).val; exact ⟨j.val,route _ _ ne.symm⟩)
  rw [cnt] at packed
  have all := card_outside_add_path q hq U out
  omega
theorem exterior_contact_minimum {x y : V} (q : G.Walk x y) (hq : q.IsPath) {z : V} (on : z∈q.support)
    (least : G.degree z=G.minDegree) :
    let U := univ \ q.support.toFinset
    ∀ w : U, G.secondSmallestDegree+1-U.card ≤ (contactPositions q w.val).card := by
  intro U w
  let k := G.secondSmallestDegree
  let m := U.card
  have out (w : V) (hw : w∈U) : w∉q.support := fun h => (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
  have wz : w.val≠z := fun h => out _ w.property (h ▸ on)
  have degree : k ≤ G.degree w.val := by
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) w.val z wz with h|h
    · exact h
    · rw [least] at h
      exact h.trans (G.minDegree_le_degree _)
  have size := card_le_card (show G.neighborFinset w.val \ q.support.toFinset ⊆ U.erase w.val from by
    intro y hy
    have h := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h.1).ne.symm,mem_sdiff.mpr ⟨mem_univ _,h.2⟩⟩)
  have cut := card_erase_add_one w.property
  have part := card_sdiff_add_card_inter (G.neighborFinset w.val) q.support.toFinset
  rw [G.card_neighborFinset_eq_degree] at part
  rw [contact_card_neighbors q hq w.val]
  change (U.erase w.val).card+1=m at cut
  change k+1-m ≤ _
  by_cases pos : m ≤ k+1 <;> omega
theorem rooted_matching_cone_order (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (notTrace : ¬ ∃ a b, ∃ q : G.Walk a b, q.IsHamiltonian)
    (cap : ∀ a, G.distEven a ≤ G.secondSmallestDegree+1)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    let u := G.secondSmallestDegree+1-U.card
    G.degree z ≤ u ∧ u ≤ U.card ∧
    ∀ l, l ≤ u → (l+1)*(G.secondSmallestDegree-l+2)-1 ≤ Fintype.card V := by
  classical
  intro U u
  obtain ⟨half,small,HC⟩ := near_spanning_rooted_exterior connected z least three k5 notTrace cap r hr q hq on longest
  change U.card ≤ G.secondSmallestDegree+1-G.degree z at small
  change ∀ i j : U, i≠j → ∃ p : (G.induce (U : Set V)).Walk i j, p.IsHamiltonian at HC
  let k := G.secondSmallestDegree
  let m := U.card
  have num : m+u=k+1 := by change m+(k+1-m)=k+1; change m ≤ k+1-G.degree z at small; omega
  have equal : m+q.support.length=Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have skip := rooted_omission z least notTrace (by omega) cap q hq on
  change q.support.length+k/2+1 ≤ Fintype.card V at skip
  change m ≤ k+1-G.degree z at small
  have many : 1 < U.card := by change 1 < m; change 5 ≤ k at k5; omega
  have um : u ≤ m := by omega
  refine ⟨by omega,um,?_⟩
  intro l le
  obtain ⟨A,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset U)) (show u≤(univ : Finset U).card by simpa using um)
  have high := exterior_contact_minimum q hq on least
  obtain ⟨f,good⟩ := hall_on_dense_vertices (fun w : U => contactPositions q w.val) u A size (fun w _ => high w)
  have packed := rooted_matching_order q hq on longest U (fun w hw h => (mem_sdiff.mp hw).2
    (List.mem_toFinset.mpr h)) many HC A f good
  rw [size] at packed
  change m+u*(m+1) ≤ Fintype.card V at packed
  obtain ⟨d,du⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨e,em⟩ := Nat.exists_eq_add_of_le (le.trans um)
  have eq : k-l+2=l+d+e+1 := by omega
  change (l+1)*(k-l+2)-1 ≤ Fintype.card V
  rw [eq]
  rw [du,em] at packed
  have h : (l+1)*(l+d+e+1) ≤ Fintype.card V+1 := by nlinarith [Nat.zero_le (d*e)]
  omega
omit [Nontrivial V] [DecidableEq V] in
theorem exists_longest_containing (G : SimpleGraph V) (root : V) :
    ∃ x y, ∃ q : G.Walk x y, q.IsPath ∧ root∈q.support ∧
      ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → root∈r.support → r.length ≤ q.length := by
  classical
  let Good (m : ℕ) := ∃ a b, ∃ q : G.Walk a b, q.IsPath ∧ root∈q.support ∧ q.length=m
  have base : Good 0 := ⟨root,root,.nil,by simp,by simp,rfl⟩
  obtain ⟨u,v,q,hq,kept,len⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨u,v,q,hq,kept,?_⟩
  intro a b r hr inside
  rw [len]
  have h := r.length_support
  have bound := hr.support_nodup.length_le_card
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨a,b,r,hr,inside,rfl⟩)
end Graph189RootedSplice
open SimpleGraph Finset
namespace Graph189RootedSplice
open Graph189ExteriorGap Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem forced_uniform {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
    (links : L → Finset R) (u : ℕ) (many : u < Fintype.card L) (high : ∀ a, u≤(links a).card)
    (no : ∀ A : Finset L, ∀ f : A ↪ R, (∀ i, f i∈links i.val) → A.card ≤ u) :
    ∃ T : Finset R, T.card=u ∧ ∀ a, links a=T := by
  classical
  let T := univ.biUnion links
  have sub (a : L) : links a⊆T := fun _ h => mem_biUnion.mpr ⟨a,mem_univ _,h⟩
  obtain ⟨x⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have lb := (high x).trans (card_le_card (sub x))
  have upper : T.card ≤ u := by
    by_contra! big
    have hall (S : Finset L) : S.card ≤ (S.biUnion links).card + (Fintype.card L-(u+1)) := by
      by_cases emp : S=∅
      · simp [emp]
      by_cases all : S=univ
      · simpa [all,T] using (show Fintype.card L ≤ T.card+(Fintype.card L-(u+1)) by omega)
      obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr emp
      have d := (high a).trans (card_le_card (show links a⊆S.biUnion links from
        fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩))
      have small : S.card < Fintype.card L := by
        simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,all⟩)
      omega
    obtain ⟨A,sz,f,h⟩ := hall_at_least links (u+1) many hall
    have := no A f h
    omega
  exact ⟨T,by omega,fun a => eq_of_subset_of_card_le (sub a) (upper.trans (high a))⟩
theorem common_marks_of_large_exterior (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (notTrace : ¬ ∃ a b, ∃ q : G.Walk a b, q.IsHamiltonian)
    (cap : ∀ a, G.distEven a ≤ G.secondSmallestDegree+1)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    let u := G.secondSmallestDegree+1-U.card
    u < U.card → ∃ T : Finset ℕ, T.card=u ∧ ∀ w : U, contactPositions q w.val=T := by
  classical
  intro U u large
  obtain ⟨half,small,HC⟩ := near_spanning_rooted_exterior connected z least three k5 notTrace cap r hr q hq on longest
  change U.card ≤ G.secondSmallestDegree+1-G.degree z at small
  change ∀ i j : U, i≠j → ∃ p : (G.induce (U : Set V)).Walk i j, p.IsHamiltonian at HC
  let m := U.card
  let k := G.secondSmallestDegree
  let d := G.degree z
  have num : m+u=k+1 := by change m+(k+1-m)=k+1; change m ≤ k+1-d at small; omega
  have equal : m+q.support.length=Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have skip := rooted_omission z least notTrace (by omega) cap q hq on
  change q.support.length+k/2+1 ≤ Fintype.card V at skip
  change 2*d ≤ k at half
  change m ≤ k+1-d at small
  change 3 ≤ d at three
  have du : d ≤ u := by omega
  have dm : d < m := by omega
  have bound := Graph189LayerCutoff.order_of_small_degree G connected z k cap (by omega)
  change Fintype.card V≤1+d+k+d*(k+1-d) at bound
  have upp : Fintype.card V ≤ m+u+d+m*u := by
    have prod : d*(k+1-d) ≤ m*u := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le dm.le
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le du
      have eq : k+1-d=d+a+b := by omega
      rw [ha,hb,eq]
      nlinarith [Nat.zero_le (a*b)]
    omega
  have high (w : U) : u≤(contactPositions q w.val).card := exterior_contact_minimum q hq on least w
  apply forced_uniform (fun w : U => contactPositions q w.val) u (by simpa using large) high
  intro A f good
  have many : 1 < U.card := by change 1 < m; omega
  have packed := rooted_matching_order q hq on longest U (fun w hw h => (mem_sdiff.mp hw).2
    (List.mem_toFinset.mpr h)) many HC A f good
  change m+A.card*(m+1) ≤ Fintype.card V at packed
  by_contra! big
  have psize := Nat.mul_le_mul_right (m+1) (show u+1 ≤ A.card by omega)
  nlinarith only [packed,equal,upp,dm,psize]
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x y : V}
structure TightGap (p : G.Walk x y) (z : V) (m : ℕ) where
  left : List V
  block : List V
  right : List V
  split : p.support = left ++ block ++ right
  size : block.length = m
  before : ∀ t∈left.getLast?, G.Adj t z
  after : ∀ t∈right.head?, G.Adj z t
  unmarked : ∀ t∈block, ¬G.Adj z t
  boundary : ∃ b, b∈left++right ∧ G.Adj z b ∧ ∃ t∈block, G.Adj b t
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
def pathSegment (p : G.Walk x y) (lo hi : ℕ) : List V := (p.support.drop lo).take (hi-lo)
private theorem segment_split (p : G.Walk x y) (lo hi : ℕ) (ordered : lo ≤ hi) :
    p.support = p.support.take lo ++ pathSegment p lo hi ++ p.support.drop hi := by
  rw [pathSegment,←List.take_add,Nat.add_sub_of_le ordered,List.take_append_drop]
theorem segment_size (p : G.Walk x y) {lo hi : ℕ} (endBound : hi ≤ p.support.length) :
    (pathSegment p lo hi).length=hi-lo := by
  simp only [pathSegment,List.length_take,List.length_drop]
  exact Nat.min_eq_left (Nat.sub_le_sub_right endBound lo)
theorem segment_member (p : G.Walk x y) {lo hi : ℕ} (endBound : hi ≤ p.support.length) (w : V) :
    w∈pathSegment p lo hi ↔ ∃ j, lo ≤ j ∧ j < hi ∧ p.getVert j=w := by
  constructor
  · intro member
    obtain ⟨r,hr,eq⟩ := List.mem_take_iff_getElem.mp member
    have range : r < (p.support.drop lo).length := by omega
    have bound : lo+r < p.support.length := by simp only [List.length_drop] at range; omega
    rw [List.getElem_drop] at eq
    exact ⟨lo+r,by omega,by omega,(get_at p bound).symm.trans eq⟩
  · rintro ⟨j,l,r,rfl⟩
    apply List.mem_take_iff_getElem.mpr
    refine ⟨j-lo,?_,?_⟩
    · simp only [List.length_drop]
      omega
    · rw [List.getElem_drop]
      simpa [Nat.add_sub_of_le l] using get_at p (r.trans_le endBound)
theorem disjoint_segments (p : G.Walk x y) (hp : p.IsPath) {l₁ h₁ l₂ h₂ : ℕ}
    (end₁ : h₁ ≤ p.support.length) (end₂ : h₂ ≤ p.support.length) (separate : h₁ ≤ l₂) :
    List.Disjoint (pathSegment p l₁ h₁) (pathSegment p l₂ h₂) := by
  apply List.disjoint_left.mpr
  intro w a b
  obtain ⟨i,li,hi,fi⟩ := (segment_member p end₁ w).mp a
  obtain ⟨j,lj,hj,fj⟩ := (segment_member p end₂ w).mp b
  have eq := hp.getVert_injOn (show i∈{i | i ≤ p.length} by
    change i ≤ p.length; have := p.length_support; omega) (show j∈{i | i ≤ p.length} by
    change j ≤ p.length; have := p.length_support; omega) (fi.trans fj.symm)
  omega
theorem coordinate_neighbors (p : G.Walk x y) (z : V) (lo hi : ℕ)
    (ordered : lo ≤ hi) (bound : hi ≤ p.support.length)
    (before : 0 < lo → G.Adj (p.getVert (lo-1)) z)
    (after : hi < p.support.length → G.Adj z (p.getVert hi)) :
    (∀ w∈(p.support.take lo).getLast?, G.Adj w z) ∧ (∀ w∈(p.support.drop hi).head?, G.Adj z w) := by
  let A := p.support.take lo
  let B := p.support.drop hi
  have lc (h : 0 < lo) : A.getLast?=some (p.getVert (lo-1)) := by
    let i := lo-1
    have eq : lo=i+1 := by dsimp [i]; omega
    have range := bound
    have valid : i < p.support.length := by omega
    change (p.support.take lo).getLast?=some (p.getVert i)
    rw [eq,List.take_succ_eq_append_getElem valid,List.getLast?_concat,get_at p valid]
  have rc (h : hi < p.support.length) : B.head? = some (p.getVert hi) := by
    simp [B,List.head?_drop,List.getElem?_eq_getElem h,get_at]
  have left (w : V) (hw : w∈A.getLast?) : G.Adj w z := by
    by_cases h : 0 < lo
    · rw [lc h] at hw
      have eq : p.getVert (lo-1)=w := by simpa using hw
      exact eq ▸ before h
    · have small : lo=0 := by omega
      simp [A,small] at hw
  have right (w : V) (hw : w∈B.head?) : G.Adj z w := by
    by_cases h : hi < p.support.length
    · rw [rc h] at hw
      have eq : p.getVert hi=w := by simpa using hw
      exact eq ▸ after h
    · have last : hi=p.support.length := by omega
      simp [B,last] at hw
  exact ⟨left,right⟩
theorem gap_from_coordinates (p : G.Walk x y) (z : V) {lo hi : ℕ}
    (pos : lo < hi) (bound : hi ≤ p.support.length)
    (before : 0 < lo → G.Adj (p.getVert (lo-1)) z)
    (after : hi < p.support.length → G.Adj z (p.getVert hi))
    (nontrivial : 0 < lo ∨ hi < p.support.length)
    (free : ∀ j, lo ≤ j → j < hi → ¬G.Adj z (p.getVert j)) :
    ∃ g : TightGap p z (hi-lo), g.block=pathSegment p lo hi := by
  let A := p.support.take lo
  let J := pathSegment p lo hi
  let B := p.support.drop hi
  obtain ⟨left,right⟩ := coordinate_neighbors p z lo hi pos.le bound before after
  refine ⟨⟨A,J,B,segment_split p lo hi pos.le,segment_size p bound,left,right,?_,?_⟩,rfl⟩
  · intro w hw
    obtain ⟨j,jl,jr,rfl⟩ := (segment_member p bound w).mp hw
    exact free j jl jr
  · rcases nontrivial with head|tail
    · have i : lo-1 < p.support.length := by omega
      have mark : p.getVert (lo-1)∈A := by
        rw [←get_at p i]
        exact inTake p.support (lo-1) lo i (by omega)
      refine ⟨_,List.mem_append_left _ mark,(before head).symm,p.getVert lo,
        (segment_member p bound _).mpr ⟨lo,le_rfl,pos,rfl⟩,?_⟩
      have adj := p.adj_getVert_succ (i:=lo-1) (by have := p.length_support; omega)
      rwa [show lo-1+1=lo by omega] at adj
    · have mark : p.getVert hi∈B := by
        apply List.mem_drop_iff_getElem.mpr
        exact ⟨0,by omega,by simpa using get_at p tail⟩
      refine ⟨_,List.mem_append_right _ mark,after tail,p.getVert (hi-1),
        (segment_member p bound _).mpr ⟨hi-1,by omega,by omega,rfl⟩,?_⟩
      have adj := p.adj_getVert_succ (i:=hi-1) (by have := p.length_support; omega)
      rw [show hi-1+1=hi by omega] at adj
      exact adj.symm
where
  inTake (L : List V) (i j : ℕ) (hi : i < L.length) (small : i < j) : L[i]∈L.take j :=
    List.mem_take_iff_getElem.mpr ⟨i,by omega,rfl⟩
theorem coordinate_gap_lower [Fintype V] (p : G.Walk x y) (hp : p.IsPath) (z : V)
    (off : z∉p.support) (near : p.support.length+1=Fintype.card V) (m lo hi : ℕ)
    (ordered : lo ≤ hi) (bound : hi ≤ p.support.length)
    (left : ∀ t∈(p.support.take lo).getLast?, G.Adj t z)
    (right : ∀ t∈(p.support.drop hi).head?, G.Adj z t)
    (max : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → z∈q.support → q.support.length+m ≤ Fintype.card V) :
    m ≤ hi-lo := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_path p hp _ _ _ (segment_split p lo hi ordered)
    (Walk.nil : G.Walk z z) (by simp) (by simpa [List.disjoint_left] using off) left right
  have h := max r hr (by simp [rs])
  have old := near
  rw [segment_split p lo hi ordered] at old
  rw [rs] at h
  simp only [List.length_append,Walk.support_nil,List.length_singleton] at old h
  rw [segment_size p bound] at old
  omega
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
theorem two_tight_contact_gaps (p : G.Walk x y) (hp : p.IsPath) (z : V) (off : z∉p.support)
    (near : p.support.length+1=Fintype.card V) (m : ℕ) (positive : 1 ≤ m)
    (marksPositive : 1≤(contactPositions p z).card)
    (upper : Fintype.card V ≤ ((contactPositions p z).card+1)*m+2*(contactPositions p z).card)
    (max : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → z∈q.support → q.support.length+m ≤ Fintype.card V) :
    ∃ A B : TightGap p z m, List.Disjoint A.block B.block := by
  classical
  let A := contactPositions p z
  let d := A.card
  let L := p.support.length
  let mark : Fin d ↪o ℕ := A.orderEmbOfFin rfl
  have real (i : Fin d) : mark i < L ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem rfl i)
  let f : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < d then mark ⟨j,h⟩+1 else L+1
  let hi (i : Fin (d+1)) := if h : i.val < d then mark ⟨i.val,h⟩ else L
  have successor (i : Fin (d+1)) : f (i.val+1)=hi i+1 := by
    by_cases h : i.val < d <;> simp [f,hi,h]
  have endBound (i : Fin (d+1)) : hi i ≤ L := by
    dsimp [hi]
    split <;> rename_i h
    · exact (real ⟨i.val,h⟩).1.le
    · rfl
  have loBound (i : Fin (d+1)) : f i.val ≤ hi i := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f]
    | succ j =>
      have jd : j < d := by omega
      change f (j+1) ≤ if t : j+1 < d then mark ⟨j+1,t⟩ else L
      simp only [f,dif_pos jd]
      split <;> rename_i h
      · exact mark.strictMono (show (⟨j,jd⟩ : Fin d) < ⟨j+1,h⟩ by exact Nat.lt_succ_self j)
      · exact (real ⟨j,jd⟩).1
  have before (i : Fin (d+1)) (positive : 0 < f i.val) : G.Adj (p.getVert (f i.val-1)) z := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f] at positive
    | succ j =>
      have jd : j < d := by omega
      simpa [f,jd] using (real ⟨j,jd⟩).2
  have after (i : Fin (d+1)) (below : hi i < L) : G.Adj z (p.getVert (hi i)) := by
    by_cases h : i.val < d
    · simpa [hi,h] using (real ⟨i.val,h⟩).2.symm
    · simp [hi,h] at below
  have oneBound (i : Fin (d+1)) : 0 < f i.val ∨ hi i < L := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero =>
      have h : 0 < d := marksPositive
      exact Or.inr (by simpa [hi,h] using (real ⟨0,h⟩).1)
    | succ j =>
      have jd : j < d := by omega
      exact Or.inl (by simp [f,jd])
  have silent (i : Fin (d+1)) (t : ℕ) (lt : f i.val ≤ t) (tr : t < hi i) : ¬G.Adj z (p.getVert t) := by
    intro edge
    have trange : t < p.support.length := tr.trans_le (endBound i)
    have tin : t∈A := (mem_contactPositions p z t).mpr ⟨trange,edge.symm⟩
    let iso := A.orderIsoOfFin (show A.card=d from rfl)
    let pos : Fin d := iso.symm ⟨t,tin⟩
    have value : mark pos=t := congrArg Subtype.val (iso.apply_symm_apply ⟨t,tin⟩)
    by_cases less : pos.val < i.val
    · rcases i with ⟨iv,ir⟩
      cases iv with
      | zero => exact (Nat.not_lt_zero _ less).elim
      | succ j =>
        have jd : j < d := by omega
        have le : pos≤(⟨j,jd⟩ : Fin d) := by change pos.val ≤ j; exact Nat.le_of_lt_succ less
        have bound := mark.monotone le
        change f (j+1) ≤ t at lt
        rw [show f (j+1)=mark ⟨j,jd⟩+1 by simp [f,jd]] at lt
        omega
    · have iRange : i.val < d := by have := pos.isLt; omega
      have le : (⟨i.val,iRange⟩ : Fin d) ≤ pos := by change i.val ≤ pos.val; omega
      have mono := mark.monotone le
      rw [show hi i=mark ⟨i.val,iRange⟩ by simp [hi,iRange]] at tr
      omega
  have lower (i : Fin (d+1)) : m ≤ hi i-f i.val := by
    obtain ⟨left,right⟩ := coordinate_neighbors p z (f i.val) (hi i) (loBound i) (endBound i) (before i) (after i)
    exact coordinate_gap_lower p hp z off near m _ _ (loBound i) (endBound i) left right max
  have lengths (i : Fin (d+1)) : m≤ f (i.val+1)-f i.val-1 := by
    have bound := lower i
    have lo := loBound i
    rw [successor]
    omega
  have ending : f (d+1)≤(d+1)*m+2*d := by
    have last : f (d+1) = L+1 := by simp only [f,lt_self_iff_false,dif_neg,not_false_eq_true]
    rw [last]
    change p.support.length+1 ≤ (d+1)*m+2*d
    rw [near]
    exact upper
  obtain ⟨i,j,lt,gi,gj⟩ := two_tight_gaps f positive lengths ending
  have witness (i : Fin (d+1)) (tight : f (i.val+1)-f i.val-1=m) :
      ∃ g : TightGap p z m, g.block=pathSegment p (f i.val) (hi i) := by
    rw [successor] at tight
    have order := loBound i
    have eq : hi i-f i.val=m := by omega
    obtain ⟨g,hg⟩ := gap_from_coordinates p z (by omega : f i.val < hi i) (endBound i)
      (before i) (after i) (oneBound i) (silent i)
    exact eq ▸ ⟨g,hg⟩
  obtain ⟨g,hg⟩ := witness i gi
  obtain ⟨h,hh⟩ := witness j gj
  refine ⟨g,h,?_⟩
  rw [hg,hh]
  apply disjoint_segments p hp (endBound i) (endBound j)
  have ij : i.val < j.val := lt
  rcases j with ⟨j,jr⟩
  cases j with
  | zero => exact (Nat.not_lt_zero _ ij).elim
  | succ b =>
    have br : b < d := by omega
    have ir : i.val < d := by omega
    have le := mark.monotone (show (⟨i.val,ir⟩ : Fin d)≤⟨b,br⟩ from Nat.le_of_lt_succ ij)
    change hi i ≤ f (b+1)
    simp [hi,f,ir,br]
    omega
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [DecidableEq V] in
private theorem tight_gap_two (p : G.Walk x y) (hp : p.IsPath) (z : V) (outside : z∉p.support)
    (near : p.support.length+1=Fintype.card V) (m : ℕ) (gap : TightGap p z m)
    (uniform : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m=Fintype.card V →
      ∀ a, a∉r.support → ∀ b, b∉r.support → ∀ t∈r.support, G.Adj t a → G.Adj t b) :
    ∀ w∈gap.block, G.dist z w=2 := by
  obtain ⟨u,v,r,hr,supp⟩ := splice_path p hp gap.left gap.block gap.right gap.split
    (Walk.nil : G.Walk z z) (by simp) (by simpa [List.disjoint_left] using outside) gap.before gap.after
  have kept : z∈r.support := by simp [supp]
  have size : r.support.length+m=Fintype.card V := by
    rw [supp]
    rw [gap.split] at near
    have sz := gap.size
    simp only [Walk.support_nil,List.length_singleton,List.length_append] at near ⊢
    omega
  have old := hp.support_nodup
  rw [gap.split] at old outside
  have out (i : V) (hi : i∈gap.block) : i∉r.support := by
    rw [supp]
    simp only [List.mem_append,Walk.support_nil,List.mem_singleton]
    rintro ((h|rfl)|h)
    · exact List.disjoint_left.mp old.of_append_left.disjoint h hi
    · exact outside (List.mem_append_left _ (List.mem_append_right _ hi))
    · exact List.disjoint_left.mp old.disjoint (List.mem_append_right _ hi) h
  obtain ⟨b,hb,zb,t,ht,bt⟩ := gap.boundary
  have inside : b∈r.support := by
    rw [supp]
    simp only [List.mem_append] at hb ⊢
    tauto
  intro w hw
  have different : z≠w := by
    rintro rfl
    exact outside (List.mem_append_left _ (List.mem_append_right _ hw))
  have edge := uniform r hr kept size t (out t ht) w (out w hw) b inside bt
  exact two_step_metric different (gap.unmarked w hw) zb edge.symm
theorem two_tight_gaps_force_cap (p : G.Walk x y) (hp : p.IsPath) (z : V) (outside : z∉p.support)
    (near : p.support.length+1=Fintype.card V) {m k : ℕ} (g h : TightGap p z m)
    (disjoint : List.Disjoint g.block h.block) (cap : G.distEven z ≤ k+1)
    (uniform : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m=Fintype.card V →
      ∀ a, a∉r.support → ∀ b, b∉r.support → ∀ t∈r.support, G.Adj t a → G.Adj t b) : 2*m ≤ k := by
  classical
  let S := g.block.toFinset ∪ h.block.toFinset
  have dis : Disjoint g.block.toFinset h.block.toFinset := Finset.disjoint_left.mpr
    (fun i hi hj => List.disjoint_left.mp disjoint (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  have nd (a : TightGap p z m) : a.block.Nodup := by
    have n := hp.support_nodup
    rw [a.split] at n
    exact n.of_append_left.of_append_right
  have size : S.card=2*m := by
    simp only [S,card_union_of_disjoint dis,List.toFinset_card_of_nodup (nd g),
      List.toFinset_card_of_nodup (nd h),g.size,h.size]
    omega
  have two (w : V) (hw : w∈S) : G.dist z w=2 := by
    rcases mem_union.mp hw with a|b
    · exact tight_gap_two p hp z outside near m g uniform w (List.mem_toFinset.mp a)
    · exact tight_gap_two p hp z outside near m h uniform w (List.mem_toFinset.mp b)
  have absent : z∉S := by intro h; have := two z h; simp at this
  have cover : insert z S ⊆ univ.filter (fun w => Even (G.dist z w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [two w h]; decide⟩
  have count := card_le_card cover
  rw [card_insert_of_notMem absent,size] at count
  change 2*m+1 ≤ G.distEven z at count
  omega
end Graph189RootedSplice
end
-- Source module Graph189FullExteriorExchange
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem full_exterior_splice (p : G.Walk x y) (hp : p.IsPath)
    (root : V) (rootOn : root∈p.support) (E : Finset V) (m : ℕ) (size : E.card=m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (A J B : List V) (split : p.support=A++J++B) (retains : root∉J)
    (before : ∀ w∈A.getLast?, G.Adj w a.val) (after : ∀ w∈B.head?, G.Adj a.val w) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ root∈r.support ∧
      r.support.length+J.length=p.support.length+m ∧
      (∀ i∈J, i∉r.support) ∧ ∀ i∈A++B, i∈r.support := by
  classical
  obtain ⟨h,hHam⟩ := routes a b ne
  let emb := Embedding.induce (G:=G) (E : Set V)
  let hG := h.map emb.toHom
  have isPath : hG.IsPath := hHam.isPath.map emb.injective
  have len : hG.support.length=m := by
    change (h.map emb.toHom).support.length=m
    rw [Walk.support_map,List.length_map,hHam.length_support]
    simpa using size
  have dis : List.Disjoint hG.support p.support := by
    apply List.disjoint_left.mpr
    intro v hit on
    change v∈(h.map emb.toHom).support at hit
    rw [Walk.support_map] at hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact outside i.val i.property on
  have endEdge (v : V) (member : v∈B.head?) : G.Adj b.val v := by
    have on : v∈p.support := by
      rw [split]
      apply List.mem_append_right
      cases eqn : B with
      | nil => simp [eqn] at member
      | cons v₀ vs =>
        simp [eqn] at member
        simp [member]
    exact (uniform v on (after v member).symm).symm
  obtain ⟨u,v,r,hr,order⟩ := splice_path p hp A J B split
    hG isPath dis before endEdge
  have preserve : root∈r.support := by
    rw [order]
    rw [split] at rootOn
    simp only [List.mem_append] at rootOn ⊢
    tauto
  have sizes : r.support.length+J.length=p.support.length+m := by
    rw [order,split]
    simp only [List.length_append]
    omega
  have old := hp.support_nodup
  rw [split] at old
  have blockOn (i : V) (hi : i∈J) : i∈p.support := by simp [split,hi]
  have omitted (i : V) (hi : i∈J) : i∉r.support := by
    rw [order]
    simp only [List.mem_append]
    rintro ((left|middle)|right)
    · exact List.disjoint_left.mp old.of_append_left.disjoint left hi
    · exact List.disjoint_left.mp dis middle (blockOn _ hi)
    · exact List.disjoint_left.mp old.disjoint (List.mem_append_right _ hi) right
  refine ⟨u,v,r,hr,preserve,sizes,omitted,?_⟩
  intro i hi
  rw [order]
  simp only [List.mem_append] at hi ⊢
  tauto
omit [Fintype V] in
theorem full_gap_dist_two (p : G.Walk x y) (hp : p.IsPath)
    (root : V) (rootOn : root∈p.support) (E : Finset V) (m : ℕ) (size : E.card=m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (alternative : ∀ {u v}, ∀ t : G.Walk u v, t.IsPath → root∈t.support → t.length=p.length →
      ∀ i, i∉t.support → ∀ j, j∉t.support → ∀ w∈t.support, G.Adj w i → G.Adj w j)
    (gap : TightGap p a.val m) (retains : root∉gap.block) :
    ∀ w∈gap.block, G.dist a.val w=2 := by
  obtain ⟨u,v,r,hr,preserve,sizes,omitted,stays⟩ := full_exterior_splice p hp root rootOn
    E m size outside a b ne routes uniform gap.left gap.block gap.right gap.split retains gap.before gap.after
  have same : r.length=p.length := by
    have lp := p.length_support
    have lr := r.length_support
    have original := gap.size
    omega
  obtain ⟨c,hc,ac,i,hi,ci⟩ := gap.boundary
  intro w hw
  have on : w∈p.support := by simp [gap.split,hw]
  have diff : a.val≠w := fun e => outside a.val a.property (by simpa [e] using on)
  have cw := alternative r hr preserve same i (omitted _ hi) w (omitted _ hw) c (stays _ hc) ci
  exact two_step_metric diff (gap.unmarked w hw) ac cw.symm
theorem even_budget_of_full_gaps (p : G.Walk x y) (hp : p.IsPath) (a : V) (m k : ℕ)
    (left right : TightGap p a m) (separate : List.Disjoint left.block right.block)
    (leftHits : ∀ w∈left.block, G.dist a w=2) (rightHits : ∀ w∈right.block, G.dist a w=2)
    (cap : G.distEven a ≤ k+1) : 2*m ≤ k := by
  classical
  let S := left.block.toFinset∪right.block.toFinset
  have dis : Disjoint left.block.toFinset right.block.toFinset := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => List.disjoint_left.mp separate (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂))
  have nodup (g : TightGap p a m) : g.block.Nodup := by
    have nd := hp.support_nodup
    rw [g.split] at nd
    exact nd.of_append_left.of_append_right
  have cnt : S.card=2*m := by
    simp only [S,card_union_of_disjoint dis,List.toFinset_card_of_nodup (nodup left),
      List.toFinset_card_of_nodup (nodup right),left.size,right.size]
    omega
  have two (w : V) (hw : w∈S) : G.dist a w=2 := by
    rcases mem_union.mp hw with h|h
    · exact leftHits w (List.mem_toFinset.mp h)
    · exact rightHits w (List.mem_toFinset.mp h)
  have absent : a∉S := by intro h; have := two a h; simp at this
  have cover : insert a S⊆univ.filter (fun w => Even (G.dist a w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [two w h]; decide⟩
  have c := card_le_card cover
  rw [card_insert_of_notMem absent,cnt] at c
  change 2*m+1 ≤ G.distEven a at c
  omega
end Graph189RootedSplice
end
-- Source module Graph189ContactGroupCensus
section
open Finset
namespace Graph189ContactGroupCensus
variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
noncomputable def beginnings (ports : Fin q → Finset E) : Finset (Fin q) := by
  classical
  exact univ.filter fun i => ∀ j : Fin q, j.val+1=i.val →
    ∃ a∈ports j, ∃ b∈ports i, a≠b
omit [Fintype E] in
private theorem ContactGroupCensus_shared_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {i : Fin q} (shared : 2≤(ports i).card) : i∈beginnings ports := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j _
  obtain ⟨a,ha⟩ := present j
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (by omega : 1<(ports i).card) a
  exact ⟨a,ha,b,hb,ne.symm⟩
omit [Fintype E] in
private theorem ContactGroupCensus_first_private_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {x : E} (exists_private : ∃ i, ports i={x}) :
    ∃ i∈beginnings ports, ports i={x} := by
  classical
  let A := univ.filter fun i => ports i={x}
  have nonempty : A.Nonempty := by
    obtain ⟨i,hi⟩ := exists_private
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := A.min' nonempty
  have only : ports i={x} := (mem_filter.mp (A.min'_mem nonempty)).2
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,only⟩
  intro j step
  have before : j < i := by change j.val < i.val; omega
  have earlier : ports j≠{x} := fun hj => (not_lt_of_ge
    (A.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩))) before
  obtain ⟨a,ha,ne⟩ : ∃ a∈ports j, a≠x := by
    by_contra! all
    obtain ⟨w,hw⟩ := present j
    apply earlier
    ext y
    simp only [mem_singleton]
    exact ⟨all y,fun hy => by simpa [hy,all w hw] using hw⟩
  exact ⟨a,ha,x,by simp [only],ne⟩
theorem rows_uniform (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    (u : ℕ) (two : 2 ≤ u) (balanced : u ≤ Fintype.card E)
    (rows : ∀ x : E, u≤(univ.filter fun i => x∈ports i).card)
    (room : q+(beginnings ports).card*Fintype.card E+Fintype.card E+1+2 ≤
      (u+1)*(Fintype.card E+1)+u) : q=u ∧ ∀ i, ports i=univ := by
  classical
  let B := beginnings ports
  have subsetAll : B.card ≤ q := by
    have := card_le_card (subset_univ B)
    simpa using this
  have factor : (u+1)*(Fintype.card E+1)=u*Fintype.card E+u+Fintype.card E+1 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  rw [factor] at room
  have bound : B.card ≤ u := by
    by_contra! bigger
    have prod : (u+1)*Fintype.card E ≤ B.card*Fintype.card E := Nat.mul_le_mul_right _ bigger
    rw [Nat.add_mul,one_mul] at prod
    change q+B.card*Fintype.card E+Fintype.card E+1+2 ≤ _ at room
    omega
  have cost (enough : u ≤ B.card) : q+2≤2*u := by
    have prod := Nat.mul_le_mul_right (Fintype.card E) enough
    change q+B.card*Fintype.card E+Fintype.card E+1+2 ≤ _ at room
    omega
  by_cases allprivate : ∀ x : E, ∃ i, ports i={x}
  · choose mark starts own using fun x => ContactGroupCensus_first_private_begins ports present (allprivate x)
    have inj : Function.Injective mark := by
      intro x y eq
      have sets : ({x} : Finset E)={y} := (own x).symm.trans ((congrArg ports eq).trans (own y))
      simpa using sets
    let image := univ.image mark
    have inside : image⊆B := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact starts _
    have count : image.card=Fintype.card E := by
      simp [image,card_image_of_injective _ inj]
    have covers : B=image := (eq_of_subset_of_card_le inside (by omega)).symm
    have singleton (i : Fin q) : ∃ x, ports i={x} := by
      by_contra! none
      have extra : 2≤(ports i).card := by
        by_contra! small
        have positive := card_pos.mpr (present i)
        obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (ports i).card=1)
        exact none w hw
      have start : i∈B := ContactGroupCensus_shared_begins ports present extra
      rw [covers] at start
      obtain ⟨w,_,rfl⟩ := mem_image.mp start
      exact none w (own w)
    have available : 1<(univ : Finset E).card := by simpa using (show 1 < Fintype.card E by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(univ : Finset E).card)
    obtain ⟨y,hy,ne⟩ := exists_mem_ne available x
    let X := univ.filter fun i => x∈ports i
    let Y := univ.filter fun i => y∈ports i
    have disjoint : Disjoint X Y := Finset.disjoint_left.mpr (by
      intro i hi hj
      obtain ⟨w,hw⟩ := singleton i
      have hxi := (mem_filter.mp hi).2
      have hyi := (mem_filter.mp hj).2
      rw [hw,mem_singleton] at hxi hyi
      exact ne (hyi.trans hxi.symm))
    have total := card_le_card (subset_univ (X∪Y))
    rw [card_union_of_disjoint disjoint,card_univ,Fintype.card_fin] at total
    have first : u ≤ X.card := rows x
    have second : u ≤ Y.card := rows y
    have budget := cost (by rw [covers,count]; exact balanced)
    omega
  · push Not at allprivate
    obtain ⟨x,none⟩ := allprivate
    let X := univ.filter fun i => x∈ports i
    have shared (i : Fin q) (hi : i∈X) : 2≤(ports i).card := by
      have hxi := (mem_filter.mp hi).2
      have positive := card_pos.mpr (present i)
      by_contra! small
      obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (ports i).card=1)
      rw [hw,mem_singleton] at hxi
      exact none i (by simpa [hxi] using hw)
    have inc : X⊆B := fun _ hi => ContactGroupCensus_shared_begins ports present (shared _ hi)
    have whole : X=B := eq_of_subset_of_card_le inc (bound.trans (rows x))
    have allshared (i : Fin q) : 2≤(ports i).card := by
      by_contra! small
      have positive := card_pos.mpr (present i)
      obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (ports i).card=1)
      obtain ⟨j,hj,single⟩ := ContactGroupCensus_first_private_begins ports present ⟨i,hw⟩
      have contradiction := shared j (whole.symm ▸ hj)
      simp [single] at contradiction
    have total : B=univ := eq_univ_iff_forall.mpr (fun i => ContactGroupCensus_shared_begins ports present (allshared i))
    have qBound : q ≤ u := by simpa [total] using bound
    have qLower : u ≤ q := (rows x).trans (by simpa using card_le_card (subset_univ X))
    refine ⟨by omega,?_⟩
    intro i
    apply eq_univ_iff_forall.mpr
    intro y
    let Y := univ.filter fun j => y∈ports j
    have all : Y=univ := eq_of_subset_of_card_le (subset_univ Y) (by simpa using qBound.trans (rows y))
    exact (mem_filter.mp (show i∈Y from all.symm ▸ mem_univ i)).2
end Graph189ContactGroupCensus
end
-- Source module Graph189ProtectedGapCount
section
open Finset
namespace Graph189ContactGroupCensus
theorem protected_gap_sum {I : Type*} [DecidableEq I] (Gaps : Finset I) (len : I→ℕ)
    {g m : ℕ} (count : Gaps.card=g+1) (positive : 1 ≤ m)
    (short_has_vertex : ∀ i∈Gaps, len i < m → 1 ≤ len i)
    (short_unique : ∀ i∈Gaps, ∀ j∈Gaps, len i < m → len j < m → i=j) :
    g*m+1≤∑ i∈Gaps, len i := by
  classical
  by_cases short : ∃ i∈Gaps, len i < m
  · obtain ⟨i,inside,small⟩ := short
    have upper := short_has_vertex i inside small
    have rest := sum_le_sum (s:=Gaps.erase i) (f:=fun _ => m) (g:=len) (by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact le_of_not_gt fun little => ne (short_unique j hj i inside little small))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem inside,count,show g+1-1=g by omega] at rest
    have add := sum_erase_add (s:=Gaps) len inside
    omega
  · have lower := sum_le_sum (s:=Gaps) (f:=fun _ => m) (g:=len) (by
      intro i hi
      exact le_of_not_gt fun little => short ⟨i,hi,little⟩)
    rw [sum_const,Nat.nsmul_eq_mul,count,Nat.add_mul,one_mul] at lower
    omega
theorem two_full_gaps {I : Type*} [DecidableEq I] (Gaps : Finset I) (len : I→ℕ)
    {u m : ℕ} (many : u ≤ Gaps.card) (bound : ∀ i∈Gaps, m ≤ len i)
    (sumRoom : (∑ i∈Gaps, len i)+2 ≤ u*m+u) :
    ∃ a∈Gaps, ∃ b∈Gaps, a≠b ∧ len a=m ∧ len b=m := by
  classical
  let T := Gaps.filter fun i => len i=m
  let R := Gaps \ T
  have split := sum_sdiff (f:=len) (filter_subset (fun i => len i=m) Gaps)
  have cards := card_sdiff_add_card_eq_card (filter_subset (fun i => len i=m) Gaps)
  change (∑ i∈R, len i)+(∑ i∈T, len i)=_ at split
  change R.card+T.card=Gaps.card at cards
  have left := sum_le_sum (s:=T) (f:=fun _ => m) (g:=len) (by
    intro i hi
    exact (mem_filter.mp hi).2.ge)
  have right := sum_le_sum (s:=R) (f:=fun _ => m+1) (g:=len) (by
    intro i hi
    obtain ⟨inside,miss⟩ := mem_sdiff.mp hi
    have ne : len i≠m := fun eq => miss (mem_filter.mpr ⟨inside,eq⟩)
    exact lt_of_le_of_ne (bound i inside) ne.symm)
  rw [sum_const,Nat.nsmul_eq_mul] at left right
  have times := Nat.mul_le_mul_right m many
  have products := congrArg (fun a : ℕ => a*m) cards
  change (R.card+T.card)*m=Gaps.card*m at products
  rw [Nat.add_mul] at products
  rw [Nat.mul_add,Nat.mul_one] at right
  have card : 1 < T.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne card a
  exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,ne.symm,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
end Graph189ContactGroupCensus
end
-- Source module Graph189GroupedContactIntervals
section
open Finset
namespace Graph189ContactGroupCensus
theorem width_sum (f : ℕ→ℕ) (q : ℕ) (zero : f 0=0)
    (strict : ∀ i j, i < j → j ≤ q+1 → f i < f j) :
    (∑ i∈range (q+1), (f (i+1)-f i-1))+(q+1)=f (q+1) := by
  have result (j : ℕ) (hj : j ≤ q+1) :
      (∑ i∈range j, (f (i+1)-f i-1))+j=f j := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      have last := ih (by omega)
      have grow := strict j (j+1) (by omega) hj
      rw [sum_range_succ]
      omega
  exact result _ le_rfl
theorem path_group_census {E : Type*} [Fintype E] [DecidableEq E]
    {q m L : ℕ} (ports : Fin q → Finset E) (f : ℕ→ℕ) (t : ℕ)
    (zero : f 0=0) (ending : f (q+1)=L+1)
    (strict : ∀ i j, i < j → j ≤ q+1 → f i < f j)
    (positive : 1 ≤ m)
    (detour : ∀ i∈insert q ((beginnings ports).image Fin.val),
      t < f i ∨ f (i+1) ≤ t+1 → m ≤ f (i+1)-f i-1) :
    q+(beginnings ports).card*m+1 ≤ L := by
  classical
  let A := (beginnings ports).image Fin.val
  let I := insert q A
  let h := fun i => f (i+1)-f i-1
  have real (i : ℕ) (member : i∈A) : i < q := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp member
    exact j.isLt
  have miss : q∉A := fun member => (lt_irrefl _) (real _ member)
  have number : I.card=(beginnings ports).card+1 := by
    rw [show I=insert q A from rfl,card_insert_of_notMem miss,
      show A.card=(beginnings ports).card from card_image_of_injective _ Fin.val_injective]
  have limited {i : ℕ} (hi : i∈I) : i ≤ q := by
    rcases mem_insert.mp hi with rfl|inA
    · exact le_rfl
    · exact (real _ inA).le
  have contains (i : ℕ) (hi : i∈I) (small : h i < m) :
      f i ≤ t ∧ t+1 < f (i+1) := by
    have neg : ¬(t < f i ∨ f (i+1) ≤ t+1) := fun safe => (not_lt_of_ge (detour i hi safe)) small
    omega
  have distinct {i j : ℕ} (hi : i∈I) (hj : j∈I) (si : h i < m) (sj : h j < m) (lt : i < j) : False := by
    have coverI := contains i hi si
    have coverJ := contains j hj sj
    have bound := limited hj
    have order : f (i+1) ≤ f j := by
      rcases eq_or_lt_of_le (by omega : i+1 ≤ j) with eq|less
      · exact eq ▸ le_rfl
      · exact (strict (i+1) j less (by omega)).le
    omega
  have cost := protected_gap_sum I h number positive
    (fun i hi low => by have := contains i hi low; dsimp [h]; omega)
    (fun i hi j hj si sj => by
      rcases lt_trichotomy i j with lt|eq|lt
      · exact (distinct hi hj si sj lt).elim
      · exact eq
      · exact (distinct hj hi sj si lt).elim)
  have sub : I⊆range (q+1) := fun i hi => mem_range.mpr (by have := limited hi; omega)
  have total := sum_le_sum_of_subset_of_nonneg (f:=h) sub (fun i _ _ => Nat.zero_le _)
  have sum := width_sum f q zero strict
  rw [ending] at sum
  change (∑ i∈range (q+1),h i)+(q+1)=L+1 at sum
  omega
end Graph189ContactGroupCensus
end
-- Source module Graph189OrdinaryContactCounts
section
open Finset
namespace Graph189ContactGroupCensus
section HighRows
variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
omit [Fintype E] in
private theorem OrdinaryContactCounts_shared_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {i : Fin q} (shared : 2≤(ports i).card) : i∈beginnings ports := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j _
  obtain ⟨a,ha⟩ := present j
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (by omega : 1<(ports i).card) a
  exact ⟨a,ha,b,hb,ne.symm⟩
omit [Fintype E] in
private theorem OrdinaryContactCounts_first_private_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {x : E} (exists_private : ∃ i, ports i={x}) :
    ∃ i∈beginnings ports, ports i={x} := by
  classical
  let A := univ.filter fun i => ports i={x}
  have nonempty : A.Nonempty := by
    obtain ⟨i,hi⟩ := exists_private
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := A.min' nonempty
  have only : ports i={x} := (mem_filter.mp (A.min'_mem nonempty)).2
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,only⟩
  intro j step
  have before : j < i := by change j.val < i.val; omega
  have earlier : ports j≠{x} := fun hj => (not_lt_of_ge
    (A.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩))) before
  obtain ⟨a,ha,ne⟩ : ∃ a∈ports j, a≠x := by
    by_contra! all
    obtain ⟨w,hw⟩ := present j
    apply earlier
    ext y
    simp only [mem_singleton]
    exact ⟨all y,fun hy => by simpa [hy,all w hw] using hw⟩
  exact ⟨a,ha,x,by simp [only],ne⟩
theorem rows_uniform_on_high (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    (H : Finset E) (u m : ℕ) (two : 2 ≤ u) (many : u ≤ H.card) (size : u < m)
    (private_overflow : 3 ≤ u ∨ u < H.card)
    (rows : ∀ x ∈ H, u ≤ (univ.filter fun i => x ∈ ports i).card)
    (room : q + (beginnings ports).card * m ≤ u * m + 2 * u) :
    q = u ∧ ∀ i, H ⊆ ports i := by
  classical
  let B := beginnings ports
  have pos : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := pos
  let marks (v : E) := univ.filter fun i => v ∈ ports i
  have marks_bound (v : E) : (marks v).card ≤ q := by
    simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (marks v))
  have qLower : u ≤ q := (rows x hx).trans (marks_bound x)
  have groupBound : B.card ≤ u := by
    by_contra! bigger
    have cost := Nat.mul_le_mul_right m (show u + 1 ≤ B.card by omega)
    rw [Nat.add_mul,one_mul] at cost
    change q + B.card * m ≤ u * m + 2 * u at room
    omega
  have positionBound (enough : u ≤ B.card) : q ≤ 2 * u := by
    have cost := Nat.mul_le_mul_right m enough
    change q + B.card * m ≤ u * m + 2 * u at room
    omega
  by_cases allPrivate : ∀ v ∈ H, ∃ i, ports i = {v}
  · choose mark begins owner using fun v : H => OrdinaryContactCounts_first_private_begins ports present
      (allPrivate v.val v.property)
    have injective : Function.Injective mark := by
      intro i j equal
      apply Subtype.ext
      have same : ({i.val} : Finset E) = {j.val} :=
        (owner i).symm.trans ((congrArg ports equal).trans (owner j))
      simpa using same
    let P := (univ : Finset H).image mark
    have included : P ⊆ B := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact begins j
    have count : P.card = H.card := by
      simp [P,card_image_of_injective _ injective,Fintype.card_coe]
    have upper := card_le_card included
    have exactGroups : B = P := (eq_of_subset_of_card_le included (by omega)).symm
    have single (i : Fin q) : ∃ v, ports i = {v} := by
      by_contra! none
      have shared : 2 ≤ (ports i).card := by
        by_contra! few
        have nonempty := card_pos.mpr (present i)
        obtain ⟨v,hv⟩ := card_eq_one.mp (show (ports i).card = 1 by omega)
        exact none v hv
      have member : i ∈ B := OrdinaryContactCounts_shared_begins ports present shared
      rw [exactGroups] at member
      obtain ⟨v,_,rfl⟩ := mem_image.mp member
      exact none _ (owner v)
    have apart {v w : E} (different : v ≠ w) : Disjoint (marks v) (marks w) :=
      Finset.disjoint_left.mpr (by
        intro i hv hw
        obtain ⟨a,actual⟩ := single i
        have hi := (mem_filter.mp hv).2
        have hj := (mem_filter.mp hw).2
        rw [actual,mem_singleton] at hi hj
        exact different (hi.trans hj.symm))
    have three : 3 ≤ u := private_overflow.resolve_right (by omega)
    obtain ⟨y,hy,hxy⟩ := exists_mem_ne (show 1 < H.card by omega) x
    have rest : 1 < (H.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨z,hz,hyz⟩ := exists_mem_ne rest y
    obtain ⟨hxz,hz'⟩ := mem_erase.mp hz
    have union_disjoint : Disjoint (marks x ∪ marks y) (marks z) := by
      apply Finset.disjoint_left.mpr
      intro i hit last
      rcases mem_union.mp hit with first | second
      · exact Finset.disjoint_left.mp (apart hxz.symm) first last
      · exact Finset.disjoint_left.mp (apart hyz.symm) second last
    have slots := card_le_card (subset_univ ((marks x ∪ marks y) ∪ marks z))
    rw [card_union_of_disjoint union_disjoint,card_union_of_disjoint (apart hxy.symm),
      card_univ,Fintype.card_fin] at slots
    have first := rows x hx
    have second := rows y hy
    have third := rows z hz'
    change u ≤ (marks x).card at first
    change u ≤ (marks y).card at second
    change u ≤ (marks z).card at third
    have cost := positionBound (by omega)
    omega
  · push Not at allPrivate
    obtain ⟨v,hv,none⟩ := allPrivate
    have shared (i : Fin q) (hit : i ∈ marks v) : 2 ≤ (ports i).card := by
      have vertex := (mem_filter.mp hit).2
      have nonempty := card_pos.mpr (present i)
      by_contra! few
      obtain ⟨w,hw⟩ := card_eq_one.mp (show (ports i).card = 1 by omega)
      rw [hw,mem_singleton] at vertex
      exact none i (by simpa only [vertex] using hw)
    have included : marks v ⊆ B :=
      fun i hi => OrdinaryContactCounts_shared_begins ports present (shared i hi)
    have whole : marks v = B := eq_of_subset_of_card_le included (groupBound.trans (rows v hv))
    have allShared (i : Fin q) : 2 ≤ (ports i).card := by
      by_contra! few
      have nonempty := card_pos.mpr (present i)
      obtain ⟨w,hw⟩ := card_eq_one.mp (show (ports i).card = 1 by omega)
      obtain ⟨j,hj,actual⟩ := OrdinaryContactCounts_first_private_begins ports present ⟨i,hw⟩
      have contradiction := shared j (whole.symm ▸ hj)
      simp [actual] at contradiction
    have total : B = univ := eq_univ_iff_forall.mpr (fun i => OrdinaryContactCounts_shared_begins ports present (allShared i))
    have qUpper : q ≤ u := by simpa only [total,card_univ,Fintype.card_fin] using groupBound
    refine ⟨le_antisymm qUpper qLower,?_⟩
    intro i w hw
    have all : marks w = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        simpa only [card_univ,Fintype.card_fin] using qUpper.trans (rows w hw))
    exact (mem_filter.mp (show i ∈ marks w from all.symm ▸ mem_univ i)).2
end HighRows
theorem ordinary_path_group_census {E : Type*} [Fintype E] [DecidableEq E]
    {q m L : ℕ} (ports : Fin q → Finset E) (f : ℕ → ℕ)
    (zero : f 0 = 0) (ending : f (q+1) = L+1)
    (strict : ∀ i j, i < j → j ≤ q+1 → f i < f j)
    (detour : ∀ i ∈ insert q ((beginnings ports).image Fin.val),
      m ≤ f (i+1) - f i - 1) :
    q + ((beginnings ports).card + 1) * m ≤ L := by
  classical
  let A := (beginnings ports).image Fin.val
  let I := insert q A
  let h (i : ℕ) := f (i+1) - f i - 1
  have real (i : ℕ) (member : i ∈ A) : i < q := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp member
    exact j.isLt
  have miss : q ∉ A := fun member => (lt_irrefl _) (real _ member)
  have number : I.card = (beginnings ports).card + 1 := by
    rw [show I = insert q A from rfl,card_insert_of_notMem miss,
      show A.card = (beginnings ports).card from card_image_of_injective _ Fin.val_injective]
  have included : I ⊆ range (q+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_insert.mp hi with rfl | inA
    · omega
    · exact (real i inA).trans (Nat.lt_succ_self q)
  have minimum := sum_le_sum (s:=I) (f:=fun _ => m) (g:=h) detour
  rw [sum_const,Nat.nsmul_eq_mul,number] at minimum
  have total := sum_le_sum_of_subset_of_nonneg (f:=h) included (fun i _ _ => Nat.zero_le _)
  have sum := width_sum f q zero strict
  rw [ending] at sum
  change (∑ i ∈ range (q+1),h i) + (q+1) = L+1 at sum
  omega
end Graph189ContactGroupCensus
end
-- Source module Graph189OrdinaryContactRows
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ContactGroupCensus
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem uniform_of_ordinary_census (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (E : Finset V) (outside : ∀ v ∈ E, v ∉ p.support)
    (routes : ∀ a b : E, a ≠ b → ∃ r : (G.induce (E : Set V)).Walk a b, r.IsHamiltonian)
    (H : Finset E) (u : ℕ) (two : 2 ≤ u) (many : u ≤ H.card) (size : u < E.card)
    (private_overflow : 3 ≤ u ∨ u < H.card)
    (rows : ∀ v ∈ H, u ≤ (contactPositions p v.val).card)
    (room : p.support.length ≤ (u+1) * E.card + 2*u) :
    ∃ A : Finset ℕ, A.card = u ∧ (∀ v : E, contactPositions p v.val ⊆ A) ∧
      ∀ v ∈ H, contactPositions p v.val = A := by
  classical
  let A : Finset ℕ := univ.biUnion fun v : E => contactPositions p v.val
  let q := A.card
  let mark := A.orderEmbOfFin (show A.card=q from rfl)
  have find (j : ℕ) (hj : j∈A) : ∃ i, mark i=j := by
    let iso := A.orderIsoOfFin (show A.card=q from rfl)
    exact ⟨iso.symm ⟨j,hj⟩,congrArg Subtype.val (iso.apply_symm_apply ⟨j,hj⟩)⟩
  have real (i : Fin q) : mark i < p.support.length := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ((mem_contactPositions p v.val _).mp hit).1
  let F (i : Fin q) : Fin p.support.length := ⟨mark i,real i⟩
  let ports (i : Fin q) := (univ : Finset E).filter fun v => mark i∈contactPositions p v.val
  have present (i) : (ports i).Nonempty := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have touch {i} {a : E} (h : a∈ports i) : G.Adj p.support[(F i).val] a.val := by
    have e := ((mem_contactPositions p a.val _).mp (mem_filter.mp h).2).2
    change G.Adj (p.support[mark i]'(real i)) a.val
    rwa [get_at p (real i)]
  have rowImage (v : E) : (univ.filter fun i => v∈ports i).image mark = contactPositions p v.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp (mem_filter.mp hi).2).2
    · intro h
      obtain ⟨i,val⟩ := find a (mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by simpa [val] using h⟩⟩,val⟩
  have counts (v : E) (member : v ∈ H) : u≤(univ.filter fun i => v∈ports i).card := by
    have size := congrArg Finset.card (rowImage v)
    rw [card_image_of_injective _ mark.injective] at size
    rw [size]
    exact rows v member
  have exterior : 1<(univ : Finset E).card := by simpa using (show 1 < E.card by omega)
  obtain ⟨one,oneHigh⟩ := card_pos.mp (by omega : 0 < H.card)
  have qpos : 0 < q := by
    have := counts one oneHigh
    have upper := card_le_card (subset_univ (univ.filter fun i => one∈ports i))
    simp only [card_univ,Fintype.card_fin] at upper
    omega
  have other (a : E) : ∃ b : E, b≠a := by
    obtain ⟨b,_,ne⟩ := exists_mem_ne exterior a
    exact ⟨b,ne⟩
  have route (a b : E) (ne : a≠b) : ExteriorRoute p a.val b.val E.card := by
    obtain ⟨r,hr⟩ := routes a b ne
    exact route_of_induced_hamilton p E outside hr
  let f : ℕ→ℕ
    | 0 => 0
    | i+1 => if h : i < q then mark ⟨i,h⟩+1 else p.support.length+1
  have ending : f (q+1)=p.support.length+1 := by simp [f]
  have strict (i j : ℕ) (lt : i < j) (le : j ≤ q+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have iq : i < q := by omega
        simp only [f,dif_pos iq]
        split <;> rename_i h
        · have lower := mark.strictMono (show (⟨i,iq⟩ : Fin q)<⟨j,h⟩ by change i < j; omega)
          omega
        · have lower := real ⟨i,iq⟩
          omega
  have detour (i : ℕ) (eligible : i∈insert q ((beginnings ports).image Fin.val)) :
      E.card ≤ f (i+1)-f i-1 := by
    rcases mem_insert.mp eligible with rfl|start
    · let j : Fin q := ⟨q-1,by omega⟩
      have pos : f q=mark j+1 := by
        have next : q=q-1+1 := by omega
        conv_lhs => rw [next]
        simp [f,j,show q-1 < q by omega]
      rw [pos,ending]
      obtain ⟨a,hit⟩ := present j
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route a b ne.symm
      have bound := protected_suffix_of_detour p hp (F j) (fun r hr _ => longest r hr)
        (F j) le_rfl r hr dis (touch hit)
      change mark j+1+r.support.length ≤ p.support.length at bound
      omega
    obtain ⟨k,inB,rfl⟩ := mem_image.mp start
    have right : f (k.val+1)=mark k+1 := by simp [f,k.isLt]
    rw [right]
    by_cases first : k.val=0
    · have left : f k.val=0 := by simp [first,f]
      rw [left]
      obtain ⟨a,hit⟩ := present k
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route b a ne
      have bound := protected_prefix_of_detour p hp (F k) (fun r hr _ => longest r hr)
        (F k) le_rfl r hr dis (touch hit).symm
      change r.support.length ≤ mark k at bound
      omega
    let j : Fin q := ⟨k.val-1,by have := k.isLt; omega⟩
    have prev : j.val+1=k.val := by change k.val-1+1=k.val; omega
    have left : f k.val=mark j+1 := by
      rw [←prev]
      simp [f,j.isLt]
    rw [left]
    obtain ⟨a,ha,b,hb,ne⟩ := (mem_filter.mp inB).2 j prev
    obtain ⟨r,hr,dis,len⟩ := route a b ne
    have ordered : F j < F k := mark.strictMono (show j < k by change j.val < k.val; omega)
    have bound := protected_interval_of_detour p hp (F j) (fun r hr _ => longest r hr)
      (F j) (F k) ordered (Or.inr le_rfl) r hr dis (touch ha) (touch hb).symm
    change mark j+1+r.support.length ≤ mark k at bound
    omega
  have chart := ordinary_path_group_census ports f rfl ending strict detour
  rw [Nat.add_mul,one_mul] at chart room
  obtain ⟨cards,_⟩ := rows_uniform_on_high ports present H u E.card two many size
    private_overflow counts (by omega)
  have cover (v : E) : contactPositions p v.val ⊆ A := by
    intro i hi
    exact mem_biUnion.mpr ⟨v,mem_univ _,hi⟩
  refine ⟨A,cards,cover,?_⟩
  intro v hv
  exact eq_of_subset_of_card_le (cover v) (by change q ≤ _; rw [cards]; exact rows v hv)
end Graph189ContactGroupCensus
end
-- Source module Graph189QuadraticOrder
section
open SimpleGraph Finset
namespace Graph189QuadraticOrder
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem second_attained [Nontrivial V] : ∃ z : V, G.degree z = G.secondSmallestDegree := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases h : ds with
    | nil => simp [h] at len
    | cons a t =>
      cases h' : t with
      | nil => simp [h,h'] at len
      | cons b t => simp
  have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
    simpa [ds,degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  exact ⟨z,hz⟩
end Graph189QuadraticOrder
end
-- Source module Graph189MinimumDeletionReplay
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem omitted_and_path_order {x y : V} (p : G.Walk x y) (path : p.IsPath) :
    (univ \ p.support.toFinset).card+p.support.length=Fintype.card V := by
  have h := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rwa [univ_inter,List.toFinset_card_of_nodup path.support_nodup,card_univ] at h
theorem strict_matching_allowance (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (nontrace : ¬ ∃ a b, ∃ q : G.Walk a b, q.IsHamiltonian)
    (cap : ∀ w, G.distEven w ≤ G.secondSmallestDegree+1)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    G.degree z < G.secondSmallestDegree+1-(univ \ q.support.toFinset).card := by
  classical
  let k := G.secondSmallestDegree
  let d := G.degree z
  let n := Fintype.card V
  let m := (univ \ q.support.toFinset).card
  obtain ⟨half,budget,_⟩ := near_spanning_rooted_exterior connected z least three k5 nontrace cap r hr q hq on longest
  change 2*d ≤ k at half
  change m ≤ k+1-d at budget
  change d < k+1-m
  by_contra! upperBudget
  have sameSize : m=k+1-d := by omega
  have positive : 1 ≤ m := by omega
  have exactSize : m+q.support.length=n := omitted_and_path_order q hq
  have allMax {u v} (t : G.Walk u v) (ht : t.IsPath) (hz : z∈t.support) :
      t.support.length+m ≤ n := by
    have bound := longest t ht hz
    have tl := t.length_support
    have ql := q.length_support
    omega
  have upper := Graph189LayerCutoff.order_of_small_degree G connected z k cap (by omega)
  change n≤1+d+k+d*(k+1-d) at upper
  rw [←sameSize] at upper
  have nBound : n≤(d+1)*m+2*d := by
    have eq : m+d=k+1 := by omega
    nlinarith only [upper,eq]
  let p := r.map (Embedding.induce (G:=G) {w : V | w≠z}).toHom
  have path : p.IsPath := hr.isPath.map Subtype.val_injective
  have supp : p.support=List.map Subtype.val r.support := Walk.support_map _ r
  have absent : z∉p.support := by
    rw [supp]
    intro hz
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hz
    exact v.property eq
  have inside (w : V) (ne : w≠z) : w∈p.support := by
    rw [supp]
    exact List.mem_map.mpr ⟨⟨w,ne⟩,hr.mem_support _,rfl⟩
  have cover : insert z p.support.toFinset=univ := by
    ext w
    simp only [mem_insert,List.mem_toFinset,mem_univ,iff_true]
    exact (em (w=z)).imp_right (inside w)
  have near : p.support.length+1=n := by
    have sz := congrArg Finset.card cover
    rwa [card_insert_of_notMem (fun h => absent (List.mem_toFinset.mp h)),List.toFinset_card_of_nodup path.support_nodup,card_univ] at sz
  have marks : (contactPositions p z).card=d := by
    have sub : G.neighborFinset z⊆p.support.toFinset := fun w hw =>
      List.mem_toFinset.mpr (inside w ((G.mem_neighborFinset _ _).mp hw).ne.symm)
    rw [contact_card_neighbors p path z,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree]
  obtain ⟨g,h,disjoint⟩ := two_tight_contact_gaps p path z absent near m positive (by omega)
    (by rw [marks]; exact nBound) allMax
  have even := two_tight_gaps_force_cap p path z absent near g h disjoint (cap z) (by
    intro i j t ht member total
    have len : t.length=q.length := by
      have tl := t.length_support
      have ql := q.length_support
      change t.support.length+m=n at total
      omega
    have maximal {u v} (w : G.Walk u v) (hw : w.IsPath) (hz : z∈w.support) : w.length ≤ t.length := by
      rw [len]
      exact longest w hw hz
    have cardEq : (univ \ t.support.toFinset).card=m := by
      have h := omitted_and_path_order t ht
      omega
    have uniform := common_marks_of_large_exterior connected z least three k5 nontrace cap r hr t ht member maximal
    obtain ⟨T,_,same⟩ := uniform (by
      change k+1-(univ \ t.support.toFinset).card < (univ \ t.support.toFinset).card
      rw [cardEq]
      omega)
    intro a aOut b bOut w hw edge
    obtain ⟨j,valid,eq⟩ := List.mem_iff_getElem.mp hw
    have hit : t.getVert j=w := (get_at t valid).symm.trans eq
    have wa : a∈univ \ t.support.toFinset := mem_sdiff.mpr ⟨mem_univ _,fun h => aOut (List.mem_toFinset.mp h)⟩
    have wb : b∈univ \ t.support.toFinset := mem_sdiff.mpr ⟨mem_univ _,fun h => bOut (List.mem_toFinset.mp h)⟩
    have ai : j∈contactPositions t a := (mem_contactPositions t a j).mpr ⟨valid,hit ▸ edge⟩
    have ae : contactPositions t a=T := same ⟨a,wa⟩
    have be : contactPositions t b=T := same ⟨b,wb⟩
    rw [ae,←be] at ai
    have bi := ((mem_contactPositions t b j).mp ai).2
    rwa [hit] at bi)
  omega
end Graph189RootedSplice
open SimpleGraph Finset
end
-- Source module Graph189UniformExchangeInterface
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order_room_for_two_exchanges {n k d m u : ℕ} (sum : m+u=k+1)
    (below : d+1 ≤ u) (balanced : u ≤ m)
    (upper : n≤1+d+k+d*(k+1-d)) :
    n+2≤(u+1)*(m+1)+u := by
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le below
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le (below.trans balanced)
  have ek : k=2*d+1+a+b := by omega
  have et : k+1-d=d+2+a+b := by omega
  rw [et,ek] at upper
  rw [ea,eb]
  nlinarith [Nat.zero_le (a*b)]
def UniformGapExclusion (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (z : V) (m u k : ℕ), 2 ≤ u → u ≤ m → m+u=k+1 →
    (∀ v, G.distEven v ≤ k+1) →
    Fintype.card V+2≤(u+1)*(m+1)+u →
    (∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ z∈p.support ∧
      (univ \ p.support.toFinset).card=m ∧
      ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → z∈q.support → q.length ≤ p.length) →
    (∀ {a b}, ∀ q : G.Walk a b, q.IsPath → z∈q.support →
      (∀ {x y}, ∀ t : G.Walk x y, t.IsPath → z∈t.support → t.length ≤ q.length) →
      (univ \ q.support.toFinset).card=m →
      let E := univ \ q.support.toFinset
      (∀ x y : E, x≠y → ∃ r : (G.induce (E : Set V)).Walk x y, r.IsHamiltonian) ∧
      ∀ x : E, u≤(contactPositions q x.val).card) → False
theorem traceable_of_minimum_deletion_via_uniform_exchange (exchange : UniformGapExclusion G)
    (hc : G.Connected) (z : V) (least : G.degree z=G.minDegree)
    (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  by_contra fail
  obtain ⟨x,y,p,hp,on,longest⟩ := exists_longest_containing G z
  let k := G.secondSmallestDegree
  let d := G.degree z
  let m := (univ \ p.support.toFinset).card
  let u := k+1-m
  obtain ⟨half,small,_⟩ := near_spanning_rooted_exterior hc z least three k5 fail cap r hr p hp on longest
  obtain ⟨_,balanced,_⟩ := rooted_matching_cone_order hc z least three k5 fail cap r hr p hp on longest
  have strict := strict_matching_allowance hc z least three k5 fail cap r hr p hp on longest
  change 2*d ≤ k at half
  change m ≤ k+1-d at small
  change u ≤ m at balanced
  change d < u at strict
  have sum : m+u=k+1 := by dsimp [u]; omega
  have upper := Graph189LayerCutoff.order_of_small_degree G hc z k cap (by omega)
  change Fintype.card V≤1+d+k+d*(k+1-d) at upper
  have room := order_room_for_two_exchanges sum strict balanced upper
  refine exchange z m u k (by change 3 ≤ d at three; omega) balanced sum cap room
    ⟨x,y,p,hp,on,rfl,longest⟩ ?_
  intro a b q hq member maximal same
  obtain ⟨_,_,routes⟩ := near_spanning_rooted_exterior hc z least three k5 fail cap r hr q hq member maximal
  refine ⟨routes,?_⟩
  intro v
  have high := exterior_contact_minimum q hq member least v
  change G.secondSmallestDegree+1-(univ \ q.support.toFinset).card ≤ _ at high
  rw [same] at high
  exact high
end Graph189RootedSplice
end
-- Source module Graph189BalancedContactRows
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ContactGroupCensus
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem uniform_of_protected_census (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → p.support[t.val]∈r.support → r.length ≤ p.length)
    (E : Finset V) (outside : ∀ v∈E, v∉p.support)
    (routes : ∀ a b : E, a≠b → ∃ h : (G.induce (E : Set V)).Walk a b, h.IsHamiltonian)
    (u : ℕ) (two : 2 ≤ u) (balanced : u ≤ E.card)
    (rows : ∀ v : E, u≤(contactPositions p v.val).card)
    (room : p.support.length+E.card+2≤(u+1)*(E.card+1)+u) :
    ∃ A : Finset ℕ, A.card=u ∧ ∀ v : E, contactPositions p v.val=A := by
  classical
  let A : Finset ℕ := univ.biUnion fun v : E => contactPositions p v.val
  let q := A.card
  let mark := A.orderEmbOfFin (show A.card=q from rfl)
  have find (j : ℕ) (hj : j∈A) : ∃ i, mark i=j := by
    let iso := A.orderIsoOfFin (show A.card=q from rfl)
    exact ⟨iso.symm ⟨j,hj⟩,congrArg Subtype.val (iso.apply_symm_apply ⟨j,hj⟩)⟩
  have real (i : Fin q) : mark i < p.support.length := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ((mem_contactPositions p v.val _).mp hit).1
  let F (i : Fin q) : Fin p.support.length := ⟨mark i,real i⟩
  let ports (i : Fin q) := (univ : Finset E).filter fun v => mark i∈contactPositions p v.val
  have present (i) : (ports i).Nonempty := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have touch {i} {a : E} (h : a∈ports i) : G.Adj p.support[(F i).val] a.val := by
    have e := ((mem_contactPositions p a.val _).mp (mem_filter.mp h).2).2
    change G.Adj (p.support[mark i]'(real i)) a.val
    rwa [get_at p (real i)]
  have rowImage (v : E) : (univ.filter fun i => v∈ports i).image mark = contactPositions p v.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp (mem_filter.mp hi).2).2
    · intro h
      obtain ⟨i,val⟩ := find a (mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by simpa [val] using h⟩⟩,val⟩
  have counts (v : E) : u≤(univ.filter fun i => v∈ports i).card := by
    have size := congrArg Finset.card (rowImage v)
    rw [card_image_of_injective _ mark.injective] at size
    rw [size]
    exact rows v
  have exterior : 1<(univ : Finset E).card := by simpa using (show 1 < E.card by omega)
  obtain ⟨one,_⟩ := card_pos.mp (by omega : 0<(univ : Finset E).card)
  have qpos : 0 < q := by
    have := counts one
    have upper := card_le_card (subset_univ (univ.filter fun i => one∈ports i))
    simp only [card_univ,Fintype.card_fin] at upper
    omega
  have other (a : E) : ∃ b : E, b≠a := by
    obtain ⟨b,_,ne⟩ := exists_mem_ne exterior a
    exact ⟨b,ne⟩
  have route (a b : E) (ne : a≠b) : ExteriorRoute p a.val b.val E.card := by
    obtain ⟨r,hr⟩ := routes a b ne
    exact route_of_induced_hamilton p E outside hr
  let f : ℕ→ℕ
    | 0 => 0
    | i+1 => if h : i < q then mark ⟨i,h⟩+1 else p.support.length+1
  have ending : f (q+1)=p.support.length+1 := by simp [f]
  have strict (i j : ℕ) (lt : i < j) (le : j ≤ q+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have iq : i < q := by omega
        simp only [f,dif_pos iq]
        split <;> rename_i h
        · have lower := mark.strictMono (show (⟨i,iq⟩ : Fin q)<⟨j,h⟩ by change i < j; omega)
          omega
        · have lower := real ⟨i,iq⟩
          omega
  have detour (i : ℕ) (eligible : i∈insert q ((beginnings ports).image Fin.val))
      (keep : t.val < f i ∨ f (i+1) ≤ t.val+1) : E.card ≤ f (i+1)-f i-1 := by
    rcases mem_insert.mp eligible with rfl|start
    · let j : Fin q := ⟨q-1,by omega⟩
      have pos : f q=mark j+1 := by
        have next : q=q-1+1 := by omega
        conv_lhs => rw [next]
        simp [f,j,show q-1 < q by omega]
      rw [pos,ending] at keep ⊢
      obtain ⟨a,hit⟩ := present j
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route a b ne.symm
      have left : t ≤ F j := by change t.val ≤ mark j; have := t.isLt; omega
      have bound := protected_suffix_of_detour p hp t longest (F j) left r hr dis (touch hit)
      change mark j+1+r.support.length ≤ p.support.length at bound
      omega
    obtain ⟨k,inB,rfl⟩ := mem_image.mp start
    have right : f (k.val+1)=mark k+1 := by simp [f,k.isLt]
    rw [right] at keep ⊢
    by_cases first : k.val=0
    · have left : f k.val=0 := by simp [first,f]
      rw [left] at keep ⊢
      obtain ⟨a,hit⟩ := present k
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route b a ne
      have inside : F k ≤ t := by change mark k ≤ t.val; omega
      have bound := protected_prefix_of_detour p hp t longest (F k) inside r hr dis (touch hit).symm
      change r.support.length ≤ mark k at bound
      omega
    let j : Fin q := ⟨k.val-1,by have := k.isLt; omega⟩
    have prev : j.val+1=k.val := by change k.val-1+1=k.val; omega
    have left : f k.val=mark j+1 := by
      rw [←prev]
      simp [f,j.isLt]
    rw [left] at keep ⊢
    obtain ⟨a,ha,b,hb,ne⟩ := (mem_filter.mp inB).2 j prev
    obtain ⟨r,hr,dis,len⟩ := route a b ne
    have ordered : F j < F k := mark.strictMono (show j < k by change j.val < k.val; omega)
    have safe : F k ≤ t ∨ t ≤ F j := by change mark k ≤ t.val ∨ t.val ≤ mark j; omega
    have bound := protected_interval_of_detour p hp t longest _ _ ordered safe r hr dis (touch ha) (touch hb).symm
    change mark j+1+r.support.length ≤ mark k at bound
    omega
  have chart := path_group_census ports f t.val rfl ending strict (by omega : 1 ≤ E.card) detour
  have actual : Fintype.card E=E.card := Fintype.card_coe E
  obtain ⟨size,_⟩ := rows_uniform ports present u two (by rwa [actual]) counts (by rw [actual]; omega)
  refine ⟨A,size,?_⟩
  intro v
  apply eq_of_subset_of_card_le (fun i h => mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
  change q ≤ _
  rw [size]
  exact rows v
end Graph189ContactGroupCensus
end
-- Source module Graph189TwoProtectedGaps
section
open Finset
namespace Graph189ContactGroupCensus
theorem two_swappable_intervals {u m L : ℕ} (f : ℕ→ℕ) (t : ℕ)
    (zero : f 0=0) (ending : f (u+1)=L+1)
    (strict : ∀ i j, i < j → j ≤ u+1 → f i < f j)
    (balance : u ≤ m) (room : L+m+2≤(u+1)*(m+1)+u)
    (lower : ∀ i ≤ u, t < f i ∨ f (i+1) ≤ t+1 → m ≤ f (i+1)-f i-1) :
    ∃ i j, i < j ∧ j ≤ u ∧ (t < f i ∨ f (i+1) ≤ t+1) ∧ (t < f j ∨ f (j+1) ≤ t+1) ∧
      f (i+1)-f i-1=m ∧ f (j+1)-f j-1=m := by
  classical
  let len := fun i => f (i+1)-f i-1
  let safe := fun i => t < f i ∨ f (i+1) ≤ t+1
  let A := range (u+1)
  have total := width_sum f u zero strict
  rw [ending] at total
  change (∑ i∈A,len i)+(u+1)=L+1 at total
  have capacity : (∑ i∈A,len i)+1 ≤ u*m+u := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at room
    omega
  have count : A.card=u+1 := card_range _
  obtain ⟨v,hv,root⟩ : ∃ v∈A, ¬safe v := by
    by_contra! all
    have high := sum_le_sum (s:=A) (f:=fun _ => m) (g:=len)
      (fun i hi => lower i (Nat.le_of_lt_succ (mem_range.mp hi)) (all i hi))
    rw [sum_const,Nat.nsmul_eq_mul,count,Nat.add_mul,Nat.one_mul] at high
    omega
  let B := A.erase v
  have size : B.card=u := by simp [B,card_erase_of_mem hv,count]
  have insideV : f v ≤ t ∧ t+1 < f (v+1) := by change ¬(_∨_) at root; omega
  have weight : 1 ≤ len v := by dsimp [len]; omega
  have outside {i j : ℕ} (hi : i∈A) (hj : j∈A) (ordered : i < j) :
      safe i ∨ safe j := by
    have ord : f (i+1) ≤ f j := by
      rcases eq_or_lt_of_le (by omega : i+1 ≤ j) with eq|lt
      · rw [eq]
      · exact (strict _ _ lt (Nat.le_of_lt (mem_range.mp hj))).le
    change (_∨_) ∨ (_∨_)
    omega
  have legal (i : ℕ) (hi : i∈B) : safe i := by
    obtain ⟨ne,hit⟩ := mem_erase.mp hi
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (outside hit hv lt).resolve_right root
    · exact (outside hv hit lt).resolve_left root
  have part := sum_erase_add (s:=A) len hv
  change (∑ i∈B,len i)+len v=_ at part
  obtain ⟨i,hi,j,hj,ne,li,lj⟩ := two_full_gaps B len size.ge
    (fun i h => lower i (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp h).2)) (legal i h)) (by omega)
  have ib : i ≤ u := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
  have jb : j ≤ u := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i,j,lt,jb,legal i hi,legal j hj,li,lj⟩
  · exact ⟨j,i,lt,ib,legal j hj,legal i hi,lj,li⟩
end Graph189ContactGroupCensus
end
-- Source module Graph189FullGapPositions
section
open Finset SimpleGraph Graph189ExteriorGap Graph189ContactGroupCensus
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem two_full_gaps_on_protected_path (p : G.Walk x y) (hp : p.IsPath)
    (root : V) (t : Fin p.support.length) (index : p.getVert t.val=root)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → root∈r.support → r.length ≤ p.length)
    (E : Finset V) (m u : ℕ) (size : E.card=m) (two : 2 ≤ u) (balanced : u ≤ m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (marks : (contactPositions p a.val).card=u) (room : p.support.length+m+2≤(u+1)*(m+1)+u) :
    ∃ I J : TightGap p a.val m, List.Disjoint I.block J.block ∧ root∉I.block ∧ root∉J.block := by
  classical
  let z := a.val
  have marksPositive : 1≤(contactPositions p z).card := by dsimp [z]; omega
  let A := contactPositions p z
  let d := A.card
  let L := p.support.length
  let mark : Fin d ↪o ℕ := A.orderEmbOfFin rfl
  have real (i : Fin d) : mark i < L ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem rfl i)
  let f : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < d then mark ⟨j,h⟩+1 else L+1
  let hi (i : Fin (d+1)) := if h : i.val < d then mark ⟨i.val,h⟩ else L
  have successor (i : Fin (d+1)) : f (i.val+1)=hi i+1 := by
    by_cases h : i.val < d <;> simp [f,hi,h]
  have endBound (i : Fin (d+1)) : hi i ≤ L := by
    dsimp [hi]
    split <;> rename_i h
    · exact (real ⟨i.val,h⟩).1.le
    · rfl
  have loBound (i : Fin (d+1)) : f i.val ≤ hi i := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f]
    | succ j =>
      have jd : j < d := by omega
      change f (j+1) ≤ if t : j+1 < d then mark ⟨j+1,t⟩ else L
      simp only [f,dif_pos jd]
      split <;> rename_i h
      · exact mark.strictMono (show (⟨j,jd⟩ : Fin d) < ⟨j+1,h⟩ by exact Nat.lt_succ_self j)
      · exact (real ⟨j,jd⟩).1
  have before (i : Fin (d+1)) (positive : 0 < f i.val) : G.Adj (p.getVert (f i.val-1)) z := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f] at positive
    | succ j =>
      have jd : j < d := by omega
      simpa [f,jd] using (real ⟨j,jd⟩).2
  have after (i : Fin (d+1)) (below : hi i < L) : G.Adj z (p.getVert (hi i)) := by
    by_cases h : i.val < d
    · simpa [hi,h] using (real ⟨i.val,h⟩).2.symm
    · simp [hi,h] at below
  have oneBound (i : Fin (d+1)) : 0 < f i.val ∨ hi i < L := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero =>
      have h : 0 < d := marksPositive
      exact Or.inr (by simpa [hi,h] using (real ⟨0,h⟩).1)
    | succ j =>
      have jd : j < d := by omega
      exact Or.inl (by simp [f,jd])
  have silent (i : Fin (d+1)) (t : ℕ) (lt : f i.val ≤ t) (tr : t < hi i) : ¬G.Adj z (p.getVert t) := by
    intro edge
    have trange : t < p.support.length := tr.trans_le (endBound i)
    have tin : t∈A := (mem_contactPositions p z t).mpr ⟨trange,edge.symm⟩
    let iso := A.orderIsoOfFin (show A.card=d from rfl)
    let pos : Fin d := iso.symm ⟨t,tin⟩
    have value : mark pos=t := congrArg Subtype.val (iso.apply_symm_apply ⟨t,tin⟩)
    by_cases less : pos.val < i.val
    · rcases i with ⟨iv,ir⟩
      cases iv with
      | zero => exact (Nat.not_lt_zero _ less).elim
      | succ j =>
        have jd : j < d := by omega
        have le : pos≤(⟨j,jd⟩ : Fin d) := by change pos.val ≤ j; exact Nat.le_of_lt_succ less
        have bound := mark.monotone le
        change f (j+1) ≤ t at lt
        rw [show f (j+1)=mark ⟨j,jd⟩+1 by simp [f,jd]] at lt
        omega
    · have iRange : i.val < d := by have := pos.isLt; omega
      have le : (⟨i.val,iRange⟩ : Fin d) ≤ pos := by change i.val ≤ pos.val; omega
      have mono := mark.monotone le
      rw [show hi i=mark ⟨i.val,iRange⟩ by simp [hi,iRange]] at tr
      omega
  have dEqual : d=u := marks
  have fStrict (i j : ℕ) (ij : i < j) (endj : j ≤ d+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have id : i < d := by omega
        simp only [f,dif_pos id]
        split <;> rename_i h
        · have order := mark.strictMono (show (⟨i,id⟩ : Fin d)<⟨j,h⟩ by change i < j; omega)
          omega
        · have limit := (real ⟨i,id⟩).1
          omega
  have insideRoot : root∈p.support := by
    rw [←index,←get_at p t.isLt]
    exact List.getElem_mem _
  have keeps (i : Fin (d+1)) (safe : t.val < f i.val ∨ f (i.val+1) ≤ t.val+1) :
      root∉pathSegment p (f i.val) (hi i) := by
    intro hit
    obtain ⟨j,lo,up,value⟩ := (segment_member p (endBound i) root).mp hit
    have same := hp.getVert_injOn (show j∈{i | i ≤ p.length} by
      have := endBound i; have := p.length_support; change j ≤ p.length; omega)
      (show t.val∈{i | i ≤ p.length} by have := p.length_support; have := t.isLt; change t.val ≤ p.length; omega)
      (value.trans index.symm)
    rw [successor] at safe
    omega
  have full (i : Fin (d+1)) (safe : t.val < f i.val ∨ f (i.val+1) ≤ t.val+1) :
      m ≤ f (i.val+1)-f i.val-1 := by
    obtain ⟨lc,rc⟩ := coordinate_neighbors p z _ _ (loBound i) (endBound i) (before i) (after i)
    obtain ⟨c,v,r,hr,on,sz,_,_⟩ := full_exterior_splice p hp root insideRoot E m size outside
      a b ne routes uniform _ _ _ (by rw [pathSegment,←List.take_add,Nat.add_sub_of_le (loBound i),List.take_append_drop]) (keeps i safe) lc rc
    have atMost := longest r hr on
    have rp := r.length_support
    have pp := p.length_support
    have seg := segment_size p (lo:=f i.val) (endBound i)
    rw [successor]
    omega
  have last : f (d+1)=L+1 := by simp [f]
  obtain ⟨i,j,lt,limit,si,sj,ti,tj⟩ := two_swappable_intervals f t.val rfl last fStrict
    (by omega : d ≤ m) (by simpa [L,dEqual] using room)
    (fun h eh safe => full ⟨h,by omega⟩ safe)
  let I : Fin (d+1) := ⟨i,by omega⟩
  let J : Fin (d+1) := ⟨j,by omega⟩
  have construct (g : Fin (d+1)) (tight : f (g.val+1)-f g.val-1=m) :
      ∃ A : TightGap p z m, A.block=pathSegment p (f g.val) (hi g) := by
    rw [successor] at tight
    have lower := loBound g
    have positive : 0 < m := by omega
    have eq : hi g-f g.val=m := by omega
    obtain ⟨A,hA⟩ := gap_from_coordinates p z (by omega : f g.val < hi g) (endBound g)
      (before g) (after g) (oneBound g) (silent g)
    exact eq ▸ ⟨A,hA⟩
  obtain ⟨X,hX⟩ := construct I ti
  obtain ⟨Y,hY⟩ := construct J tj
  refine ⟨X,Y,?_,by rw [hX]; exact keeps I si,by rw [hY]; exact keeps J sj⟩
  rw [hX,hY]
  apply disjoint_segments p hp (endBound I) (endBound J)
  have beforeJ : f (I.val+1) ≤ f J.val := by
    rcases eq_or_lt_of_le (show i+1 ≤ j by omega) with eq|less
    · change f (i+1) ≤ f j
      rw [eq]
    · exact (fStrict _ _ less (by omega)).le
  rw [successor] at beforeJ
  omega
end Graph189RootedSplice
end
-- Source module Graph189UnrestrictedMinimumDeletion
section
open Finset SimpleGraph Graph189ExteriorGap Graph189ContactGroupCensus
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem omitted_plus_vertices {a b : V} (q : G.Walk a b) (hq : q.IsPath) :
    ((univ : Finset V) \ q.support.toFinset).card+q.support.length=Fintype.card V := by
  have c := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
  rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at c
private theorem transfer_contacts {a b : V} (q : G.Walk a b)
    (A : Finset ℕ) (uniform : ∀ v : {w : V // w∈((univ : Finset V) \ q.support.toFinset)}, contactPositions q v.val=A)
    {i j : V} (iOff : i∉q.support) (jOff : j∉q.support) {c : V} (member : c∈q.support)
    (edge : G.Adj c i) : G.Adj c j := by
  let x : {w : V // w∈((univ : Finset V) \ q.support.toFinset)} := ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun h => iOff (List.mem_toFinset.mp h)⟩⟩
  let y : {w : V // w∈((univ : Finset V) \ q.support.toFinset)} := ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun h => jOff (List.mem_toFinset.mp h)⟩⟩
  obtain ⟨t,valid,value⟩ := List.mem_iff_getElem.mp member
  have atPos := (get_at q valid).symm.trans value
  have hit : t∈contactPositions q x.val := (mem_contactPositions _ _ _).mpr ⟨valid,by rwa [atPos]⟩
  rw [uniform x,←uniform y] at hit
  have actual := ((mem_contactPositions _ _ _).mp hit).2
  rwa [atPos] at actual
theorem uniform_gap_exclusion : UniformGapExclusion G := by
  classical
  intro root m u k two balanced total cap budget initial setup
  obtain ⟨x,y,p,hp,rootOn,order,longest⟩ := initial
  have uniform {a b : V} (q : G.Walk a b) (hq : q.IsPath) (on : root∈q.support)
      (mx : ∀ {x y}, ∀ s : G.Walk x y, s.IsPath → root∈s.support → s.length ≤ q.length)
      (eq : ((univ : Finset V) \ q.support.toFinset).card=m) :
      ∃ A : Finset ℕ, A.card=u ∧ ∀ v : {w : V // w∈((univ : Finset V) \ q.support.toFinset)}, contactPositions q v.val=A := by
    let E : Finset V := univ \ q.support.toFinset
    obtain ⟨routes,rows⟩ := setup q hq on mx eq
    obtain ⟨j,range,value⟩ := List.mem_iff_getElem.mp on
    let t : Fin q.support.length := ⟨j,range⟩
    have position : q.support[t.val]=root := value
    have num := omitted_plus_vertices q hq
    refine uniform_of_protected_census q hq t (fun r hr member => mx r hr (position ▸ member))
      E (fun w hw h => (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)) routes u two
      (by change u≤((univ : Finset V) \ q.support.toFinset).card; omega) rows ?_
    change q.support.length+((univ : Finset V) \ q.support.toFinset).card+2 ≤ _
    rw [eq]
    omega
  let E : Finset V := univ \ p.support.toFinset
  have omits (i : V) (h : i∈E) : i∉p.support := fun on =>
    (mem_sdiff.mp h).2 (List.mem_toFinset.mpr on)
  obtain ⟨A,marks,old⟩ := uniform p hp rootOn longest order
  obtain ⟨routes,_⟩ := setup p hp rootOn longest order
  have count : Fintype.card E=m := by rw [Fintype.card_coe]; exact order
  have many : 1<(univ : Finset E).card := by rw [card_univ,count]; omega
  obtain ⟨a,_⟩ := card_pos.mp (by omega : 0<(univ : Finset E).card)
  obtain ⟨b,_,different⟩ := exists_mem_ne many a
  have oldEdge (v : V) (on : v∈p.support) : G.Adj v a.val → G.Adj v b.val :=
    transfer_contacts p A old (omits _ a.property) (omits _ b.property) on
  obtain ⟨i,valid,atRoot⟩ := List.mem_iff_getElem.mp rootOn
  let t : Fin p.support.length := ⟨i,valid⟩
  have location : p.getVert t.val=root := (get_at p valid).symm.trans atRoot
  have num := omitted_plus_vertices p hp
  have room : p.support.length+m+2≤(u+1)*(m+1)+u := by omega
  have rowCount : (contactPositions p a.val).card=u := by rw [old a,marks]
  obtain ⟨I,J,dis,safeI,safeJ⟩ := two_full_gaps_on_protected_path p hp root t location longest
    E m u order two balanced omits a b different.symm routes oldEdge rowCount room
  have alt {c e : V} (q : G.Walk c e) (hq : q.IsPath) (on : root∈q.support) (same : q.length=p.length) :
      ∀ i, i∉q.support → ∀ j, j∉q.support → ∀ w∈q.support, G.Adj w i → G.Adj w j := by
    have longestQ {f g} (s : G.Walk f g) (hs : s.IsPath) (mem : root∈s.support) : s.length ≤ q.length := by
      rw [same]
      exact longest s hs mem
    have sizes := omitted_plus_vertices q hq
    have lp := p.length_support
    have lq := q.length_support
    have eq : ((univ : Finset V) \ q.support.toFinset).card=m := by omega
    obtain ⟨B,_,common⟩ := uniform q hq on longestQ eq
    intro i hi j hj w hw
    exact transfer_contacts q B common hi hj hw
  have measure (g : TightGap p a.val m) (safe : root∉g.block) :=
    full_gap_dist_two p hp root rootOn E m order omits a b different.symm routes oldEdge
      (fun r hr on same => alt r hr on same) g safe
  have excess := even_budget_of_full_gaps p hp a.val m k I J dis (measure I safeI) (measure J safeJ) (cap a.val)
  omega
theorem traceable_of_hamiltonian_minimum_deletion_unrestricted (hc : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b)
    (hr : r.IsHamiltonian) : ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian :=
  traceable_of_minimum_deletion_via_uniform_exchange uniform_gap_exclusion hc z least three k5 cap r hr
end Graph189RootedSplice
end
-- Source module Graph189OrdinaryPathGap
section
open Finset SimpleGraph Graph189ExteriorGap Graph189RootedSplice
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
def Longest {x y : V} (p : G.Walk x y) : Prop :=
  ∀ {a b : V}, ∀ q : G.Walk a b, q.IsPath → q.length ≤ p.length
def Near {x y : V} (p : G.Walk x y) : Prop :=
  Fintype.card V ≤ p.support.length + (G.secondSmallestDegree + 1) / 2 + 1
def CliqueExterior {x y : V} (p : G.Walk x y) : Prop :=
  let E := univ \ p.support.toFinset
  E.card = (G.secondSmallestDegree + 1) / 2 + 1 ∧
    ∀ a ∈ E, ∀ b ∈ E, a ≠ b → G.Adj a b
theorem second_layer_budget (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (a : V) : (univ.filter (fun b => G.dist a b = 2)).card ≤ G.secondSmallestDegree := by
  classical
  let T := univ.filter (fun b => G.dist a b = 2)
  have absent : a ∉ T := by simp [T]
  have subset : insert a T ⊆ univ.filter (fun b => Even (G.dist a b)) := by
    intro b hb
    rcases mem_insert.mp hb with rfl | member
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp member).2]; decide⟩
  have count := card_le_card subset
  rw [card_insert_of_notMem absent] at count
  change T.card + 1 ≤ G.distEven a at count
  have bound := cap a
  change T.card ≤ G.secondSmallestDegree
  omega
theorem high_exterior_neighbor [Nontrivial V]
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (k5 : 5 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p)
    {a : V} (outside : a ∉ p.support) (high : G.secondSmallestDegree ≤ G.degree a) :
    ∃ b, b ∉ p.support ∧ G.secondSmallestDegree ≤ G.degree b ∧ G.Adj a b := by
  classical
  by_contra none
  let O := G.neighborFinset a \ p.support.toFinset
  have off {b : V} (hb : b ∈ O) : b ∉ p.support :=
    fun on => (mem_sdiff.mp hb).2 (List.mem_toFinset.mpr on)
  have edge {b : V} (hb : b ∈ O) : G.Adj a b :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1
  have low {b : V} (hb : b ∈ O) : G.degree b < G.secondSmallestDegree :=
    Nat.lt_of_not_ge (fun h => none ⟨b,off hb,h,edge hb⟩)
  have one : O.card ≤ 1 := card_le_one_iff.mpr (by
    intro b c hb hc
    by_contra ne
    rcases degree_pair (G:=G) b c ne with h | h
    · exact (not_le_of_gt (low hb)) h
    · exact (not_le_of_gt (low hc)) h)
  have split := card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [G.card_neighborFinset_eq_degree, ← contact_card_neighbors p hp a] at split
  change O.card + (contactPositions p a).card = G.degree a at split
  have quota := second_layer_budget cap a
  by_cases empty : O.card = 0
  · have marks : (contactPositions p a).Nonempty := card_pos.mp (by omega)
    have witness := single_positions_lt_path_shell p hp longest outside marks
    have subset : p.support.toFinset.filter (fun b => G.dist a b = 2) ⊆
        univ.filter (fun b => G.dist a b = 2) :=
      filter_subset_filter _ (subset_univ _)
    have bound := (card_le_card subset).trans quota
    omega
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < O.card by omega)
    have bound := cross_contact_degree p hp longest outside (off hb) (edge hb) quota
    rw [← contact_card_neighbors p hp a] at bound
    change (contactPositions p a).card + G.degree b ≤ G.secondSmallestDegree + O.card at bound
    have bMinimum := minimum.trans (G.minDegree_le_degree b)
    omega
theorem near_exterior_clique [Nontrivial V]
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (k5 : 5 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p) (near : Near p)
    (highOutside : ∃ a, a ∉ p.support ∧ G.secondSmallestDegree ≤ G.degree a) :
    CliqueExterior p := by
  classical
  let E := univ \ p.support.toFinset
  let h := (G.secondSmallestDegree + 1) / 2
  have outside {a : V} (ha : a ∈ E) : a ∉ p.support :=
    fun on => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr on)
  have internal {a : V} (ha : a ∈ E) (high : G.secondSmallestDegree ≤ G.degree a) :
      h ≤ (G.neighborFinset a \ p.support.toFinset).card := by
    obtain ⟨b,bOutside,bHigh,ab⟩ := high_exterior_neighbor cap k5 minimum p hp longest (outside ha) high
    have bound := half_degree_outside_longest p hp longest (outside ha) bOutside ab
      (second_layer_budget cap a) bHigh
    dsimp [h]
    omega
  have within (a : V) : G.neighborFinset a \ p.support.toFinset ⊆ E.erase a := by
    intro b hb
    obtain ⟨adj,off⟩ := mem_sdiff.mp hb
    have different := ((G.mem_neighborFinset _ _).mp adj).ne.symm
    exact mem_erase.mpr ⟨different,mem_sdiff.mpr ⟨mem_univ _,off⟩⟩
  have total := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rw [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at total
  change E.card + p.support.length = Fintype.card V at total
  change Fintype.card V ≤ p.support.length + h + 1 at near
  obtain ⟨a,off,high⟩ := highOutside
  have inE : a ∈ E := mem_sdiff.mpr ⟨mem_univ _,fun hit => off (List.mem_toFinset.mp hit)⟩
  have lower := (internal inE high).trans (card_le_card (within a))
  rw [card_erase_of_mem inE] at lower
  have size : E.card = h + 1 := by omega
  change E.card = h + 1 ∧ _
  refine ⟨size,?_⟩
  have fromHigh {a b : V} (ha : a ∈ E) (hb : b ∈ E) (ne : a ≠ b)
      (high : G.secondSmallestDegree ≤ G.degree a) : G.Adj a b := by
    have count := internal ha high
    have saturated := eq_of_subset_of_card_le (within a) (by
      rw [card_erase_of_mem ha,size]
      omega)
    have hit : b ∈ G.neighborFinset a \ p.support.toFinset :=
      saturated.symm ▸ mem_erase.mpr ⟨ne.symm,hb⟩
    exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hit).1
  intro a ha b hb ne
  rcases degree_pair (G:=G) a b ne with high | high
  · exact fromHigh ha hb ne high
  · exact (fromHigh hb ha ne.symm high).symm
theorem high_omitted_of_nontraceable [Nontrivial V] (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (k5 : 5 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (notTraceable : ¬ ∃ a b : V, ∃ q : G.Walk a b, q.IsHamiltonian)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p) :
    ∃ a, a ∉ p.support ∧ G.secondSmallestDegree ≤ G.degree a := by
  classical
  by_contra never
  let E := univ \ p.support.toFinset
  have small (a : V) (ha : a ∈ E) : G.degree a < G.secondSmallestDegree :=
    Nat.lt_of_not_ge (fun high => never ⟨a,fun h => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr h),high⟩)
  have one : E.card ≤ 1 := card_le_one_iff.mpr (by
    intro a b ha hb
    by_contra different
    rcases degree_pair (G:=G) a b different with high | high
    · exact (not_le_of_gt (small a ha)) high
    · exact (not_le_of_gt (small b hb)) high)
  have total := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rw [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at total
  change E.card + p.support.length = Fintype.card V at total
  have cap' (a : V) : G.distEven a ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm] using cap a
  have minPoint (a : V) : 3 ≤ G.degree a := minimum.trans (G.minDegree_le_degree a)
  obtain ⟨z,low,a,b,P,hP⟩ := Graph189ExteriorDegreeCycle.near_longest_has_hamiltonian_low_deletion
    p hp longest (by omega) notTraceable k5 cap' minPoint
  have least : G.degree z = G.minDegree := by
    obtain ⟨w,hw⟩ := G.exists_minimal_degree_vertex
    by_cases eq : w = z
    · subst w
      exact hw.symm
    have high := (degree_pair (G:=G) w z eq).resolve_right (not_le_of_gt low)
    have minimal := G.minDegree_le_degree z
    omega
  exact notTraceable (traceable_of_hamiltonian_minimum_deletion_unrestricted hc z least
    (minPoint z) k5 cap' P hP)
theorem ordinary_path_room [Nontrivial V] (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (clique : CliqueExterior p) :
    p.support.length ≤ (G.secondSmallestDegree/2+1)*(univ \ p.support.toFinset).card +
      2*(G.secondSmallestDegree/2) := by
  classical
  let E := univ \ p.support.toFinset
  let k := G.secondSmallestDegree
  let u := k/2
  change E.card = (k+1)/2+1 ∧ _ at clique
  have size := clique.1
  have allCount := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rw [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at allCount
  change E.card+p.support.length=Fintype.card V at allCount
  have maximum : (univ.image (distEven G)).max' (by simp) ≤ 1 + k := by
    apply max'_le
    rintro _ hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact cap z
  have upper := Graph189OrderBound.order_le hc maximum
  change Fintype.card V ≤ 1 + G.minDegree + k + (k+1)^2/4 at upper
  obtain ⟨vertex,degree⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have minBound : G.minDegree ≤ k := (G.minDegree_le_degree vertex).trans_eq degree
  have pathRoom : p.support.length ≤ (u+1)*E.card+2*u := by
    have split := Nat.div_add_mod k 2
    have remain := Nat.mod_lt k (by decide : 0 < 2)
    have factor : k = 2*u + k%2 := by dsimp [u]; omega
    by_cases parity : k%2 = 0
    · have eq : k = 2*u := by omega
      have e : E.card = u+1 := by rw [eq] at size; omega
      have square : (k+1)^2/4 = u*(u+1) := by
        rw [eq,show (2*u+1)^2 = 4*(u*(u+1))+1 by ring]
        omega
      rw [square,eq] at upper
      rw [e] at allCount ⊢
      nlinarith
    · have eq : k = 2*u+1 := by omega
      have e : E.card = u+2 := by rw [eq] at size; omega
      have square : (k+1)^2/4 = (u+1)^2 := by
        rw [eq,show (2*u+1+1)^2 = 4*(u+1)^2 by ring]
        omega
      rw [square,eq] at upper
      rw [e] at allCount ⊢
      nlinarith
  exact pathRoom
theorem ordinary_census [Nontrivial V] (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (k5 : 5 ≤ G.secondSmallestDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p)
    (clique : CliqueExterior p) :
    let E := univ \ p.support.toFinset
    ∃ A : Finset ℕ, A.card = G.secondSmallestDegree / 2 ∧
      (∀ v : E, contactPositions p v.val ⊆ A) ∧
      ∀ v : E, G.secondSmallestDegree ≤ G.degree v.val → contactPositions p v.val = A := by
  classical
  let E := univ \ p.support.toFinset
  let k := G.secondSmallestDegree
  let u := k / 2
  let H : Finset E := univ.filter fun v => k ≤ G.degree v.val
  let L : Finset E := univ.filter fun v => ¬ k ≤ G.degree v.val
  change E.card = (k+1)/2 + 1 ∧ _ at clique
  have size := clique.1
  have outside (a : V) (ha : a ∈ E) : a ∉ p.support :=
    fun on => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr on)
  have full : G.induce (E : Set V) = ⊤ := by
    ext a b
    change G.Adj a.val b.val ↔ a ≠ b
    constructor
    · exact fun edge same => edge.ne (congrArg Subtype.val same)
    · exact fun different => clique.2 a.val a.property b.val b.property
        (fun same => different (Subtype.ext same))
  have routes (a b : E) (ne : a ≠ b) :
      ∃ q : (G.induce (E : Set V)).Walk a b, q.IsHamiltonian := by
    rw [full]
    exact Graph189TerminalLeafClosure.complete_prescribed a b ne
  have leastTwo : 2 ≤ u := by dsimp [u,k]; omega
  have enoughSpace : u < E.card := by dsimp [u]; omega
  have lowCount : L.card ≤ 1 := card_le_one_iff.mpr (by
    intro a b ha hb
    by_contra different
    have diff : a.val ≠ b.val := fun e => different (Subtype.ext e)
    rcases degree_pair (G:=G) a.val b.val diff with high | high
    · exact (mem_filter.mp ha).2 high
    · exact (mem_filter.mp hb).2 high)
  have sideCount : H.card + L.card = E.card := by
    have eq := card_filter_add_card_filter_not (s:=(univ : Finset E))
      (p:=fun v => k ≤ G.degree v.val)
    rw [card_univ,Fintype.card_coe] at eq
    exact eq
  have many : u ≤ H.card := by dsimp [u]; omega
  have privateOverflow : 3 ≤ u ∨ u < H.card := by
    have hk : 5 ≤ k := k5
    dsimp [u]
    omega
  have rows (a : E) (ha : a ∈ H) : u ≤ (contactPositions p a.val).card := by
    have high := (mem_filter.mp ha).2
    have subset : G.neighborFinset a.val \ p.support.toFinset ⊆ E.erase a.val := by
      intro b hb
      obtain ⟨adj,off⟩ := mem_sdiff.mp hb
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,
        mem_sdiff.mpr ⟨mem_univ _,off⟩⟩
    have bound := card_le_card subset
    rw [card_erase_of_mem a.property] at bound
    have split := card_sdiff_add_card_inter (G.neighborFinset a.val) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp a.val] at split
    dsimp [u]
    omega
  have pathRoom := ordinary_path_room hc cap p hp clique
  obtain ⟨A,count,cover,uniform⟩ := Graph189ContactGroupCensus.uniform_of_ordinary_census
    p hp longest E outside routes H u leastTwo many enoughSpace privateOverflow rows pathRoom
  refine ⟨A,count,cover,?_⟩
  intro v high
  exact uniform v (mem_filter.mpr ⟨mem_univ _,high⟩)
end Graph189OrdinaryPathGap
end
-- Source module Graph189OrdinaryTightGap
section
open Finset SimpleGraph Graph189ExteriorGap Graph189ContactGroupCensus Graph189RootedSplice
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem find_tight_interval (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (E : Finset V) (m u : ℕ) (size : E.card=m) (two : 2 ≤ u) (positive : 0 < m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (marks : (contactPositions p a.val).card=u) (room : p.support.length≤(u+1)*m+2*u) :
    ∃ lo hi : ℕ, lo+m=hi ∧ hi ≤ p.support.length ∧
      ∃ J : TightGap p a.val m, J.block=pathSegment p lo hi := by
  classical
  let z := a.val
  have marksPositive : 1≤(contactPositions p z).card := by dsimp [z]; omega
  let A := contactPositions p z
  let d := A.card
  let L := p.support.length
  let mark : Fin d ↪o ℕ := A.orderEmbOfFin rfl
  have real (i : Fin d) : mark i < L ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem rfl i)
  let f : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < d then mark ⟨j,h⟩+1 else L+1
  let hi (i : Fin (d+1)) := if h : i.val < d then mark ⟨i.val,h⟩ else L
  have successor (i : Fin (d+1)) : f (i.val+1)=hi i+1 := by
    by_cases h : i.val < d <;> simp [f,hi,h]
  have endBound (i : Fin (d+1)) : hi i ≤ L := by
    dsimp [hi]
    split <;> rename_i h
    · exact (real ⟨i.val,h⟩).1.le
    · rfl
  have loBound (i : Fin (d+1)) : f i.val ≤ hi i := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f]
    | succ j =>
      have jd : j < d := by omega
      change f (j+1) ≤ if t : j+1 < d then mark ⟨j+1,t⟩ else L
      simp only [f,dif_pos jd]
      split <;> rename_i h
      · exact mark.strictMono (show (⟨j,jd⟩ : Fin d) < ⟨j+1,h⟩ by exact Nat.lt_succ_self j)
      · exact (real ⟨j,jd⟩).1
  have before (i : Fin (d+1)) (positive : 0 < f i.val) : G.Adj (p.getVert (f i.val-1)) z := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f] at positive
    | succ j =>
      have jd : j < d := by omega
      simpa [f,jd] using (real ⟨j,jd⟩).2
  have after (i : Fin (d+1)) (below : hi i < L) : G.Adj z (p.getVert (hi i)) := by
    by_cases h : i.val < d
    · simpa [hi,h] using (real ⟨i.val,h⟩).2.symm
    · simp [hi,h] at below
  have oneBound (i : Fin (d+1)) : 0 < f i.val ∨ hi i < L := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero =>
      have h : 0 < d := marksPositive
      exact Or.inr (by simpa [hi,h] using (real ⟨0,h⟩).1)
    | succ j =>
      have jd : j < d := by omega
      exact Or.inl (by simp [f,jd])
  have silent (i : Fin (d+1)) (t : ℕ) (lt : f i.val ≤ t) (tr : t < hi i) : ¬G.Adj z (p.getVert t) := by
    intro edge
    have trange : t < p.support.length := tr.trans_le (endBound i)
    have tin : t∈A := (mem_contactPositions p z t).mpr ⟨trange,edge.symm⟩
    let iso := A.orderIsoOfFin (show A.card=d from rfl)
    let pos : Fin d := iso.symm ⟨t,tin⟩
    have value : mark pos=t := congrArg Subtype.val (iso.apply_symm_apply ⟨t,tin⟩)
    by_cases less : pos.val < i.val
    · rcases i with ⟨iv,ir⟩
      cases iv with
      | zero => exact (Nat.not_lt_zero _ less).elim
      | succ j =>
        have jd : j < d := by omega
        have le : pos≤(⟨j,jd⟩ : Fin d) := by change pos.val ≤ j; exact Nat.le_of_lt_succ less
        have bound := mark.monotone le
        change f (j+1) ≤ t at lt
        rw [show f (j+1)=mark ⟨j,jd⟩+1 by simp [f,jd]] at lt
        omega
    · have iRange : i.val < d := by have := pos.isLt; omega
      have le : (⟨i.val,iRange⟩ : Fin d) ≤ pos := by change i.val ≤ pos.val; omega
      have mono := mark.monotone le
      rw [show hi i=mark ⟨i.val,iRange⟩ by simp [hi,iRange]] at tr
      omega
  have dEqual : d=u := marks
  have fStrict (i j : ℕ) (ij : i < j) (endj : j ≤ d+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have id : i < d := by omega
        simp only [f,dif_pos id]
        split <;> rename_i h
        · have order := mark.strictMono (show (⟨i,id⟩ : Fin d)<⟨j,h⟩ by change i < j; omega)
          omega
        · have limit := (real ⟨i,id⟩).1
          omega
  let first : Fin d := ⟨0,by omega⟩
  let root := p.getVert (mark first)
  have insideRoot : root∈p.support := p.getVert_mem_support _
  have safe (i : Fin (d+1)) : root∉pathSegment p (f i.val) (hi i) := by
    intro hit
    obtain ⟨j,lo,up,value⟩ := (segment_member p (endBound i) root).mp hit
    exact silent i j lo up (value ▸ (real first).2.symm)
  have full (i : Fin (d+1)) : m ≤ hi i-f i.val := by
    obtain ⟨lc,rc⟩ := coordinate_neighbors p z _ _ (loBound i) (endBound i) (before i) (after i)
    obtain ⟨c,v,r,hr,_,sz,_,_⟩ := full_exterior_splice p hp root insideRoot E m size outside
      a b ne routes uniform _ _ _ (by rw [pathSegment,←List.take_add,Nat.add_sub_of_le (loBound i),List.take_append_drop]) (safe i) lc rc
    have atMost := longest r hr
    have rp := r.length_support
    have pp := p.length_support
    have seg := segment_size p (lo:=f i.val) (endBound i)
    omega
  obtain ⟨i,tight⟩ : ∃ i : Fin (d+1), hi i-f i.val=m := by
    by_contra! fail
    have counts := width_sum f d rfl fStrict
    rw [show f (d+1)=L+1 by simp [f]] at counts
    have upper := sum_le_sum (s:=range (d+1)) (f:=fun _ => m+1)
      (g:=fun i => f (i+1)-f i-1) (fun j hj => by
        let i : Fin (d+1) := ⟨j,mem_range.mp hj⟩
        have bound := full i
        have diff := fail i
        have step := successor i
        change f (j+1)=hi i+1 at step
        change m+1 ≤ f (j+1)-f i.val-1
        omega)
    simp only [sum_const,card_range,Nat.nsmul_eq_mul] at upper
    change L≤(u+1)*m+2*u at room
    rw [dEqual] at counts upper
    nlinarith
  have low := loBound i
  have pos : f i.val < hi i := by omega
  obtain ⟨J,hJ⟩ := gap_from_coordinates p z pos (endBound i)
    (before i) (after i) (oneBound i) (silent i)
  exact ⟨f i.val,hi i,by omega,endBound i,tight ▸ ⟨J,hJ⟩⟩
end Graph189OrdinaryPathGap
end
-- Source module Graph189OrdinaryShiftPositions
section
namespace Graph189ExteriorGap
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem double_shift_positions (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (wide : ∀ i∈contactPositions p a, ∀ j∈contactPositions p a, i < j → i+3 ≤ j) :
    let A := contactPositions p a
    let W := A.image (fun i => i+1) ∪ A.image (fun i => i-1)
    W.card = 2*A.card ∧ ∀ i ∈ W, i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
  classical
  let A := contactPositions p a
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact omitted_contact_internal p hp longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let F := A.image (fun i => i+1)
  let W := F ∪ B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have disjoint : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,ei⟩ := mem_image.mp hv
    obtain ⟨j,hj,ej⟩ := mem_image.mp hw
    have := (internal j hj).1
    change i+1=v at ei
    change j-1=v at ej
    have := wide i hi j hj (by omega)
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  refine ⟨?_,valid⟩
  change (F ∪ B).card = 2*A.card
  rw [card_union_of_disjoint disjoint,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj,
    show F = A.image (fun i => i+1) from rfl,card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) by
      intro i j eq; change i+1=j+1 at eq; omega)]
  omega
end Graph189ExteriorGap
end
-- Source module Graph189OrdinaryGapDebit
section
open Finset SimpleGraph Graph189ExteriorGap Graph189RootedSplice
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem tight_gap_debit (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (off : a∉p.support) {m u lo hi : ℕ}
    (large : 3 ≤ m) (width : lo+m=hi) (bound : hi ≤ p.support.length)
    (marks : (contactPositions p a).card=u)
    (wide : ∀ i∈contactPositions p a, ∀ j∈contactPositions p a, i < j → i+3 ≤ j)
    (gap : TightGap p a m) (coords : gap.block=pathSegment p lo hi)
    (hits : ∀ v∈gap.block, G.secondSmallestDegree ≤ G.degree v → G.dist a v=2)
    (budget : (univ.filter (fun v => G.dist a v=2)).card ≤ G.secondSmallestDegree) :
    2*u+m ≤ G.secondSmallestDegree+3 := by
  classical
  let A := contactPositions p a
  let W := A.image (fun i => i+1) ∪ A.image (fun i => i-1)
  obtain ⟨sz,valid⟩ := double_shift_positions p hp longest off wide
  change W.card=2*A.card at sz
  have wc : W.card=2*u := sz.trans (congrArg (2*·) marks)
  let I := Ico (lo+1) (hi-1)
  let H := I.filter fun i => G.secondSmallestDegree ≤ G.degree (p.getVert i)
  let L := I.filter fun i => ¬G.secondSmallestDegree ≤ G.degree (p.getVert i)
  have inside {i} (h : i∈I) : lo < i ∧ i+1 < hi := by
    obtain ⟨lower,upper⟩ := mem_Ico.mp h
    omega
  have member {i} (lower : lo ≤ i) (upper : i < hi) : p.getVert i∈gap.block := by
    rw [coords]
    exact (segment_member p bound _).mpr ⟨i,lower,upper,rfl⟩
  have ls := p.length_support
  have low : L.card≤1 := card_le_one_iff.mpr (by
    intro i j ai aj
    obtain ⟨ri,ni⟩ := mem_filter.mp ai
    obtain ⟨rj,nj⟩ := mem_filter.mp aj
    by_contra diff
    have ir := (inside ri).2
    have jr := (inside rj).2
    have ne : p.getVert i≠p.getVert j := fun eq => diff (hp.getVert_injOn
      (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) eq)
    exact (degree_pair (G:=G) _ _ ne).elim ni nj)
  have census : H.card+L.card=I.card := card_filter_add_card_filter_not (fun i => G.secondSmallestDegree ≤ G.degree (p.getVert i))
  have ic : I.card=hi-1-(lo+1) := Nat.card_Ico _ _
  have separate : Disjoint W H := by
    apply Finset.disjoint_left.mpr
    intro i wi ih
    obtain ⟨lt,gt⟩ := inside (mem_filter.mp ih).1
    rcases mem_union.mp wi with plus | minus
    · obtain ⟨j,hj,id⟩ := mem_image.mp plus
      change j+1=i at id
      exact gap.unmarked _ (member (by omega : lo ≤ j) (by omega : j < hi))
        ((mem_contactPositions p a _).mp hj).2.symm
    · obtain ⟨j,hj,id⟩ := mem_image.mp minus
      change j-1=i at id
      exact gap.unmarked _ (member (by omega : lo ≤ j) (by omega : j < hi))
        ((mem_contactPositions p a _).mp hj).2.symm
  have validBoth (i) (h : i∈W∪H) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    rcases mem_union.mp h with w | high
    · exact valid i w
    · obtain ⟨ii,degree⟩ := mem_filter.mp high
      obtain ⟨lt,gt⟩ := inside ii
      exact ⟨by omega,hits _ (member (by omega : lo ≤ i) (by omega : i < hi)) degree⟩
  have inclusion : (W∪H).image p.getVert ⊆ univ.filter (fun v => G.dist a v=2) := by
    intro v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(validBoth i h).2⟩
  have total := (card_le_card inclusion).trans budget
  have inj : Set.InjOn p.getVert ((W∪H : Finset ℕ) : Set ℕ) := by
    intro i h j t eq
    have first := (validBoth i h).1
    have second := (validBoth j t).1
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) eq
  rw [card_image_of_injOn inj,card_union_of_disjoint separate,wc] at total
  omega
end Graph189OrdinaryPathGap
end
-- Source module Graph189OrdinaryNearOriginal
section
open Finset SimpleGraph Graph189ExteriorGap Graph189RootedSplice
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem transfer_to_high (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree) (k5 : 5 ≤ G.secondSmallestDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p) (clique : CliqueExterior p)
    (a : V) (ha : a∉p.support) (b : V) (hb : b∉p.support) (bh : G.secondSmallestDegree ≤ G.degree b)
    (w : V) (hw : w∈p.support) (wa : G.Adj w a) : G.Adj w b := by
  classical
  let E := univ \ p.support.toFinset
  have member (v : V) (hv : v ∉ p.support) : v ∈ E :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => hv (List.mem_toFinset.mp h)⟩
  let first : E := ⟨a,member a ha⟩
  let second : E := ⟨b,member b hb⟩
  obtain ⟨A,_,cover,rows⟩ := ordinary_census hc cap k5 p hp longest clique
  obtain ⟨i,valid,why⟩ := List.mem_iff_getElem.mp hw
  have atPos := (get_at p valid).symm.trans why
  have hit : i ∈ contactPositions p first.val :=
    (mem_contactPositions p _ i).mpr ⟨valid,by simpa [first,atPos] using wa⟩
  have secondHit : i∈contactPositions p second.val := (rows second bh).symm ▸ cover first hit
  have real := (mem_contactPositions p _ i).mp secondHit
  simpa [second,atPos] using real.2
theorem traceable_of_near_unrestricted (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (k6 : 6 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (near : Near p) :
    ∃ a b : V, ∃ q : G.Walk a b, q.IsHamiltonian := by
  classical
  have k5 : 5 ≤ G.secondSmallestDegree := by omega
  by_contra fail
  obtain ⟨a,b,P,hP,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) x
  have longestP : Longest P := fun r hr => longest r hr
  have lengthBound := longest p hp
  have pLen := p.length_support
  have PLen := P.length_support
  have nearP : Near P := by
    change Fintype.card V ≤ p.support.length + (G.secondSmallestDegree + 1) / 2 + 1 at near
    change Fintype.card V ≤ P.support.length + (G.secondSmallestDegree + 1) / 2 + 1
    omega
  have clique {u v : V} (r : G.Walk u v) (hr : r.IsPath) (maximal : Longest r)
      (near : Near r) : CliqueExterior r :=
    near_exterior_clique cap k5 minimum r hr maximal near
      (high_omitted_of_nontraceable hc cap k5 minimum fail r hr maximal)
  have cliqueP := clique P hP longestP nearP
  let E := univ \ P.support.toFinset
  let k := G.secondSmallestDegree
  let u := k/2
  have hk : 6 ≤ k := k6
  have size : E.card=(k+1)/2+1 := cliqueP.1
  have outside (v : V) (hv : v∈E) : v∉P.support := fun h =>
    (mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
  let H : Finset E := univ.filter fun z => k ≤ G.degree z.val
  let L : Finset E := univ.filter fun z => ¬k ≤ G.degree z.val
  have low : L.card≤1 := card_le_one_iff.mpr (by
    intro v w hv hw
    by_contra diff
    have ne : v.val≠w.val := fun eq => diff (Subtype.ext eq)
    exact (degree_pair (G:=G) _ _ ne).elim (mem_filter.mp hv).2 (mem_filter.mp hw).2)
  have total : H.card+L.card=E.card := by
    have e := card_filter_add_card_filter_not (s:=(univ : Finset E)) (p:=fun v => k ≤ G.degree v.val)
    rwa [card_univ,Fintype.card_coe] at e
  obtain ⟨first,fH,last,lH,ne⟩ := one_lt_card.mp (show 1 < H.card by omega)
  have fh := (mem_filter.mp fH).2
  have lh := (mem_filter.mp lH).2
  have uniform (v : V) (hv : v∈P.support) (adj : G.Adj v first.val) : G.Adj v last.val :=
    transfer_to_high hc cap k5 P hP longestP cliqueP first.val (outside _ first.property)
      last.val (outside _ last.property) lh v hv adj
  have full : G.induce (E : Set V) = ⊤ := by
    ext a b
    change G.Adj a.val b.val ↔ a ≠ b
    constructor
    · exact fun edge same => edge.ne (congrArg Subtype.val same)
    · exact fun different => cliqueP.2 a.val a.property b.val b.property
        (fun same => different (Subtype.ext same))
  have routes (a b : E) (ne : a ≠ b) :
      ∃ q : (G.induce (E : Set V)).Walk a b, q.IsHamiltonian := by
    rw [full]
    exact Graph189TerminalLeafClosure.complete_prescribed a b ne
  obtain ⟨A,cardA,_,rows⟩ := ordinary_census hc cap k5 P hP longestP cliqueP
  have marks := (congrArg Finset.card (rows first fh)).trans cardA
  obtain ⟨lo,hi,width,bound,g,coords⟩ := find_tight_interval P hP longestP E E.card u rfl
    (by dsimp [u]; omega) (by omega) outside first last ne routes uniform marks
    (ordinary_path_room hc cap P hP cliqueP)
  obtain ⟨root,rootBoundary,fromFirst,i,iGap,edge⟩ := g.boundary
  have rootOn : root ∈ P.support := by
    rw [g.split]
    simp only [List.mem_append] at rootBoundary ⊢
    tauto
  have nd := hP.support_nodup
  rw [g.split] at nd
  have rootOutside : root ∉ g.block := by
    intro h
    rcases List.mem_append.mp rootBoundary with l | r
    · exact List.disjoint_left.mp nd.of_append_left.disjoint l h
    · exact List.disjoint_left.mp nd.disjoint (List.mem_append_right _ h) r
  obtain ⟨c,d,Q,hQ,_,lengthQ,omits,stays⟩ := full_exterior_splice P hP root rootOn
    E E.card rfl outside first last ne
    routes uniform g.left g.block g.right g.split rootOutside g.before g.after
  have same : Q.length = P.length := by
    have QLen := Q.length_support
    have size := g.size
    omega
  have longestQ : Longest Q := by
    intro c d r hr
    rw [same]
    exact longestP r hr
  have nearQ : Near Q := by
    have equal : Q.support.length = P.support.length := by
      have QLen := Q.length_support
      omega
    change Fintype.card V ≤ Q.support.length + (G.secondSmallestDegree + 1) / 2 + 1
    rw [equal]
    exact nearP
  have hits (w : V) (hw : w∈g.block) (high : k ≤ G.degree w) : G.dist first.val w=2 := by
    have on : w∈P.support := by simp [g.split,hw]
    have diff : first.val≠w := fun e => outside _ first.property (by simpa [e] using on)
    have cw := transfer_to_high hc cap k5 Q hQ longestQ (clique Q hQ longestQ nearQ)
      i (omits _ iGap) w (omits _ hw) high root (stays _ rootBoundary) edge
    exact two_step_metric diff (g.unmarked _ hw) fromFirst cw.symm
  have wide (i) (ii : i∈contactPositions P first.val) (j) (jj : j∈contactPositions P first.val)
      (lt : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions P _ _).mp ii
    obtain ⟨jr,jc⟩ := (mem_contactPositions P _ _).mp jj
    have right := uniform (P.getVert j) (P.getVert_mem_support j) jc
    have edge := cliqueP.2 _ first.property _ last.property (fun eq => ne (Subtype.ext eq))
    exact adjacent_omitted_contact_spacing P hP longestP (outside _ first.property)
      (outside _ last.property) edge ⟨i,ir⟩ ⟨j,jr⟩ lt
      (by simpa [get_at] using ic) (by simpa [get_at] using right)
  have quota := second_layer_budget cap first.val
  have debit := tight_gap_debit P hP longestP (outside _ first.property) (by omega : 3 ≤ E.card)
    width bound marks wide g coords hits quota
  change 2*(k/2)+E.card ≤ k+3 at debit
  omega
end Graph189OrdinaryPathGap
end
-- Source module Graph189ChosenExterior
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Chosen {a b : V} (p : G.Walk a b) (C : Finset V) (k : ℕ) : Prop where
  path : p.IsPath
  longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length
  connected : (G.induce (C:Set V)).Preconnected
  outside : ∀v∈C,v∉p.support
  closed : ∀x∈C,∀y,G.Adj x y → y∉p.support → y∈C
  high : ∃x∈C,k ≤ G.degree x
  midpoint : ∀x∈C,(G.induce (C.erase x:Set V)).Preconnected →
    ∀t,t∈contactPositions p x → t+2∈contactPositions p x → G.degree (p.getVert (t+1)) < k
theorem choose (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 6 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (bad : ¬∃a b,∃p : G.Walk a b,p.IsHamiltonian) :
    ∃a b,∃p : G.Walk a b,∃C,Chosen p C G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  have point (v : V) : G.distEven v≤1+k := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have quota (v : V) := Graph189OrdinaryPathGap.second_layer_budget point v
  have unique (x y : V) (hx : G.degree x < k) (hy : G.degree y < k) : x=y := by
    by_contra diff
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y diff).elim
      (Nat.not_le_of_gt hx) (Nat.not_le_of_gt hy)
  obtain ⟨a,b,p,F,path,long,Fdata,best⟩ := exists_optimal G
  let Cands := univ.filter (fun i => ∃v∈F i,k ≤ G.degree v)
  have candidates : Cands.Nonempty := by
    by_contra empty
    have small : p.support.toFinsetᶜ.card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have low (v : V) (hv : v∈p.support.toFinsetᶜ) : G.degree v < k := by
        by_contra! high
        obtain ⟨i,hi⟩ := (Fdata.cover v).mp hv
        exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,v,hi,high⟩⟩
      exact unique _ _ (low _ hx) (low _ hy)
    have size := card_compl_add_card p.support.toFinset
    rw [List.toFinset_card_of_nodup path.support_nodup] at size
    exact bad (Graph189OrdinaryPathGap.traceable_of_near_unrestricted hc point large minimum p path
      (by unfold Graph189OrdinaryPathGap.Near; omega))
  obtain ⟨i,hi,minimal⟩ := Cands.exists_min_image (fun j => (F j).card) candidates
  have least (j : V) (hj : ∃v∈F j,k ≤ G.degree v) : (F i).card≤(F j).card :=
    minimal j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨a,b,p,F i,path,long,Fdata.connected i,?_,?_,(mem_filter.mp hi).2,?_⟩
  · intro v vi on
    exact mem_compl.mp ((Fdata.cover v).mpr ⟨i,vi⟩) (List.mem_toFinset.mpr on)
  · intro x xi y edge off
    obtain ⟨j,yj⟩ := (Fdata.cover y).mp (mem_compl.mpr (fun on => off (List.mem_toFinset.mp on)))
    have eq := same_part Fdata (fun K data => best p path rfl K data) xi yj edge
    exact eq.symm ▸ yj
  intro x xi noncut t left right
  obtain ⟨valid,adj⟩ := (mem_contactPositions p x _).mp right
  exact midpoint_low p path long Fdata best xi noncut least valid
    ((mem_contactPositions p x t).mp left).2 adj quota
    (fun v => minimum.trans (G.minDegree_le_degree v)) unique
end Graph189OptimalExterior
end
-- Source module Graph189ExteriorLeaf
section
open SimpleGraph Finset
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem crossing {C T : Finset V} (conn : (G.induce (C:Set V)).Preconnected)
    (sub : T⊆C) (non : T.Nonempty) {v : V} (vc : v∈C) (off : v∉T) :
    ∃x∈T,∃y∈C,y∉T ∧ G.Adj x y := by
  obtain ⟨x,hx⟩ := non
  obtain ⟨p⟩ := conn ⟨x,sub hx⟩ ⟨v,vc⟩
  obtain ⟨i,j,it,jt,edge,_⟩ := Graph189CutSides.walk_exits (fun a : C => a.val∈T) p hx off
  exact ⟨i,it,j,j.property,jt,edge⟩
end Graph189ExteriorLeaf
end
-- Source module Graph189OptimalNeighborhood
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem degree_split {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) : (contactPositions p x).card+(G.neighborFinset x∩C).card=G.degree x := by
  classical
  have eq : G.neighborFinset x \ p.support.toFinset=G.neighborFinset x∩C := by
    ext v
    constructor
    · intro hv
      obtain ⟨adj,off⟩ := mem_sdiff.mp hv
      exact mem_inter.mpr ⟨adj,h.closed _ xc _ ((G.mem_neighborFinset _ _).mp adj)
        (fun on => off (List.mem_toFinset.mpr on))⟩
    intro hv
    obtain ⟨adj,vc⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨adj,fun on => h.outside _ vc (List.mem_toFinset.mp on)⟩
  rw [contact_card_neighbors p h.path,←eq]
  exact card_inter_add_card_sdiff _ _
end Graph189OptimalExterior
end
-- Source module Graph189OptimalCoreOrder
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem internal_half {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (high : k ≤ G.degree x) (quota : (univ.filter (fun v => G.dist x v=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    G.degree x≤2*(G.neighborFinset x∩C).card := by
  have half := (high_exterior_half p h.path h.longest (h.outside _ xc) quota high minimum uniqueLow).2
  have parts := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
  rw [←contact_card_neighbors p h.path x] at parts
  change _+(contactPositions p x).card=G.degree x at parts
  have split := degree_split h xc
  omega
end Graph189OptimalExterior
end
-- Source module Graph189LeafRemainder
section
open SimpleGraph Finset Graph189ExteriorGap Graph189OptimalExterior
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem two_internal {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (four : 4 ≤ k) (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    2≤(G.neighborFinset x∩C).card := by
  by_cases high : k ≤ G.degree x
  · have half := internal_half h xc high (quota _) minimum uniqueLow
    omega
  obtain ⟨v,vc,vh⟩ := h.high
  have vx : v≠x := fun eq => high (eq ▸ vh)
  obtain ⟨y,ys,z,zc,zs,edge⟩ := crossing h.connected (singleton_subset_iff.mpr xc)
    (singleton_nonempty x) vc (by simpa using vx)
  have sy : y=x := mem_singleton.mp ys
  subst y
  have zh : k ≤ G.degree z := by
    by_contra! low
    exact zs (mem_singleton.mpr (uniqueLow _ _ low (by omega)))
  have sum := adjacent_ambient_degree_sum p h.path h.longest (h.outside _ xc) (h.outside _ zc) edge (quota _)
  have split := degree_split h xc
  have parts := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
  rw [←contact_card_neighbors p h.path x] at parts
  change _+(contactPositions p x).card=G.degree x at parts
  have min := minimum x
  omega
end Graph189ExteriorLeaf
end
-- Source module Graph189ExteriorClosure
section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
def fillInside (W : Finset V) : SimpleGraph V where
  Adj x y := x∈W ∧ y∈W ∧ x≠y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩
private theorem degree_in_filled {H : SimpleGraph V} [DecidableRel H.Adj] (W : Finset V)
    {v : V} (hv : v∈W) (all : fillInside W ≤ H) : W.card ≤ H.degree v + 1 := by
  classical
  have incl : W.erase v ⊆ H.neighborFinset v := by
    intro x hx
    obtain ⟨hneq, hxW⟩ := Finset.mem_erase.mp hx
    simp only [SimpleGraph.mem_neighborFinset]
    exact all ⟨hv,hxW,hneq.symm⟩
  have card := Finset.card_le_card incl
  rw [Finset.card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree] at card
  omega
theorem exterior_one_low {G : SimpleGraph V} [DecidableRel G.Adj] (low u v : V) (huv : u≠v)
    (minimum : ∀ z, 3 ≤ G.degree z)
    (high : ∀ z, z≠low → Fintype.card V+1 ≤ 2*G.degree z) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let W := Finset.univ.erase low
  let H := G⊔fillInside W
  have inc : G ≤ H := le_sup_left
  apply prescribed_of_supergraph inc
  · intro a b h hn
    rcases h with h | h
    · exact (hn h).elim
    · have ha := high a (Finset.mem_erase.mp h.1).1
      have hb := high b (Finset.mem_erase.mp h.2.1).1
      omega
  apply prescribed_of_supergraph (le_top : H≤⊤) _ (complete_prescribed u v huv)
  intro a b hab hnot
  have hne : a≠b := (top_adj _ _).mp hab
  have upper (z : V) (hz : z≠low) : Fintype.card V ≤ H.degree z+2 := by
    have hm : z∈W := by simp [W,hz]
    have hr := degree_in_filled W hm (show fillInside W ≤ H from le_sup_right)
    have wc : W.card = Fintype.card V-1 := by simp [W,Finset.card_erase_of_mem]
    omega
  have min (z : V) : 3 ≤ H.degree z := (minimum z).trans (degree_le_of_le inc)
  by_cases ha : a=low
  · have hb : b≠low := fun h => hne (ha.trans h.symm)
    have := upper b hb
    have := min a
    omega
  · have := upper a ha
    have := min b
    omega
end Graph189TerminalLeafClosure
end
-- Source module Graph189EndpointDegreeClosure
section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem endpoint_degree_gain (G : SimpleGraph V) [DecidableRel G.Adj] (u v a : V)
    (endpoint : a=u ∨ a=v) :
    G.degree a+1 ≤ (terminalLeaves G u v).degree (.inl a) := by
  classical
  obtain ⟨l,attached⟩ : ∃ l : Bool, (terminalLeaves G u v).Adj (.inl a) (.inr l) := by
    rcases endpoint with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let core := (G.neighborFinset a).image (Sum.inl : V → V⊕Bool)
  have absent : Sum.inr l∉core := by simp [core]
  have incl : insert (.inr l) core ⊆ (terminalLeaves G u v).neighborFinset (.inl a) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hc
    · exact ((terminalLeaves G u v).mem_neighborFinset _ _).mpr attached
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
      simp only [SimpleGraph.mem_neighborFinset] at hb ⊢
      exact hb
  have count := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem absent,show core.card=G.degree a from
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)] at count
  exact count
theorem prescribed_of_incident_edge {G : SimpleGraph V} [DecidableRel G.Adj] {u v a b : V}
    (distinct : a≠b) (missing : ¬G.Adj a b)
    (incident : (a=u ∨ a=v) ∨ (b=u ∨ b=v))
    (degree : Fintype.card V ≤ G.degree a+G.degree b)
    (path : ∃ p : (G⊔edge a b).Walk u v, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨p,hp⟩ := path
  have aug := leaf_traceable_of_prescribed hp
  rw [terminalLeaves_sup_edge] at aug
  apply prescribed_of_leaf_traceable
  apply Graph189.traceable_of_sup_edge (G := terminalLeaves G u v) (x := .inl a) (y := .inl b)
  · exact fun h => distinct (Sum.inl.inj h)
  · exact missing
  · have ha := core_degree_le G u v a
    have hb := core_degree_le G u v b
    simp only [Fintype.card_sum,Fintype.card_bool]
    rcases incident with atA | atB
    · have := endpoint_degree_gain G u v a atA
      omega
    · have := endpoint_degree_gain G u v b atB
      omega
  · exact aug
theorem add_edge_degree_gain (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (distinct : a≠b)
    (missing : ¬G.Adj a b) : G.degree a+1 ≤ (G⊔edge a b).degree a := by
  classical
  have inc : insert b (G.neighborFinset a) ⊆ (G⊔edge a b).neighborFinset a := by
    intro z hz
    simp only [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | inside
    · exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,distinct⟩)
    · exact Or.inl ((G.mem_neighborFinset _ _).mp inside)
  have card := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem (fun h => missing ((G.mem_neighborFinset _ _).mp h))] at card
  exact card
end Graph189TerminalLeafClosure
end
-- Source module Graph189NearHCBlock
section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prescribed_avoiding_low_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (z u v : V) (distinct : u≠v) (low_degree : 2 ≤ G.degree z)
    (high : ∀ a, a≠z → Fintype.card V+1 ≤ 2*G.degree a)
    (avoids : ¬(G.Adj z u ∧ G.Adj z v)) : ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let W := Finset.univ.erase z
  let H := G⊔fillInside W
  have inc : G ≤ H := le_sup_left
  apply prescribed_of_supergraph inc
  · intro a b adj missing
    rcases adj with h | h
    · exact (missing h).elim
    · have := high a (Finset.mem_erase.mp h.1).1
      have := high b (Finset.mem_erase.mp h.2.1).1
      omega
  have same (a : V) (h : H.Adj z a) : G.Adj z a := by
    rcases h with h | h
    · exact h
    · exact (Finset.notMem_erase _ _ h.1).elim
  by_cases all : ∀ t, t≠z → H.Adj z t
  · have eq : H=⊤ := by
      apply le_antisymm le_top
      intro a b hab
      have ab := (top_adj _ _).mp hab
      by_cases az : a=z
      · subst a
        exact all b ab.symm
      by_cases bz : b=z
      · subst b
        exact (all a az).symm
      · exact Or.inr ⟨by simp [W,az],by simp [W,bz],ab⟩
    rw [eq]
    exact complete_prescribed u v distinct
  push Not at all
  obtain ⟨q,qz,qmiss⟩ := all
  obtain ⟨t,tz,missing,incident⟩ : ∃ t, t≠z ∧ ¬H.Adj z t ∧
      ((z=u ∨ z=v) ∨ (t=u ∨ t=v)) := by
    by_cases zu : z=u
    · exact ⟨q,qz,qmiss,Or.inl (Or.inl zu)⟩
    by_cases zv : z=v
    · exact ⟨q,qz,qmiss,Or.inl (Or.inr zv)⟩
    by_cases hn : H.Adj z u
    · exact ⟨v,Ne.symm zv,fun hv => avoids ⟨same u hn,same v hv⟩,Or.inr (Or.inr rfl)⟩
    · exact ⟨u,Ne.symm zu,hn,Or.inr (Or.inl rfl)⟩
  have tW : t∈W := by simp [W,tz]
  have subset : W.erase t ⊆ H.neighborFinset t := by
    intro a ha
    obtain ⟨diff,inside⟩ := Finset.mem_erase.mp ha
    exact (H.mem_neighborFinset _ _).mpr (Or.inr ⟨tW,inside,diff.symm⟩)
  have d := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem tW,SimpleGraph.card_neighborFinset_eq_degree] at d
  have wc : W.card=Fintype.card V-1 := by simp [W,Finset.card_erase_of_mem]
  have dz := low_degree.trans (degree_le_of_le (v:=z) inc)
  let J := H⊔edge z t
  have hj : H ≤ J := le_sup_left
  have gain := add_edge_degree_gain H tz.symm missing
  have z3 : 3 ≤ J.degree z := by change 3≤(H⊔edge z t).degree z; omega
  have large := J.degree_lt_card_verts z
  have hjhigh (a : V) (az : a≠z) : Fintype.card V+1≤2*J.degree a := by
    have := high a az
    have := degree_le_of_le (v:=a) (inc.trans hj)
    omega
  apply prescribed_of_incident_edge tz.symm missing incident (by omega)
  apply exterior_one_low z u v distinct _ hjhigh
  intro a
  by_cases az : a=z
  · subst a
    exact z3
  · have := hjhigh a az
    omega
end Graph189TerminalLeafClosure
end
-- Source module Graph189ExceptionalNeighbors
section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prescribed_between_low_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (z u v : V) (distinct : u≠v) (two : G.degree z=2)
    (high : ∀ a, a≠z → Fintype.card V+1 ≤ 2*G.degree a)
    (zu : G.Adj z u) (zv : G.Adj z v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support.length+1=Fintype.card V ∧
      ∀ a, a∈q.support ↔ a≠z := by
  classical
  obtain ⟨p,hp⟩ := prescribed_avoiding_low_neighbors z z v zv.ne (by omega) high
    (fun h => h.1.ne rfl)
  have nn := Walk.not_nil_of_ne (p:=p) zv.ne
  have pair : ({u,v} : Finset V)=G.neighborFinset z := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr zu
      · exact (G.mem_neighborFinset _ _).mpr zv
    · simp [G.card_neighborFinset_eq_degree,two,distinct]
  have firstAdj := (G.mem_neighborFinset _ _).mpr (p.adj_snd nn)
  rw [←pair] at firstAdj
  have full := hp.length_support
  have parts := Walk.cons_support_tail nn
  have len : p.tail.support.length+1=Fintype.card V := by
    rw [←parts] at full
    exact full
  have ends : p.snd=u := by
    rcases Finset.mem_insert.mp firstAdj with hu | hv
    · exact hu
    · have hv' := Finset.mem_singleton.mp hv
      have nilLen := (hp.isPath.tail.nil_iff_eq.mpr hv').length_eq_zero
      have sz := p.tail.length_support
      have large := G.degree_lt_card_verts z
      omega
  refine ⟨p.tail.copy ends rfl,(Walk.isPath_copy _ _ _).mpr hp.isPath.tail,?_,?_⟩
  · simpa only [Walk.support_copy] using len
  · intro a
    rw [Walk.support_copy]
    have nd := hp.isPath.support_nodup
    rw [←parts] at nd
    constructor
    · intro mem eq
      exact (List.nodup_cons.mp nd).1 (eq ▸ mem)
    · intro diff
      have coverage := hp.mem_support a
      rw [←parts] at coverage
      exact (List.mem_cons.mp coverage).resolve_left diff
end Graph189TerminalLeafClosure
end
-- Source module Graph189AlmostSpanningGaps
section
open SimpleGraph Finset
open scoped BigOperators
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem longest_variable_route_order (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    {j left right : ℕ} (sizes : ℕ → ℕ) (mark : Fin (j+1) ↪o Fin p.support.length)
    (port : Fin (j+1) → V) (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) (sizes i.val))
    (before : ∃ a, ExteriorRoute p a (port 0) left)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b right) :
    left + j + (∑ i∈Finset.range j, sizes i) + 1 + right ≤ p.support.length := by
  obtain ⟨a,q,hq,hdis,hlen⟩ := before
  have hfirst := prefix_of_detour p hp longest (mark 0) q hq hdis (contacts 0).symm
  obtain ⟨b,r,hr,hother,hend⟩ := after
  have hlast := suffix_of_detour p hp longest (mark (Fin.last j)) r hr hother (contacts _)
  have spread (i : Fin j) : (mark i.castSucc).val+1+sizes i.val ≤ (mark i.succ).val := by
    obtain ⟨t,ht,hd,hm⟩ := inner i
    have bound := interval_of_detour p hp longest _ _ (mark.strictMono i.castSucc_lt_succ)
      t ht hd (contacts _) (contacts _).symm
    omega
  have positions : ∀ i : Fin (j+1), left+i.val+(∑ h∈Finset.range i.val, sizes h) ≤ (mark i).val := by
    intro i
    induction i using Fin.induction with
    | zero => simpa using hlen.trans hfirst
    | succ i ih =>
      have step := spread i
      simp only [Fin.val_succ,Fin.val_castSucc,Finset.sum_range_succ] at ih ⊢
      omega
  have h := positions (Fin.last j)
  simp only [Fin.val_last] at h
  omega
theorem near_core_order [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ v∈W, v∉p.support)
    {j m : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length) (port : Fin (j+1) → V)
    (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (exception : ℕ) (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ)
      (if i.val=exception then m-1 else m))
    (before : ∃ a, ExteriorRoute p a (port 0) m)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b m) :
    W.card+(j+1)+(j+2)*m ≤ Fintype.card V+1 := by
  let cost := fun i : ℕ => if i=exception then m-1 else m
  have plen := longest_variable_route_order p hp longest cost mark port contacts inner before after
  have total := card_outside_add_path p hp W outside
  have parts : (∑ _i∈Finset.range j, m) ≤
      ∑ i∈Finset.range j, (cost i + (if i=exception then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases eq : i=exception
    · simp [cost,eq]
      omega
    · simp [cost,eq]
  rw [Finset.sum_add_distrib] at parts
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_range] at parts
  split at parts <;> simp only [Nat.succ_mul] <;> omega
end Graph189ExteriorGap
end
-- Source module Graph189OneExceptionalPair
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] [DecidableEq V] in
private theorem bad_indices_eq {j : ℕ} (f : Fin (j+1) ↪ V) (u v : V) {i l : Fin j}
    (hi : f i.castSucc=u ∧ f i.succ=v ∨ f i.castSucc=v ∧ f i.succ=u)
    (hl : f l.castSucc=u ∧ f l.succ=v ∨ f l.castSucc=v ∧ f l.succ=u) : i=l := by
  have parallel (h : f i.castSucc=f l.castSucc) : i=l :=
    Fin.ext (congrArg (fun k : Fin (j+1) => k.val) (f.injective h))
  have cross (h₁ : f i.castSucc=f l.succ) (h₂ : f i.succ=f l.castSucc) : False := by
    have e₁ := congrArg Fin.val (f.injective h₁)
    have e₂ := congrArg Fin.val (f.injective h₂)
    simp only [Fin.val_succ,Fin.val_castSucc] at e₁ e₂
    omega
  rcases hi with h | h <;> rcases hl with k | k
  · exact parallel (h.1.trans k.1.symm)
  · exact (cross (h.1.trans k.2.symm) (h.2.trans k.1.symm)).elim
  · exact (cross (h.1.trans k.2.symm) (h.2.trans k.1.symm)).elim
  · exact parallel (h.1.trans k.1.symm)
theorem exterior_order_one_exceptional_pair (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ v∈W, v∉p.support)
    {j m : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length) (port : Fin (j+1) ↪ V)
    (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i)) (u v : V)
    (fallback : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) (m-1))
    (regular : ∀ i : Fin j, ¬(port i.castSucc=u ∧ port i.succ=v ∨ port i.castSucc=v ∧ port i.succ=u) →
      ExteriorRoute p (port i.castSucc) (port i.succ) m)
    (before : ∃ a, ExteriorRoute p a (port 0) m)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b m) :
    W.card+(j+1)+(j+2)*m ≤ Fintype.card V+1 := by
  classical
  let bad := fun i : Fin j => port i.castSucc=u ∧ port i.succ=v ∨ port i.castSucc=v ∧ port i.succ=u
  have one : ∃ t : ℕ, ∀ i : Fin j, bad i → i.val=t := by
    by_cases ex : ∃ i, bad i
    · obtain ⟨i,hi⟩ := ex
      exact ⟨i.val,fun l hl => congrArg Fin.val (bad_indices_eq port u v hl hi)⟩
    · exact ⟨j,fun i hi => (ex ⟨i,hi⟩).elim⟩
  obtain ⟨t,unique⟩ := one
  apply near_core_order p hp longest W outside mark port contacts t _ before after
  intro i
  by_cases eq : i.val=t
  · simpa [eq] using fallback i
  · simpa [eq] using regular i (fun h => eq (unique i h))
end Graph189ExteriorGap
end
-- Source module Graph189DenseComponentRoutes
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap Graph189TerminalLeafClosure
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure ComponentRoutes {a b : V} (p : G.Walk a b) (C : Finset V) where
  first : V
  second : V
  tails : ∀x∈C,∃y,ExteriorRoute p y x C.card
  short : ∀x y : C,x≠y → ExteriorRoute p x.val y.val (C.card-1)
  full : ∀x y : C,x≠y → ¬(x.val=first ∧ y.val=second ∨ x.val=second ∧ y.val=first) →
    ExteriorRoute p x.val y.val C.card
omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem weaken {a b i j : V} {p : G.Walk a b} {m : ℕ} (route : ExteriorRoute p i j m) :
    ExteriorRoute p i j (m-1) := by
  obtain ⟨q,hq,off,len⟩ := route
  exact ⟨q,hq,off,by omega⟩
theorem dense_component_routes {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (lo : 7 ≤ k) (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (dense : ∀v∈C,k ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card) :
    Nonempty (ComponentRoutes p C) := by
  classical
  let J := G.induce (C:Set V)
  have calcDegree (v : C) : J.degree v=(G.neighborFinset v.val∩C).card := by
    rw [show J.degree v=_ from Graph189ExteriorDegreeCycle.degree_induce_filter (C:Set V) v]
    congr 1
  obtain ⟨x,xc,xhigh⟩ := h.high
  have half := xhigh.trans (internal_half h xc xhigh (quota _) minimum uniqueLow)
  have lim := J.degree_lt_card_verts (⟨x,xc⟩ : C)
  change J.degree ⟨x,xc⟩ < Fintype.card C at lim
  rw [Fintype.card_coe,calcDegree] at lim
  change (G.neighborFinset x∩C).card < C.card at lim
  have many : 4 ≤ C.card := by omega
  obtain ⟨z,others⟩ : ∃z : C,∀v : C,v≠z → Fintype.card C+1≤2*J.degree v := by
    by_cases low : ∃z∈C,G.degree z < k
    · obtain ⟨z,zc,zlow⟩ := low
      refine ⟨⟨z,zc⟩,fun v ne => ?_⟩
      rw [Fintype.card_coe,calcDegree]
      apply dense _ v.property
      by_contra! miss
      exact ne (Subtype.ext (uniqueLow _ _ miss zlow))
    refine ⟨⟨x,xc⟩,fun v _ => ?_⟩
    rw [Fintype.card_coe,calcDegree]
    exact dense _ v.property (Nat.le_of_not_lt (fun m => low ⟨_,v.property,m⟩))
  have dz : 2 ≤ J.degree z := by
    rw [calcDegree]; exact two_internal h z.property (by omega) quota minimum uniqueLow
  have tail (v : C) : ∃w,ExteriorRoute p w v.val C.card := by
    by_cases eq : v=z
    · subst v
      obtain ⟨u,hu⟩ := card_pos.mp (show 0<(J.neighborFinset z).card by change 0 < J.degree z; omega)
      have e := (J.mem_neighborFinset _ _).mp hu
      obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z u z e.ne.symm dz others (fun t => J.irrefl t.2)
      exact ⟨u.val,route_of_induced_hamilton p C h.outside hq⟩
    obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z z v (Ne.symm eq) dz others (fun t => J.irrefl t.1)
    exact ⟨z.val,route_of_induced_hamilton p C h.outside hq⟩
  by_cases three : 3 ≤ J.degree z
  · have all (u v : C) (ne : u≠v) : ExteriorRoute p u.val v.val C.card := by
      obtain ⟨q,hq⟩ := exterior_one_low (G:=J) z u v ne (by
        intro i
        by_cases eq : i=z
        · exact eq ▸ three
        have o := others i eq
        rw [Fintype.card_coe] at o
        omega) others
      exact route_of_induced_hamilton p C h.outside hq
    exact ⟨⟨z.val,z.val,fun u uc => tail ⟨u,uc⟩,fun u v ne => weaken (all u v ne),fun u v ne _ => all u v ne⟩⟩
  have two : J.degree z=2 := by omega
  obtain ⟨s,t,st,pair⟩ := card_eq_two.mp (show (J.neighborFinset z).card=2 from two)
  have special (u v : C) (ne : u≠v) (zu : J.Adj z u) (zv : J.Adj z v) :
      u.val=s.val ∧ v.val=t.val ∨ u.val=t.val ∧ v.val=s.val := by
    have us := (J.mem_neighborFinset _ _).mpr zu
    have vs := (J.mem_neighborFinset _ _).mpr zv
    rw [pair] at us vs
    simp only [mem_insert,mem_singleton] at us vs
    rcases us with rfl|rfl <;> rcases vs with rfl|rfl <;> simp_all
  refine ⟨⟨s.val,t.val,fun v vc => tail ⟨v,vc⟩,?_,?_⟩⟩
  · intro u v ne
    by_cases both : J.Adj z u ∧ J.Adj z v
    · obtain ⟨q,hq,len,_⟩ := prescribed_between_low_neighbors z u v ne two others both.1 both.2
      let emb := (Embedding.induce (G:=G) (C:Set V)).toHom
      refine ⟨q.map emb,hq.map Subtype.val_injective,?_,?_⟩
      · rw [List.disjoint_left]
        intro w hit
        change w∈(q.map emb).support at hit
        rw [Walk.support_map] at hit
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
        exact h.outside _ v.property
      change q.support.length+1=Fintype.card C at len
      rw [Fintype.card_coe] at len
      change C.card-1≤(q.map emb).support.length
      rw [Walk.support_map,List.length_map]
      omega
    obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z u v ne dz others both
    exact weaken (route_of_induced_hamilton p C h.outside hq)
  intro u v ne good
  obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z u v ne dz others (fun both => good (special u v ne both.1 both.2))
  exact route_of_induced_hamilton p C h.outside hq
end Graph189ExteriorLeaf
end
-- Source module Graph189DenseMatching
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem near_match_with_omissions {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (r : ComponentRoutes p C) (W : Finset V) (outside : ∀v∈W,v∉p.support) (M : Finset (Fin p.support.length)) (nonempty : M.Nonempty)
    (f : M ↪ C) (edges : ∀i : M,G.Adj p.support[i.val.val] (f i).val) :
    W.card+(M.card+1)*C.card+M.card ≤ Fintype.card V+1 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : ℕ,M.card=j+1 := ⟨M.card-1,by have := card_pos.mpr nonempty; omega⟩
  let iso := M.orderIsoOfFin hj
  let mark := M.orderEmbOfFin hj
  let port := iso.toEquiv.toEmbedding.trans f
  let lift : C ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let assigned := port.trans lift
  have adj (i : Fin (j+1)) : G.Adj p.support[(mark i).val] (assigned i) := edges (iso i)
  have ne (i : Fin j) : port i.castSucc≠port i.succ := port.injective.ne (ne_of_lt i.castSucc_lt_succ)
  obtain ⟨w,q,hq,off,len⟩ := r.tails (port (Fin.last j)).val (port (Fin.last j)).property
  have after : ExteriorRoute p (port (Fin.last j)).val w C.card :=
    ⟨q.reverse,hq.reverse,by simpa using off,by simpa using len⟩
  have bound := exterior_order_one_exceptional_pair p h.path h.longest W outside mark assigned adj
    r.first r.second (fun i => r.short _ _ (ne i)) (fun i good => r.full _ _ (ne i) good)
    (r.tails (port 0).val (port 0).property) ⟨w,after⟩
  rw [hj]
  simp only [Nat.add_mul,Nat.one_mul] at bound ⊢
  omega
omit [Nontrivial V] in
theorem near_match_order {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (r : ComponentRoutes p C) (M : Finset (Fin p.support.length)) (nonempty : M.Nonempty)
    (f : M ↪ C) (edges : ∀i : M,G.Adj p.support[i.val.val] (f i).val) :
    (M.card+2)*C.card+M.card ≤ Fintype.card V+1 := by
  have bound := near_match_with_omissions h r C h.outside M nonempty f edges
  simp only [Nat.add_mul,Nat.one_mul] at bound ⊢
  omega
omit [Nontrivial V] in
theorem dense_component_size {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (r : ComponentRoutes p C) (many : 3 ≤ C.card) (upper : Fintype.card V≤5*k-5) (lo : 7 ≤ k)
    (conn : ∀cut : Finset V,cut.card<3 → (G.induce {z : V|z∉cut}).Connected) :
    C.card+2 ≤ k := by
  classical
  obtain ⟨x,xc,_⟩ := h.high
  obtain ⟨w,q,hq,_,len⟩ := r.tails x xc
  have longest := h.longest q hq
  rw [Walk.length_support] at len
  have smallP : 3 ≤ p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup h.path.support_nodup,Walk.length_support]
    omega
  obtain ⟨A,inP,wide,f,edge⟩ := matching_at_component_boundary p.support.toFinset C
    (disjoint_left.mpr (fun v vp vc => h.outside v vc (List.mem_toFinset.mp vp)))
    (fun v vc u out e => List.mem_toFinset.mpr (by by_contra miss; exact out (h.closed v vc u e miss)))
    smallP many conn
  obtain ⟨M,eq,eval⟩ := vertex_positions_equiv p A (fun v hv => List.mem_toFinset.mp (inP hv))
  have size : M.card=A.card := by simpa using Fintype.card_congr eq
  have bound := near_match_order h r M (card_pos.mp (by omega)) (eq.toEmbedding.trans f) (by
    intro i
    rw [eval]
    exact edge (eq i))
  have product := Nat.mul_le_mul_right C.card (show 5 ≤ M.card+2 by omega)
  omega
end Graph189ExteriorLeaf
end
-- Source module Graph189ExteriorAttachment
section
open Finset SimpleGraph
namespace Graph189ExteriorAttachment
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem marks_of_many_neighbors (p : G.Walk x y) (W : Finset V) (j : ℕ)
    (size : j ≤ W.card)
    (rows : ∀ w ∈ W, j ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card) :
    ∃ marks : Finset (Fin p.support.length), marks.card = j ∧
      ∃ attach : marks ↪ W, ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val := by
  classical
  obtain ⟨U,uw,us⟩ := exists_subset_card_eq size
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  obtain ⟨f,edges⟩ := Graph189ExteriorGap.hall_on_dense_vertices N j U us (fun w hw => rows w (uw hw))
  let M := (univ : Finset U).image f
  let f' (u : U) : M := ⟨f u,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective f' := by
    constructor
    · intro a b eq; exact f.injective (congrArg Subtype.val eq)
    · intro m
      obtain ⟨u,_,eq⟩ := mem_image.mp m.property
      exact ⟨u,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective f' bij
  let inc : U ↪ W := ⟨fun u => ⟨u.val,uw u.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun w : W => w.val) eq)⟩
  have card : M.card = U.card := by simpa using Fintype.card_congr equiv.symm
  refine ⟨M,card.trans us,equiv.symm.toEmbedding.trans inc,?_⟩
  intro m
  have eq : f (equiv.symm m) = m.val := congrArg Subtype.val (equiv.apply_symm_apply m)
  have edge := (mem_filter.mp (edges (equiv.symm m))).2
  rw [eq] at edge
  exact edge
end Graph189ExteriorAttachment
end
-- Source module Graph189DenseExteriorOrder
section
open Finset SimpleGraph
namespace Graph189DenseExteriorOrder
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V}
theorem neighbors_on_path (p : G.Walk x y) (W : Finset V)
    (boundary : ∀ w ∈ W, ∀ v, G.Adj w v → v ∉ W → v ∈ p.support)
    {w : V} (hw : w ∈ W) :
    G.degree w+1 ≤ W.card+((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card := by
  classical
  let R := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let P := R.image (fun i => p.support[i.val])
  have sub : insert w (G.neighborFinset w) ⊆ W ∪ P := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact mem_union_left _ hw
    have edge := (G.mem_neighborFinset _ _).mp h
    by_cases vw : v ∈ W
    · exact mem_union_left _ vw
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (boundary w hw v edge vw)
    exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,
      mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using edge.symm⟩,eq⟩)
  have h := (card_le_card sub).trans (card_union_le W P)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at h
  exact h.trans (Nat.add_le_add_left card_image_le _)
end Graph189DenseExteriorOrder
end
-- Source module Graph189ExtraPort
section
open Finset SimpleGraph
namespace Graph189ExteriorAttachment
theorem extra_port {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (p : G.Walk x y) (W : Finset V) (j : ℕ) (many : j < W.card)
    (rows : ∀ w ∈ W, j ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card)
    (cover : j < (W.biUnion (fun w => (univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w))).card) :
    ∃ marks : Finset (Fin p.support.length), marks.card = j+1 ∧
      ∃ attach : marks ↪ W, ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val := by
  classical
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let F (w : W) := N w.val
  have size : Fintype.card W = W.card := Fintype.card_coe W
  have whole : (univ.biUnion F).card = (W.biUnion N).card := by
    congr 1
    ext i
    constructor
    · intro hi
      obtain ⟨w,_,hw⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨w.val,w.property,hw⟩
    · intro hi
      obtain ⟨w,hw,edge⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨⟨w,hw⟩,mem_univ _,edge⟩
  have hall (T : Finset W) : T.card ≤ (T.biUnion F).card + (Fintype.card W-(j+1)) := by
    by_cases all : T=univ
    · rw [all,card_univ,whole,size]
      change j < (W.biUnion N).card at cover
      omega
    rcases T.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
    · simp
    have proper : T.card < W.card := by
      by_contra! h
      exact all (Finset.eq_of_subset_of_card_le (subset_univ _) (by simpa using h))
    have incl : F w ⊆ T.biUnion F := fun i hi => mem_biUnion.mpr ⟨w,hw,hi⟩
    have lower := (rows w.val w.property).trans (card_le_card incl)
    omega
  obtain ⟨U,large,f,edge⟩ := Graph189ExteriorGap.hall_at_least F (j+1) (by omega) hall
  obtain ⟨B,sub,cardB⟩ := exists_subset_card_eq large
  let inc : B ↪ U := ⟨fun b => ⟨b.val,sub b.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun w : U => w.val) e)⟩
  let pos := inc.trans f
  let M := (univ : Finset B).image pos
  let chosen (b : B) : M := ⟨pos b,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective chosen := by
    constructor
    · intro u v eq
      exact pos.injective (congrArg Subtype.val eq)
    · intro i
      obtain ⟨b,_,eq⟩ := mem_image.mp i.property
      exact ⟨b,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective chosen bij
  let vertex : B ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  have card : M.card = B.card := by simpa using Fintype.card_congr equiv.symm
  refine ⟨M,card.trans cardB,equiv.symm.toEmbedding.trans vertex,?_⟩
  intro i
  have value : pos (equiv.symm i) = i.val := congrArg Subtype.val (equiv.apply_symm_apply i)
  have adj := (mem_filter.mp (edge (inc (equiv.symm i)))).2
  change G.Adj p.support[(pos (equiv.symm i)).val] (equiv.symm i).val.val at adj
  exact (congrArg (fun index : Fin p.support.length =>
    G.Adj (p.support.get index) (equiv.symm i).val.val) value).mp adj
end Graph189ExteriorAttachment
end
-- Source module Graph189DenseExteriorCensus
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem dense_exterior_census {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ}
    (h : Chosen p C k) (r : ComponentRoutes p C) (small : C.card+2 ≤ k)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) :
    let H := C.filter (fun v => k ≤ G.degree v)
    let s := k+1-C.card
    let E := p.support.toFinsetᶜ
    s < H.card ∧ E.card ≤ C.card+3 ∧ (∀v∈E, v∉C → G.degree v < k) ∧
    5*k-8 ≤ Fintype.card V ∧ Fintype.card V+1<(s+3)*C.card+s+1 := by
  classical
  let H := C.filter (fun v => k ≤ G.degree v)
  let m := C.card
  let s := k+1-m
  let E := p.support.toFinsetᶜ
  change s < H.card ∧ E.card ≤ m+3 ∧ _ ∧ _ ∧ _
  have LH : (C \ H).card≤1 := card_le_one_iff.mpr (by
    intro u v hu hv
    have low {w : V} (hw : w∈C \ H) : G.degree w < k :=
      Nat.lt_of_not_ge (fun high => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,high⟩))
    exact uniqueLow _ _ (low hu) (low hv))
  have Hsub : H⊆C := filter_subset _ _
  have parts := card_sdiff_add_card_eq_card Hsub
  change (C \ H).card+H.card=m at parts
  obtain ⟨x,xc,xh⟩ := h.high
  have half := xh.trans (internal_half h xc xh (quota _) minimum uniqueLow)
  have lowQ : (G.neighborFinset x∩C).card < m := by
    have sub : G.neighborFinset x∩C ⊆ C.erase x := fun v hv => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).ne.symm,(mem_inter.mp hv).2⟩
    have := card_le_card sub
    have := card_erase_add_one xc
    dsimp [m]; omega
  change m+2 ≤ k at small
  have sum : m+s=k+1 := by dsimp [s]; omega
  have many : s ≤ H.card := by omega
  have three : 3 ≤ s := by omega
  have pos : 5 ≤ m := by omega
  let links (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  have rows (v : V) (vh : v∈H) : s≤(links v).card := by
    have hv := mem_filter.mp vh
    have bound := Graph189DenseExteriorOrder.neighbors_on_path p C
      (fun x xc y e out => by by_contra miss; exact out (h.closed x xc y e miss)) hv.1
    change G.degree v+1 ≤ m+(links v).card at bound
    omega
  obtain ⟨M,count,f,edges⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p H s many rows
  let inc : H ↪ C := ⟨fun v => ⟨v.val,Hsub v.property⟩,fun u v eq => Subtype.ext (congrArg (fun q:C => q.val) eq)⟩
  have off (v : V) (ve : v∈E) : v∉p.support := fun on => (mem_compl.mp ve) (List.mem_toFinset.mpr on)
  have need := near_match_with_omissions h r E off M (card_pos.mp (by omega)) (f.trans inc) edges
  rw [count] at need
  change E.card+(s+1)*m+s ≤ Fintype.card V+1 at need
  have inE : C⊆E := fun v vc => mem_compl.mpr (fun on => h.outside _ vc (List.mem_toFinset.mp on))
  have CE : m ≤ E.card := card_le_card inE
  have arith : 5*k≤(s+2)*m+s+7 := by
    have prod' := Int.mul_nonneg (show 0≤(s:ℤ)-3 by omega) (show 0≤(m:ℤ)-4 by omega)
    zify at sum ⊢
    nlinarith only [sum,prod']
  have pack : E.card ≤ m+3 ∧ 5*k-8 ≤ Fintype.card V ∧ Fintype.card V+1<(s+3)*m+s+1 := by
    simp only [Nat.add_mul,Nat.one_mul] at need arith ⊢
    omega
  have spare := card_sdiff_add_card_eq_card inE
  have tiny : (E \ C).card≤3 := by change (E \ C).card+m=E.card at spare; omega
  have noExtra (v : V) (ve : v∈E) (vc : v∉C) : G.degree v < k := by
    by_contra! high
    have halfV := (high_exterior_half p h.path h.longest (off _ ve) (quota _) high minimum uniqueLow).2
    have sub : G.neighborFinset v \ p.support.toFinset ⊆ E \ C := by
      intro w hw
      have m := mem_sdiff.mp hw
      have adj := (G.mem_neighborFinset _ _).mp m.1
      exact mem_sdiff.mpr ⟨mem_compl.mpr m.2,fun wc => vc (h.closed w wc v adj.symm (off _ ve))⟩
    have := card_le_card sub
    omega
  refine ⟨?_,pack.1,noExtra,pack.2⟩
  by_contra! fail
  have all : E=C := by
    apply Subset.antisymm _ inE
    intro w we
    by_contra wc
    obtain ⟨v,vs⟩ := card_pos.mp (show 0<(C \ H).card by omega)
    have low : G.degree v < k := Nat.lt_of_not_ge (fun vh => (mem_sdiff.mp vs).2
      (mem_filter.mpr ⟨(mem_sdiff.mp vs).1,vh⟩))
    exact wc ((uniqueLow w v (noExtra w we wc) low).symm ▸ (mem_sdiff.mp vs).1)
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup h.path.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  rw [all] at total
  change p.support.length+m=Fintype.card V at total
  omega
end Graph189ExteriorLeaf
end
-- Source module Graph189DenseCommonContacts
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem common_contacts {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ}
    (h : Chosen p C k) (r : ComponentRoutes p C) {s : ℕ} (pos : 0 < s)
    (H : Finset V) (sub : H⊆C) (many : s < H.card)
    (rows : ∀v∈H,s≤((univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)).card)
    (upper : Fintype.card V+1<(s+3)*C.card+s+1) :
    ∃A : Finset (Fin p.support.length), A.card=s ∧
      (∀v∈H,∀i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈A) ∧
      (∀v∈C,∀i : Fin p.support.length, G.Adj p.support[i.val] v → i∈A) := by
  classical
  let N (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  let A := H.biUnion N
  let inc : H ↪ C := ⟨fun v => ⟨v.val,sub v.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun v:C => v.val) eq)⟩
  have exclude (M : Finset (Fin p.support.length)) (size : M.card=s+1) (f : M ↪ C)
      (edge : ∀i : M,G.Adj p.support[i.val.val] (f i).val) : False := by
    have bound := near_match_order h r M (card_pos.mp (by omega)) f edge
    rw [size,show s+1+2=s+3 by omega] at bound
    omega
  have small : A.card ≤ s := by
    by_contra! wide
    obtain ⟨M,size,f,edge⟩ := Graph189ExteriorAttachment.extra_port p H s many rows wide
    exact exclude M size (f.trans inc) edge
  have incl (v : V) (vh : v∈H) : N v⊆A := fun i hi => mem_biUnion.mpr ⟨v,vh,hi⟩
  have same (v : V) (vh : v∈H) : N v=A :=
    eq_of_subset_of_card_le (incl v vh) (small.trans (rows v vh))
  obtain ⟨w,wh⟩ := card_pos.mp (show 0 < H.card by omega)
  have card : A.card=s := le_antisymm small ((rows w wh).trans (card_le_card (incl w wh)))
  have all (v : V) (vh : v∈H) (i : Fin p.support.length) : G.Adj p.support[i.val] v ↔ i∈A := by
    rw [←same v vh]; simp [N]
  refine ⟨A,card,all,?_⟩
  intro v vc i e
  by_contra out
  have vh : v∉H := fun hv => out ((all v hv i).mp e)
  obtain ⟨M,size,f,edge⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p H s many.le rows
  have ma : M⊆A := fun j hj => (all (f ⟨j,hj⟩).val (f ⟨j,hj⟩).property j).mp (edge ⟨j,hj⟩)
  have off : i∉M := fun mem => out (ma mem)
  let B := insert i M
  have rest (j : B) (ne : j.val≠i) : j.val∈M := (mem_insert.mp j.property).resolve_left ne
  let assign (j : B) : C := if eq : j.val=i then ⟨v,vc⟩ else inc (f ⟨j.val,rest j eq⟩)
  have inject : Function.Injective assign := by
    intro j l eq
    by_cases ji : j.val=i <;> by_cases li : l.val=i
    · exact Subtype.ext (ji.trans li.symm)
    · have vals := congrArg (fun t:C => t.val) eq
      simp only [assign,dif_pos ji,dif_neg li] at vals
      exact False.elim (vh (vals.symm ▸ (f ⟨l.val,rest l li⟩).property))
    · have vals := congrArg (fun t:C => t.val) eq
      simp only [assign,dif_neg ji,dif_pos li] at vals
      exact False.elim (vh (vals ▸ (f ⟨j.val,rest j ji⟩).property))
    · simp only [assign,dif_neg ji,dif_neg li] at eq
      exact Subtype.ext (congrArg (fun t:M => t.val) (f.injective (inc.injective eq)))
  apply exclude B (by simp [B,off,size]) ⟨assign,inject⟩
  intro j
  by_cases eq : j.val=i
  · change G.Adj p.support[j.val.val] (assign j).val
    simpa [assign,eq] using e
  change G.Adj p.support[j.val.val] (assign j).val
  simp only [assign,dif_neg eq]
  exact edge ⟨j.val,rest j eq⟩
end Graph189ExteriorLeaf
end
-- Source module Graph189DenseClique
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Saturated {a b : V} (p : G.Walk a b) (C : Finset V) (k : ℕ) : Prop where
  small : C.card+2 ≤ k
  spare : p.support.toFinsetᶜ.card ≤ C.card+1
  clique : G.IsClique (C:Set V)
  marks : ∃A : Finset (Fin p.support.length), A.card=k+1-C.card ∧
    (∀v∈C,k ≤ G.degree v → ∀i : Fin p.support.length,G.Adj p.support[i.val] v ↔ i∈A) ∧
    ∀v∈C,∀i : Fin p.support.length,G.Adj p.support[i.val] v → i∈A
theorem dense_clique_of_size {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (dense : ∀v∈C,k ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5) (small : C.card+2 ≤ k)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) : Saturated p C k := by
  classical
  obtain ⟨r⟩ := dense_component_routes h lo quota minimum uniqueLow dense
  obtain ⟨many,_,low,_,upperM⟩ := dense_exterior_census h r small lo upper quota minimum uniqueLow gap
  let H := C.filter (fun v => k ≤ G.degree v)
  let E := p.support.toFinsetᶜ
  let s := k+1-C.card
  have subE : C⊆E := fun v vc => mem_compl.mpr (fun on => h.outside _ vc (List.mem_toFinset.mp on))
  have spare : (E \ C).card≤1 := card_le_one_iff.mpr (by
    intro u v hu hv
    exact uniqueLow _ _ (low u (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2) (low v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2))
  have total := card_sdiff_add_card_eq_card subE
  have rows (v : V) (vh : v∈H) : s≤((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] v)).card := by
    have bound := Graph189DenseExteriorOrder.neighbors_on_path p C
      (fun u uc y e out => by by_contra miss; exact out (h.closed u uc y e miss)) (mem_filter.mp vh).1
    have high := (mem_filter.mp vh).2
    dsimp [s]; omega
  obtain ⟨A,count,links,cover⟩ := common_contacts h r (s:=s) (by dsimp [s]; omega) H
    (filter_subset _ _) many rows upperM
  refine ⟨small,by change E.card ≤ C.card+1; omega,?_,
    ⟨A,count,fun v vc high => links v (mem_filter.mpr ⟨vc,high⟩),cover⟩⟩
  let B := A.image (fun i : Fin p.support.length => p.support[i.val])
  have bsize : B.card ≤ s := card_image_le.trans count.le
  have universal (u : V) (uc : u∈C) (high : k ≤ G.degree u) (v : V) (vc : v∈C) (ne : u≠v) : G.Adj u v := by
    let W := C.erase u ∪ B
    have sub : G.neighborFinset u⊆W := by
      intro z hz
      have edge := (G.mem_neighborFinset _ _).mp hz
      by_cases zc : z∈C
      · exact mem_union_left _ (mem_erase.mpr ⟨edge.ne.symm,zc⟩)
      have on : z∈p.support := by by_contra miss; exact zc (h.closed u uc z edge miss)
      obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp on
      let j : Fin p.support.length := ⟨i,valid⟩
      have marked := cover u uc j (by simpa [j,eq] using edge.symm)
      exact mem_union_right _ (mem_image.mpr ⟨j,marked,eq⟩)
    have union := card_union_le (C.erase u) B
    have er := card_erase_add_one uc
    have du := G.card_neighborFinset_eq_degree u
    have size : W.card ≤ G.degree u := by
      change W.card ≤ _ at union
      dsimp [s] at bsize
      omega
    have eq := eq_of_subset_of_card_le sub (size.trans_eq du.symm)
    exact (G.mem_neighborFinset _ _).mp (eq ▸ mem_union_left _ (mem_erase.mpr ⟨ne.symm,vc⟩))
  intro u uc v vc ne
  by_cases hu : k ≤ G.degree u
  · exact universal u uc hu v vc ne
  have hv : k ≤ G.degree v := by by_contra! miss; exact ne (uniqueLow _ _ (by omega) miss)
  exact (universal v vc hv u uc ne.symm).symm
theorem dense_clique {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (dense : ∀v∈C,k ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5) (conn : 3 ≤ G.vertexConnectivity)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) : Saturated p C k := by
  obtain ⟨x,xc,xh⟩ := h.high
  have half := xh.trans (internal_half h xc xh (quota _) minimum uniqueLow)
  have deg := card_le_card (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=C))
  obtain ⟨r⟩ := dense_component_routes h lo quota minimum uniqueLow dense
  have small := dense_component_size h r (by omega) upper lo (fun cut lt =>
    Graph189CutSides.connected_after_smaller_deletion cut (by omega))
  exact dense_clique_of_size h dense lo upper small quota minimum uniqueLow gap
end Graph189ExteriorLeaf
end
-- Source module Graph189SmallExteriorComponent
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem max_parts (U : Finset V) : ∃F : V→Finset V,Partition G U F ∧
    ∀K : V→Finset V,Partition G U K → score K ≤ score F := by
  classical
  let good := (univ : Finset (V→Finset V)).filter (Partition G U)
  let first (i : V) : Finset V := if i∈U then {i} else ∅
  have singleton : Partition G U first := by
    constructor
    · intro v
      constructor
      · intro vu; exact ⟨v,by simp [first,vu]⟩
      rintro ⟨i,hi⟩
      by_cases mem : i∈U <;> simp_all [first]
    · intro i j ne
      dsimp [first]; split_ifs <;> simp_all
    · intro i u v
      have left := u.property
      have right := v.property
      have eq : u=v := by
        apply Subtype.ext
        by_cases mem : i∈U <;> simp_all [first]
      subst v; exact Reachable.refl _
  obtain ⟨F,hF,maximal⟩ := good.exists_max_image score ⟨first,mem_filter.mpr ⟨mem_univ _,singleton⟩⟩
  exact ⟨F,(mem_filter.mp hF).2,fun K hk => maximal K (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
theorem chosen_of_small_exterior {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (mx : ∀{i j},∀q : G.Walk i j,q.IsPath → q.length ≤ p.length) {k : ℕ}
    (size : p.support.toFinsetᶜ.card+1 ≤ k) (wo : w∉p.support) (wh : k ≤ G.degree w)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    ∃D : Finset V,Chosen p D k ∧ w∈D ∧ ∀v,v∉p.support → k ≤ G.degree v → v∈D := by
  classical
  let E := p.support.toFinsetᶜ
  obtain ⟨F,part,best⟩ := max_parts (G:=G) E
  have off (i v : V) (vi : v∈F i) : v∉p.support :=
    fun on => mem_compl.mp ((part.cover _).mpr ⟨i,vi⟩) (List.mem_toFinset.mpr on)
  have covered (v : V) (vo : v∉p.support) : ∃i,v∈F i := (part.cover _).mp
    (mem_compl.mpr (fun mem => vo (List.mem_toFinset.mp mem)))
  have closed (i x : V) (xi : x∈F i) (y : V) (e : G.Adj x y) (yo : y∉p.support) : y∈F i := by
    obtain ⟨j,yj⟩ := covered y yo
    exact (same_part part best xi yj e).symm ▸ yj
  have large (i v : V) (vi : v∈F i) (high : k ≤ G.degree v) : k≤2*(F i).card := by
    have half := (high_exterior_half p hp mx (off i v vi) (quota _) high minimum uniqueLow).2
    have sub : G.neighborFinset v \ p.support.toFinset ⊆ F i := by
      intro z hz
      exact closed i v vi z ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1)
        (fun on => (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr on))
    have := card_le_card sub
    omega
  obtain ⟨i,wi⟩ := covered w wo
  have unique (v : V) (vo : v∉p.support) (high : k ≤ G.degree v) : v∈F i := by
    obtain ⟨j,vj⟩ := covered v vo
    by_cases eq : i=j
    · exact eq.symm ▸ vj
    have sub : F i∪F j⊆E := by
      intro z hz
      exact (part.cover _).mpr ((mem_union.mp hz).elim (fun m => ⟨i,m⟩) (fun m => ⟨j,m⟩))
    have both := card_le_card sub
    rw [card_union_of_disjoint (part.separate _ _ eq)] at both
    have left := large i w wi wh
    have right := large j v vj high
    change E.card+1 ≤ k at size
    omega
  refine ⟨F i,⟨hp,mx,part.connected i,off i,closed i,⟨w,wi,wh⟩,?_⟩,wi,unique⟩
  intro x xi _ t lt rt
  obtain ⟨valid,right⟩ := (mem_contactPositions p x _).mp rt
  have left := ((mem_contactPositions p x _).mp lt).2
  let y := p.getVert (t+1)
  change G.degree y < k
  by_contra! high
  obtain ⟨u,v,q,hq,len,swap⟩ := swap_contact_midpoint p hp (off i x xi) t valid left right
  have yon : y∈p.support.toFinset := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have ne : x≠y := fun eq => off i x xi (eq ▸ List.mem_toFinset.mp yon)
  have newE : q.support.toFinsetᶜ=insert y (E.erase x) := by
    ext z
    rw [swap]
    simp only [E,mem_compl,mem_insert,mem_erase]
    change (¬(z=x ∨ z≠y ∧ z∈p.support.toFinset)) ↔ z=y ∨ z≠x ∧ z∉p.support.toFinset
    grind
  have yo : y∉q.support := fun on => mem_compl.mp (newE ▸ mem_insert_self _ _) (List.mem_toFinset.mpr on)
  obtain ⟨⟨z,zo,edge,zh⟩,_⟩ := high_exterior_half q hq
    (fun r hr => (mx r hr).trans_eq len.symm) yo (quota _) high minimum uniqueLow
  have ze : z∈q.support.toFinsetᶜ := mem_compl.mpr (fun on => zo (List.mem_toFinset.mp on))
  rw [newE] at ze
  have old := (mem_erase.mp ((mem_insert.mp ze).resolve_left edge.ne.symm)).2
  have zi := unique z (fun on => mem_compl.mp old (List.mem_toFinset.mpr on)) zh
  exact no_next_contact p hp mx part xi zi (by omega) left edge.symm
end Graph189ExteriorLeaf
end
-- Source module Graph189SmallExteriorTransfer
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem Saturated.transfer {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (sat : Saturated p C k)
    {u v x : V} (uc : u∈C) (vc : v∈C) (vh : k ≤ G.degree v) (on : x∈p.support)
    (edge : G.Adj x u) : G.Adj x v := by
  obtain ⟨A,_,rows,cover⟩ := sat.marks
  obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp on
  let j : Fin p.support.length := ⟨i,valid⟩
  have mem := cover _ uc j (by simpa [j,eq] using edge)
  have hit := (rows v vc vh j).mpr mem
  simpa [j,eq] using hit
theorem small_exterior_transfer {a b u v x : V} {p : G.Walk a b} (hp : p.IsPath)
    (mx : ∀{i j},∀q : G.Walk i j,q.IsPath → q.length ≤ p.length) {k : ℕ}
    (size : p.support.toFinsetᶜ.card+1 ≤ k) (uo : u∉p.support) (vo : v∉p.support) (vh : k ≤ G.degree v)
    (joined : ∃y,y∉p.support ∧ G.Adj u y) (on : x∈p.support) (edge : G.Adj x u)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5) (conn : 3 ≤ G.vertexConnectivity ∨ p.support.toFinsetᶜ.card+2 ≤ k)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) : G.Adj x v := by
  obtain ⟨C,h,vc,all⟩ := chosen_of_small_exterior hp mx size vo vh quota minimum uniqueLow
  have sub : C⊆p.support.toFinsetᶜ := fun z zc => mem_compl.mpr
    (fun on => h.outside _ zc (List.mem_toFinset.mp on))
  have small := card_le_card sub
  have dense (z : V) (zc : z∈C) (high : k ≤ G.degree z) : C.card+1≤2*(G.neighborFinset z∩C).card := by
    have half := internal_half h zc high (quota _) minimum uniqueLow
    omega
  have sat : Saturated p C k := by
    rcases conn with conn|order
    · exact dense_clique h dense lo upper conn quota minimum uniqueLow gap
    exact dense_clique_of_size h dense lo upper (by omega) quota minimum uniqueLow gap
  apply sat.transfer (u:=u) ?_ vc vh on edge
  by_cases high : k ≤ G.degree u
  · exact all u uo high
  obtain ⟨y,yo,uy⟩ := joined
  have yh : k ≤ G.degree y := by by_contra! low; exact uy.ne (uniqueLow _ _ (by omega) low)
  exact h.closed y (all y yo yh) u uy.symm uo
end Graph189ExteriorLeaf
end
-- Source module Graph189DenseTerminal
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap Graph189OrdinaryPathGap Graph189RootedSplice
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_dense_component {a b : V} {p : G.Walk a b} {C : Finset V}
    (h : Chosen p C G.secondSmallestDegree)
    (dense : ∀v∈C,G.secondSmallestDegree ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card)
    (lo : 7 ≤ G.secondSmallestDegree) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (conn : 3 ≤ G.vertexConnectivity ∨ p.support.toFinsetᶜ.card+2 ≤ G.secondSmallestDegree)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ G.secondSmallestDegree)
    (minimum : ∀v,3 ≤ G.degree v)
    (uniqueLow : ∀u v,G.degree u < G.secondSmallestDegree → G.degree v < G.secondSmallestDegree → u=v)
    (gap : p.support.length+(G.secondSmallestDegree+1)/2+1 < Fintype.card V) : False := by
  classical
  let k := G.secondSmallestDegree
  let m := C.card
  let s := k+1-m
  have subE : C⊆p.support.toFinsetᶜ := fun z zc => mem_compl.mpr
    (fun on => h.outside _ zc (List.mem_toFinset.mp on))
  have sat : Saturated p C k := by
    rcases conn with conn|order
    · exact dense_clique h dense lo upper conn quota minimum uniqueLow gap
    have sc := card_le_card subE
    exact dense_clique_of_size h dense lo upper (by omega) quota minimum uniqueLow gap
  have small := sat.small
  change m+2 ≤ k at small
  have sum : m+s=k+1 := by dsimp [s]; omega
  have three : 3 ≤ s := by omega
  obtain ⟨x,xc,xh⟩ := h.high
  have capx := xh.trans (internal_half h xc xh (quota _) minimum uniqueLow)
  have qsmall := card_le_card (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=C))
  change _ ≤ m at qsmall
  change 7 ≤ k at lo
  have wideM : 4 ≤ m := by change k ≤ _ at capx; omega
  obtain ⟨⟨y,yo,xy,yh⟩,_⟩ := high_exterior_half p h.path h.longest (h.outside _ xc) (quota _) xh minimum uniqueLow
  have yc := h.closed _ xc _ xy yo
  let u : C := ⟨x,xc⟩
  let v : C := ⟨y,yc⟩
  have ne : u≠v := fun eq => xy.ne (congrArg Subtype.val eq)
  have routes (i j : C) (diff : i≠j) : ∃q : (G.induce (C : Set V)).Walk i j,q.IsHamiltonian := by
    have full : G.induce (C : Set V) = ⊤ := by
      ext w z
      change G.Adj w.val z.val ↔ w≠z
      exact ⟨fun e eq => e.ne (congrArg Subtype.val eq), fun miss => sat.clique w.property z.property
        (fun eq => miss (Subtype.ext eq))⟩
    rw [full]; exact Graph189TerminalLeafClosure.complete_prescribed i j diff
  have uniform (z : V) (on : z∈p.support) (edge : G.Adj z u.val) : G.Adj z v.val :=
    sat.transfer xc yc yh on edge
  obtain ⟨A,count,rows,_⟩ := sat.marks
  have equality : contactPositions p x=A.map Fin.valEmbedding := by
    ext i
    constructor
    · intro hit
      obtain ⟨valid,e⟩ := (mem_contactPositions p x i).mp hit
      let j : Fin p.support.length := ⟨i,valid⟩
      exact mem_map.mpr ⟨j,(rows _ xc xh j).mp (by simpa only [get_at] using e),rfl⟩
    intro hit
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hit
    apply (mem_contactPositions p x _).mpr
    refine ⟨j.isLt,?_⟩
    change G.Adj (p.getVert j.val) x
    simpa only [get_at] using (rows _ xc xh j).mpr hj
  have marks : (contactPositions p u.val).card=s := by change (contactPositions p x).card=s; rw [equality,card_map]; exact count
  have Ptotal := card_outside_add_path p h.path C h.outside
  have room : p.support.length≤(s+1)*m+2*s := by
    change m+p.support.length ≤ Fintype.card V at Ptotal
    change Fintype.card V≤5*k-5 at upper
    have prod := Int.mul_nonneg (show 0≤(s:ℤ)-3 by omega) (show 0≤(m:ℤ)-3 by omega)
    zify at sum Ptotal ⊢
    have ub : (Fintype.card V:ℤ)≤5*(k:ℤ)-5 := by omega
    nlinarith only [prod,Ptotal,sum,ub]
  obtain ⟨l,t,width,bound,g,coords⟩ := find_tight_interval p h.path h.longest C m s rfl
    (by omega) (by omega) h.outside u v ne routes uniform marks room
  obtain ⟨root,rb,fromX,i,ig,edge⟩ := g.boundary
  have rootOn : root∈p.support := by rw [g.split]; simp only [List.mem_append] at rb ⊢; tauto
  have nd := h.path.support_nodup
  rw [g.split] at nd
  have rootOut : root∉g.block := by
    intro hit
    rcases List.mem_append.mp rb with left|right
    · exact List.disjoint_left.mp nd.of_append_left.disjoint left hit
    · exact List.disjoint_left.mp nd.disjoint (List.mem_append_right _ hit) right
  obtain ⟨c,d,Q,hQ,_,lengthQ,omits,stays⟩ := full_exterior_splice p h.path root rootOn C m rfl h.outside
    u v ne routes uniform g.left g.block g.right g.split rootOut g.before g.after
  have same : Q.support.length=p.support.length := by have := g.size; omega
  have lengths : Q.length=p.length := by have := Q.length_support; have := p.length_support; omega
  have longestQ : ∀{i j},∀q : G.Walk i j,q.IsPath → q.length ≤ Q.length :=
    fun q hq => (h.longest q hq).trans_eq lengths.symm
  have sameOmissions : Q.support.toFinsetᶜ.card=p.support.toFinsetᶜ.card := by
    have first := card_add_card_compl p.support.toFinset
    have next := card_add_card_compl Q.support.toFinset
    rw [List.toFinset_card_of_nodup h.path.support_nodup] at first
    rw [List.toFinset_card_of_nodup hQ.support_nodup,same] at next
    omega
  have smallQ : Q.support.toFinsetᶜ.card+1 ≤ k := by
    rw [sameOmissions]
    have spare := sat.spare
    change _ ≤ m+1 at spare
    omega
  have linked : ∃z,z∉Q.support ∧ G.Adj i z := by
    obtain ⟨j,lower,upper,eq⟩ := (segment_member p bound i).mp (coords ▸ ig)
    have pl := p.length_support
    have mem (q : ℕ) (low : l ≤ q) (high : q < t) : p.getVert q∈g.block :=
      coords.symm ▸ (segment_member p bound _).mpr ⟨q,low,high,rfl⟩
    by_cases start : j=l
    · exact ⟨p.getVert (j+1),omits _ (mem _ (by omega) (by omega)),eq ▸ p.adj_getVert_succ (i:=j) (by omega)⟩
    have adj := (p.adj_getVert_succ (i:=j-1) (by omega)).symm
    rw [show j-1+1=j by omega] at adj
    exact ⟨p.getVert (j-1),omits _ (mem _ (by omega) (by omega)),eq ▸ adj⟩
  have hits (w : V) (hw : w∈g.block) (high : G.secondSmallestDegree ≤ G.degree w) : G.dist u.val w=2 := by
    have on : w∈p.support := by simp [g.split,hw]
    have diff : u.val≠w := fun e => h.outside _ u.property (e ▸ on)
    have e := small_exterior_transfer hQ longestQ smallQ (omits _ ig) (omits _ hw) high linked
      (stays _ rb) edge lo upper (sameOmissions.symm ▸ conn) quota minimum uniqueLow (same ▸ gap)
    exact two_step_metric diff (g.unmarked w hw) fromX e.symm
  have wide (i) (ii : i∈contactPositions p u.val) (j) (jj : j∈contactPositions p u.val) (lt : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions p _ _).mp ii
    obtain ⟨jr,jc⟩ := (mem_contactPositions p _ _).mp jj
    have right := uniform (p.getVert j) (p.getVert_mem_support _) jc
    exact adjacent_omitted_contact_spacing p h.path h.longest (h.outside _ xc) (h.outside _ yc) xy
      ⟨i,ir⟩ ⟨j,jr⟩ lt (by simpa [get_at] using ic) (by simpa [get_at] using right)
  have debit := tight_gap_debit p h.path h.longest (h.outside _ u.property) (by omega : 3 ≤ m)
    width bound marks wide g coords hits (quota _)
  change 2*s+m ≤ k+3 at debit
  omega
end Graph189ExteriorLeaf
end
-- Source module Graph189NearDegreeWindow
section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_near_degree (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (lo : 7 ≤ G.secondSmallestDegree) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (minimum : 3 ≤ G.minDegree) {x y : V} (r : G.Walk x y) (hr : r.IsPath)
    (near : Fintype.card V+2 ≤ r.support.length+G.secondSmallestDegree) :
    ∃a b,∃Q : G.Walk a b,Q.IsHamiltonian := by
  classical
  by_contra bad
  obtain ⟨a,b,p,C,h⟩ := choose hc cap (by omega) minimum bad
  have mx := h.longest r hr
  have lp := p.length_support
  have lr := r.length_support
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup h.path.support_nodup] at total
  have small : p.support.toFinsetᶜ.card+2 ≤ G.secondSmallestDegree := by omega
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have quota := Graph189OrdinaryPathGap.second_layer_budget point
  have unique (u v : V) (hu : G.degree u < G.secondSmallestDegree) (hv : G.degree v < G.secondSmallestDegree) : u=v := by
    by_contra ne
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne).elim
      (Nat.not_le_of_gt hu) (Nat.not_le_of_gt hv)
  have min (v : V) := minimum.trans (G.minDegree_le_degree v)
  have sub : C⊆p.support.toFinsetᶜ := fun v vc => mem_compl.mpr (fun on => h.outside _ vc (List.mem_toFinset.mp on))
  have lim := card_le_card sub
  apply no_dense_component h _ lo upper (Or.inr small) quota min unique
  · by_contra! short
    exact bad (Graph189OrdinaryPathGap.traceable_of_near_unrestricted hc point (by omega) minimum p h.path short)
  · intro v vc high
    have hf := (internal_half h vc high (quota _) min unique)
    omega
end Graph189ExteriorLeaf
end
-- Source module Graph189TwoSoleNearest
section
open SimpleGraph Finset Graph189DenseSideRoute
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoSoleNearest
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem join_routes (sides : Graph189CutSides.CutSides G A B S) {i : V} (is_ : i∈S)
    {a b : ℕ} (la : Route G A i a) (rb : Route G B i b) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ Fintype.card V+1 ≤ q.support.length+S.card+a+b := by
  obtain ⟨x,y,p,hp,ix,insideA,lc⟩ := la
  obtain ⟨x',y',r,hr,ix',insideB,rc⟩ := rb
  let tail := r.cons ix'
  have missing : i∉r.support := fun h => Finset.disjoint_left.mp sides.right_cut (insideB i h) is_
  have path := (Walk.cons_isPath_iff ix' r).mpr ⟨hr,missing⟩
  have ds : List.Disjoint p.reverse.support tail.support := by
    apply List.disjoint_left.mpr
    intro c hl ht
    have ca := insideA c (by simpa using hl)
    rcases List.mem_cons.mp (show c∈i::r.support from ht) with rfl|cr
    · exact Finset.disjoint_left.mp sides.left_cut ca is_
    · exact Finset.disjoint_left.mp sides.apart ca (insideB c cr)
  obtain ⟨q,hq,qs⟩ := Graph189TwoCutSingleton.joined p.reverse hp.reverse tail path ix.symm ds
  refine ⟨_,_,q,hq,?_⟩
  have cover : univ⊆(A∪B)∪S := by
    intro v _
    rcases sides.cover v with aa|bb|ss
    · exact mem_union_left _ (mem_union_left _ aa)
    · exact mem_union_left _ (mem_union_right _ bb)
    · exact mem_union_right _ ss
  have n := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at n
  have ab := card_union_le A B
  rw [qs,List.length_append]
  have pl : p.reverse.support.length=p.support.length := by simp
  have tl : tail.support.length=r.support.length+1 := rfl
  omega
end Graph189TwoSoleNearest
end
-- Source module Graph189SmallMixedPaths
section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
def ports (G : SimpleGraph V) [DecidableRel G.Adj] (W S : Finset V) := W.filter (fun x => ∃i∈S,G.Adj i x)
end Graph189SmallMixedPair
end
-- Source module Graph189SmallMixedOrders
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem total (sides : Graph189CutSides.CutSides G A B S) (size : S.card=2) :
    A.card+B.card+2=Fintype.card V := by
  have all : A∪B∪S=univ := eq_univ_of_forall (by
    intro u
    rcases sides.cover u with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h)
  have count := congrArg Finset.card all
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
    card_union_of_disjoint sides.apart,size,card_univ] at count
end Graph189SmallMixedPair
end
-- Source module Graph189LeastSideContacts
section
open SimpleGraph Finset
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem least_two_marks (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (two : 2 ≤ A.card)
    (least : ∀ C D T,Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) :
    2≤(A.filter (G.Adj p)).card := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  obtain ⟨⟨x,xa,xp⟩,_⟩ := sides.contacts_of_minimum (fun T h => Graph189CutSides.connected_after_smaller_deletion T (h.trans_le sc)) ps
  by_contra! few
  have only : ∀v∈A,G.Adj p v → v=x := by
    intro v va pv
    exact card_le_one.mp (by omega : (A.filter (G.Adj p)).card≤1) v (mem_filter.mpr ⟨va,pv⟩) x (mem_filter.mpr ⟨xa,xp.symm⟩)
  have xq : x≠q := fun eq => disjoint_left.mp sides.left_cut xa (eq ▸ qs)
  have xnp : x≠p := fun eq => disjoint_left.mp sides.left_cut xa (eq ▸ ps)
  have cnt := card_erase_add_one xa
  have cut : Graph189CutSides.CutSides G (A.erase x) (insert p B) {x,q} := by
    refine ⟨card_pos.mp (by omega),⟨p,mem_insert_self _ _⟩,?_,?_,?_,?_,?_⟩
    · refine disjoint_left.mpr (fun v hv hi => ?_)
      rcases mem_insert.mp hi with rfl|h
      · exact disjoint_left.mp sides.left_cut (mem_erase.mp hv).2 ps
      · exact disjoint_left.mp sides.apart (mem_erase.mp hv).2 h
    · refine disjoint_left.mpr (fun v hv hi => ?_)
      rcases (show v=x ∨ v=q by simpa using hi) with h|rfl
      · exact (mem_erase.mp hv).1 h
      · exact disjoint_left.mp sides.left_cut (mem_erase.mp hv).2 qs
    · refine disjoint_left.mpr (fun v hv hi => ?_)
      rcases (show v=x ∨ v=q by simpa using hi) with rfl|rfl
      · exact (mem_insert.mp hv).elim xnp (fun h => disjoint_left.mp sides.apart xa h)
      · exact (mem_insert.mp hv).elim ne.symm (fun h => disjoint_left.mp sides.right_cut h qs)
    · intro v
      rcases sides.cover v with h|h|h
      · by_cases eq : v=x
        · exact Or.inr (Or.inr (by simp [eq]))
        · exact Or.inl (mem_erase.mpr ⟨eq,h⟩)
      · exact Or.inr (Or.inl (mem_insert_of_mem h))
      · rcases (show v=p ∨ v=q by simpa [pair] using h) with rfl|rfl <;> simp
    · intro u hu v hv e
      rcases mem_insert.mp hv with rfl|vb
      · exact (mem_erase.mp hu).1 (only _ (mem_erase.mp hu).2 e.symm)
      · exact sides.no_cross _ (mem_erase.mp hu).2 _ vb e
  have no := least _ _ _ cut (by simp [xq])
  omega
theorem two_side_ports (sides : Graph189CutSides.CutSides G A B S) (sz : S.card=2)
    (sc : S.card ≤ G.vertexConnectivity) (two : 2 ≤ A.card) : 2≤(ports G A S).card := by
  classical
  obtain ⟨T,ts,tm,f,edges⟩ := Graph189ExteriorGap.matching_at_component_boundary S A sides.left_cut.symm
    (fun x xa y ya e => by
      rcases sides.cover y with h|h|h
      · exact (ya h).elim
      · exact (sides.no_cross _ xa _ h e).elim
      · exact h) sz.ge two (fun cut lt => Graph189CutSides.connected_after_smaller_deletion cut (by omega))
  let embed : T ↪ (ports G A S) := ⟨fun i => ⟨(f i).val,mem_filter.mpr ⟨(f i).property,i.val,ts i.property,edges i⟩⟩,
    fun i j e => f.injective (Subtype.ext (congrArg (fun w : (ports G A S) => w.val) e))⟩
  have h := Fintype.card_le_of_embedding embed
  rw [Fintype.card_coe,Fintype.card_coe] at h
  omega
end Graph189SmallMixedPair
end

namespace Graph189PrivateCut
open SimpleGraph Finset Graph189CutSides Graph189DenseSideRoute Graph189SmallMixedPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {p q : V}

private abbrev Good (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  G.secondSmallestDegree ≤ G.degree x
private abbrev Separate (G : SimpleGraph V) (A : Finset V) (p q : V) :=
  ∀ x ∈ A, ¬ (G.Adj x p ∧ G.Adj x q)
private abbrev Near (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p q : V) :=
  ∀ x ∈ A, Good G x → G.dist p x ≤ 2 ∧ G.dist q x ≤ 2
private abbrev Cap (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ v, G.distEven v ≤ G.secondSmallestDegree+1

private theorem missing (T : Finset V) : T.card ≤ (T.filter (Good G)).card + 1 := by
  classical
  let H := T.filter (Good G)
  have small : (T \ H).card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra diff
    rcases degree_pair (G:=G) a b diff with h|h
    · exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
    · exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,h⟩))
  have eq := card_sdiff_add_card_eq_card (show H ⊆ T from filter_subset _ _)
  change T.card ≤ H.card+1
  omega

private theorem dist_pos (hc : G.Connected) {T S : Finset V} (dis : Disjoint T S)
    {x i : V} (hx : x∈T) (hi : i∈S) : 0 < G.dist i x :=
  Nat.pos_of_ne_zero (fun z => disjoint_left.mp dis hx ((hc.dist_eq_zero_iff.mp z) ▸ hi))

private theorem split_dist (hc : G.Connected) (cut : CutSides G A B {p,q}) {x y : V}
    (xa : x∈A) (yb : y∈B) :
    G.dist x y = min (G.dist p x+G.dist p y) (G.dist q x+G.dist q y) := by
  obtain ⟨w,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨i,si,hit⟩ := cut.meets xa yb w
  have both := congrArg Walk.length (Walk.take_spec w hit)
  rw [Walk.length_append,len] at both
  have l := G.dist_le (w.takeUntil i hit)
  have r := G.dist_le (w.dropUntil i hit)
  have u := hc.dist_triangle (u:=x) (v:=p) (w:=y)
  have v := hc.dist_triangle (u:=x) (v:=q) (w:=y)
  rw [G.dist_comm (u:=x) (v:=i)] at l
  rw [G.dist_comm (u:=x) (v:=p)] at u
  rw [G.dist_comm (u:=x) (v:=q)] at v
  rcases (show i=p ∨ i=q by simpa using si) with rfl|rfl <;> omega

private theorem high_dist (hc : G.Connected) (cap : Cap G) {x y : V}
    (hx : Good G x) (hy : Good G y) : G.dist x y ≤ 4 := by
  have h := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
  have h5 := five_endpoints hc cap x y
  by_contra! far
  exact (h5 (by omega)).elim (not_lt_of_ge hx) (not_lt_of_ge hy)

private noncomputable abbrev row (G : SimpleGraph V) (T : Finset V) (v : V) :=
  T.filter (fun y => Even (G.dist v y))

private theorem boundary (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    {x : V} (xa : x∈A) : (row G B x).card + 1 ≤ G.secondSmallestDegree := by
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  have s := Graph189BoundaryDebit.even_quota hc cut (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (by omega)) cap (Subset.rfl (s:=B)) xa
  have f : (Graph189PortLabels.support G {p,q} x).card ≤ 1 := by
    by_cases e : G.Adj x p
    · have h := sep x xa
      simp [Graph189PortLabels.support,Finset.filter_insert,Finset.filter_singleton,e,show ¬ G.Adj x q from fun hq => h ⟨e,hq⟩]
    · by_cases eq : G.Adj x q <;> simp [Graph189PortLabels.support,Finset.filter_insert,Finset.filter_singleton,e,eq]
  change (row G B x).card+_ ≤ _ at s
  omega

private theorem port (cut : CutSides G A B {p,q}) (ne : p≠q) (conn : G.vertexConnectivity=2)
    {i : V} (hi : i∈({p,q}:Finset V)) : ∃x∈A,G.Adj x i := by
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  exact (cut.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (by omega)) hi).1

private theorem port_row (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    (con : (G.induce (A:Set V)).Connected) : (row G B p).card+1 ≤ G.secondSmallestDegree := by
  obtain ⟨u,ua,up⟩ := port cut ne conn (mem_insert_self p _)
  obtain ⟨v,va,vq⟩ := port (i:=q) cut ne conn (by simp)
  let M := A.filter (G.Adj p)
  have off : v∉M := fun h => sep v va ⟨(mem_filter.mp h).2.symm,vq⟩
  obtain ⟨a,am,b,ba,bm,e⟩ := Graph189ExteriorLeaf.crossing con.preconnected
    (show M⊆A from filter_subset _ _) (show M.Nonempty from ⟨u,mem_filter.mpr ⟨ua,up.symm⟩⟩) va off
  have ps : p∈({p,q}:Finset V) := by simp
  have two := Graph189LowDegreeTwo.two_edges (mem_filter.mp am).2 e
    (fun eq => disjoint_left.mp cut.left_cut ba (eq ▸ ps))
    (fun pb => bm (mem_filter.mpr ⟨ba,pb⟩))
  have nb : b∉B := disjoint_left.mp cut.apart ba
  have np : p∉insert b B := by
    intro h
    rcases mem_insert.mp h with rfl|pb
    · simp at two
    · exact disjoint_left.mp cut.right_cut pb ps
  have quota := Graph189TwofoldCover.outside_quota cap (insert b B) np
  have ev : Even (G.dist p b) := by simp [two]
  simpa [row,Finset.filter_insert,ev,nb] using quota

private theorem far_bound (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    (con : (G.induce (A:Set V)).Connected) {x : V} (xa : x∈A) (xh : Good G x)
    (far : 3 ≤ G.dist q x) : B.card+1 ≤ 2*G.secondSmallestDegree := by
  classical
  let H := B.filter (Good G)
  have s := missing (G:=G) B
  change B.card ≤ H.card+1 at s
  have debit := boundary hc cap cut ne conn sep xa
  have pp : p∈({p,q}:Finset V) := by simp
  have qq : q∈({p,q}:Finset V) := by simp
  have px := dist_pos hc cut.left_cut xa pp
  obtain ⟨u,ua,up⟩ := port cut ne conn pp
  have cover (y : V) (hy : y∈H) (odd : ¬ Even (G.dist x y)) :
      G.dist p x + G.dist p y = 3 := by
    obtain ⟨yb,yh⟩ := mem_filter.mp hy
    have f := high_dist hc cap xh yh
    have m := split_dist hc cut xa yb
    have l := dist_pos hc cut.right_cut yb pp
    have r := dist_pos hc cut.right_cut yb qq
    rw [Nat.even_iff] at odd
    omega
  have go (v : V) (bound : (row G B v).card+1 ≤ G.secondSmallestDegree)
      (covers : ∀y∈H,¬ Even (G.dist x y) → Even (G.dist v y)) :
      B.card+1 ≤ 2*G.secondSmallestDegree := by
    have sub : H ⊆ row G B x ∪ row G B v := by
      intro y hy
      have yb := (mem_filter.mp hy).1
      by_cases e : Even (G.dist x y)
      · exact mem_union_left _ (mem_filter.mpr ⟨yb,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨yb,covers y hy e⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    omega
  by_cases one : G.dist p x=1
  · apply go p (port_row cap cut ne conn sep con)
    intro y hy odd
    have e := cover y hy odd
    rw [Nat.even_iff]
    omega
  · apply go u (boundary hc cap cut ne conn sep ua)
    intro y hy odd
    have m := cover y hy odd
    have yb := (mem_filter.mp hy).1
    have py := dist_pos hc cut.right_cut yb pp
    have eq := Graph189PortDifference.cross_two hc cut ua yb up
      (dist_eq_one_iff_adj.mp (by omega : G.dist p y=1))
    simp [eq]

private theorem near_of_large (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    (con : (G.induce (A:Set V)).Connected) (big : 2*G.secondSmallestDegree ≤ B.card) :
    Near G A p q := by
  have rev : CutSides G A B {q,p} := Finset.pair_comm p q ▸ cut
  have sep' : Separate G A q p := fun x hx h => sep x hx h.symm
  intro x xa xh
  constructor
  · by_contra! far
    have h := far_bound hc cap rev ne.symm conn sep' con xa xh (by omega)
    omega
  · by_contra! far
    have h := far_bound hc cap cut ne conn sep con xa xh (by omega)
    omega

private theorem retained (cut : CutSides G A B {p,q}) (sep : Separate G A p q)
    (v : A) : G.degree v.val ≤ (G.induce (A:Set V)).degree v + 1 := by
  have outer (t : V) (e : G.Adj v.val t) (out : t∉A) : t=p ∨ t=q := by
    rcases cut.cover t with h|h|h
    · exact (out h).elim
    · exact (cut.no_cross _ v.property _ h e).elim
    · simpa using h
  by_cases vp : G.Adj v.val p
  · have h := Graph189BalancedSideRoutes.retained_at A {p} v (fun t e out => by
      rcases outer t e out with rfl|rfl
      · simp
      · exact (sep _ v.property ⟨vp,e⟩).elim)
    simpa only [card_singleton] using h
  · have h := Graph189BalancedSideRoutes.retained_at A {q} v (fun t e out => by
      rcases outer t e out with rfl|rfl
      · exact (vp e).elim
      · simp)
    simpa only [card_singleton] using h

private theorem size_lower (cut : CutSides G A B {p,q}) (sep : Separate G A p q)
    (two : 2≤A.card) : G.secondSmallestDegree ≤ A.card := by
  have few := missing (G:=G) A
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (A.filter (Good G)).card)
  obtain ⟨va,high⟩ := mem_filter.mp hv
  let v' : A := ⟨v,va⟩
  have loss := retained cut sep v'
  have lt := (G.induce (A:Set V)).degree_lt_card_verts v'
  change _ < Fintype.card A at lt
  rw [Fintype.card_coe] at lt
  change G.degree v ≤ _ at loss
  exact high.trans (by omega)

private theorem marked_path (cut : CutSides G A B {p,q}) (sep : Separate G A p q)
    (con : (G.induce (A:Set V)).Connected) (minimum : 3≤G.minDegree)
    (lo : 7≤G.secondSmallestDegree) (two : 2≤A.card)
    (P : Finset V) (sub : P⊆A) (mark : P.Nonempty) (bonus : ℕ) (b1 : bonus≤1)
    (extra : bonus=1 → ∀v∈A,v∉P → ∀i∈({p,q}:Finset V),¬G.Adj v i)
    (room : A.card < 2*(G.secondSmallestDegree-1+bonus)+P.card) :
    ∃x∈P,∃y,∃r : G.Walk x y,r.IsPath ∧ (∀v∈r.support,v∈A) ∧
      A.card ≤ r.support.length +
        min (A.card-2*(G.secondSmallestDegree-1))
          (max 1 (A.card-(2*(G.secondSmallestDegree-1)+bonus))) := by
  classical
  let J := G.induce (A:Set V)
  let k := G.secondSmallestDegree
  let M := P.subtype (fun v => v∈A)
  have mc : M.card=P.card := by
    change (P.subtype (fun v => v∈A)).card=P.card
    rw [card_subtype,filter_eq_self.mpr sub]
  let _ : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨z,za,other⟩ : ∃z∈A,∀v∈A,v≠z → Good G v := by
    by_cases all : ∀v∈A,Good G v
    · obtain ⟨z,za⟩ := cut.left_nonempty
      exact ⟨z,za,fun v va _ => all v va⟩
    push Not at all
    obtain ⟨z,za,hz⟩ := all
    exact ⟨z,za,fun v _ nv => (degree_pair (G:=G) v z nv).resolve_right (by simpa [Good] using hz)⟩
  let z' : A := ⟨z,za⟩
  have low : 2≤J.degree z' := by
    have h := retained cut sep z'
    have m := minimum.trans (G.minDegree_le_degree z)
    change G.degree z ≤ J.degree z'+1 at h
    omega
  have high (v : A) (vz : v≠z') : k-1≤J.degree v := by
    have h := retained cut sep v
    have g := other v.val v.property (fun e => vz (Subtype.ext e))
    change k ≤ G.degree v.val at g
    change _ ≤ J.degree v+1 at h
    omega
  have strong (v : A) (vz : v≠z') (vm : v∉M) : k-1+bonus≤J.degree v := by
    by_cases b : bonus=0
    · simpa [b] using high v vz
    have outside := extra (by omega) v.val v.property (fun mem => vm (mem_subtype.mpr mem))
    have h := Graph189BalancedSideRoutes.retained_at A ∅ v (fun t e out => by
      rcases cut.cover t with h|h|h
      · exact (out h).elim
      · exact (cut.no_cross _ v.property _ h e).elim
      · exact (outside t h e).elim)
    have g := other v.val v.property (fun e => vz (Subtype.ext e))
    change k ≤ G.degree v.val at g
    change G.degree v.val ≤ J.degree v+0 at h
    omega
  have rm : Fintype.card A < 2*(k-1+bonus)+M.card := by rwa [Fintype.card_coe,mc]
  obtain ⟨a,am,b,r,hr,len⟩ := Graph189MarkedHighEnds.marked_with_bonus (G:=J) con z' low high M
    (card_pos.mp (mc ▸ card_pos.mpr mark)) bonus b1 strong (fun a b ha hb am bm => by
      change Fintype.card A < J.degree a+J.degree b+M.card
      have sa := strong a ha am
      have sb := strong b hb bm
      omega)
  let f := (Embedding.induce (G:=G) (A:Set V)).toHom
  refine ⟨f a,mem_subtype.mp am,f b,r.map f,hr.map Subtype.val_injective,?_,?_⟩
  · intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  · change Fintype.card A ≤ r.support.length+min (Fintype.card A-2*(k-1)) (max 1 (Fintype.card A-(2*(k-1)+bonus))) at len
    simpa only [Walk.support_map,List.length_map,Fintype.card_coe] using len

private theorem join (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    (sepB : Separate G B p q) (conA : (G.induce (A:Set V)).Connected)
    (conB : (G.induce (B:Set V)).Connected) (twoA : 2≤A.card) (twoB : 2≤B.card)
    (least : ∀ C D T, CutSides G C D T → T.card=2 → A.card≤C.card)
    (minimum : 3≤G.minDegree) (lo : 7≤G.secondSmallestDegree)
    (small : A.card+1≤2*G.secondSmallestDegree)
    (room : B.card < 2*G.secondSmallestDegree+(ports G B {p,q}).card)
    (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (budget : (A.card-2*(G.secondSmallestDegree-1)) +
      max 1 (B.card-(2*(G.secondSmallestDegree-1)+1))+3 ≤ G.secondSmallestDegree) :
    ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  let P := ports G B {p,q}
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  have sc : ({p,q}:Finset V).card≤G.vertexConnectivity := by omega
  have nP := two_side_ports cut.swap sz sc twoB
  obtain ⟨x,xP,y,w,hw,inside,len⟩ := marked_path cut.swap sepB conB minimum lo twoB P
    (filter_subset _ _) (card_pos.mp (by change 0 < (ports G B {p,q}).card; omega)) 1
    (by decide) (fun _ v vb vm i hi vi => vm (mem_filter.mpr ⟨vb,i,hi,vi.symm⟩)) (by
      change B.card < 2*(k-1+1)+P.card
      change B.card < 2*k+P.card at room
      change 7≤k at lo
      omega)
  obtain ⟨_,i,si,ix⟩ := mem_filter.mp xP
  have aux {i j : V} (eq : ({p,q}:Finset V)={i,j}) (ij : i≠j) :
      Route G A i (A.card-2*(k-1)) := by
    have many := least_two_marks cut eq ij sc twoA least
    let M := A.filter (G.Adj i)
    obtain ⟨a,am,b,r,hr,inside,len⟩ := marked_path cut sep conA minimum lo twoA M
      (filter_subset _ _) (card_pos.mp (by change 0 < (A.filter (G.Adj i)).card; omega)) 0
      (by decide) (by intro h; exact (Nat.zero_ne_one h).elim) (by
        change A.card < 2*(k-1+0)+M.card
        change 2≤M.card at many
        change A.card+1≤2*k at small
        omega)
    exact ⟨a,b,r,hr,(mem_filter.mp am).2,inside,len.trans (Nat.add_le_add_left (min_le_left _ _) _)⟩
  have aRoute : Route G A i (A.card-2*(k-1)) := by
    rcases (show i=p ∨ i=q by simpa using si) with rfl|rfl
    · exact aux rfl ne
    · exact aux (Finset.pair_comm _ _) ne.symm
  have bRoute : Route G B i (max 1 (B.card-(2*(k-1)+1))) :=
    ⟨x,y,w,hw,ix,inside,len.trans (Nat.add_le_add_left (min_le_right _ _) _)⟩
  obtain ⟨a,b,r,hr,h⟩ := Graph189TwoSoleNearest.join_routes cut si aRoute bRoute
  rw [sz] at h
  have cap' : (univ.image (distEven G)).max' (by simp)≤1+k := by
    apply max'_le
    rintro _ m
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    simpa only [Nat.add_comm] using cap v
  apply Graph189ExteriorLeaf.traceable_of_near_degree hc cap' lo upper minimum r hr
  change _+_+3≤k at budget
  change Fintype.card V+2≤r.support.length+k
  omega

end Graph189PrivateCut

namespace Graph189PrivateCut
open SimpleGraph Finset Graph189CutSides Graph189SmallMixedPair
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {p q : V}

private theorem two_for_high (hc : G.Connected) (cut : CutSides G A B {p,q})
    (sep : Separate G A p q) (near : Near G A p q) {x : V} (xa : x∈A) (xh : Good G x) :
    G.dist p x=2 ∨ G.dist q x=2 := by
  obtain ⟨a,b⟩ := near x xa xh
  have l := dist_pos hc cut.left_cut xa (by simp : p∈({p,q}:Finset V))
  have r := dist_pos hc cut.left_cut xa (by simp : q∈({p,q}:Finset V))
  by_contra! h
  exact sep x xa ⟨(dist_eq_one_iff_adj.mp (by omega : G.dist p x=1)).symm,
    (dist_eq_one_iff_adj.mp (by omega : G.dist q x=1)).symm⟩

private theorem small_left (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sepA : Separate G A p q)
    (sepB : Separate G B p q) (conA : (G.induce (A:Set V)).Connected)
    (conB : (G.induce (B:Set V)).Connected) (order : A.card≤B.card)
    (big : 3*G.secondSmallestDegree+3≤Fintype.card V) (lo : 7≤G.secondSmallestDegree) :
    A.card+1≤2*G.secondSmallestDegree := by
  classical
  by_contra! h
  have a := near_of_large hc cap cut ne conn sepA conA (by omega)
  have b := near_of_large hc cap cut.swap ne conn sepB conB (by omega)
  let Y := (A∪B).filter (Good G)
  have dis : Disjoint ({p,q}:Finset V) Y :=
    (Finset.disjoint_union_right.mpr ⟨cut.left_cut.symm,cut.right_cut.symm⟩).mono_right
      (filter_subset _ _)
  have bound := Graph189PortDifference.even_cover {p,q} Y G.secondSmallestDegree dis cap (by
    intro v hv
    obtain ⟨vm,vh⟩ := mem_filter.mp hv
    have pair : G.dist p v=2 ∨ G.dist q v=2 := by
      rcases mem_union.mp vm with va|vb
      · exact two_for_high hc cut sepA a va vh
      · exact two_for_high hc cut.swap sepB b vb vh
    rcases pair with e|e
    · exact ⟨p,by simp,by simp [e]⟩
    · exact ⟨q,by simp,by simp [e]⟩)
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  rw [sz] at bound
  have miss := missing (G:=G) (A∪B)
  change (A∪B).card≤Y.card+1 at miss
  rw [card_union_of_disjoint cut.apart] at miss
  have total := Graph189SmallMixedPair.total cut sz
  omega

private noncomputable def unit (G : SimpleGraph V) (r y : V) : ℕ := if Even (G.dist r y) then 1 else 0

private theorem unit_sum (T : Finset V) (r : V) :
    (∑y∈T,unit G r y)=(row G T r).card := by
  classical
  simp [unit,row]

private theorem sum_boundary (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    {x : V} (xa : x∈A) {T : Finset V} (sub : T⊆B) :
    (∑y∈T,unit G x y)+1≤G.secondSmallestDegree := by
  have l := card_le_card (filter_subset_filter (fun y => Even (G.dist x y)) sub)
  rw [unit_sum]
  exact (Nat.add_le_add_right l 1).trans (boundary hc cap cut ne conn sep xa)

private theorem sum_sep (cap : Cap G) (cut : CutSides G A B {p,q})
    {X Y : Finset V} (xs : X⊆A) (ys : Y⊆B) {i : V} (hi : i∈({p,q}:Finset V)) :
    (∑v∈X,unit G i v)+(∑v∈Y,unit G i v)≤G.secondSmallestDegree := by
  classical
  rw [←sum_union (cut.apart.mono xs ys),unit_sum]
  apply Graph189TwofoldCover.outside_quota cap
  intro h
  rcases mem_union.mp h with h|h
  · exact disjoint_left.mp cut.left_cut (xs h) hi
  · exact disjoint_left.mp cut.right_cut (ys h) hi

private theorem count_large (hc : G.Connected) (cap : Cap G) (cut : CutSides G A B {p,q})
    (ne : p≠q) (conn : G.vertexConnectivity=2) (sep : Separate G A p q)
    (near : Near G A p q) (two : 2≤A.card)
    (least : ∀ C D T,CutSides G C D T → T.card=2 → A.card≤C.card) :
    A.card+2*B.card+1≤6*G.secondSmallestDegree ∧
    2*(B \ ports G B {p,q}).card+A.card ≤ 4*G.secondSmallestDegree+1 := by
  classical
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  have sc : ({p,q}:Finset V).card≤G.vertexConnectivity := by omega
  have pp : p∈({p,q}:Finset V) := by simp
  have qq : q∈({p,q}:Finset V) := by simp
  have pick (i j : V) (eq : ({p,q}:Finset V)={i,j}) (ij : i≠j) :
      ∃x∈A,Good G x ∧ G.Adj i x := by
    have marks := least_two_marks cut eq ij sc two least
    have miss := missing (G:=G) (A.filter (G.Adj i))
    obtain ⟨v,vm⟩ := card_pos.mp (by omega : 0 < ((A.filter (G.Adj i)).filter (Good G)).card)
    obtain ⟨vi,vh⟩ := mem_filter.mp vm
    exact ⟨v,(mem_filter.mp vi).1,vh,(mem_filter.mp vi).2⟩
  obtain ⟨u,ua,uh,pu⟩ := pick p q rfl ne
  obtain ⟨v,va,vh,qv⟩ := pick q p (Finset.pair_comm _ _) ne.symm
  have pu1 := dist_eq_one_iff_adj.mpr pu
  have qv1 := dist_eq_one_iff_adj.mpr qv
  have qu2 := (two_for_high hc cut sep near ua uh).resolve_left (by omega)
  have pv2 := (two_for_high hc cut sep near va vh).resolve_right (by omega)
  let X := A.filter (Good G)
  have xs : X⊆A := filter_subset _ _
  have left := missing (G:=G) A
  change A.card≤X.card+1 at left
  have xaCount : X.card ≤ (∑x∈X,unit G p x)+(∑x∈X,unit G q x) := by
    have h := sum_le_sum (s:=X) (f:=fun _ => 1) (g:=fun x => unit G p x+unit G q x) (by
      intro x hx
      obtain ⟨xa,xh⟩ := mem_filter.mp hx
      rcases two_for_high hc cut sep near xa xh with l|r
      · simp [unit,l]
      · simp [unit,r])
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one] using h
  have cost (y : V) (yb : y∈B) (yh : Good G y) :
      2 ≤ unit G p y+unit G q y+2*unit G u y+2*unit G v y ∧
      (¬G.Adj p y → ¬G.Adj q y →
        2 ≤ unit G p y+unit G q y+unit G u y+unit G v y) := by
    have e := split_dist hc cut ua yb
    have f := split_dist hc cut va yb
    rw [pu1,qu2] at e
    rw [pv2,qv1] at f
    have up := high_dist hc cap uh yh
    have vp := high_dist hc cap vh yh
    have py := dist_pos hc cut.right_cut yb pp
    have qy := dist_pos hc cut.right_cut yb qq
    simp only [unit,Nat.even_iff,←dist_eq_one_iff_adj]
    constructor
    · split_ifs <;> omega
    · intro np nq
      split_ifs <;> omega
  have counts (T : Finset V) (sub : T⊆B) (factor : ℕ)
      (charge : ∀y∈T,2≤unit G p y+unit G q y+factor*unit G u y+factor*unit G v y) :
      A.card+2*T.card+2*factor ≤ (2+2*factor)*G.secondSmallestDegree+1 := by
    have h := sum_le_sum charge
    simp only [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum] at h
    have pSum := sum_sep cap cut xs sub pp
    have qSum := sum_sep cap cut xs sub qq
    have uSum := Nat.mul_le_mul_left factor (sum_boundary hc cap cut ne conn sep ua sub)
    have vSum := Nat.mul_le_mul_left factor (sum_boundary hc cap cut ne conn sep va sub)
    simp only [Nat.mul_add,Nat.mul_one] at uSum vSum
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  constructor
  · let Y := B.filter (Good G)
    have c := counts Y (filter_subset _ _) 2 (fun y hy =>
      (cost y (mem_filter.mp hy).1 (mem_filter.mp hy).2).1)
    have m := missing (G:=G) B
    change B.card ≤ Y.card+1 at m
    omega
  · let R := B \ ports G B {p,q}
    let Y := R.filter (Good G)
    have sub : R⊆B := sdiff_subset
    have c := counts Y ((filter_subset _ _).trans sub) 1 (by
      intro y hy
      obtain ⟨yr,yh⟩ := mem_filter.mp hy
      have yb := sub yr
      have no (i : V) (hi : i∈({p,q}:Finset V)) (e : G.Adj i y) :=
        (mem_sdiff.mp yr).2 (mem_filter.mpr ⟨yb,i,hi,e⟩)
      simpa only [one_mul] using (cost y yb yh).2 (no p pp) (no q qq))
    have m := missing (G:=G) R
    change R.card≤Y.card+1 at m
    change 2*R.card+A.card≤_
    omega

end Graph189PrivateCut

open SimpleGraph Finset Graph189CutSides Graph189PrivateCut



theorem wowCase1Proof : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1]
  intro V _ _ _ G _ hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb
  classical
  obtain ⟨an,bn,ab,as_,bs,cover,cross⟩ := raw
  have cut : CutSides G A B {p,q} := ⟨an,bn,ab,as_,bs,cover,cross⟩
  have cp : Cap G := fun v => by simpa only [Nat.add_comm] using point v
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  have minimal (C D T) (c : CutSides G C D T) (h : T.card=2) : A.card ≤ C.card :=
    least C D T ⟨c.left_nonempty,c.right_nonempty,c.apart,c.left_cut,c.right_cut,c.cover,c.no_cross⟩ h
  have free (T : Finset V) (h : ¬∃x∈T,∀i∈({p,q}:Finset V),G.Adj x i) : Separate G T p q := by
    intro x hx pair
    apply h
    refine ⟨x,hx,fun i hi => ?_⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
    · exact pair.1
    · exact pair.2
  have sepA := free A fa
  have sepB := free B fb
  have total := Graph189SmallMixedPair.total cut sz
  intro _
  have a := small_left hc cp cut ne conn sepA sepB conA conB (minimal _ _ _ cut.swap sz) big lo
  by_cases b : B.card+1≤2*G.secondSmallestDegree
  · exact join hc cp cut ne conn sepA sepB conA conB twoA twoB minimal minimum lo a
      (by omega) (by omega) (by omega)
  have near := near_of_large hc cp cut ne conn sepA conA (by omega)
  obtain ⟨weight,nonports⟩ := count_large hc cp cut ne conn sepA near twoA minimal
  have lower := size_lower cut sepA twoA
  have parts := card_sdiff_add_card_eq_card (show Graph189SmallMixedPair.ports G B {p,q}⊆B from filter_subset _ _)
  exact join hc cp cut ne conn sepA sepB conA conB twoA twoB minimal minimum lo a
    (by omega) (by omega) (by omega)


theorem wowCase2Proof : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2]
  intro V _ _ _ G _ hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb
  classical
  obtain ⟨an,bn,ab,as_,bs,cover,cross⟩ := raw
  have cut : CutSides G A B {p,q} := ⟨an,bn,ab,as_,bs,cover,cross⟩
  have cp : Cap G := fun v => by simpa only [Nat.add_comm] using point v
  have sz : ({p,q}:Finset V).card=2 := by simp [ne]
  have minimal (C D T) (c : CutSides G C D T) (h : T.card=2) : A.card ≤ C.card :=
    least C D T ⟨c.left_nonempty,c.right_nonempty,c.apart,c.left_cut,c.right_cut,c.cover,c.no_cross⟩ h
  have free (T : Finset V) (h : ¬∃x∈T,∀i∈({p,q}:Finset V),G.Adj x i) : Separate G T p q := by
    intro x hx pair
    apply h
    refine ⟨x,hx,fun i hi => ?_⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
    · exact pair.1
    · exact pair.2
  have sepA := free A fa
  have sepB := free B fb
  have total := Graph189SmallMixedPair.total cut sz
  intro dirtyA dirtyB
  have clean_of {T : Finset V} (dis : Disjoint T {p,q}) (sep : Separate G T p q) (nr : Near G T p q) :
      Separate G T p q ∧ (∀x∈T,Good G x → G.dist p x=2 ∨ G.dist q x=2) ∧
      (∀x∈T,Good G x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2) := by
    have pos (i : V) (hi : i∈({p,q}:Finset V)) (x : V) (hx : x∈T) := dist_pos hc dis hx hi
    refine ⟨sep,?_,?_⟩
    · intro x hx h
      obtain ⟨u,v⟩ := nr x hx h
      have a := pos p (by simp) x hx
      have b := pos q (by simp) x hx
      by_contra! bad
      exact sep x hx ⟨(dist_eq_one_iff_adj.mp (by omega : G.dist p x=1)).symm,
        (dist_eq_one_iff_adj.mp (by omega : G.dist q x=1)).symm⟩
    · intro x hx h np nq
      obtain ⟨u,v⟩ := nr x hx h
      have a := pos p (by simp) x hx
      have b := pos q (by simp) x hx
      omega
  have a : A.card+1≤2*G.secondSmallestDegree := by
    by_contra! h
    exact dirtyB (clean_of bs sepB (near_of_large hc cp cut.swap ne conn sepB conB (by omega)))
  have b : B.card+1≤2*G.secondSmallestDegree := by
    by_contra! h
    exact dirtyA (clean_of as_ sepA (near_of_large hc cp cut ne conn sepA conA (by omega)))
  exact join hc cp cut ne conn sepA sepB conA conB twoA twoB minimal minimum lo a
    (by omega) (by omega) (by omega)


theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H4 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.main wowCase1Proof wowCase2Proof
