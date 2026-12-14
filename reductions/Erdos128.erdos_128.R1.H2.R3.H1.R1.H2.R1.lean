import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1
-- Credit: @Digital-ZEL

/-
# Sparse halves by local descent and a three-vertex extension test

Write E for the internal degree sum (twice the edge count).
The two remaining tasks only ask for a strict improvement over a given
expensive half. Neither assumes that half is a global minimum.

* H1 handles strict one-vertex local minima.
* H2 handles neutral moves. We can demand that every neutral exchange
  sends a vertex to one of no higher total degree, by a secondary
  extremization among all cheapest halves.
* Both branches exclude every core of size k-3 admitting six cheap
  candidates. Three of the six are independent, by the triangle-free
  Ramsey bound. Adding these costs at most six times the fee in E.

The Ramsey test is uniform in the order and core. For example at order 22
an independent eight-set with six outside vertices of fee at most three
already yields the desired eleven-set.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- Strict exchange gap. Find any cheaper set of the same size. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    ∀ S : Finset V, S.card = Fintype.card V / 2 →
    let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
    let E := fun A : Finset V => ∑ x ∈ A, d A x
    Fintype.card V ^ 2 < 25 * E S →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card →
      25 * (E A + 6 * p) ≤ Fintype.card V ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x < d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

/-- A neutral exchange exists, with total degree ordered on all ties. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    ∀ S : Finset V, S.card = Fintype.card V / 2 →
    let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
    let E := fun A : Finset V => ∑ x ∈ A, d A x
    Fintype.card V ^ 2 < 25 * E S →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card →
      25 * (E A + 6 * p) ≤ Fintype.card V ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x ≤ d (S.erase x) y ∧
      (d S x = d (S.erase x) y → G.degree y ≤ G.degree x)) →
    (∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

variable {V : Type} {G : SimpleGraph V} {L : Finset V}

lemma sixRamsey (tri : G.CliqueFree 3) (large : 6 ≤ L.card) :
    ∃ U ⊆ L, U.card = 3 ∧ ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j := by
  classical
  by_cases h : ∃ i ∈ L, 3 ≤ (L.filter (G.Adj i)).card
  · obtain ⟨v,_,n⟩ := h
    obtain ⟨U,sub,sz⟩ := exists_subset_card_eq n
    exact ⟨U,sub.trans (filter_subset _ _),sz,fun i hi j hj ij =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp (sub hi)).2,(mem_filter.mp (sub hj)).2,ij⟩)⟩
  push Not at h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  let R := (L \ L.filter (G.Adj v)).erase v
  have vl : v ∈ L \ L.filter (G.Adj v) := mem_sdiff.mpr ⟨hv,by simp⟩
  have r3 : 3 ≤ R.card := by
    have z := h v hv
    unfold R
    rw [card_erase_of_mem vl,card_sdiff_of_subset (show L.filter (G.Adj v) ⊆ L from filter_subset _ _)]
    omega
  obtain ⟨T,tr,t3⟩ := exists_subset_card_eq r3
  obtain ⟨x,hx,y,hy,ne,non⟩ : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! all
    exact tri T ⟨fun i hi j hj n => all i hi j hj n,t3⟩
  have prop (i : V) (hi : i ∈ T) : i ≠ v ∧ i ∈ L ∧ ¬ G.Adj v i := by
    obtain ⟨n,hs⟩ := mem_erase.mp (tr hi)
    obtain ⟨il,no⟩ := mem_sdiff.mp hs
    exact ⟨n,il,fun a => no (mem_filter.mpr ⟨il,a⟩)⟩
  obtain ⟨xv,xl,vx⟩ := prop x hx
  obtain ⟨yv,yl,vy⟩ := prop y hy
  refine ⟨{v,x,y},insert_subset hv (insert_subset xl (singleton_subset_iff.mpr yl)),by simp [Ne.symm xv,Ne.symm yv,ne],?_⟩
  have xv' : ¬ G.Adj x v := fun a => vx a.symm
  have yv' : ¬ G.Adj y v := fun a => vy a.symm
  have yx : ¬ G.Adj y x := fun a => non a.symm
  simp [vx,vy,non,xv',yv',yx]

lemma crossSymm (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ x ∈ B, (A.filter (G.Adj x)).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.adj_comm j i]

lemma expand (G : SimpleGraph V) {A U : Finset V} (sep : Disjoint U A)
    (free : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) :
    ∑ x ∈ U ∪ A, ((U ∪ A).filter (G.Adj x)).card =
    (∑ x ∈ A, (A.filter (G.Adj x)).card) + 2 * ∑ x ∈ U, (A.filter (G.Adj x)).card := by
  have z : (∑ i ∈ U, (U.filter (G.Adj i)).card) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [card_eq_zero,filter_eq_empty_iff]
    exact free i hi
  rw [sum_union sep,crossSymm G U (U ∪ A),crossSymm G A (U ∪ A),
    sum_union sep,sum_union sep,z,crossSymm G A U]
  omega

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  classical
  intro hs ht V _ G tri cap lo hi
  let k := Fintype.card V / 2
  let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
  let E := fun A : Finset V => ∑ x ∈ A, d A x
  let D := fun A : Finset V => ∑ x ∈ A, G.degree x
  let F := (univ : Finset V).powersetCard k
  have memF (S : Finset V) : S ∈ F ↔ S.card = k := by simp [F]
  obtain ⟨A,_,a⟩ := exists_subset_card_eq (s:=(univ : Finset V)) (n:=k)
    (by rw [card_univ]; unfold k; omega)
  obtain ⟨M,mf,m⟩ := exists_min_image F E ⟨A,(memF A).mpr a⟩
  let Q := F.filter fun S => E S = E M
  obtain ⟨S,sq,best⟩ := exists_max_image Q D ⟨M,mem_filter.mpr ⟨mf,rfl⟩⟩
  obtain ⟨sf,eq⟩ := mem_filter.mp sq
  have sk := (memF S).mp sf
  have optimal (U : Finset V) (u : U.card = S.card) : E S ≤ E U :=
    eq.le.trans (m U ((memF U).mpr (u.trans sk)))
  refine ⟨S,by rw [sk]; unfold k; omega,?_⟩
  change 25 * E S ≤ Fintype.card V ^ 2
  by_contra! large
  have few (C : Finset V) (p : ℕ) (sz : C.card + 3 = S.card)
      (fee : 25 * (E C + 6 * p) ≤ Fintype.card V ^ 2) :
      ((univ \ C).filter (fun x => d C x ≤ p)).card ≤ 5 := by
    by_contra! many
    obtain ⟨U,sub,u3,free⟩ := sixRamsey tri many
    have sep : Disjoint U C := disjoint_left.mpr fun _ h =>
      (mem_sdiff.mp (mem_filter.mp (sub h)).1).2
    have opt := optimal (U ∪ C) (by rw [card_union_of_disjoint sep,u3]; omega)
    have z : E (U ∪ C) = E C + 2 * (∑ x ∈ U, d C x) := expand G sep free
    have cheap := sum_le_sum (s:=U) (fun i hi => (mem_filter.mp (sub hi)).2)
    rw [sum_const,smul_eq_mul,u3] at cheap
    omega
  have stable (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) :
      d S x ≤ d (S.erase x) y ∧ (d S x = d (S.erase x) y → G.degree y ≤ G.degree x) := by
    let T := insert y (S.erase x)
    have out : y ∉ S.erase x := fun h => hy (mem_of_mem_erase h)
    have same : T.card = S.card := by
      rw [show T = insert y (S.erase x) from rfl,card_insert_of_notMem out,
        card_erase_of_mem hx,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)]
    have drop : E S = E (S.erase x) + 2 * d S x :=
      OMA.R_Erdos128_erdos_128_R1.deg_sum_erase G S hx
    have add : E T = E (S.erase x) + 2 * d (S.erase x) y := by
      have e : E T = E (T.erase y) + 2 * d T y :=
        OMA.R_Erdos128_erdos_128_R1.deg_sum_erase G T (mem_insert_self _ _)
      have self : d T y = d (S.erase x) y := by
        simp [d,T,filter_insert]
      rwa [self,show T.erase y = S.erase x from erase_insert out] at e
    have lower := optimal T same
    refine ⟨by omega,fun tie => ?_⟩
    have upper := best T (mem_filter.mpr ⟨(memF T).mpr (same.trans sk),by omega⟩)
    change D T ≤ D S at upper
    have first : D S = G.degree x + D (S.erase x) := (add_sum_erase S _ hx).symm
    have second : D T = G.degree y + D (S.erase x) := sum_insert out
    omega
  suffices cheaper : ∃ U : Finset V, U.card = S.card ∧ E U < E S by
    obtain ⟨U,u,l⟩ := cheaper
    exact (optimal U u).not_gt l
  by_cases tie : ∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y
  · exact ht V G tri cap lo hi S sk large few stable tie
  · apply hs V G tri cap lo hi S sk large few
    intro x hx y hy
    exact lt_of_le_of_ne (stable x hx y hy).1 (fun e => tie ⟨x,hx,y,hy,e⟩)

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1
