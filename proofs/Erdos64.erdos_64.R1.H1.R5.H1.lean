import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! Tutte barriers and the edge budget of their odd components. -/

open SimpleGraph Finset
open scoped Classical

namespace Barrier64

variable {V C : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def inc (A B : Finset V) : ℕ :=
  ∑ u ∈ A, ((G.neighborFinset u) ∩ B).card

private lemma inc_symm (A B : Finset V) : inc G A B = inc G B A := by
  classical
  have form (A B : Finset V) : inc G A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    apply sum_congr rfl
    intro u hu
    rw [sum_boole]
    congr 1
    ext v
    simp [and_comm]
  rw [form, form, sum_comm]
  simp_rw [G.adj_comm]

private lemma inc_split (A B : Finset V) :
    inc G A B + inc G A Bᶜ = ∑ u ∈ A, G.degree u := by
  classical
  unfold inc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [← card_neighborFinset_eq_degree]
  simpa only [sdiff_eq_inter_compl] using card_inter_add_card_sdiff (G.neighborFinset u) B

private lemma inc_boundary (A : Finset V) :
    inc G A Aᶜ = ∑ u ∈ A, ((G.neighborFinset u) \ A).card := by
  classical
  unfold inc
  apply sum_congr rfl
  intro u hu
  congr 1
  ext
  simp

private lemma inc_even (A : Finset V) : Even (inc G A A) := by
  classical
  let H := G.induce (A : Set V)
  have h (v : (A : Set V)) : H.degree v = ((G.neighborFinset v) ∩ A).card := by
    have hm := congrArg Finset.card (G.map_neighborFinset_induce (s := (A : Set V)) v)
    simp only [card_map, card_neighborFinset_eq_degree, toFinset_coe] at hm
    convert! hm using 1
    unfold H
    congr 1
    exact Subsingleton.elim _ _
  have he := H.sum_degrees_eq_twice_card_edges
  simp_rw [h] at he
  have hs : inc G A A = ∑ v : (A : Set V), ((G.neighborFinset v) ∩ A).card := by
    exact (Finset.sum_attach A (fun v ↦ ((G.neighborFinset v) ∩ A).card)).symm
  exact ⟨_, by rw [hs, he, two_mul]⟩

private lemma inc_mono {A B T : Finset V} (h : A ⊆ B) : inc G A T ≤ inc G B T :=
  sum_le_sum_of_subset_of_nonneg h (by simp)

private lemma inc_union [DecidableEq C] (P : Finset C) (F : C → Finset V) (T : Finset V)
    (hd : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (F a) (F b)) :
    inc G (P.biUnion F) T = ∑ c ∈ P, inc G (F c) T := by
  classical
  exact sum_biUnion (fun a ha b hb hn ↦ hd a ha b hb hn)

private lemma extract [DecidableEq C] (cubic : ∀ v, G.degree v = 3)
    (D T : Finset V) (hd : D ⊆ T) (hd4 : D.card = 4) (dense : 6 ≤ inc G D D)
    (P : Finset C) (F : C → Finset V) (gap : T.card ≤ P.card + 2)
    (oddF : ∀ c ∈ P, Odd (F c).card)
    (disj : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (F a) (F b))
    (outside : ∀ c ∈ P, F c ⊆ Tᶜ)
    (closed : ∀ c ∈ P, ∀ u ∈ F c, ∀ v, G.Adj u v → v ∈ F c ∨ v ∈ T) :
    (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
      (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) ∨
    ∃ T I : Finset V, ∃ z : ℕ, 4 ≤ T.card ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧
      T.card ≤ I.card + z + 2 ∧ 3 * I.card + 5 * z + 6 ≤ 3 * T.card := by
  classical
  apply or_iff_not_imp_left.mpr
  intro nocut
  have ht : 4 ≤ T.card := hd4 ▸ card_le_card hd
  have bound (c) (hc : c ∈ P) : inc G (F c) T = inc G (F c) (F c)ᶜ := by
    apply sum_congr rfl
    intro u hu
    congr 1
    ext v
    simp only [mem_inter, mem_neighborFinset, mem_compl]
    constructor
    · rintro ⟨ha, hv⟩
      exact ⟨ha, fun h ↦ (mem_compl.mp (outside c hc h)) hv⟩
    · rintro ⟨ha, hv⟩
      exact ⟨ha, (closed c hc u hu v ha).resolve_left hv⟩
  let A := P.filter (fun c ↦ (F c).card = 1)
  let B := P \ A
  let I := A.biUnion F
  have aP : A ⊆ P := filter_subset _ _
  have bP : B ⊆ P := sdiff_subset
  have single {c} (hc : c ∈ A) : (F c).card = 1 := (mem_filter.mp hc).2
  have hn {u} (hu : u ∈ I) {v} (ha : G.Adj u v) : v ∈ T := by
    obtain ⟨c,hc,huc⟩ := mem_biUnion.mp hu
    obtain ⟨w, hw⟩ := card_eq_one.mp (single hc)
    apply (closed c (aP hc) u huc v ha).resolve_left
    intro hvc
    rw [hw, mem_singleton] at huc hvc
    exact ha.ne (huc.trans hvc.symm)
  have io : I ⊆ Tᶜ := by
    intro u hu
    obtain ⟨c,hc,huc⟩ := mem_biUnion.mp hu
    exact outside c (aP hc) huc
  have ic : I.card = A.card := by
    rw [show I.card = ∑ c ∈ A, (F c).card from card_biUnion
      (fun a ha b hb hn ↦ disj a (aP ha) b (aP hb) hn), sum_congr rfl (fun _ h ↦ single h)]
    simp
  have split : B.card + A.card = P.card := card_sdiff_add_card_eq_card aP
  refine ⟨T,I,B.card,ht,fun u hu v hv h ↦ (mem_compl.mp (io hv)) (hn hu h),
    fun u hu v ha ↦ hn hu ha,by omega,?_⟩
  have costA : inc G I T = 3 * I.card := by
    unfold inc
    have h (u) (hu : u ∈ I) : G.neighborFinset u ⊆ T := fun v hv ↦ hn hu (by simpa using hv)
    rw [sum_congr rfl (fun u hu ↦ congrArg card (inter_eq_left.mpr (h u hu)))]
    simp [cubic, Nat.mul_comm]
  have costB (c) (hc : c ∈ B) : 5 ≤ inc G (F c) T := by
    have oc := oddF c (bP hc)
    have notone : (F c).card ≠ 1 := fun e ↦ (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨bP hc,e⟩)
    have big : 2 ≤ (F c).card := by obtain ⟨k,hk⟩ := oc; omega
    have hcB := card_le_card (outside c (bP hc))
    rw [card_compl] at hcB
    have htV := card_le_univ T
    have four : 4 ≤ inc G (F c) (F c)ᶜ := by
      by_contra! small
      apply nocut
      exact ⟨F c,big,by omega,by rw [← inc_boundary]; omega⟩
    obtain ⟨k,hk⟩ := inc_even G (F c)
    have eqn := inc_split G (F c) (F c)
    simp [cubic] at eqn
    rw [bound c (bP hc)]
    obtain ⟨j,hj⟩ := oc
    omega
  have cost : inc G I T + 5 * B.card ≤ inc G (P.biUnion F) T := by
    rw [inc_union G P F T disj, inc_union G A F T (fun a ha b hb h ↦ disj a (aP ha) b (aP hb) h)]
    have he := sum_sdiff aP (f := fun c ↦ inc G (F c) T)
    have hl := sum_le_sum costB
    simp only [sum_const, smul_eq_mul, Nat.mul_comm] at hl
    dsimp [B] at *
    omega
  have allout : P.biUnion F ⊆ Tᶜ := by
    intro u hu
    obtain ⟨c,hc,h⟩ := mem_biUnion.mp hu
    exact outside c hc h
  have hb := inc_mono G (T := T) allout
  rw [inc_symm G Tᶜ T] at hb
  have di : inc G D D ≤ inc G T T :=
    (inc_mono G (T := D) hd).trans (by rw [inc_symm G T D]; exact inc_mono G hd)
  have total := inc_split G T T
  simp [cubic] at total
  omega

end Barrier64

open Barrier64 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R5.H1 := by
  classical
  intro V G _ _ _ cubic fails
  obtain ⟨D,h⟩ := not_forall.mp fails
  obtain ⟨d4,h⟩ := Classical.not_imp.mp h
  obtain ⟨dense,fail⟩ := Classical.not_imp.mp h
  let R := {v : V // v ∉ D}
  let H : SimpleGraph R := G.induce {v | v ∉ D}
  have nom : ¬ ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M,hm⟩
    have h := Subgraph.isPerfectMatching_iff.mp hm
    choose f hf hfuniq using h
    let m (v : V) : V := if hv : v ∉ D then (f ⟨v,hv⟩).val else v
    apply fail
    refine ⟨m,fun v hv ↦ ?_⟩
    let x : R := ⟨v,hv⟩
    have ffx : f (f x) = x := (hfuniq (f x) x (hf x).symm).symm
    have fx := (f x).property
    change m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v
    have hm' : m v = (f x).val := dif_pos hv
    rw [hm']
    refine ⟨fx,M.adj_sub (hf x),?_⟩
    simpa only [m, dif_pos fx] using congrArg Subtype.val ffx
  obtain ⟨U,hu⟩ := not_forall.mp (fun all ↦ nom (H.tutte.mpr all))
  have viol := Classical.not_not.mp hu
  let Ksub := (⊤ : H.Subgraph).deleteVerts U
  let K := Ksub.coe
  let p : R ↪ V := Function.Embedding.subtype _
  let q : Ksub.verts ↪ V := (Function.Embedding.subtype _).trans p
  let T := D ∪ U.toFinset.map p
  let P := K.oddComponents.toFinset
  let F (c : K.ConnectedComponent) := c.supp.toFinset.map q
  have inU (x : R) : p x ∈ T ↔ x ∈ U := by
    change x.val ∈ D ∪ U.toFinset.map p ↔ _
    simp only [mem_union, x.property, false_or]
    exact (mem_map' p).trans (Set.mem_toFinset)
  have om (x : Ksub.verts) : x.val ∉ U := x.property.2
  have oq (x : Ksub.verts) : q x ∉ T := fun h ↦ om x ((inU x.val).mp h)
  have liftV {v : V} (hv : v ∉ T) : ∃ x : Ksub.verts, q x = v := by
    have hD : v ∉ D := fun h ↦ hv (mem_union_left _ h)
    let x : R := ⟨v,hD⟩
    exact ⟨⟨x,Set.mem_univ _,fun h ↦ hv ((inU x).mpr h)⟩,rfl⟩
  have cT : T.card = 4 + U.ncard := by
    have dis : Disjoint D (U.toFinset.map p) := by
      rw [Finset.disjoint_left]
      intro v hD hmap
      obtain ⟨x,_,rfl⟩ := mem_map.mp hmap
      exact x.property hD
    simp [T,card_union_of_disjoint dis,d4,Set.ncard_eq_toFinset_card']
  have cq : (univ.map q : Finset V) = Tᶜ := by
    ext v
    simp only [mem_map, mem_univ, true_and,mem_compl]
    exact ⟨fun ⟨x,h⟩ ↦ h ▸ oq x,liftV⟩
  have ord : Fintype.card Ksub.verts + T.card = Fintype.card V := by
    have a := congrArg card cq
    simp only [card_map,card_univ,card_compl] at a
    have := card_le_univ T
    omega
  have evenV := G.sum_degrees_eq_twice_card_edges
  simp [cubic] at evenV
  have parity := K.odd_ncard_oddComponents
  rw [Nat.card_eq_fintype_card] at parity
  have cP : P.card = K.oddComponents.ncard := by simp [P, Set.ncard_eq_toFinset_card']
  have gap : T.card ≤ P.card + 2 := by
    change U.ncard < K.oddComponents.ncard at viol
    rw [← cP] at parity viol
    simp only [Nat.odd_iff] at parity
    omega
  have fm (c : K.ConnectedComponent) (x : Ksub.verts) : q x ∈ F c ↔ x ∈ c.supp := by
    exact (mem_map' q).trans Set.mem_toFinset
  apply extract G cubic D T subset_union_left d4 dense P F gap
  · intro c hc
    have odd : c ∈ K.oddComponents := Set.mem_toFinset.mp hc
    change Odd c.supp.ncard at odd
    simpa [F, Set.ncard_eq_toFinset_card'] using odd
  · intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro v ha hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    exact hab (((a.mem_supp_iff x).mp (Set.mem_toFinset.mp hx)).symm.trans
      ((b.mem_supp_iff x).mp ((fm b x).mp hb)))
  · intro c _ v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact mem_compl.mpr (oq x)
  · intro c _ u hu v ha
    by_cases ht : v ∈ T
    · exact Or.inr ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,rfl⟩ := liftV ht
    apply Or.inl ((fm c y).mpr _)
    have edge : K.Adj x y := Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
      ⟨Set.mem_univ _,om x,Set.mem_univ _,om y,ha⟩)
    exact (c.mem_supp_iff y).mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj edge).symm.trans
      ((c.mem_supp_iff x).mp (Set.mem_toFinset.mp hx)))

