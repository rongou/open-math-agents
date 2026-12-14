import OMAReductions.R_Erdos64_erdos_64_R1_H1_R7
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

-- Credit: @longvvy

/-!
# Proof of `Erdos64.erdos_64.R1.H1.R7.H2`

In any finite cubic graph without 4-cycles or 8-cycles in which every vertex lies on
at least two distinct 5-cycles, every vertex sits inside a 7-vertex subdivided-K4 piece
and every port of a piece leads to a disjoint 7-vertex piece. Following ports in a
finite graph closes a cyclic chain of pairwise disjoint 7-vertex pieces.
-/

namespace OMA.E64R7H2

open SimpleGraph Finset

private def IsPiece {V : Type*} (G : SimpleGraph V) (a : Fin 7 ↪ V) : Prop :=
  G.Adj (a 0) (a 1) ∧ G.Adj (a 0) (a 2) ∧ G.Adj (a 0) (a 3) ∧
  G.Adj (a 1) (a 4) ∧ G.Adj (a 2) (a 5) ∧ G.Adj (a 3) (a 6) ∧
  G.Adj (a 4) (a 5) ∧ G.Adj (a 5) (a 6) ∧ G.Adj (a 6) (a 4)

private lemma cycle4_of_vertices {V : Type*} (G : SimpleGraph V)
    (v0 v1 v2 v3 : V)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e30 : G.Adj v3 v0) :
    cycleGraph 4 ⊑ G := by
  let f : Fin 4 → V := ![v0, v1, v2, v3]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij <;>
      first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  refine ⟨⟨f, ?_⟩, hinj⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [f]
  all_goals first
    | (exfalso; revert hij; decide)
    | exact e01 | exact e01.symm | exact e12 | exact e12.symm
    | exact e23 | exact e23.symm | exact e30 | exact e30.symm

private lemma no_c4 {V : Type*} (G : SimpleGraph V) (hc4 : ¬ cycleGraph 4 ⊑ G)
    (v0 v1 v2 v3 : V) (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e30 : G.Adj v3 v0) : False :=
  hc4 (cycle4_of_vertices G v0 v1 v2 v3 (G.ne_of_adj e01) h02 (G.ne_of_adj e30).symm
    (G.ne_of_adj e12) h13 (G.ne_of_adj e23) e01 e12 e23 e30)

private lemma cycle8_of_vertices {V : Type*} (G : SimpleGraph V)
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0) :
    cycleGraph 8 ⊑ G := by
  let l : List V := [v0, v1, v2, v3, v4, v5, v6, v7]
  let f : Fin 8 → V := fun i => l[i]
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  refine ⟨⟨f, ?_⟩, hinj⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [f, l]
  all_goals first
    | (exfalso; revert hij; decide)
    | exact e01 | exact e01.symm | exact e12 | exact e12.symm
    | exact e23 | exact e23.symm | exact e34 | exact e34.symm
    | exact e45 | exact e45.symm | exact e56 | exact e56.symm
    | exact e67 | exact e67.symm | exact e70 | exact e70.symm

private lemma no_c8 {V : Type*} (G : SimpleGraph V) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0) : False :=
  hc8 (cycle8_of_vertices G v0 v1 v2 v3 v4 v5 v6 v7 hnd e01 e12 e23 e34 e45 e56 e67 e70)

private lemma pentagon_vertices {V : Type*} (G : SimpleGraph V) (p : (cycleGraph 5).Copy G)
    {x : V} (hx : x ∈ Set.range p) :
    ∃ y1 y2 y3 y4 : V,
      x ≠ y1 ∧ x ≠ y2 ∧ x ≠ y3 ∧ x ≠ y4 ∧
      y1 ≠ y2 ∧ y1 ≠ y3 ∧ y1 ≠ y4 ∧ y2 ≠ y3 ∧ y2 ≠ y4 ∧ y3 ≠ y4 ∧
      G.Adj x y1 ∧ G.Adj y1 y2 ∧ G.Adj y2 y3 ∧ G.Adj y3 y4 ∧ G.Adj y4 x ∧
      Set.range p = ({x, y1, y2, y3, y4} : Set V) := by
  obtain ⟨i, rfl⟩ := hx
  refine ⟨p (i + 1), p (i + 2), p (i + 3), p (i + 4), ?_⟩
  have hne : ∀ a b : Fin 5, a ≠ b → p a ≠ p b := fun a b hab h => hab (p.injective h)
  refine ⟨hne i (i + 1) (by omega), hne i (i + 2) (by omega), hne i (i + 3) (by omega), hne i (i + 4) (by omega),
    hne (i + 1) (i + 2) (by omega), hne (i + 1) (i + 3) (by omega), hne (i + 1) (i + 4) (by omega),
    hne (i + 2) (i + 3) (by omega), hne (i + 2) (i + 4) (by omega), hne (i + 3) (i + 4) (by omega),
    p.toHom.map_adj (by fin_cases i <;> decide),
    p.toHom.map_adj (by fin_cases i <;> decide),
    p.toHom.map_adj (by fin_cases i <;> decide),
    p.toHom.map_adj (by fin_cases i <;> decide),
    p.toHom.map_adj (by fin_cases i <;> decide), ?_⟩
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩
    · exact ⟨i + 2, rfl⟩
    · exact ⟨i + 3, rfl⟩
    · exact ⟨i + 4, rfl⟩

private lemma adj_of_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b c : V} (hdeg : G.degree v = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    ∀ w : V, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr (by assumption)
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]), card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg, hcard])
  intro w hw
  have hmem : w ∈ ({a, b, c} : Finset V) := heq ▸ (G.mem_neighborFinset v w).mpr hw
  simpa [mem_insert, mem_singleton] using hmem

private lemma third_neighbor_of_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b : V} (hdeg : G.degree v = 3) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj v c := by
  have hcard : (G.neighborFinset v).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  have ha' : a ∈ ({x, y, z} : Finset V) := hset ▸ (G.mem_neighborFinset v a).mpr ha
  have hb' : b ∈ ({x, y, z} : Finset V) := hset ▸ (G.mem_neighborFinset v b).mpr hb
  have hx : G.Adj v x := (G.mem_neighborFinset v x).mp (hset ▸ by simp)
  have hy : G.Adj v y := (G.mem_neighborFinset v y).mp (hset ▸ by simp)
  have hz : G.Adj v z := (G.mem_neighborFinset v z).mp (hset ▸ by simp)
  simp only [mem_insert, mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨z, hxz.symm, hyz.symm, hz⟩
  · exact ⟨y, hxy.symm, hyz, hy⟩
  · exact ⟨z, hyz.symm, hxz.symm, hz⟩
  · exact absurd rfl hab
  · exact ⟨x, hxy, hxz, hx⟩
  · exact ⟨y, hyz, hxy.symm, hy⟩
  · exact ⟨x, hxz, hxy, hx⟩
  · exact absurd rfl hab

private lemma unique_third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b c d : V} (hdeg : G.degree v = 3) (hab : a ≠ b)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  rcases adj_of_deg3 G hdeg hab hca.symm hcb.symm ha hb hc d hd with rfl | rfl | rfl
  · exact absurd rfl hda
  · exact absurd rfl hdb
  · rfl

private lemma piece_mk {V : Type*} (G : SimpleGraph V) (v0 v1 v2 v3 v4 v5 v6 : V)
    (hnd : [v0, v1, v2, v3, v4, v5, v6].Nodup)
    (e01 : G.Adj v0 v1) (e02 : G.Adj v0 v2) (e03 : G.Adj v0 v3)
    (e14 : G.Adj v1 v4) (e25 : G.Adj v2 v5) (e36 : G.Adj v3 v6)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e64 : G.Adj v6 v4) :
    ∃ a : Fin 7 ↪ V, IsPiece G a ∧ a 1 = v1 := by
  let l : List V := [v0, v1, v2, v3, v4, v5, v6]
  let f : Fin 7 → V := fun i => l[i]
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  exact ⟨⟨f, hinj⟩, ⟨e01, e02, e03, e14, e25, e36, e45, e56, e64⟩, rfl⟩

private lemma posB_oriented {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {x a b u1 v1 u2 v2 w1 y1 y2 y3 y4 : V}
    (hnd7 : [x, a, b, u1, v1, u2, v2].Nodup)
    (exa : G.Adj x a) (exb : G.Adj x b)
    (eau1 : G.Adj a u1) (eu1v1 : G.Adj u1 v1) (ev1b : G.Adj v1 b)
    (eau2 : G.Adj a u2) (eu2v2 : G.Adj u2 v2) (ev2b : G.Adj v2 b)
    (ew1 : G.Adj u1 w1) (hw1a : w1 ≠ a) (hw1v1 : w1 ≠ v1)
    (hnu : ¬ G.Adj u1 u2) (hnv : ¬ G.Adj v1 v2)
    (hy_nd : [u1, y1, y2, y3, y4].Nodup)
    (ey1 : G.Adj u1 y1) (ey2 : G.Adj y1 y2) (ey3 : G.Adj y2 y3) (ey4 : G.Adj y3 y4) (ey0 : G.Adj y4 u1)
    (hq_ne : ({u1, y1, y2, y3, y4} : Set V) ≠ {x, a, u1, v1, b})
    (horient : (y1 = a ∧ y4 = v1) ∨ (y1 = a ∧ y4 = w1) ∨ (y1 = v1 ∧ y4 = w1)) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hnd7 hy_nd
  rcases hnd7 with ⟨⟨hxa, hxb, hxu1, hxv1, hxu2, hxv2⟩, ⟨hab, hau1, hav1, hau2, hav2⟩,
    ⟨hbu1, hbv1, hbu2, hbv2⟩, ⟨hu1v1, hu12, hu1v2⟩, ⟨hv1u2, hv12⟩, hu2v2⟩
  rcases hy_nd with ⟨⟨hy1, hy2, hy3, hy4⟩, ⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
  have ha_nbr : ∀ w, G.Adj a w → w = x ∨ w = u1 ∨ w = u2 :=
    adj_of_deg3 G (hcubic a) hxu1 hxu2 hu12 exa.symm eau1 eau2
  have hb_nbr : ∀ w, G.Adj b w → w = x ∨ w = v1 ∨ w = v2 :=
    adj_of_deg3 G (hcubic b) hxv1 hxv2 hv12 exb.symm ev1b.symm ev2b.symm
  have hw1_not : w1 ≠ x ∧ w1 ≠ b ∧ w1 ≠ u2 ∧ w1 ≠ v2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; subst w1
      exact no_c4 G hc4 x u1 v1 b hxv1 hbu1.symm ew1.symm eu1v1 ev1b exb.symm
    · intro h; subst w1
      rcases hb_nbr u1 ew1.symm with h' | h' | h' <;> grind
    · intro h; subst w1
      exact hnu ew1
    · intro h; subst w1
      exact no_c4 G hc4 u1 v2 b v1 hbu1.symm hv12.symm ew1 ev2b ev1b.symm eu1v1.symm
  rcases hw1_not with ⟨hw1x, hw1b, hw1u2, hw1v2⟩
  have hnxu2 : ¬ G.Adj x u2 := fun h => no_c4 G hc4 x u2 v2 b hxv2 hbu2.symm h eu2v2 ev2b exb.symm
  have hnxv1 : ¬ G.Adj x v1 := fun h => no_c4 G hc4 x a u1 v1 hxu1 hav1 exa eau1 eu1v1 h.symm
  have hnxv2 : ¬ G.Adj x v2 := fun h => no_c4 G hc4 x a u2 v2 hxu2 hav2 exa eau2 eu2v2 h.symm
  have hnbu2 : ¬ G.Adj b u2 := fun h => by rcases hb_nbr u2 h with h' | h' | h' <;> grind
  have hnau1 : ¬ G.Adj a v1 := fun h => by rcases ha_nbr v1 h with h' | h' | h' <;> grind
  have hnav2 : ¬ G.Adj a v2 := fun h => by rcases ha_nbr v2 h with h' | h' | h' <;> grind
  have hnbw1 : ¬ G.Adj b w1 := fun h => by rcases hb_nbr w1 h with h' | h' | h' <;> grind
  have hw1u1 : w1 ≠ u1 := (G.ne_of_adj ew1).symm
  have hnaw1 : ¬ G.Adj a w1 := fun h => by rcases ha_nbr w1 h with h' | h' | h' <;> grind
  rcases horient with ⟨hy1a, hy4v1⟩ | ⟨hy1a, hy4w1⟩ | ⟨hy1v1, hy4w1⟩
  · subst y1; subst y4
    rcases ha_nbr y2 ey2 with hy2x | hy2u1 | hy2u2
    · subst y2
      have hy3_not : y3 ≠ b := by
        intro h; subst y3
        apply hq_ne; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact no_c4 G hc4 x y3 v1 b hxv1 hy3_not ey3 ey4 ev1b exb.symm
    · exact absurd hy2u1.symm hy2
    · subst y2
      have hy3x : y3 ≠ x := fun h => hnxu2 (h ▸ ey3.symm)
      have hy3b : y3 ≠ b := fun h => hnbu2 (h ▸ ey3.symm)
      have hy3u2 : y3 ≠ u2 := (G.ne_of_adj ey3).symm
      have hy3v2 : y3 ≠ v2 := fun h => hnv (h ▸ ey4.symm)
      exact no_c8 G hc8 x a u1 v1 y3 u2 v2 b
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        exa eau1 eu1v1 ey4.symm ey3.symm eu2v2 ev2b exb.symm
  · subst y1; subst y4
    rcases ha_nbr y2 ey2 with hy2x | hy2u1 | hy2u2
    · subst y2
      have hy3b : y3 ≠ b := fun h => hnbw1 (h ▸ ey4)
      have hy3v1 : y3 ≠ v1 := fun h => hnxv1 (h ▸ ey3)
      have hy3u2 : y3 ≠ u2 := fun h => hnxu2 (h ▸ ey3)
      have hy3v2 : y3 ≠ v2 := fun h => hnxv2 (h ▸ ey3)
      exact no_c8 G hc8 x y3 w1 u1 a u2 v2 b
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        ey3 ey4 ew1.symm eau1.symm eau2 eu2v2 ev2b exb.symm
    · exact absurd hy2u1.symm hy2
    · subst y2
      have hy3x : y3 ≠ x := fun h => hnxu2 (h ▸ ey3.symm)
      have hy3b : y3 ≠ b := fun h => hnbu2 (h ▸ ey3.symm)
      have hy3u2 : y3 ≠ u2 := (G.ne_of_adj ey3).symm
      by_cases hy3v1 : y3 = v1
      · subst y3
        exact no_c8 G hc8 x a u1 w1 v1 u2 v2 b
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          exa eau1 ew1 ey4.symm ey3.symm eu2v2 ev2b exb.symm
      · by_cases hy3v2 : y3 = v2
        · subst y3
          exact no_c8 G hc8 x a u2 v2 w1 u1 v1 b
            (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
            exa eau2 eu2v2 ey4 ew1.symm eu1v1 ev1b exb.symm
        · exact no_c8 G hc8 x a u1 w1 y3 u2 v2 b
            (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
            exa eau1 ew1 ey4.symm ey3.symm eu2v2 ev2b exb.symm
  · subst y1; subst y4
    have hy2x : y2 ≠ x := fun h => hnxv1 (h ▸ ey2.symm)
    have hy2a : y2 ≠ a := fun h => hnau1 (h ▸ ey2.symm)
    have hy2v1 : y2 ≠ v1 := (G.ne_of_adj ey2).symm
    have hy2u2 : y2 ≠ u2 := fun h => no_c4 G hc4 v1 u2 a u1 hav1.symm hu12.symm (h ▸ ey2) eau2.symm eau1 eu1v1
    have hy2v2 : y2 ≠ v2 := fun h => hnv (h ▸ ey2)
    by_cases hy2b : y2 = b
    · subst y2
      rcases hb_nbr y3 ey3 with hy3x | hy3v2 | hy3v1
      · subst y3
        exact no_c4 G hc4 x a u1 w1 hxu1 hw1a.symm exa eau1 ew1 ey4.symm
      · exact absurd hy3v2 hy13.symm
      · subst y3
        exact no_c8 G hc8 x a u2 v2 w1 u1 v1 b
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          exa eau2 eu2v2 ey4 ew1.symm eu1v1 ev1b exb.symm
    · have hy3a : y3 ≠ a := fun h => hnaw1 (h ▸ ey4)
      have hy3b : y3 ≠ b := fun h => hnbw1 (h ▸ ey4)
      have hy3v1 : y3 ≠ v1 := hy13.symm
      have hy3y2 : y3 ≠ y2 := (G.ne_of_adj ey3).symm
      have hy3x : y3 ≠ x := by
        intro h; subst y3
        have h1 : y2 = w1 := unique_third_neighbor G (hcubic x) hab exa exb ey3.symm ey4
          hy2a hy2b hw1a hw1b
        exact hy24 h1
      exact no_c8 G hc8 x a u1 w1 y3 y2 v1 b
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        exa eau1 ew1 ey4.symm ey3.symm ey2.symm ev1b exb.symm

private lemma posB_piece {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hpent : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q)
    {x a b u1 v1 u2 v2 : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hxau1 : x ≠ u1) (hxv1 : x ≠ v1) (hau1 : a ≠ u1) (hav1 : a ≠ v1) (hbu1 : b ≠ u1) (hbv1 : b ≠ v1) (hu1v1 : u1 ≠ v1)
    (hxau2 : x ≠ u2) (hxv2 : x ≠ v2) (hau2 : a ≠ u2) (hav2 : a ≠ v2) (hbu2 : b ≠ u2) (hbv2 : b ≠ v2) (hu2v2 : u2 ≠ v2)
    (exa : G.Adj x a) (exb : G.Adj x b)
    (eau1 : G.Adj a u1) (eu1v1 : G.Adj u1 v1) (ev1b : G.Adj v1 b)
    (eau2 : G.Adj a u2) (eu2v2 : G.Adj u2 v2) (ev2b : G.Adj v2 b)
    (hne : ({x, a, u1, v1, b} : Set V) ≠ {x, a, u2, v2, b}) :
    ∃ P : Fin 7 ↪ V, IsPiece G P ∧ P 1 = x := by
  have hu12 : u1 ≠ u2 := by
    rintro rfl
    have hv12 : v1 ≠ v2 := by
      rintro rfl
      exact hne rfl
    exact no_c4 G hc4 u1 v1 b v2 hbu1.symm hv12 eu1v1 ev1b ev2b.symm eu2v2.symm
  have hv12 : v1 ≠ v2 := by
    rintro rfl
    exact no_c4 G hc4 v1 u1 a u2 hav1.symm hu12 eu1v1.symm eau1.symm eau2 eu2v2
  have hu1v2 : u1 ≠ v2 := by
    rintro rfl
    exact no_c4 G hc4 x a u1 b hxau1 hab exa eau1 ev2b exb.symm
  have hv1u2 : v1 ≠ u2 := by
    rintro rfl
    exact no_c4 G hc4 x a v1 b hxv1 hab exa eau2 ev1b exb.symm
  by_cases he_u : G.Adj u1 u2
  · exact piece_mk G b x v2 v1 a u2 u1
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
      exb.symm ev2b.symm ev1b.symm exa eu2v2.symm eu1v1.symm eau2 he_u.symm eau1.symm
  by_cases he_v : G.Adj v1 v2
  · exact piece_mk G a x u1 u2 b v1 v2
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
      exa.symm eau1 eau2 exb eu1v1 eu2v2 ev1b.symm he_v ev2b
  exfalso
  obtain ⟨q1, q2, hq1, hq2, hqne⟩ := hpent u1
  have hpick : ∃ q : (cycleGraph 5).Copy G, u1 ∈ Set.range q ∧ Set.range q ≠ {x, a, u1, v1, b} := by
    by_cases h1 : Set.range q1 = {x, a, u1, v1, b}
    · exact ⟨q2, hq2, fun h2 => hqne (h1.trans h2.symm)⟩
    · exact ⟨q1, hq1, h1⟩
  obtain ⟨q, hqu1, hq_diff⟩ := hpick
  obtain ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hy12, hy13, hy14, hy23, hy24, hy34,
    ey1, ey2, ey3, ey4, ey0, hqrange⟩ := pentagon_vertices G q hqu1
  obtain ⟨w1, hw1a, hw1v1, ew1⟩ := third_neighbor_of_deg3 G (hcubic u1) hav1 eau1.symm eu1v1
  have hu1_nbr : ∀ w, G.Adj u1 w → w = a ∨ w = v1 ∨ w = w1 :=
    adj_of_deg3 G (hcubic u1) hav1 hw1a.symm hw1v1.symm eau1.symm eu1v1 ew1
  have hnd7 : [x, a, b, u1, v1, u2, v2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind
  have hy_nd : [u1, y1, y2, y3, y4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind
  have hy_nd_rev : [u1, y4, y3, y2, y1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind
  have hq_ne' : ({u1, y1, y2, y3, y4} : Set V) ≠ {x, a, u1, v1, b} := hqrange ▸ hq_diff
  have hq_ne_rev : ({u1, y4, y3, y2, y1} : Set V) ≠ {x, a, u1, v1, b} := by
    convert hq_ne' using 2
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases hu1_nbr y1 ey1 with hy1a | hy1v1 | hy1w1 <;> rcases hu1_nbr y4 ey0.symm with hy4a | hy4v1 | hy4w1
  · exact hy14 (hy1a.trans hy4a.symm)
  · exact posB_oriented G hcubic hc4 hc8 hnd7 exa exb eau1 eu1v1 ev1b eau2 eu2v2 ev2b ew1 hw1a hw1v1
      he_u he_v hy_nd ey1 ey2 ey3 ey4 ey0 hq_ne' (Or.inl ⟨hy1a, hy4v1⟩)
  · exact posB_oriented G hcubic hc4 hc8 hnd7 exa exb eau1 eu1v1 ev1b eau2 eu2v2 ev2b ew1 hw1a hw1v1
      he_u he_v hy_nd ey1 ey2 ey3 ey4 ey0 hq_ne' (Or.inr (Or.inl ⟨hy1a, hy4w1⟩))
  · exact posB_oriented G hcubic hc4 hc8 hnd7 exa exb eau1 eu1v1 ev1b eau2 eu2v2 ev2b ew1 hw1a hw1v1
      he_u he_v hy_nd_rev ey0.symm ey4.symm ey3.symm ey2.symm ey1.symm hq_ne_rev (Or.inl ⟨hy4a, hy1v1⟩)
  · exact hy14 (hy1v1.trans hy4v1.symm)
  · exact posB_oriented G hcubic hc4 hc8 hnd7 exa exb eau1 eu1v1 ev1b eau2 eu2v2 ev2b ew1 hw1a hw1v1
      he_u he_v hy_nd ey1 ey2 ey3 ey4 ey0 hq_ne' (Or.inr (Or.inr ⟨hy1v1, hy4w1⟩))
  · exact posB_oriented G hcubic hc4 hc8 hnd7 exa exb eau1 eu1v1 ev1b eau2 eu2v2 ev2b ew1 hw1a hw1v1
      he_u he_v hy_nd_rev ey0.symm ey4.symm ey3.symm ey2.symm ey1.symm hq_ne_rev (Or.inr (Or.inl ⟨hy4a, hy1w1⟩))
  · exact posB_oriented G hcubic hc4 hc8 hnd7 exa exb eau1 eu1v1 ev1b eau2 eu2v2 ev2b ew1 hw1a hw1v1
      he_u he_v hy_nd_rev ey0.symm ey4.symm ey3.symm ey2.symm ey1.symm hq_ne_rev (Or.inr (Or.inr ⟨hy4v1, hy1w1⟩))
  · exact hy14 (hy1w1.trans hy4w1.symm)

private lemma posA_oriented {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {x a b c u v1 v2 w y1 y2 y3 y4 : V}
    (hnd7 : [x, a, b, c, u, v1, v2].Nodup)
    (exa : G.Adj x a) (exb : G.Adj x b) (exc : G.Adj x c)
    (eau : G.Adj a u) (euv1 : G.Adj u v1) (ev1b : G.Adj v1 b)
    (euv2 : G.Adj u v2) (ev2c : G.Adj v2 c)
    (ew : G.Adj b w) (hwx : w ≠ x) (hwv1 : w ≠ v1)
    (hnbc : ¬ G.Adj b c) (hnvv : ¬ G.Adj v1 v2)
    (hy_nd : [b, y1, y2, y3, y4].Nodup)
    (ey1 : G.Adj b y1) (ey2 : G.Adj y1 y2) (ey3 : G.Adj y2 y3) (ey4 : G.Adj y3 y4) (ey0 : G.Adj y4 b)
    (hq_ne : ({b, y1, y2, y3, y4} : Set V) ≠ {x, a, u, v1, b})
    (horient : (y1 = x ∧ y4 = v1) ∨ (y1 = x ∧ y4 = w) ∨ (y1 = v1 ∧ y4 = w)) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hnd7 hy_nd
  rcases hnd7 with ⟨⟨hxa, hxb, hxc, hxu, hxv1, hxv2⟩, ⟨hab, hac, hau, hav1, hav2⟩,
    ⟨hbc, hbu, hbv1, hbv2⟩, ⟨hcu, hcv1, hcv2⟩, ⟨huv1, huv2⟩, hv12⟩
  rcases hy_nd with ⟨⟨hy1, hy2, hy3, hy4⟩, ⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
  have hx_nbr : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c :=
    adj_of_deg3 G (hcubic x) hab hac hbc exa exb exc
  have hu_nbr : ∀ z, G.Adj u z → z = a ∨ z = v1 ∨ z = v2 :=
    adj_of_deg3 G (hcubic u) hav1 hav2 hv12 eau.symm euv1 euv2
  have hw_not : w ≠ a ∧ w ≠ c ∧ w ≠ u ∧ w ≠ v2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; subst w
      exact no_c4 G hc4 a u v1 b hav1 hbu.symm eau euv1 ev1b ew
    · intro h; subst w
      exact hnbc ew
    · intro h; subst w
      rcases hu_nbr b ew.symm with h' | h' | h' <;> grind
    · intro h; subst w
      exact no_c4 G hc4 x b v2 c hxv2 hbc exb ew ev2c exc.symm
  rcases hw_not with ⟨hwa, hwc, hwu, hwv2⟩
  have hnav1 : ¬ G.Adj a v1 := fun h => no_c4 G hc4 x a v1 b hxv1 hab exa h ev1b exb.symm
  have hnav2 : ¬ G.Adj a v2 := fun h => no_c4 G hc4 x a v2 c hxv2 hac exa h ev2c exc.symm
  have hncv1 : ¬ G.Adj c v1 := fun h => no_c4 G hc4 x c v1 b hxv1 hbc.symm exc h ev1b exb.symm
  have hnxv1 : ¬ G.Adj x v1 := fun h => no_c4 G hc4 x a u v1 hxu hav1 exa eau euv1 h.symm
  have hnaw : ¬ G.Adj a w := fun h => no_c4 G hc4 x a w b hwx.symm hab exa h ew.symm exb.symm
  have hnuw : ¬ G.Adj u w := fun h => by rcases hu_nbr w h with h' | h' | h' <;> grind
  have hncu : ¬ G.Adj c u := fun h => by rcases hu_nbr c h.symm with h' | h' | h' <;> grind
  rcases horient with ⟨hy1x, hy4v1⟩ | ⟨hy1x, hy4w⟩ | ⟨hy1v1, hy4w⟩
  · subst y1; subst y4
    rcases hx_nbr y2 ey2 with hy2a | hy2b | hy2c
    · subst y2
      have hy3c : y3 ≠ c := fun h => hncv1 (h ▸ ey4)
      have hy3u : y3 ≠ u := by
        intro h; subst y3
        apply hq_ne; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hy3v2 : y3 ≠ v2 := fun h => hnvv (h ▸ ey4.symm)
      exact no_c8 G hc8 x c v2 u a y3 v1 b
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        exc ev2c.symm euv2.symm eau.symm ey3 ey4 ev1b exb.symm
    · exact absurd hy2b.symm hy2
    · subst y2
      have hy3a : y3 ≠ a := fun h => hnav1 (h ▸ ey4)
      have hy3u : y3 ≠ u := fun h => hncu (h ▸ ey3)
      have hy3v2 : y3 ≠ v2 := fun h => hnvv (h ▸ ey4.symm)
      exact no_c8 G hc8 x a u v2 c y3 v1 b
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        exa eau euv2 ev2c ey3 ey4 ev1b exb.symm
  · subst y1; subst y4
    rcases hx_nbr y2 ey2 with hy2a | hy2b | hy2c
    · subst y2
      have hy3u : y3 ≠ u := fun h => hnuw (h ▸ ey4)
      have hy3v1 : y3 ≠ v1 := fun h => hnav1 (h ▸ ey3)
      have hy3v2 : y3 ≠ v2 := fun h => hnav2 (h ▸ ey3)
      have hy3c : y3 ≠ c := by
        intro h; subst y3
        exact no_c4 G hc4 x b w c hwx.symm hbc exb ew ey4.symm exc.symm
      exact no_c8 G hc8 x c v2 u a y3 w b
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        exc ev2c.symm euv2.symm eau.symm ey3 ey4 ew.symm exb.symm
    · exact absurd hy2b.symm hy2
    · subst y2
      by_cases hy3v2 : y3 = v2
      · subst y3
        exact no_c8 G hc8 x a u v1 b w v2 c
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          exa eau euv1 ev1b ew ey4.symm ev2c exc.symm
      · have hy3a : y3 ≠ a := fun h => hnaw (h ▸ ey4)
        have hy3u : y3 ≠ u := fun h => hnuw (h ▸ ey4)
        have hy3v1 : y3 ≠ v1 := fun h => hncv1 (h ▸ ey3)
        exact no_c8 G hc8 x a u v2 c y3 w b
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          exa eau euv2 ev2c ey3 ey4 ew.symm exb.symm
  · subst y1; subst y4
    by_cases hy2u : y2 = u
    · subst y2
      rcases hu_nbr y3 ey3 with hy3a | hy3v1 | hy3v2
      · exact hnaw (hy3a ▸ ey4)
      · exact absurd hy3v1.symm hy13
      · subst y3
        exact no_c8 G hc8 x a u v1 b w v2 c
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          exa eau euv1 ev1b ew ey4.symm ev2c exc.symm
    · have hy2x : y2 ≠ x := fun h => hnxv1 (h ▸ ey2.symm)
      have hy2a : y2 ≠ a := fun h => hnav1 (h ▸ ey2.symm)
      have hy3a : y3 ≠ a := fun h => hnaw (h ▸ ey4)
      have hy3u : y3 ≠ u := fun h => hnuw (h ▸ ey4)
      have hy3x : y3 ≠ x := by
        intro h; subst y3
        rcases hx_nbr w ey4 with h' | h' | h' <;> grind
      exact no_c8 G hc8 b x a u v1 y2 y3 w
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
        exb.symm exa eau euv1 ey2 ey3 ey4 ew.symm

private lemma posA_piece {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hpent : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q)
    {x a b c u1 v1 u2 v2 : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxau1 : x ≠ u1) (hxv1 : x ≠ v1) (hau1 : a ≠ u1) (hav1 : a ≠ v1) (hbu1 : b ≠ u1) (hbv1 : b ≠ v1) (hu1v1 : u1 ≠ v1)
    (hxau2 : x ≠ u2) (hxv2 : x ≠ v2) (hau2 : a ≠ u2) (hav2 : a ≠ v2) (hcu2 : c ≠ u2) (hcv2 : c ≠ v2) (hu2v2 : u2 ≠ v2)
    (exa : G.Adj x a) (exb : G.Adj x b) (exc : G.Adj x c)
    (eau1 : G.Adj a u1) (eu1v1 : G.Adj u1 v1) (ev1b : G.Adj v1 b)
    (eau2 : G.Adj a u2) (eu2v2 : G.Adj u2 v2) (ev2c : G.Adj v2 c) :
    ∃ P : Fin 7 ↪ V, IsPiece G P := by
  have hu : u1 = u2 := by
    by_contra hu12
    have hv1c : v1 ≠ c := by
      intro h; subst v1
      exact no_c4 G hc4 x a u1 c hxau1 hac exa eau1 eu1v1 exc.symm
    have hv2b : v2 ≠ b := by
      intro h; subst v2
      exact no_c4 G hc4 x a u2 b hxau2 hab exa eau2 eu2v2 exb.symm
    have hu1v2 : u1 ≠ v2 := by
      intro h; subst u1
      exact no_c4 G hc4 x a v2 c hxau1 hac exa eau1 ev2c exc.symm
    have hv1u2 : v1 ≠ u2 := by
      intro h; subst v1
      exact no_c4 G hc4 x a u2 b hxau2 hab exa eau2 ev1b exb.symm
    have hu1c : u1 ≠ c := by
      intro h; subst u1
      exact no_c4 G hc4 x c v1 b hxv1 hbc.symm exc eu1v1 ev1b exb.symm
    have hu2b : u2 ≠ b := by
      intro h; subst u2
      exact no_c4 G hc4 x b v2 c hxv2 hbc exb eu2v2 ev2c exc.symm
    have hv12 : v1 ≠ v2 := by
      intro h; subst v1
      exact no_c4 G hc4 x b v2 c hxv2 hbc exb ev1b.symm ev2c exc.symm
    exact no_c8 G hc8 x b v1 u1 a u2 v2 c
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
      exb ev1b.symm eu1v1.symm eau1.symm eau2 eu2v2 ev2c exc.symm
  subst hu
  have hv1c : v1 ≠ c := by
    intro h; subst v1
    exact no_c4 G hc4 x a u1 c hxau1 hac exa eau1 eu1v1 exc.symm
  have hv2b : v2 ≠ b := by
    intro h; subst v2
    exact no_c4 G hc4 x a u1 b hxau1 hab exa eau1 eu2v2 exb.symm
  have hv12 : v1 ≠ v2 := by
    intro h; subst v1
    exact no_c4 G hc4 x b v2 c hxv2 hbc exb ev1b.symm ev2c exc.symm
  by_cases he_bc : G.Adj b c
  · obtain ⟨P, hP, -⟩ := piece_mk G u1 a v1 v2 x b c
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
      eau1.symm eu1v1 eu2v2 exa.symm ev1b ev2c exb he_bc exc.symm
    exact ⟨P, hP⟩
  by_cases he_vv : G.Adj v1 v2
  · obtain ⟨P, hP, -⟩ := piece_mk G x a b c u1 v1 v2
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
      exa exb exc eau1 ev1b.symm ev2c.symm eu1v1 he_vv eu2v2.symm
    exact ⟨P, hP⟩
  exfalso
  obtain ⟨q1, q2, hq1, hq2, hqne⟩ := hpent b
  have hpick : ∃ q : (cycleGraph 5).Copy G, b ∈ Set.range q ∧ Set.range q ≠ {x, a, u1, v1, b} := by
    by_cases h1 : Set.range q1 = {x, a, u1, v1, b}
    · exact ⟨q2, hq2, fun h2 => hqne (h1.trans h2.symm)⟩
    · exact ⟨q1, hq1, h1⟩
  obtain ⟨q, hqb, hq_diff⟩ := hpick
  obtain ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hy12, hy13, hy14, hy23, hy24, hy34,
    ey1, ey2, ey3, ey4, ey0, hqrange⟩ := pentagon_vertices G q hqb
  obtain ⟨w, hwx, hwv1, ew⟩ := third_neighbor_of_deg3 G (hcubic b) hxv1 exb.symm ev1b.symm
  have hb_nbr : ∀ z, G.Adj b z → z = x ∨ z = v1 ∨ z = w :=
    adj_of_deg3 G (hcubic b) hxv1 hwx.symm hwv1.symm exb.symm ev1b.symm ew
  have hnd7 : [x, a, b, c, u1, v1, v2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind
  have hy_nd : [b, y1, y2, y3, y4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind
  have hy_nd_rev : [b, y4, y3, y2, y1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind
  have hq_ne' : ({b, y1, y2, y3, y4} : Set V) ≠ {x, a, u1, v1, b} := hqrange ▸ hq_diff
  have hq_ne_rev : ({b, y4, y3, y2, y1} : Set V) ≠ {x, a, u1, v1, b} := by
    convert hq_ne' using 2
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases hb_nbr y1 ey1 with hy1x | hy1v1 | hy1w <;> rcases hb_nbr y4 ey0.symm with hy4x | hy4v1 | hy4w
  · exact hy14 (hy1x.trans hy4x.symm)
  · exact posA_oriented G hcubic hc4 hc8 hnd7 exa exb exc eau1 eu1v1 ev1b eu2v2 ev2c ew hwx hwv1
      he_bc he_vv hy_nd ey1 ey2 ey3 ey4 ey0 hq_ne' (Or.inl ⟨hy1x, hy4v1⟩)
  · exact posA_oriented G hcubic hc4 hc8 hnd7 exa exb exc eau1 eu1v1 ev1b eu2v2 ev2c ew hwx hwv1
      he_bc he_vv hy_nd ey1 ey2 ey3 ey4 ey0 hq_ne' (Or.inr (Or.inl ⟨hy1x, hy4w⟩))
  · exact posA_oriented G hcubic hc4 hc8 hnd7 exa exb exc eau1 eu1v1 ev1b eu2v2 ev2c ew hwx hwv1
      he_bc he_vv hy_nd_rev ey0.symm ey4.symm ey3.symm ey2.symm ey1.symm hq_ne_rev (Or.inl ⟨hy4x, hy1v1⟩)
  · exact hy14 (hy1v1.trans hy4v1.symm)
  · exact posA_oriented G hcubic hc4 hc8 hnd7 exa exb exc eau1 eu1v1 ev1b eu2v2 ev2c ew hwx hwv1
      he_bc he_vv hy_nd ey1 ey2 ey3 ey4 ey0 hq_ne' (Or.inr (Or.inr ⟨hy1v1, hy4w⟩))
  · exact posA_oriented G hcubic hc4 hc8 hnd7 exa exb exc eau1 eu1v1 ev1b eu2v2 ev2c ew hwx hwv1
      he_bc he_vv hy_nd_rev ey0.symm ey4.symm ey3.symm ey2.symm ey1.symm hq_ne_rev (Or.inr (Or.inl ⟨hy4x, hy1w⟩))
  · exact posA_oriented G hcubic hc4 hc8 hnd7 exa exb exc eau1 eu1v1 ev1b eu2v2 ev2c ew hwx hwv1
      he_bc he_vv hy_nd_rev ey0.symm ey4.symm ey3.symm ey2.symm ey1.symm hq_ne_rev (Or.inr (Or.inr ⟨hy4v1, hy1w⟩))
  · exact hy14 (hy1w.trans hy4w.symm)

private lemma set5_swap {V : Type*} (x a m n b : V) :
    ({x, a, m, n, b} : Set V) = {x, b, n, m, a} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma piece_at_port_of_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hpent : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q)
    {x w : V} (hxw : G.Adj x w)
    (havoid : ∀ (y1 y2 y3 y4 : V), [x, y1, y2, y3, y4].Nodup →
      G.Adj x y1 → G.Adj y1 y2 → G.Adj y2 y3 → G.Adj y3 y4 → G.Adj y4 x → y1 ≠ w) :
    ∃ P : Fin 7 ↪ V, IsPiece G P ∧ P 1 = x := by
  have hcard : (G.neighborFinset x).card = 3 := by rw [G.card_neighborFinset_eq_degree, hcubic x]
  obtain ⟨v1, v2, v3, hv12, hv13, hv23, hset⟩ := Finset.card_eq_three.mp hcard
  have hwmem : w ∈ ({v1, v2, v3} : Finset V) := hset ▸ (G.mem_neighborFinset x w).mpr hxw
  have hv1 : G.Adj x v1 := (G.mem_neighborFinset x v1).mp (hset ▸ by simp)
  have hv2 : G.Adj x v2 := (G.mem_neighborFinset x v2).mp (hset ▸ by simp)
  have hv3 : G.Adj x v3 := (G.mem_neighborFinset x v3).mp (hset ▸ by simp)
  obtain ⟨a, b, hab, hwa, hwb, exa, exb, hnbr⟩ :
      ∃ a b : V, a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ G.Adj x a ∧ G.Adj x b ∧
        (∀ z, G.Adj x z → z = a ∨ z = b ∨ z = w) := by
    simp only [mem_insert, mem_singleton] at hwmem
    rcases hwmem with rfl | rfl | rfl
    · exact ⟨v2, v3, hv23, hv12.symm, hv13.symm, hv2, hv3,
        fun z hz => by rcases adj_of_deg3 G (hcubic x) hv23 hv12.symm hv13.symm hv2 hv3 hxw z hz with rfl | rfl | rfl <;> tauto⟩
    · exact ⟨v1, v3, hv13, hv12, hv23.symm, hv1, hv3,
        fun z hz => by rcases adj_of_deg3 G (hcubic x) hv13 hv12 hv23.symm hv1 hv3 hxw z hz with rfl | rfl | rfl <;> tauto⟩
    · exact ⟨v1, v2, hv12, hv13, hv23, hv1, hv2,
        fun z hz => by rcases adj_of_deg3 G (hcubic x) hv12 hv13 hv23 hv1 hv2 hxw z hz with rfl | rfl | rfl <;> tauto⟩
  obtain ⟨p1, p2, hp1, hp2, hpne⟩ := hpent x
  obtain ⟨u1, m1, n1, v1', hx_u1, hx_m1, hx_n1, hx_v1, hu1_m1, hu1_n1, hu1_v1, hm1_n1, hm1_v1, hn1_v1,
    e1a, e1b, e1c, e1d, e1e, hr1⟩ := pentagon_vertices G p1 hp1
  obtain ⟨u2, m2, n2, v2', hx_u2, hx_m2, hx_n2, hx_v2, hu2_m2, hu2_n2, hu2_v2, hm2_n2, hm2_v2, hn2_v2,
    e2a, e2b, e2c, e2d, e2e, hr2⟩ := pentagon_vertices G p2 hp2
  have hu1w : u1 ≠ w := havoid u1 m1 n1 v1'
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    e1a e1b e1c e1d e1e
  have hv1w : v1' ≠ w := havoid v1' n1 m1 u1
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    e1e.symm e1d.symm e1c.symm e1b.symm e1a.symm
  have hu2w : u2 ≠ w := havoid u2 m2 n2 v2'
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    e2a e2b e2c e2d e2e
  have hv2w : v2' ≠ w := havoid v2' n2 m2 u2
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    e2e.symm e2d.symm e2c.symm e2b.symm e2a.symm
  have h1pair : (u1 = a ∧ v1' = b) ∨ (u1 = b ∧ v1' = a) := by
    rcases hnbr u1 e1a with rfl | rfl | rfl <;> rcases hnbr v1' e1e.symm with rfl | rfl | rfl
    · exact absurd rfl hu1_v1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hv1w
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hu1_v1
    · exact absurd rfl hv1w
    · exact absurd rfl hu1w
    · exact absurd rfl hu1w
    · exact absurd rfl hu1w
  have h2pair : (u2 = a ∧ v2' = b) ∨ (u2 = b ∧ v2' = a) := by
    rcases hnbr u2 e2a with rfl | rfl | rfl <;> rcases hnbr v2' e2e.symm with rfl | rfl | rfl
    · exact absurd rfl hu2_v2
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hv2w
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hu2_v2
    · exact absurd rfl hv2w
    · exact absurd rfl hu2w
    · exact absurd rfl hu2w
    · exact absurd rfl hu2w
  rcases h1pair with ⟨hu1a, hv1b⟩ | ⟨hu1b, hv1a⟩
  · subst u1; subst v1'
    rcases h2pair with ⟨hu2a, hv2b⟩ | ⟨hu2b, hv2a⟩
    · subst u2; subst v2'
      exact posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exb) hab
        hx_m1 hx_n1 hu1_m1 hu1_n1 hm1_v1.symm hn1_v1.symm hm1_n1
        hx_m2 hx_n2 hu2_m2 hu2_n2 hm2_v2.symm hn2_v2.symm hm2_n2
        exa exb e1b e1c e1d e2b e2c e2d (by rw [← hr1, ← hr2]; exact hpne)
    · subst u2; subst v2'
      exact posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exb) hab
        hx_m1 hx_n1 hu1_m1 hu1_n1 hm1_v1.symm hn1_v1.symm hm1_n1
        hx_n2 hx_m2 hn2_v2.symm hm2_v2.symm hu2_n2 hu2_m2 hm2_n2.symm
        exa exb e1b e1c e1d e2d.symm e2c.symm e2b.symm (by
          rw [set5_swap x a n2 m2 b, ← hr1, ← hr2]; exact hpne)
  · subst u1; subst v1'
    rcases h2pair with ⟨hu2a, hv2b⟩ | ⟨hu2b, hv2a⟩
    · subst u2; subst v2'
      exact posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exb) hab
        hx_n1 hx_m1 hn1_v1.symm hm1_v1.symm hu1_n1 hu1_m1 hm1_n1.symm
        hx_m2 hx_n2 hu2_m2 hu2_n2 hm2_v2.symm hn2_v2.symm hm2_n2
        exa exb e1d.symm e1c.symm e1b.symm e2b e2c e2d (by
          rw [set5_swap x a n1 m1 b, ← hr1, ← hr2]; exact hpne)
    · subst u2; subst v2'
      exact posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exb) hab
        hx_n1 hx_m1 hn1_v1.symm hm1_v1.symm hu1_n1 hu1_m1 hm1_n1.symm
        hx_n2 hx_m2 hn2_v2.symm hm2_v2.symm hu2_n2 hu2_m2 hm2_n2.symm
        exa exb e1d.symm e1c.symm e1b.symm e2d.symm e2c.symm e2b.symm (by
          rw [set5_swap x a n1 m1 b, set5_swap x a n2 m2 b, ← hr1, ← hr2]; exact hpne)

private lemma pentagon_of_deg3 {V : Type*} (G : SimpleGraph V)
    {x a b c : V} (hnbr : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c)
    (p : (cycleGraph 5).Copy G) (hp : x ∈ Set.range p) :
    (∃ m n : V, x ≠ m ∧ x ≠ n ∧ a ≠ m ∧ a ≠ n ∧ b ≠ m ∧ b ≠ n ∧ m ≠ n ∧
      G.Adj a m ∧ G.Adj m n ∧ G.Adj n b ∧ Set.range p = {x, a, m, n, b}) ∨
    (∃ m n : V, x ≠ m ∧ x ≠ n ∧ a ≠ m ∧ a ≠ n ∧ c ≠ m ∧ c ≠ n ∧ m ≠ n ∧
      G.Adj a m ∧ G.Adj m n ∧ G.Adj n c ∧ Set.range p = {x, a, m, n, c}) ∨
    (∃ m n : V, x ≠ m ∧ x ≠ n ∧ b ≠ m ∧ b ≠ n ∧ c ≠ m ∧ c ≠ n ∧ m ≠ n ∧
      G.Adj b m ∧ G.Adj m n ∧ G.Adj n c ∧ Set.range p = {x, b, m, n, c}) := by
  obtain ⟨u, m, n, v, hxu, hxm, hxn, hxv, hum, hun, huv, hmn, hmv, hnv,
    ea, eb, ec, ed, ee, hr⟩ := pentagon_vertices G p hp
  rcases hnbr u ea with rfl | rfl | rfl <;> rcases hnbr v ee.symm with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨m, n, hxm, hxn, hum, hun, hmv.symm, hnv.symm, hmn, eb, ec, ed, hr⟩
  · exact Or.inr (Or.inl ⟨m, n, hxm, hxn, hum, hun, hmv.symm, hnv.symm, hmn, eb, ec, ed, hr⟩)
  · exact Or.inl ⟨n, m, hxn, hxm, hnv.symm, hmv.symm, hun, hum, hmn.symm, ed.symm, ec.symm, eb.symm,
      hr.trans (set5_swap x _ m n _)⟩
  · exact absurd rfl huv
  · exact Or.inr (Or.inr ⟨m, n, hxm, hxn, hum, hun, hmv.symm, hnv.symm, hmn, eb, ec, ed, hr⟩)
  · exact Or.inr (Or.inl ⟨n, m, hxn, hxm, hnv.symm, hmv.symm, hun, hum, hmn.symm, ed.symm, ec.symm, eb.symm,
      hr.trans (set5_swap x _ m n _)⟩)
  · exact Or.inr (Or.inr ⟨n, m, hxn, hxm, hnv.symm, hmv.symm, hun, hum, hmn.symm, ed.symm, ec.symm, eb.symm,
      hr.trans (set5_swap x _ m n _)⟩)
  · exact absurd rfl huv

private lemma exists_piece_of_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hpent : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q)
    (x : V) : ∃ P : Fin 7 ↪ V, IsPiece G P := by
  have hcard : (G.neighborFinset x).card = 3 := by rw [G.card_neighborFinset_eq_degree, hcubic x]
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
  have exa : G.Adj x a := (G.mem_neighborFinset x a).mp (hset ▸ by simp)
  have exb : G.Adj x b := (G.mem_neighborFinset x b).mp (hset ▸ by simp)
  have exc : G.Adj x c := (G.mem_neighborFinset x c).mp (hset ▸ by simp)
  have hnbr : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c :=
    adj_of_deg3 G (hcubic x) hab hac hbc exa exb exc
  obtain ⟨p1, p2, hp1, hp2, hpne⟩ := hpent x
  rcases pentagon_of_deg3 G hnbr p1 hp1 with
    ⟨m1, n1, hxm1, hxn1, ham1, han1, hbm1, hbn1, hmn1, e1b, e1c, e1d, hr1⟩ |
    ⟨m1, n1, hxm1, hxn1, ham1, han1, hcm1, hcn1, hmn1, e1b, e1c, e1d, hr1⟩ |
    ⟨m1, n1, hxm1, hxn1, hbm1, hbn1, hcm1, hcn1, hmn1, e1b, e1c, e1d, hr1⟩ <;>
  rcases pentagon_of_deg3 G hnbr p2 hp2 with
    ⟨m2, n2, hxm2, hxn2, ham2, han2, hbm2, hbn2, hmn2, e2b, e2c, e2d, hr2⟩ |
    ⟨m2, n2, hxm2, hxn2, ham2, han2, hcm2, hcn2, hmn2, e2b, e2c, e2d, hr2⟩ |
    ⟨m2, n2, hxm2, hxn2, hbm2, hbn2, hcm2, hcn2, hmn2, e2b, e2c, e2d, hr2⟩
  · obtain ⟨P, hP, -⟩ := posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exb) hab
      hxm1 hxn1 ham1 han1 hbm1 hbn1 hmn1 hxm2 hxn2 ham2 han2 hbm2 hbn2 hmn2
      exa exb e1b e1c e1d e2b e2c e2d (by rw [← hr1, ← hr2]; exact hpne)
    exact ⟨P, hP⟩
  · exact posA_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exb) (G.ne_of_adj exc) hab hac hbc
      hxm1 hxn1 ham1 han1 hbm1 hbn1 hmn1 hxm2 hxn2 ham2 han2 hcm2 hcn2 hmn2
      exa exb exc e1b e1c e1d e2b e2c e2d
  · exact posA_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exb) (G.ne_of_adj exa) (G.ne_of_adj exc) hab.symm hbc hac
      hxn1 hxm1 hbn1 hbm1 han1 ham1 hmn1.symm hxm2 hxn2 hbm2 hbn2 hcm2 hcn2 hmn2
      exb exa exc e1d.symm e1c.symm e1b.symm e2b e2c e2d
  · exact posA_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exc) (G.ne_of_adj exb) hac hab hbc.symm
      hxm1 hxn1 ham1 han1 hcm1 hcn1 hmn1 hxm2 hxn2 ham2 han2 hbm2 hbn2 hmn2
      exa exc exb e1b e1c e1d e2b e2c e2d
  · obtain ⟨P, hP, -⟩ := posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exa) (G.ne_of_adj exc) hac
      hxm1 hxn1 ham1 han1 hcm1 hcn1 hmn1 hxm2 hxn2 ham2 han2 hcm2 hcn2 hmn2
      exa exc e1b e1c e1d e2b e2c e2d (by rw [← hr1, ← hr2]; exact hpne)
    exact ⟨P, hP⟩
  · exact posA_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exc) (G.ne_of_adj exa) (G.ne_of_adj exb) hac.symm hbc.symm hab
      hxn1 hxm1 hcn1 hcm1 han1 ham1 hmn1.symm hxn2 hxm2 hcn2 hcm2 hbn2 hbm2 hmn2.symm
      exc exa exb e1d.symm e1c.symm e1b.symm e2d.symm e2c.symm e2b.symm
  · exact posA_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exb) (G.ne_of_adj exc) (G.ne_of_adj exa) hbc hab.symm hac.symm
      hxm1 hxn1 hbm1 hbn1 hcm1 hcn1 hmn1 hxn2 hxm2 hbn2 hbm2 han2 ham2 hmn2.symm
      exb exc exa e1b e1c e1d e2d.symm e2c.symm e2b.symm
  · exact posA_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exc) (G.ne_of_adj exb) (G.ne_of_adj exa) hbc.symm hac.symm hab.symm
      hxn1 hxm1 hcn1 hcm1 hbn1 hbm1 hmn1.symm hxn2 hxm2 hcn2 hcm2 han2 ham2 hmn2.symm
      exc exb exa e1d.symm e1c.symm e1b.symm e2d.symm e2c.symm e2b.symm
  · obtain ⟨P, hP, -⟩ := posB_piece G hcubic hc4 hc8 hpent (G.ne_of_adj exb) (G.ne_of_adj exc) hbc
      hxm1 hxn1 hbm1 hbn1 hcm1 hcn1 hmn1 hxm2 hxn2 hbm2 hbn2 hcm2 hcn2 hmn2
      exb exc e1b e1c e1d e2b e2c e2d (by rw [← hr1, ← hr2]; exact hpne)
    exact ⟨P, hP⟩

private lemma piece_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hpent : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q)
    (S : Fin 7 ↪ V) (hS : IsPiece G S) :
    ∃ T : Fin 7 ↪ V, IsPiece G T ∧ G.Adj (S 2) (T 1) ∧ T 1 ∉ Set.range S := by
  have hne : ∀ i j : Fin 7, i ≠ j → S i ≠ S j := fun i j hij h => hij (S.injective h)
  obtain ⟨e01, e02, e03, e14, e25, e36, e45, e56, e64⟩ := hS
  obtain ⟨p, hp0, hp5, ep⟩ := third_neighbor_of_deg3 G (hcubic (S 2)) (hne 0 5 (by decide)) e02.symm e25
  have hs0_nbr : ∀ z, G.Adj (S 0) z → z = S 1 ∨ z = S 2 ∨ z = S 3 :=
    adj_of_deg3 G (hcubic (S 0)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide)) e01 e02 e03
  have hs4_nbr : ∀ z, G.Adj (S 4) z → z = S 1 ∨ z = S 5 ∨ z = S 6 :=
    adj_of_deg3 G (hcubic (S 4)) (hne 1 5 (by decide)) (hne 1 6 (by decide)) (hne 5 6 (by decide)) e14.symm e45 e64.symm
  have hs5_nbr : ∀ z, G.Adj (S 5) z → z = S 2 ∨ z = S 4 ∨ z = S 6 :=
    adj_of_deg3 G (hcubic (S 5)) (hne 2 4 (by decide)) (hne 2 6 (by decide)) (hne 4 6 (by decide)) e25.symm e45.symm e56
  have hs6_nbr : ∀ z, G.Adj (S 6) z → z = S 3 ∨ z = S 4 ∨ z = S 5 :=
    adj_of_deg3 G (hcubic (S 6)) (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide)) e36.symm e64 e56.symm
  have hp_not_in : p ∉ Set.range S := by
    rintro ⟨i, rfl⟩
    fin_cases i
    · exact hp0 rfl
    · exact no_c4 G hc4 (S 1) (S 4) (S 5) (S 2) (hne 1 5 (by decide)) (hne 4 2 (by decide)) e14 e45 e25.symm ep
    · exact G.loopless.irrefl (S 2) ep
    · exact no_c4 G hc4 (S 3) (S 6) (S 5) (S 2) (hne 3 5 (by decide)) (hne 6 2 (by decide)) e36 e56.symm e25.symm ep
    · rcases hs4_nbr (S 2) ep.symm with h | h | h
      · exact hne 2 1 (by decide) h
      · exact hne 2 5 (by decide) h
      · exact hne 2 6 (by decide) h
    · exact hp5 rfl
    · rcases hs6_nbr (S 2) ep.symm with h | h | h
      · exact hne 2 3 (by decide) h
      · exact hne 2 4 (by decide) h
      · exact hne 2 5 (by decide) h
  have hp_not_S : ∀ i : Fin 7, p ≠ S i := fun i h => hp_not_in ⟨i, h.symm⟩
  have hS_not_adj_p : ∀ i ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)), ¬ G.Adj (S i) p := by
    intro i hi hadj
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hs0_nbr p hadj with h | h | h
      · exact hp_not_S 1 h
      · exact hp_not_S 2 h
      · exact hp_not_S 3 h
    · exact no_c4 G hc4 p (S 2) (S 0) (S 1) (hp_not_S 0) (hne 2 1 (by decide)) ep.symm e02.symm e01 hadj
    · exact no_c4 G hc4 p (S 2) (S 0) (S 3) (hp_not_S 0) (hne 2 3 (by decide)) ep.symm e02.symm e03 hadj
    · rcases hs4_nbr p hadj with h | h | h
      · exact hp_not_S 1 h
      · exact hp_not_S 5 h
      · exact hp_not_S 6 h
    · rcases hs5_nbr p hadj with h | h | h
      · exact hp_not_S 2 h
      · exact hp_not_S 4 h
      · exact hp_not_S 6 h
    · rcases hs6_nbr p hadj with h | h | h
      · exact hp_not_S 3 h
      · exact hp_not_S 4 h
      · exact hp_not_S 5 h
  have havoid : ∀ y1 y2 y3 y4 : V,
      [p, y1, y2, y3, y4].Nodup →
      G.Adj p y1 → G.Adj y1 y2 → G.Adj y2 y3 → G.Adj y3 y4 → G.Adj y4 p →
      y1 ≠ S 2 := by
    intro y1 y2 y3 y4 hynd ey1 ey2 ey3 ey4 ey0 hy1
    subst y1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true, ← ne_eq] at hynd
    rcases hynd with ⟨⟨hy1, hy2, hy3, hy4⟩, ⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
    rcases adj_of_deg3 G (hcubic (S 2)) (hne 0 5 (by decide)) hp0.symm hp5.symm e02.symm e25 ep y2 ey2 with hy20 | hy25 | hy2p
    · subst y2
      rcases hs0_nbr y3 ey3 with hy31 | hy32 | hy33
      · subst y3
        have hy4S : ∀ i : Fin 7, y4 ≠ S i := by
          intro i hi; subst y4
          fin_cases i
          · exact hy24 rfl
          · exact hy34 rfl
          · exact hy14 rfl
          · exact hS_not_adj_p 3 (by simp) ey0
          · exact hS_not_adj_p 4 (by simp) ey0
          · exact hS_not_adj_p 5 (by simp) ey0
          · exact hS_not_adj_p 6 (by simp) ey0
        exact no_c8 G hc8 p (S 2) (S 5) (S 6) (S 3) (S 0) (S 1) y4
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          ep.symm e25 e56 e36.symm e03.symm e01 ey4 ey0
      · exact absurd hy32.symm hy13
      · subst y3
        have hy4S : ∀ i : Fin 7, y4 ≠ S i := by
          intro i hi; subst y4
          fin_cases i
          · exact hy24 rfl
          · exact hS_not_adj_p 1 (by simp) ey0
          · exact hy14 rfl
          · exact hy34 rfl
          · exact hS_not_adj_p 4 (by simp) ey0
          · exact hS_not_adj_p 5 (by simp) ey0
          · exact hS_not_adj_p 6 (by simp) ey0
        exact no_c8 G hc8 p (S 2) (S 5) (S 4) (S 1) (S 0) (S 3) y4
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
          ep.symm e25 e45.symm e14.symm e01.symm e03 ey4 ey0
    · subst y2
      rcases hs5_nbr y3 ey3 with hy32 | hy34' | hy36
      · exact absurd hy32.symm hy13
      · subst y3
        rcases hs4_nbr y4 ey4 with hy41 | hy45 | hy46
        · exact hS_not_adj_p 1 (by simp) (hy41 ▸ ey0)
        · exact absurd hy45.symm hy24
        · exact hS_not_adj_p 6 (by simp) (hy46 ▸ ey0)
      · subst y3
        rcases hs6_nbr y4 ey4 with hy43 | hy44 | hy45
        · exact hS_not_adj_p 3 (by simp) (hy43 ▸ ey0)
        · exact hS_not_adj_p 4 (by simp) (hy44 ▸ ey0)
        · exact absurd hy45.symm hy24
    · exact absurd hy2p.symm hy2
  obtain ⟨T, hT, hT1⟩ := piece_at_port_of_avoid G hcubic hc4 hc8 hpent ep.symm havoid
  exact ⟨T, hT, hT1 ▸ ep, hT1 ▸ hp_not_in⟩

private lemma no_triangle_on_non_tri {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) (hc4 : ¬ cycleGraph 4 ⊑ G)
    (A : Fin 7 ↪ V) (hA : IsPiece G A) :
    (∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), ¬ ∃ u v : V, G.Adj (A i) u ∧ G.Adj (A i) v ∧ G.Adj u v) ∧
    (∀ u v : V, G.Adj (A 4) u → G.Adj (A 4) v → G.Adj u v → (u = A 5 ∧ v = A 6) ∨ (u = A 6 ∧ v = A 5)) ∧
    (∀ u v : V, G.Adj (A 5) u → G.Adj (A 5) v → G.Adj u v → (u = A 4 ∧ v = A 6) ∨ (u = A 6 ∧ v = A 4)) ∧
    (∀ u v : V, G.Adj (A 6) u → G.Adj (A 6) v → G.Adj u v → (u = A 4 ∧ v = A 5) ∨ (u = A 5 ∧ v = A 4)) := by
  have hne : ∀ i j : Fin 7, i ≠ j → A i ≠ A j := fun i j hij h => hij (A.injective h)
  obtain ⟨e01, e02, e03, e14, e25, e36, e45, e56, e64⟩ := hA
  have hn0 : ∀ z, G.Adj (A 0) z → z = A 1 ∨ z = A 2 ∨ z = A 3 :=
    adj_of_deg3 G (hcubic (A 0)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide)) e01 e02 e03
  have hn4 : ∀ z, G.Adj (A 4) z → z = A 1 ∨ z = A 5 ∨ z = A 6 :=
    adj_of_deg3 G (hcubic (A 4)) (hne 1 5 (by decide)) (hne 1 6 (by decide)) (hne 5 6 (by decide)) e14.symm e45 e64.symm
  have hn5 : ∀ z, G.Adj (A 5) z → z = A 2 ∨ z = A 4 ∨ z = A 6 :=
    adj_of_deg3 G (hcubic (A 5)) (hne 2 4 (by decide)) (hne 2 6 (by decide)) (hne 4 6 (by decide)) e25.symm e45.symm e56
  have hn6 : ∀ z, G.Adj (A 6) z → z = A 3 ∨ z = A 4 ∨ z = A 5 :=
    adj_of_deg3 G (hcubic (A 6)) (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide)) e36.symm e64 e56.symm
  have hn12 : ¬ G.Adj (A 1) (A 2) := fun h => no_c4 G hc4 (A 1) (A 4) (A 5) (A 2) (hne 1 5 (by decide)) (hne 4 2 (by decide)) e14 e45 e25.symm h.symm
  have hn13 : ¬ G.Adj (A 1) (A 3) := fun h => no_c4 G hc4 (A 1) (A 4) (A 6) (A 3) (hne 1 6 (by decide)) (hne 4 3 (by decide)) e14 e64.symm e36.symm h.symm
  have hn23 : ¬ G.Adj (A 2) (A 3) := fun h => no_c4 G hc4 (A 2) (A 5) (A 6) (A 3) (hne 2 6 (by decide)) (hne 5 3 (by decide)) e25 e56 e36.symm h.symm
  have hn15 : ¬ G.Adj (A 1) (A 5) := fun h => no_c4 G hc4 (A 0) (A 1) (A 5) (A 2) (hne 0 5 (by decide)) (hne 1 2 (by decide)) e01 h e25.symm e02.symm
  have hn16 : ¬ G.Adj (A 1) (A 6) := fun h => no_c4 G hc4 (A 0) (A 1) (A 6) (A 3) (hne 0 6 (by decide)) (hne 1 3 (by decide)) e01 h e36.symm e03.symm
  have hn24 : ¬ G.Adj (A 2) (A 4) := fun h => no_c4 G hc4 (A 0) (A 2) (A 4) (A 1) (hne 0 4 (by decide)) (hne 2 1 (by decide)) e02 h e14.symm e01.symm
  have hn26 : ¬ G.Adj (A 2) (A 6) := fun h => no_c4 G hc4 (A 0) (A 2) (A 6) (A 3) (hne 0 6 (by decide)) (hne 2 3 (by decide)) e02 h e36.symm e03.symm
  have hn34 : ¬ G.Adj (A 3) (A 4) := fun h => no_c4 G hc4 (A 0) (A 3) (A 4) (A 1) (hne 0 4 (by decide)) (hne 3 1 (by decide)) e03 h e14.symm e01.symm
  have hn35 : ¬ G.Adj (A 3) (A 5) := fun h => no_c4 G hc4 (A 0) (A 3) (A 5) (A 2) (hne 0 5 (by decide)) (hne 3 2 (by decide)) e03 h e25.symm e02.symm
  have hn04 : ¬ G.Adj (A 0) (A 4) := fun h => by rcases hn0 (A 4) h with h' | h' | h' <;> exact absurd h' (hne _ _ (by decide))
  have hn05 : ¬ G.Adj (A 0) (A 5) := fun h => by rcases hn0 (A 5) h with h' | h' | h' <;> exact absurd h' (hne _ _ (by decide))
  have hn06 : ¬ G.Adj (A 0) (A 6) := fun h => by rcases hn0 (A 6) h with h' | h' | h' <;> exact absurd h' (hne _ _ (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi ⟨u, v, hu, hv, huv⟩
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rcases hn0 u hu with rfl | rfl | rfl <;> rcases hn0 v hv with rfl | rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hn12 huv
      · exact hn13 huv
      · exact hn12 huv.symm
      · exact G.loopless.irrefl _ huv
      · exact hn23 huv
      · exact hn13 huv.symm
      · exact hn23 huv.symm
      · exact G.loopless.irrefl _ huv
    · obtain ⟨p1, hp0, hp4, ep1⟩ := third_neighbor_of_deg3 G (hcubic (A 1)) (hne 0 4 (by decide)) e01.symm e14
      have hn1 := adj_of_deg3 G (hcubic (A 1)) (hne 0 4 (by decide)) hp0.symm hp4.symm e01.symm e14 ep1
      have hp_not0 : ¬ G.Adj (A 0) p1 := fun h => by
        rcases hn0 p1 h with h' | h' | h'
        · exact G.loopless.irrefl _ (h' ▸ ep1)
        · exact no_c4 G hc4 (A 1) (A 4) (A 5) (A 2) (hne 1 5 (by decide)) (hne 4 2 (by decide)) e14 e45 e25.symm (h' ▸ ep1).symm
        · exact no_c4 G hc4 (A 1) (A 4) (A 6) (A 3) (hne 1 6 (by decide)) (hne 4 3 (by decide)) e14 e64.symm e36.symm (h' ▸ ep1).symm
      have hp_not4 : ¬ G.Adj (A 4) p1 := fun h => by
        rcases hn4 p1 h with h' | h' | h'
        · exact (G.ne_of_adj ep1).symm h'
        · exact hn15 (h' ▸ ep1)
        · exact hn16 (h' ▸ ep1)
      rcases hn1 u hu with rfl | rfl | rfl <;> rcases hn1 v hv with rfl | rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hn04 huv
      · exact hp_not0 huv
      · exact hn04 huv.symm
      · exact G.loopless.irrefl _ huv
      · exact hp_not4 huv
      · exact hp_not0 huv.symm
      · exact hp_not4 huv.symm
      · exact G.loopless.irrefl _ huv
    · obtain ⟨p2, hp0, hp5, ep2⟩ := third_neighbor_of_deg3 G (hcubic (A 2)) (hne 0 5 (by decide)) e02.symm e25
      have hn2 := adj_of_deg3 G (hcubic (A 2)) (hne 0 5 (by decide)) hp0.symm hp5.symm e02.symm e25 ep2
      have hp_not0 : ¬ G.Adj (A 0) p2 := fun h => by
        rcases hn0 p2 h with h' | h' | h'
        · exact hn12 (h' ▸ ep2).symm
        · exact G.loopless.irrefl _ (h' ▸ ep2)
        · exact hn23 (h' ▸ ep2)
      have hp_not5 : ¬ G.Adj (A 5) p2 := fun h => by
        rcases hn5 p2 h with h' | h' | h'
        · exact (G.ne_of_adj ep2).symm h'
        · exact hn24 (h' ▸ ep2)
        · exact hn26 (h' ▸ ep2)
      rcases hn2 u hu with rfl | rfl | rfl <;> rcases hn2 v hv with rfl | rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hn05 huv
      · exact hp_not0 huv
      · exact hn05 huv.symm
      · exact G.loopless.irrefl _ huv
      · exact hp_not5 huv
      · exact hp_not0 huv.symm
      · exact hp_not5 huv.symm
      · exact G.loopless.irrefl _ huv
    · obtain ⟨p3, hp0, hp6, ep3⟩ := third_neighbor_of_deg3 G (hcubic (A 3)) (hne 0 6 (by decide)) e03.symm e36
      have hn3 := adj_of_deg3 G (hcubic (A 3)) (hne 0 6 (by decide)) hp0.symm hp6.symm e03.symm e36 ep3
      have hp_not0 : ¬ G.Adj (A 0) p3 := fun h => by
        rcases hn0 p3 h with h' | h' | h'
        · exact hn13 (h' ▸ ep3).symm
        · exact hn23 (h' ▸ ep3).symm
        · exact G.loopless.irrefl _ (h' ▸ ep3)
      have hp_not6 : ¬ G.Adj (A 6) p3 := fun h => by
        rcases hn6 p3 h with h' | h' | h'
        · exact (G.ne_of_adj ep3).symm h'
        · exact hn34 (h' ▸ ep3)
        · exact hn35 (h' ▸ ep3)
      rcases hn3 u hu with rfl | rfl | rfl <;> rcases hn3 v hv with rfl | rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hn06 huv
      · exact hp_not0 huv
      · exact hn06 huv.symm
      · exact G.loopless.irrefl _ huv
      · exact hp_not6 huv
      · exact hp_not0 huv.symm
      · exact hp_not6 huv.symm
      · exact G.loopless.irrefl _ huv
  · intro u v hu hv huv
    rcases hn4 u hu with rfl | rfl | rfl <;> rcases hn4 v hv with rfl | rfl | rfl
    · exact absurd rfl (G.ne_of_adj huv)
    · exact absurd huv hn15
    · exact absurd huv hn16
    · exact absurd huv.symm hn15
    · exact absurd rfl (G.ne_of_adj huv)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd huv.symm hn16
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl (G.ne_of_adj huv)
  · intro u v hu hv huv
    rcases hn5 u hu with rfl | rfl | rfl <;> rcases hn5 v hv with rfl | rfl | rfl
    · exact absurd rfl (G.ne_of_adj huv)
    · exact absurd huv hn24
    · exact absurd huv hn26
    · exact absurd huv.symm hn24
    · exact absurd rfl (G.ne_of_adj huv)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd huv.symm hn26
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl (G.ne_of_adj huv)
  · intro u v hu hv huv
    rcases hn6 u hu with rfl | rfl | rfl <;> rcases hn6 v hv with rfl | rfl | rfl
    · exact absurd rfl (G.ne_of_adj huv)
    · exact absurd huv hn34
    · exact absurd huv hn35
    · exact absurd huv.symm hn34
    · exact absurd rfl (G.ne_of_adj huv)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd huv.symm hn35
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl (G.ne_of_adj huv)

private lemma piece_disjoint_of_port_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) (hc4 : ¬ cycleGraph 4 ⊑ G)
    {S T : Fin 7 ↪ V} (hS : IsPiece G S) (hT : IsPiece G T)
    (hT1 : T 1 ∉ Set.range S) :
    ∀ i j : Fin 7, S i ≠ T j := by
  have hS_ne : ∀ i j : Fin 7, i ≠ j → S i ≠ S j := fun i j hij h => hij (S.injective h)
  have hT_ne : ∀ i j : Fin 7, i ≠ j → T i ≠ T j := fun i j hij h => hij (T.injective h)
  obtain ⟨hSno, hS4, hS5, hS6⟩ := no_triangle_on_non_tri G hcubic hc4 S hS
  obtain ⟨hTno, hT4, hT5, hT6⟩ := no_triangle_on_non_tri G hcubic hc4 T hT
  have hS_tri : ∀ i ∈ ({4, 5, 6} : Finset (Fin 7)), ∃ u v : V, G.Adj (S i) u ∧ G.Adj (S i) v ∧ G.Adj u v := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨S 5, S 6, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.symm, hS.2.2.2.2.2.2.2.1⟩
    · exact ⟨S 4, S 6, hS.2.2.2.2.2.2.1.symm, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.symm⟩
    · exact ⟨S 4, S 5, hS.2.2.2.2.2.2.2.2, hS.2.2.2.2.2.2.2.1.symm, hS.2.2.2.2.2.2.1⟩
  have hT_tri : ∀ j ∈ ({4, 5, 6} : Finset (Fin 7)), ∃ u v : V, G.Adj (T j) u ∧ G.Adj (T j) v ∧ G.Adj u v := by
    intro j hj; simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨T 5, T 6, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.symm, hT.2.2.2.2.2.2.2.1⟩
    · exact ⟨T 4, T 6, hT.2.2.2.2.2.2.1.symm, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.symm⟩
    · exact ⟨T 4, T 5, hT.2.2.2.2.2.2.2.2, hT.2.2.2.2.2.2.2.1.symm, hT.2.2.2.2.2.2.1⟩
  have h_no_tri : ∀ i ∈ ({4, 5, 6} : Finset (Fin 7)), ∀ j ∈ ({4, 5, 6} : Finset (Fin 7)), S i ≠ T j := by
    have hT1_not_S4 : T 4 = S 4 → False := fun h => by
      have hn4 := adj_of_deg3 G (hcubic (S 4)) (hS_ne 1 5 (by decide)) (hS_ne 1 6 (by decide)) (hS_ne 5 6 (by decide))
        hS.2.2.2.1.symm hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.symm
      have h56 := hS4 (T 5) (T 6) (h ▸ hT.2.2.2.2.2.2.1) (h ▸ hT.2.2.2.2.2.2.2.2.symm) hT.2.2.2.2.2.2.2.1
      rcases hn4 (T 1) (h ▸ hT.2.2.2.1.symm) with h1 | h1 | h1
      · exact hT1 ⟨1, h1.symm⟩
      · rcases h56 with ⟨h5, _⟩ | ⟨_, h6⟩
        · exact hT_ne 1 5 (by decide) (h1.trans h5.symm)
        · exact hT_ne 1 6 (by decide) (h1.trans h6.symm)
      · rcases h56 with ⟨_, h6⟩ | ⟨h5, _⟩
        · exact hT_ne 1 6 (by decide) (h1.trans h6.symm)
        · exact hT_ne 1 5 (by decide) (h1.trans h5.symm)
    have hT1_not_S5 : T 4 = S 5 → False := fun h => by
      have hn5 := adj_of_deg3 G (hcubic (S 5)) (hS_ne 2 4 (by decide)) (hS_ne 2 6 (by decide)) (hS_ne 4 6 (by decide))
        hS.2.2.2.2.1.symm hS.2.2.2.2.2.2.1.symm hS.2.2.2.2.2.2.2.1
      have h46 := hS5 (T 5) (T 6) (h ▸ hT.2.2.2.2.2.2.1) (h ▸ hT.2.2.2.2.2.2.2.2.symm) hT.2.2.2.2.2.2.2.1
      rcases hn5 (T 1) (h ▸ hT.2.2.2.1.symm) with h1 | h1 | h1
      · exact hT1 ⟨2, h1.symm⟩
      · rcases h46 with ⟨h4, _⟩ | ⟨_, h6⟩
        · exact hT_ne 1 5 (by decide) (h1.trans h4.symm)
        · exact hT_ne 1 6 (by decide) (h1.trans h6.symm)
      · rcases h46 with ⟨_, h6⟩ | ⟨h4, _⟩
        · exact hT_ne 1 6 (by decide) (h1.trans h6.symm)
        · exact hT_ne 1 5 (by decide) (h1.trans h4.symm)
    have hT1_not_S6 : T 4 = S 6 → False := fun h => by
      have hn6 := adj_of_deg3 G (hcubic (S 6)) (hS_ne 3 4 (by decide)) (hS_ne 3 5 (by decide)) (hS_ne 4 5 (by decide))
        hS.2.2.2.2.2.1.symm hS.2.2.2.2.2.2.2.2 hS.2.2.2.2.2.2.2.1.symm
      have h45 := hS6 (T 5) (T 6) (h ▸ hT.2.2.2.2.2.2.1) (h ▸ hT.2.2.2.2.2.2.2.2.symm) hT.2.2.2.2.2.2.2.1
      rcases hn6 (T 1) (h ▸ hT.2.2.2.1.symm) with h1 | h1 | h1
      · exact hT1 ⟨3, h1.symm⟩
      · rcases h45 with ⟨h4, _⟩ | ⟨_, h5⟩
        · exact hT_ne 1 5 (by decide) (h1.trans h4.symm)
        · exact hT_ne 1 6 (by decide) (h1.trans h5.symm)
      · rcases h45 with ⟨_, h5⟩ | ⟨h4, _⟩
        · exact hT_ne 1 6 (by decide) (h1.trans h5.symm)
        · exact hT_ne 1 5 (by decide) (h1.trans h4.symm)
    intro i hi j hj heq
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact hT1_not_S4 heq.symm
    · rcases hS4 (T 4) (T 6) (heq ▸ hT.2.2.2.2.2.2.1.symm) (heq ▸ hT.2.2.2.2.2.2.2.1) hT.2.2.2.2.2.2.2.2.symm with ⟨h, _⟩ | ⟨h, _⟩
      · exact hT1_not_S5 h
      · exact hT1_not_S6 h
    · rcases hS4 (T 4) (T 5) (heq ▸ hT.2.2.2.2.2.2.2.2) (heq ▸ hT.2.2.2.2.2.2.2.1.symm) hT.2.2.2.2.2.2.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hT1_not_S5 h
      · exact hT1_not_S6 h
    · exact hT1_not_S5 heq.symm
    · rcases hS5 (T 4) (T 6) (heq ▸ hT.2.2.2.2.2.2.1.symm) (heq ▸ hT.2.2.2.2.2.2.2.1) hT.2.2.2.2.2.2.2.2.symm with ⟨h, _⟩ | ⟨h, _⟩
      · exact hT1_not_S4 h
      · exact hT1_not_S6 h
    · rcases hS5 (T 4) (T 5) (heq ▸ hT.2.2.2.2.2.2.2.2) (heq ▸ hT.2.2.2.2.2.2.2.1.symm) hT.2.2.2.2.2.2.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hT1_not_S4 h
      · exact hT1_not_S6 h
    · exact hT1_not_S6 heq.symm
    · rcases hS6 (T 4) (T 6) (heq ▸ hT.2.2.2.2.2.2.1.symm) (heq ▸ hT.2.2.2.2.2.2.2.1) hT.2.2.2.2.2.2.2.2.symm with ⟨h, _⟩ | ⟨h, _⟩
      · exact hT1_not_S4 h
      · exact hT1_not_S5 h
    · rcases hS6 (T 4) (T 5) (heq ▸ hT.2.2.2.2.2.2.2.2) (heq ▸ hT.2.2.2.2.2.2.2.1.symm) hT.2.2.2.2.2.2.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hT1_not_S4 h
      · exact hT1_not_S5 h
  have hS0_ne_T0 : S 0 ≠ T 0 := by
    intro h
    have hn0 := adj_of_deg3 G (hcubic (S 0)) (hS_ne 1 2 (by decide)) (hS_ne 1 3 (by decide)) (hS_ne 2 3 (by decide))
      hS.1 hS.2.1 hS.2.2.1
    rcases hn0 (T 1) (h ▸ hT.1) with h1 | h1 | h1
    · exact hT1 ⟨1, h1.symm⟩
    · exact hT1 ⟨2, h1.symm⟩
    · exact hT1 ⟨3, h1.symm⟩
  have h_S_port_ne_T0 : ∀ i ∈ ({1, 2, 3} : Finset (Fin 7)), S i ≠ T 0 := by
    intro i hi h
    have hT0 := adj_of_deg3 G (hcubic (T 0)) (hT_ne 1 2 (by decide)) (hT_ne 1 3 (by decide)) (hT_ne 2 3 (by decide))
      hT.1 hT.2.1 hT.2.2.1
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rcases hT0 (S 4) (h ▸ hS.2.2.2.1) with h1 | h1 | h1
      · exact hTno 1 (by simp) (h1 ▸ hS_tri 4 (by simp))
      · exact hTno 2 (by simp) (h1 ▸ hS_tri 4 (by simp))
      · exact hTno 3 (by simp) (h1 ▸ hS_tri 4 (by simp))
    · rcases hT0 (S 5) (h ▸ hS.2.2.2.2.1) with h1 | h1 | h1
      · exact hTno 1 (by simp) (h1 ▸ hS_tri 5 (by simp))
      · exact hTno 2 (by simp) (h1 ▸ hS_tri 5 (by simp))
      · exact hTno 3 (by simp) (h1 ▸ hS_tri 5 (by simp))
    · rcases hT0 (S 6) (h ▸ hS.2.2.2.2.2.1) with h1 | h1 | h1
      · exact hTno 1 (by simp) (h1 ▸ hS_tri 6 (by simp))
      · exact hTno 2 (by simp) (h1 ▸ hS_tri 6 (by simp))
      · exact hTno 3 (by simp) (h1 ▸ hS_tri 6 (by simp))
  have h_S0_ne_T_port : ∀ j ∈ ({1, 2, 3} : Finset (Fin 7)), S 0 ≠ T j := by
    intro j hj h
    have hS0 := adj_of_deg3 G (hcubic (S 0)) (hS_ne 1 2 (by decide)) (hS_ne 1 3 (by decide)) (hS_ne 2 3 (by decide))
      hS.1 hS.2.1 hS.2.2.1
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hT1 ⟨0, h⟩
    · rcases hS0 (T 5) (h ▸ hT.2.2.2.2.1) with h1 | h1 | h1
      · exact hSno 1 (by simp) (h1.symm ▸ hT_tri 5 (by simp))
      · exact hSno 2 (by simp) (h1.symm ▸ hT_tri 5 (by simp))
      · exact hSno 3 (by simp) (h1.symm ▸ hT_tri 5 (by simp))
    · rcases hS0 (T 6) (h ▸ hT.2.2.2.2.2.1) with h1 | h1 | h1
      · exact hSno 1 (by simp) (h1.symm ▸ hT_tri 6 (by simp))
      · exact hSno 2 (by simp) (h1.symm ▸ hT_tri 6 (by simp))
      · exact hSno 3 (by simp) (h1.symm ▸ hT_tri 6 (by simp))
  have h_port_port : ∀ i ∈ ({1, 2, 3} : Finset (Fin 7)), ∀ j ∈ ({2, 3} : Finset (Fin 7)), S i ≠ T j := by
    intro i hi j hj heq
    have hkill : ∀ (s0 s4 t0 t4 : V),
        s0 ≠ s4 → t0 ≠ t4 → G.Adj (S i) s0 → G.Adj (S i) s4 → G.Adj (T j) t0 → G.Adj (T j) t4 →
        s0 ≠ t0 → s0 ≠ t4 → s4 ≠ t0 → s4 ≠ t4 → False := by
      intro s0 s4 t0 t4 hs04 ht04 es0 es4 et0 et4 h00 h04 h40 h44
      exact ht04 (unique_third_neighbor G (hcubic (S i)) hs04 es0 es4 (heq ▸ et0) (heq ▸ et4)
        h00.symm h40.symm h04.symm h44.symm)
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl
    · exact hkill (S 0) (S 4) (T 0) (T 5) (hS_ne 0 4 (by decide)) (hT_ne 0 5 (by decide))
        hS.1.symm hS.2.2.2.1 hT.2.1.symm hT.2.2.2.2.1
        hS0_ne_T0 (fun h => hSno 0 (by simp) (h ▸ hT_tri 5 (by simp)))
        (fun h => hTno 0 (by simp) (h ▸ hS_tri 4 (by simp))) (h_no_tri 4 (by simp) 5 (by simp))
    · exact hkill (S 0) (S 4) (T 0) (T 6) (hS_ne 0 4 (by decide)) (hT_ne 0 6 (by decide))
        hS.1.symm hS.2.2.2.1 hT.2.2.1.symm hT.2.2.2.2.2.1
        hS0_ne_T0 (fun h => hSno 0 (by simp) (h ▸ hT_tri 6 (by simp)))
        (fun h => hTno 0 (by simp) (h ▸ hS_tri 4 (by simp))) (h_no_tri 4 (by simp) 6 (by simp))
    · exact hkill (S 0) (S 5) (T 0) (T 5) (hS_ne 0 5 (by decide)) (hT_ne 0 5 (by decide))
        hS.2.1.symm hS.2.2.2.2.1 hT.2.1.symm hT.2.2.2.2.1
        hS0_ne_T0 (fun h => hSno 0 (by simp) (h ▸ hT_tri 5 (by simp)))
        (fun h => hTno 0 (by simp) (h ▸ hS_tri 5 (by simp))) (h_no_tri 5 (by simp) 5 (by simp))
    · exact hkill (S 0) (S 5) (T 0) (T 6) (hS_ne 0 5 (by decide)) (hT_ne 0 6 (by decide))
        hS.2.1.symm hS.2.2.2.2.1 hT.2.2.1.symm hT.2.2.2.2.2.1
        hS0_ne_T0 (fun h => hSno 0 (by simp) (h ▸ hT_tri 6 (by simp)))
        (fun h => hTno 0 (by simp) (h ▸ hS_tri 5 (by simp))) (h_no_tri 5 (by simp) 6 (by simp))
    · exact hkill (S 0) (S 6) (T 0) (T 5) (hS_ne 0 6 (by decide)) (hT_ne 0 5 (by decide))
        hS.2.2.1.symm hS.2.2.2.2.2.1 hT.2.1.symm hT.2.2.2.2.1
        hS0_ne_T0 (fun h => hSno 0 (by simp) (h ▸ hT_tri 5 (by simp)))
        (fun h => hTno 0 (by simp) (h ▸ hS_tri 6 (by simp))) (h_no_tri 6 (by simp) 5 (by simp))
    · exact hkill (S 0) (S 6) (T 0) (T 6) (hS_ne 0 6 (by decide)) (hT_ne 0 6 (by decide))
        hS.2.2.1.symm hS.2.2.2.2.2.1 hT.2.2.1.symm hT.2.2.2.2.2.1
        hS0_ne_T0 (fun h => hSno 0 (by simp) (h ▸ hT_tri 6 (by simp)))
        (fun h => hTno 0 (by simp) (h ▸ hS_tri 6 (by simp))) (h_no_tri 6 (by simp) 6 (by simp))
  intro i j heq
  fin_cases i <;> fin_cases j
  · exact hS0_ne_T0 heq
  · exact hT1 ⟨0, heq⟩
  · exact h_S0_ne_T_port 2 (by simp) heq
  · exact h_S0_ne_T_port 3 (by simp) heq
  · exact hSno 0 (by simp) (heq.symm ▸ hT_tri 4 (by simp))
  · exact hSno 0 (by simp) (heq.symm ▸ hT_tri 5 (by simp))
  · exact hSno 0 (by simp) (heq.symm ▸ hT_tri 6 (by simp))
  · exact h_S_port_ne_T0 1 (by simp) heq
  · exact hT1 ⟨1, heq⟩
  · exact h_port_port 1 (by simp) 2 (by simp) heq
  · exact h_port_port 1 (by simp) 3 (by simp) heq
  · exact hSno 1 (by simp) (heq.symm ▸ hT_tri 4 (by simp))
  · exact hSno 1 (by simp) (heq.symm ▸ hT_tri 5 (by simp))
  · exact hSno 1 (by simp) (heq.symm ▸ hT_tri 6 (by simp))
  · exact h_S_port_ne_T0 2 (by simp) heq
  · exact hT1 ⟨2, heq⟩
  · exact h_port_port 2 (by simp) 2 (by simp) heq
  · exact h_port_port 2 (by simp) 3 (by simp) heq
  · exact hSno 2 (by simp) (heq.symm ▸ hT_tri 4 (by simp))
  · exact hSno 2 (by simp) (heq.symm ▸ hT_tri 5 (by simp))
  · exact hSno 2 (by simp) (heq.symm ▸ hT_tri 6 (by simp))
  · exact h_S_port_ne_T0 3 (by simp) heq
  · exact hT1 ⟨3, heq⟩
  · exact h_port_port 3 (by simp) 2 (by simp) heq
  · exact h_port_port 3 (by simp) 3 (by simp) heq
  · exact hSno 3 (by simp) (heq.symm ▸ hT_tri 4 (by simp))
  · exact hSno 3 (by simp) (heq.symm ▸ hT_tri 5 (by simp))
  · exact hSno 3 (by simp) (heq.symm ▸ hT_tri 6 (by simp))
  · exact hTno 0 (by simp) (heq ▸ hS_tri 4 (by simp))
  · exact hT1 ⟨4, heq⟩
  · exact hTno 2 (by simp) (heq ▸ hS_tri 4 (by simp))
  · exact hTno 3 (by simp) (heq ▸ hS_tri 4 (by simp))
  · exact h_no_tri 4 (by simp) 4 (by simp) heq
  · exact h_no_tri 4 (by simp) 5 (by simp) heq
  · exact h_no_tri 4 (by simp) 6 (by simp) heq
  · exact hTno 0 (by simp) (heq ▸ hS_tri 5 (by simp))
  · exact hT1 ⟨5, heq⟩
  · exact hTno 2 (by simp) (heq ▸ hS_tri 5 (by simp))
  · exact hTno 3 (by simp) (heq ▸ hS_tri 5 (by simp))
  · exact h_no_tri 5 (by simp) 4 (by simp) heq
  · exact h_no_tri 5 (by simp) 5 (by simp) heq
  · exact h_no_tri 5 (by simp) 6 (by simp) heq
  · exact hTno 0 (by simp) (heq ▸ hS_tri 6 (by simp))
  · exact hT1 ⟨6, heq⟩
  · exact hTno 2 (by simp) (heq ▸ hS_tri 6 (by simp))
  · exact hTno 3 (by simp) (heq ▸ hS_tri 6 (by simp))
  · exact h_no_tri 6 (by simp) 4 (by simp) heq
  · exact h_no_tri 6 (by simp) 5 (by simp) heq
  · exact h_no_tri 6 (by simp) 6 (by simp) heq

private def swap13 {V : Type*} (a : Fin 7 ↪ V) : Fin 7 ↪ V :=
  ⟨fun i => match i with | 1 => a 3 | 3 => a 1 | 4 => a 6 | 6 => a 4 | k => a k, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private lemma isPiece_swap13 {V : Type*} {G : SimpleGraph V} {a : Fin 7 ↪ V} (ha : IsPiece G a) :
    IsPiece G (swap13 a) := by
  obtain ⟨e01, e02, e03, e14, e25, e36, e45, e56, e64⟩ := ha
  exact ⟨e03, e02, e01, e36, e25, e14, e56.symm, e45.symm, e64.symm⟩

end OMA.E64R7H2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R7.H2 := by
  classical
  intro V G _ _ hne hcubic hc4 hc8 hpent
  obtain ⟨x0⟩ := hne
  obtain ⟨S0, hS0⟩ := OMA.E64R7H2.exists_piece_of_vertex G hcubic hc4 hc8 hpent x0
  let step : {S : Fin 7 ↪ V // OMA.E64R7H2.IsPiece G S} →
      {S : Fin 7 ↪ V // OMA.E64R7H2.IsPiece G S} := fun S =>
    let ex := OMA.E64R7H2.piece_step G hcubic hc4 hc8 hpent S.1 S.2
    ⟨ex.choose, ex.choose_spec.1⟩
  let seq : ℕ → {S : Fin 7 ↪ V // OMA.E64R7H2.IsPiece G S} := Nat.rec ⟨S0, hS0⟩ (fun _ cur => step cur)
  have hseq_adj : ∀ n, G.Adj ((seq n).1 2) ((seq (n + 1)).1 1) := fun n =>
    (OMA.E64R7H2.piece_step G hcubic hc4 hc8 hpent (seq n).1 (seq n).2).choose_spec.2.1
  have hseq_notMem : ∀ n, (seq (n + 1)).1 1 ∉ Set.range (seq n).1 := fun n =>
    (OMA.E64R7H2.piece_step G hcubic hc4 hc8 hpent (seq n).1 (seq n).2).choose_spec.2.2
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ j < k, (seq k).1 1 ∈ Set.range (seq j).1 := by
    let f : Fin (Fintype.card V + 1) → V := fun i => (seq i.1).1 1
    obtain ⟨i1, i2, hne_i, heq_f⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hlt
    · exact ⟨i2.1, by omega, i1.1, hlt, ⟨1, heq_f⟩⟩
    · exact ⟨i1.1, by omega, i2.1, hlt, ⟨1, heq_f.symm⟩⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  obtain ⟨j, hjk, hjmem⟩ := hk_spec.2
  have hdisj_lt : ∀ a b : ℕ, a < b → b < k → ∀ u v : Fin 7, (seq a).1 u ≠ (seq b).1 v := by
    intro a b hab hbk
    apply OMA.E64R7H2.piece_disjoint_of_port_notMem G hcubic hc4 (seq a).2 (seq b).2
    intro hmem
    by_cases hb0 : b = 0
    · omega
    · exact Nat.find_min hex hbk ⟨by omega, a, hab, hmem⟩
  have hjk1 : j < k - 1 := by
    by_contra hge
    have heq : j = k - 1 := by omega
    subst heq
    have hstep := hseq_notMem (k - 1)
    rw [show k - 1 + 1 = k by omega] at hstep
    exact hstep hjmem
  obtain ⟨p0, hp0⟩ := hjmem
  have hp0' : (seq j).1 p0 = (seq k).1 1 := hp0
  have hkpred_adj : G.Adj ((seq (k - 1)).1 2) ((seq j).1 p0) := by
    rw [hp0']
    have heq_k : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [← heq_k]
    exact hseq_adj (k - 1)
  have hne_j : ∀ a b : Fin 7, a ≠ b → (seq j).1 a ≠ (seq j).1 b :=
    fun a b hab h => hab ((seq j).1.injective h)
  obtain ⟨je01, je02, je03, je14, je25, je36, je45, je56, je64⟩ := (seq j).2
  have hp0_13 : p0 = 1 ∨ p0 = 3 := by
    fin_cases p0
    · have := OMA.E64R7H2.adj_of_deg3 G (hcubic ((seq j).1 0)) (hne_j 1 2 (by decide))
        (hne_j 1 3 (by decide)) (hne_j 2 3 (by decide))
        je01 je02 je03 ((seq (k - 1)).1 2) hkpred_adj.symm
      rcases this with h | h | h <;> exact absurd h (hdisj_lt j (k - 1) hjk1 (by omega) _ _).symm
    · exact Or.inl rfl
    · have h20 := je02.symm
      have h25 := je25
      have h2next := hseq_adj j
      have hn05 := hne_j 0 5 (by decide)
      have hn0next : (seq (j + 1)).1 1 ≠ (seq j).1 0 := fun h => hseq_notMem j ⟨0, h.symm⟩
      have hn5next : (seq (j + 1)).1 1 ≠ (seq j).1 5 := fun h => hseq_notMem j ⟨5, h.symm⟩
      have hnbr := OMA.E64R7H2.adj_of_deg3 G (hcubic ((seq j).1 2)) hn05 hn0next.symm hn5next.symm
        h20 h25 h2next ((seq (k - 1)).1 2) hkpred_adj.symm
      rcases hnbr with h | h | h
      · exact absurd h (hdisj_lt j (k - 1) hjk1 (by omega) 0 2).symm
      · exact absurd h (hdisj_lt j (k - 1) hjk1 (by omega) 5 2).symm
      · by_cases hjk2 : j + 1 = k - 1
        · rw [hjk2] at h
          exact absurd h (fun heq => by have := (seq (k - 1)).1.injective heq; exact absurd this (by decide))
        · exact absurd h (hdisj_lt (j + 1) (k - 1) (by omega) (by omega) 1 2).symm
    · exact Or.inr rfl
    · have := OMA.E64R7H2.adj_of_deg3 G (hcubic ((seq j).1 4)) (hne_j 1 5 (by decide))
        (hne_j 1 6 (by decide)) (hne_j 5 6 (by decide))
        je14.symm je45 je64.symm ((seq (k - 1)).1 2) hkpred_adj.symm
      rcases this with h | h | h <;> exact absurd h (hdisj_lt j (k - 1) hjk1 (by omega) _ _).symm
    · have := OMA.E64R7H2.adj_of_deg3 G (hcubic ((seq j).1 5)) (hne_j 2 4 (by decide))
        (hne_j 2 6 (by decide)) (hne_j 4 6 (by decide))
        je25.symm je45.symm je56 ((seq (k - 1)).1 2) hkpred_adj.symm
      rcases this with h | h | h <;> exact absurd h (hdisj_lt j (k - 1) hjk1 (by omega) _ _).symm
    · have := OMA.E64R7H2.adj_of_deg3 G (hcubic ((seq j).1 6)) (hne_j 3 4 (by decide))
        (hne_j 3 5 (by decide)) (hne_j 4 5 (by decide))
        je36.symm je64 je56.symm ((seq (k - 1)).1 2) hkpred_adj.symm
      rcases this with h | h | h <;> exact absurd h (hdisj_lt j (k - 1) hjk1 (by omega) _ _).symm
  let S0' : Fin 7 ↪ V := if p0 = 1 then (seq j).1 else OMA.E64R7H2.swap13 (seq j).1
  have hS0'_piece : OMA.E64R7H2.IsPiece G S0' := by
    dsimp only [S0']
    split_ifs
    · exact (seq j).2
    · exact OMA.E64R7H2.isPiece_swap13 (seq j).2
  have hS0'_1 : S0' 1 = (seq k).1 1 := by
    dsimp only [S0']
    rcases hp0_13 with hp0_1 | hp0_3
    · rw [if_pos hp0_1]
      calc (seq j).1 1 = (seq j).1 p0 := by rw [hp0_1]
        _ = (seq k).1 1 := hp0'
    · rw [if_neg (by rw [hp0_3]; decide)]
      calc (seq j).1 3 = (seq j).1 p0 := by rw [hp0_3]
        _ = (seq k).1 1 := hp0'
  have hS0'_2 : S0' 2 = (seq j).1 2 := by
    dsimp only [S0']
    split_ifs <;> rfl
  have hS0'_mem : ∀ a : Fin 7, S0' a ∈ Set.range (seq j).1 := by
    intro a
    dsimp only [S0']
    split_ifs
    · exact ⟨a, rfl⟩
    · fin_cases a
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨4, rfl⟩
  let m : ℕ := k - j - 1
  have hm_eq : m + 1 = k - j := by omega
  have hm1 : 1 ≤ m := by omega
  let v : Fin (m + 1) → Fin 7 ↪ V := fun i =>
    if i.val = 0 then S0' else (seq (j + i.val)).1
  refine ⟨m, v, ?_, ?_, ?_⟩
  · intro i
    dsimp only [v]
    split_ifs
    · exact hS0'_piece
    · exact (seq (j + i.val)).2
  · intro i1 i2 hii a b heq
    have hi12 : i1.val ≠ i2.val := Fin.val_ne_of_ne hii
    have hlt_or : i1.val < i2.val ∨ i2.val < i1.val := lt_or_gt_of_ne hi12
    rcases hlt_or with hlt | hlt
    · by_cases h1 : i1.val = 0
      · have h2 : i2.val ≠ 0 := by omega
        dsimp only [v] at heq
        rw [if_pos h1, if_neg h2] at heq
        obtain ⟨a', ha'⟩ := hS0'_mem a
        rw [← ha'] at heq
        exact hdisj_lt j (j + i2.val) (by omega) (by omega) a' b heq
      · have h2 : i2.val ≠ 0 := by omega
        dsimp only [v] at heq
        rw [if_neg h1, if_neg h2] at heq
        exact hdisj_lt (j + i1.val) (j + i2.val) (by omega) (by omega) a b heq
    · by_cases h2 : i2.val = 0
      · have h1 : i1.val ≠ 0 := by omega
        dsimp only [v] at heq
        rw [if_neg h1, if_pos h2] at heq
        obtain ⟨b', hb'⟩ := hS0'_mem b
        rw [← hb'] at heq
        exact hdisj_lt j (j + i1.val) (by omega) (by omega) b' a heq.symm
      · have h1 : i1.val ≠ 0 := by omega
        dsimp only [v] at heq
        rw [if_neg h1, if_neg h2] at heq
        exact hdisj_lt (j + i2.val) (j + i1.val) (by omega) (by omega) b a heq.symm
  · intro i
    have hone : (1 : Fin (m + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
    by_cases him : i.val = m
    · have hi1 : (i + 1).val = 0 := by
        rw [Fin.val_add, hone, him]
        simp
      have hv1 : v i 2 = (seq (k - 1)).1 2 := by
        dsimp only [v]
        rw [if_neg (by omega), show j + i.val = k - 1 by omega]
      have hv2 : v (i + 1) 1 = (seq k).1 1 := by
        dsimp only [v]
        rw [if_pos hi1, hS0'_1]
      rw [hv1, hv2]
      simpa [Nat.sub_add_cancel hk1] using hseq_adj (k - 1)
    · have hi1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, hone]
        exact Nat.mod_eq_of_lt (by omega)
      have hv1 : v i 2 = (seq (j + i.val)).1 2 := by
        dsimp only [v]
        by_cases h0 : i.val = 0
        · rw [if_pos h0, h0, Nat.add_zero, hS0'_2]
        · rw [if_neg h0]
      have hv2 : v (i + 1) 1 = (seq (j + i.val + 1)).1 1 := by
        dsimp only [v]
        rw [if_neg (by omega), hi1, add_assoc]
      rw [hv1, hv2]
      exact hseq_adj (j + i.val)
