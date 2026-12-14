import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Heavenyygq

/-! The two hypotheses estimate weighted cuts on the remainder of an edge neighborhood.
The proof closes all graphs with a cheap greedy extension or a sufficiently
large cut in a five-vertex remainder. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2

private theorem extend_by_flipping {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) (inside r : V → Bool)
    (proper : ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → inside u ≠ inside v) :
    let monochromatic := fun c : V → Bool => ∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else (0 : ℕ)
    let outsideCut := ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ H.Adj u v ∧ r u ≠ r v then 1 else (0 : ℕ)
    ∃ c : V → Bool,
      monochromatic c + outsideCut ≤ ∑ u, if u ∈ W then 0 else H.degree u := by
  dsimp only
  let monochromatic := fun c : V → Bool => ∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else (0 : ℕ)
  let outsideCut := ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ H.Adj u v ∧ r u ≠ r v then 1 else (0 : ℕ)
  let c (flip : Bool) (u : V) := if u ∈ W then inside u else r u != flip
  let bad (flip : Bool) (u v : V) : ℕ := if H.Adj u v ∧ c flip u = c flip v then 1 else 0
  let cut (u v : V) : ℕ := if u ∉ W ∧ v ∉ W ∧ H.Adj u v ∧ r u ≠ r v then 1 else 0
  let inc (u v : V) : ℕ := if u ∉ W ∧ H.Adj u v then 1 else 0
  have entry (u v : V) : bad false u v + bad true u v + 2 * cut u v = inc u v + inc v u := by
    by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> by_cases h : H.Adj u v
    · simp [bad, cut, inc, c, hu, hv, h, h.symm, proper u hu v hv h]
    · simp [bad, cut, inc, c, hu, hv, h, show ¬ H.Adj v u from fun hvu => h hvu.symm]
    · cases hit : inside u <;> cases hrv : r v <;>
        simp [bad, cut, inc, c, hu, hv, h, h.symm, hit, hrv]
    · simp [bad, cut, inc, c, hu, hv, h, H.adj_comm v u]
    · cases hru : r u <;> cases hiv : inside v <;>
        simp [bad, cut, inc, c, hu, hv, h, h.symm, hru, hiv]
    · simp [bad, cut, inc, c, hu, hv, h, H.adj_comm v u]
    · cases hru : r u <;> cases hrv : r v <;>
        simp [bad, cut, inc, c, hu, hv, h, h.symm, hru, hrv]
    · simp [bad, cut, inc, c, hu, hv, h, H.adj_comm v u]
  have degreeSum (u : V) : (∑ v, inc u v) = if u ∈ W then 0 else H.degree u := by
    by_cases hu : u ∈ W
    · simp [inc, hu]
    · simp only [inc, hu, not_false_eq_true, true_and, if_false]
      rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, Finset.card_filter]
  have sameSum : (∑ u, ∑ v, inc v u) = ∑ u, ∑ v, inc u v := Finset.sum_comm
  have total : (∑ u, ∑ v, (bad false u v + bad true u v + 2 * cut u v)) =
      (∑ u, ∑ v, (inc u v + inc v u)) :=
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => entry u v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [sameSum] at total
  simp_rw [degreeSum] at total
  change monochromatic (c false) + monochromatic (c true) + 2 * outsideCut =
    (∑ u, if u ∈ W then 0 else H.degree u) + (∑ u, if u ∈ W then 0 else H.degree u) at total
  by_cases h : monochromatic (c false) ≤ monochromatic (c true)
  · refine ⟨c false, ?_⟩
    change monochromatic (c false) + outsideCut ≤ _
    omega
  · refine ⟨c true, ?_⟩
    change monochromatic (c true) + outsideCut ≤ _
    omega

private theorem extension_cost {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) (inside r : V → Bool)
    (proper : ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → inside u ≠ inside v) :
    let c := fun u => if u ∈ W then inside u else r u
    (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else (0 : ℕ)) =
      2 * (∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ H.Adj u v ∧ r u = inside v then 1 else (0 : ℕ)) +
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ H.Adj u v ∧ r u = r v then 1 else (0 : ℕ) := by
  let c (u : V) := if u ∈ W then inside u else r u
  let outIn (u v : V) : ℕ :=
    if u ∉ W ∧ v ∈ W ∧ H.Adj u v ∧ r u = inside v then 1 else 0
  let outOut (u v : V) : ℕ :=
    if u ∉ W ∧ v ∉ W ∧ H.Adj u v ∧ r u = r v then 1 else 0
  have h (u v : V) : (if H.Adj u v ∧ c u = c v then 1 else (0 : ℕ)) =
      outIn u v + outIn v u + outOut u v := by
    by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> by_cases hadj : H.Adj u v
    · simp [outIn, outOut, c, hu, hv, hadj, proper u hu v hv hadj]
    · simp [outIn, outOut, c, hu, hv, hadj]
    · simp [outIn, outOut, c, hu, hv, hadj, hadj.symm, eq_comm]
    · simp [outIn, outOut, c, hu, hv, hadj, H.adj_comm v u]
    · simp [outIn, outOut, c, hu, hv, hadj]
    · simp [outIn, outOut, c, hu, hv, hadj]
    · simp [outIn, outOut, c, hu, hv, hadj]
    · simp [outIn, outOut, c, hu, hv, hadj]
  have hsum : (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else (0 : ℕ)) = ∑ u, ∑ v, (outIn u v + outIn v u + outOut u v) :=
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => h u v
  have hflip : (∑ u, ∑ v, outIn v u) = ∑ u, ∑ v, outIn u v := Finset.sum_comm
  simp only [Finset.sum_add_distrib, hflip, ← two_mul] at hsum
  exact hsum

private theorem neighborhood_proper (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (a b : Fin 24) :
    let W := G.neighborFinset a ∪ G.neighborFinset b
    let inside (u : Fin 24) := decide (u ∈ G.neighborFinset a)
    ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → inside u ≠ inside v := by
  dsimp only
  intro u hu v hv huv heq
  have noTri {x y z} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
    tri {x,y,z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy,hxz,hyz⟩)
  by_cases hau : u ∈ G.neighborFinset a <;> by_cases hav : v ∈ G.neighborFinset a
  · exact noTri ((G.mem_neighborFinset _ _).1 hau) ((G.mem_neighborFinset _ _).1 hav) huv
  · simp [hau, hav] at heq
  · simp [hau, hav] at heq
  · have hbu := (mem_union.1 hu).resolve_left hau
    have hbv := (mem_union.1 hv).resolve_left hav
    exact noTri ((G.mem_neighborFinset _ _).1 hbu) ((G.mem_neighborFinset _ _).1 hbv) huv

private theorem neighborhood_greedy (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (a b : Fin 24) :
    let W := G.neighborFinset a ∪ G.neighborFinset b
    let k (u : Fin 24) (color : Bool) :=
      ∑ v, if v ∈ W ∧ G.Adj u v ∧ color = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)
    ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else (0 : ℕ)) ≤
      2 * (∑ u, if u ∈ W then 0 else min (k u false) (k u true)) +
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ) := by
  dsimp only
  let W := G.neighborFinset a ∪ G.neighborFinset b
  let inside (u : Fin 24) := decide (u ∈ G.neighborFinset a)
  let k (u : Fin 24) (color : Bool) := ∑ v, if v ∈ W ∧ G.Adj u v ∧ color = inside v then 1 else (0 : ℕ)
  let r (u : Fin 24) := if k u false ≤ k u true then false else true
  have cheapest (u : Fin 24) : k u (r u) = min (k u false) (k u true) := by
    by_cases h : k u false ≤ k u true
    · simp [r, h]
    · simp [r, h, min_eq_right (le_of_not_ge h)]
  refine ⟨fun u => if u ∈ W then inside u else r u, ?_⟩
  rw [extension_cost G W inside r (neighborhood_proper G tri a b)]
  have hcost : (∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = inside v then 1 else (0 : ℕ)) =
      ∑ u, if u ∈ W then 0 else min (k u false) (k u true) := by
    apply sum_congr rfl
    intro u _
    by_cases hu : u ∈ W
    · simp [hu]
    · simpa [hu, k] using cheapest u
  rw [hcost]
  refine Nat.add_le_add_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) _
  by_cases h : u ∉ W ∧ v ∉ W ∧ G.Adj u v
  · rw [if_pos h]
    split <;> omega
  · have hn : ¬ (u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v) :=
      fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1⟩
    rw [if_neg hn, if_neg h]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem four_cut5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (h : 8 ≤ ∑ a, ∑ b, if G.Adj a b then 1 else (0 : ℕ)) :
    ∃ c : Fin 5 → Bool, 8 ≤ ∑ a, ∑ b, if G.Adj a b ∧ c a ≠ c b then 1 else (0 : ℕ) := by
  let pairs5 : Fin 10 → Fin 5 × Fin 5 :=
    ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  let edge5 (f : Fin 10 → Bool) (a b : Fin 5) : Bool :=
    (List.finRange 10).any fun i =>
      f i && ((a == (pairs5 i).1 && b == (pairs5 i).2) ||
              (b == (pairs5 i).1 && a == (pairs5 i).2))
  let cut5 (f : Fin 10 → Bool) (c : Fin 5 → Bool) : ℕ :=
    ∑ a, ∑ b, if edge5 f a b && (c a != c b) then 1 else 0
  have four_cut_mask5 : ∀ f : Fin 10 → Bool,
      (8 ≤ ∑ a : Fin 5, ∑ b : Fin 5, if edge5 f a b then 1 else (0 : ℕ)) →
      (∀ a b c, edge5 f a b = true → edge5 f a c = true → edge5 f b c = false) →
      ∃ c : Fin 5 → Bool, 8 ≤ cut5 f c := by decide +kernel
  let f (i : Fin 10) := decide (G.Adj (pairs5 i).1 (pairs5 i).2)
  have eq (a b : Fin 5) : edge5 f a b = true ↔ G.Adj a b := by
    unfold edge5
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨i, _, hf, hsame | hswap⟩
      · simpa [hsame.1, hsame.2, f] using hf
      · exact (by simpa [hswap.1, hswap.2, f] using hf : G.Adj b a).symm
    · intro hab
      have hr : a ≠ b := hab.ne
      have hp : ∃ i : Fin 10, (a = (pairs5 i).1 ∧ b = (pairs5 i).2) ∨
          (b = (pairs5 i).1 ∧ a = (pairs5 i).2) := by
        have cert : ∀ a b : Fin 5, a ≠ b → ∃ i : Fin 10,
            (a = (pairs5 i).1 ∧ b = (pairs5 i).2) ∨
            (b = (pairs5 i).1 ∧ a = (pairs5 i).2) := by decide
        exact cert a b hr
      obtain ⟨i, hi⟩ := hp
      refine ⟨i, by simp, ?_, hi⟩
      rcases hi with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · simpa [ha, hb, f] using hab
      · simpa [ha, hb, f] using hab.symm
  have h1 : 8 ≤ ∑ a : Fin 5, ∑ b : Fin 5, if edge5 f a b then 1 else (0 : ℕ) := by
    simpa [eq] using h
  have h2 (a b c : Fin 5) (hab : edge5 f a b = true) (hac : edge5 f a c = true) :
      edge5 f b c = false := by
    cases hbc : edge5 f b c
    · rfl
    · exact (tri {a,b,c} (is3Clique_triple_iff.2 ⟨(eq a b).1 hab,(eq a c).1 hac,(eq b c).1 hbc⟩)).elim
  obtain ⟨c,hc⟩ := four_cut_mask5 f h1 h2
  exact ⟨c, by simpa [cut5, Bool.and_eq_true, eq] using hc⟩

private theorem sum_on_complement (W : Finset (Fin 24)) (f : Fin 24 → Fin 24 → ℕ) :
    (∑ u ∈ Wᶜ, ∑ v ∈ Wᶜ, f u v) =
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W then f u v else 0 := by
  have hr : Wᶜ = univ.filter (fun u => u ∉ W) := by ext u; simp
  rw [hr, Finset.sum_filter]
  apply sum_congr rfl
  intro u _
  rw [Finset.sum_filter]
  by_cases h : u ∈ W <;> simp [h]

private theorem dense_remainder_cut (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (W : Finset (Fin 24)) (hcard : Wᶜ.card = 5)
    (h : 8 ≤ ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) :
    ∃ c : Fin 24 → Bool,
      8 ≤ ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ c u ≠ c v then 1 else (0 : ℕ) := by
  let R := Wᶜ
  let e : Fin 5 ≃ R := (Finset.equivFinOfCardEq hcard).symm
  let f : Fin 5 ↪ Fin 24 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let : DecidableRel (G.comap f).Adj := fun u v => inferInstanceAs (Decidable (G.Adj (f u) (f v)))
  let K := G.comap f
  have ktri : K.CliqueFree 3 := tri.comap (SimpleGraph.isContained_iff_exists_le_comap.2 ⟨f, le_rfl⟩)
  have count (F : Fin 24 → Fin 24 → ℕ) :
      (∑ i : Fin 5, ∑ j : Fin 5, F (f i) (f j)) =
        ∑ u, ∑ v, if u ∉ W ∧ v ∉ W then F u v else 0 := by
    rw [← sum_on_complement W F]
    calc
      _ = ∑ u : R, ∑ v : R, F u v := by
        change (∑ i : Fin 5, ∑ j : Fin 5, F (e i) (e j)) = _
        rw [e.sum_comp (fun u : R => ∑ j : Fin 5, F u (e j))]
        apply sum_congr rfl
        intro u _
        exact e.sum_comp (fun v : R => F u v)
      _ = ∑ u ∈ R, ∑ v : R, F u v :=
        Finset.sum_coe_sort R (fun u => ∑ v : R, F u v)
      _ = _ := by
        apply sum_congr rfl
        intro u _
        exact Finset.sum_coe_sort R (F u)
  have hk : 8 ≤ ∑ i : Fin 5, ∑ j : Fin 5, if K.Adj i j then 1 else (0 : ℕ) := by
    change 8 ≤ ∑ i : Fin 5, ∑ j : Fin 5, if G.Adj (f i) (f j) then 1 else (0 : ℕ)
    rw [count (fun u v => if G.Adj u v then 1 else 0)]
    simpa [ite_and] using h
  obtain ⟨r, hr⟩ := four_cut5 K ktri hk
  let c (u : Fin 24) : Bool := if hu : u ∈ R then r (e.symm ⟨u, hu⟩) else false
  have color (i : Fin 5) : c (f i) = r i := by simp [c, f]
  have equal_cut : (∑ i : Fin 5, ∑ j : Fin 5, if K.Adj i j ∧ r i ≠ r j then 1 else (0 : ℕ)) =
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ c u ≠ c v then 1 else (0 : ℕ) := by
    calc
      _ = ∑ i : Fin 5, ∑ j : Fin 5, if G.Adj (f i) (f j) ∧ c (f i) ≠ c (f j) then 1 else (0 : ℕ) := by
        simp [K, color]
      _ = _ := by
        rw [count (fun u v => if G.Adj u v ∧ c u ≠ c v then 1 else 0)]
        simp [ite_and]
  rw [equal_cut] at hr
  exact ⟨c, hr⟩

private theorem high_edge_with_four_remaining (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (maxd : ∀ u, G.degree u ≤ 10) {a b : Fin 24}
    (hab : G.Adj a b) (hdeg : G.degree a + G.degree b = 19)
    (h : let W := G.neighborFinset a ∪ G.neighborFinset b
      8 ≤ ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) :
    ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else (0 : ℕ)) ≤ 42 := by
  let W := G.neighborFinset a ∪ G.neighborFinset b
  have dis : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
    rw [Finset.disjoint_left]
    intro v hav hbv
    exact tri {a,b,v} (is3Clique_triple_iff.2 ⟨hab,(G.mem_neighborFinset _ _).1 hav,(G.mem_neighborFinset _ _).1 hbv⟩)
  have Wcard : W.card = 19 := by
    change (G.neighborFinset a ∪ G.neighborFinset b).card = 19
    rw [card_union_of_disjoint dis, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree, hdeg]
  have Rcard : Wᶜ.card = 5 := by simp [Finset.card_compl, Wcard]
  obtain ⟨r, hr⟩ := dense_remainder_cut G tri W Rcard h
  have hd : (∑ u, if u ∈ W then 0 else G.degree u) ≤ 50 := by
    calc
      _ ≤ ∑ u : Fin 24, if u ∈ W then 0 else 10 := by
        apply sum_le_sum
        intro u _
        by_cases hu : u ∈ W <;> simp [hu, maxd u]
      _ = ∑ _u ∈ Wᶜ, (10 : ℕ) := by
        rw [show Wᶜ = univ.filter (fun u => u ∉ W) from by ext u; simp, Finset.sum_filter]
        apply sum_congr rfl
        intro u _
        by_cases hu : u ∈ W <;> simp [hu]
      _ = 50 := by simp [Rcard]
  obtain ⟨c,hc⟩ := extend_by_flipping G W (fun u => decide (u ∈ G.neighborFinset a)) r
    (neighborhood_proper G tri a b)
  change (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else (0 : ℕ)) + _ ≤ _ at hc
  exact ⟨c, by omega⟩

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∃ v, G.degree v = 8) → (∀ v, G.degree v ≤ 10) →
  (∃ c : Fin 5 → Fin 24, ∀ i, G.Adj (c i) (c (i+1))) →
  (∀ y, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, G.Adj u v → (f v = f u+3 ∨ f v = f u+4 ∨ f v = f u+5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, G.Adj u v →
    (f v = f u+4 ∨ f v = f u+5 ∨ f v = f u+6 ∨ f v = f u+7)) →
  (∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card) →
  96 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 112 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (∑ u ∈ I, G.degree u) + 22 ≤ G.edgeFinset.card) →
  (∀ u v, G.Adj u v → (G.edgeFinset.filter (fun e =>
    ∀ z ∈ e, z ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 44 ≤ G.edgeFinset.card) →
  (∀ a b, let W := G.neighborFinset a ∪ G.neighborFinset b
    let k (u : Fin 24) (t : Bool) := ∑ v,
      if v ∈ W ∧ G.Adj u v ∧ t = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)
    42 < 2*(∑ u, if u ∈ W then 0 else min (k u false) (k u true)) +
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) →
  (∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19) →
  (∃ a b, G.Adj a b ∧ G.degree a + G.degree b = 19) →
  (∀ a b, G.Adj a b → G.degree a + G.degree b = 19 →
    let W := G.neighborFinset a ∪ G.neighborFinset b
    (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 7) →
  ∃ (a b : Fin 24), G.Adj a b ∧ ∃ r : Fin 24 → Bool,
    let W := G.neighborFinset a ∪ G.neighborFinset b
    2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∃ v, G.degree v = 8) → (∀ v, G.degree v ≤ 10) →
  (∃ c : Fin 5 → Fin 24, ∀ i, G.Adj (c i) (c (i+1))) →
  (∀ y, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, G.Adj u v → (f v = f u+3 ∨ f v = f u+4 ∨ f v = f u+5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, G.Adj u v →
    (f v = f u+4 ∨ f v = f u+5 ∨ f v = f u+6 ∨ f v = f u+7)) →
  (∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card) →
  96 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 112 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (∑ u ∈ I, G.degree u) + 22 ≤ G.edgeFinset.card) →
  (∀ u v, G.Adj u v → (G.edgeFinset.filter (fun e =>
    ∀ z ∈ e, z ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 44 ≤ G.edgeFinset.card) →
  (∀ a b, let W := G.neighborFinset a ∪ G.neighborFinset b
    let k (u : Fin 24) (t : Bool) := ∑ v,
      if v ∈ W ∧ G.Adj u v ∧ t = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)
    42 < 2*(∑ u, if u ∈ W then 0 else min (k u false) (k u true)) +
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) →
  (∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 18) →
  ∃ (a b : Fin 24), G.Adj a b ∧ ∃ r : Fin 24 → Bool,
    let W := G.neighborFinset a ∪ G.neighborFinset b
    2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro first second G maximal minD exactD maxD edgeD cycle no5 no8 no11 classes edgeLo edgeHi independent cover
  classical
  by_contra impossible
  push Not at impossible
  have greedy (a b : Fin 24) :
      let W := G.neighborFinset a ∪ G.neighborFinset b
      let k (u : Fin 24) (t : Bool) := ∑ v,
        if v ∈ W ∧ G.Adj u v ∧ t = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)
      42 < 2*(∑ u, if u ∈ W then 0 else min (k u false) (k u true)) +
        ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ) := by
    obtain ⟨c,hc⟩ := neighborhood_greedy G maximal.1 a b
    exact (impossible c).trans_le hc
  have sparse (a b : Fin 24) (hab : G.Adj a b) (hdeg : G.degree a + G.degree b = 19) :
      let W := G.neighborFinset a ∪ G.neighborFinset b
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 7 := by
    dsimp only
    by_contra! h
    obtain ⟨c,hc⟩ := high_edge_with_four_remaining G maximal.1 maxD hab hdeg (by omega)
    exact (impossible c).not_ge hc
  have finish (a b : Fin 24) (r : Fin 24 → Bool)
      (certificate :
        let W := G.neighborFinset a ∪ G.neighborFinset b
        2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
          (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42) : False := by
    let W := G.neighborFinset a ∪ G.neighborFinset b
    let c (u : Fin 24) : Bool := if u ∈ W then decide (u ∈ G.neighborFinset a) else r u
    have h := extension_cost G W (fun u => decide (u ∈ G.neighborFinset a)) r
      (neighborhood_proper G maximal.1 a b)
    exact (impossible c).not_ge (h.trans_le certificate)
  by_cases high : ∃ a b, G.Adj a b ∧ G.degree a + G.degree b = 19
  · obtain ⟨a,b,_,r,hr⟩ := first G maximal minD exactD maxD cycle no5 no8 no11 classes edgeLo edgeHi
      independent cover greedy edgeD high sparse
    exact finish a b r hr
  · have low (a b : Fin 24) (hab : G.Adj a b) : G.degree a + G.degree b ≤ 18 := by
      have h := edgeD a b hab
      by_contra! hn
      exact high ⟨a,b,hab,by omega⟩
    obtain ⟨a,b,_,r,hr⟩ := second G maximal minD exactD maxD cycle no5 no8 no11 classes edgeLo edgeHi
      independent cover greedy low
    exact finish a b r hr

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2
