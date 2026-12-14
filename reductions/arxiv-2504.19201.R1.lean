import OMAStatements.S_arxiv_2504_19201

/-!
# Triangle expansions in bridgeless cubic multigraphs: reduction to cycle double covers

Source: G. Mazzuoccolo and V. Mkrtchyan, *Expanding vertices to triangles in cubic graphs*,
arXiv:2504.19201, Conjecture 8 (`T(G) ≤ |V(G)| / 10`), with Remark 1, Theorem 5 and Conjecture 11.

The target says: a bridgeless cubic loopless multigraph `G` has four parity subgraphs
`J 0, …, J 3` (every vertex has odd degree in each), every edge is in one or two of them, and
at most `|V(G)| / 10` vertices have degree three in one of them.

## What this file proves with no hypothesis

* `class_one`: if `G` is cubic and has a proper 3-edge-colouring, then the three colour
  classes and a second copy of the first one are four perfect matchings that cover every edge
  once or twice. No vertex has degree three, so the bound holds with zero.
* `cover_of_cdc`: Theorem 5 of the paper, for one graph. If five even subgraphs
  `C 0, …, C 4` cover every edge of a cubic graph exactly twice, then the four sets
  `J i = E(G) \ (C 0 ∆ C (i + 1))` are parity subgraphs, every edge is in one or two of them,
  and a vertex with degree three in some `J i` is not on `C 0`.
* `split_closed` and `reduce_to_connected`: the bound is additive over connected
  components. If a vertex set `S` is closed under adjacency, the target for the two induced
  graphs on `S` and on `V(G) \ S` gives the target for `G`. So the target follows from its
  restriction to connected graphs.

## The two hypotheses

Both are about graphs that are loopless, cubic, bridgeless, connected and not
3-edge-colourable.

* `H1` is the 5-Cycle Double Cover Conjecture (Conjecture 3 of the paper) for these graphs:
  there are five even subgraphs that cover every edge exactly twice.
* `H2` is the open direction of Conjecture 11 of the paper, for cubic graphs and written for
  one graph at a time: if such a graph has a 5-cycle double cover, then it has one whose
  first even subgraph `C 0` misses at most `|V(G)| / 10` vertices. In a cubic graph
  `|E(G)| = 3 |V(G)| / 2` and an even subgraph has as many edges as vertices of degree two,
  so this is the condition `|C 0| ≥ 3 |E(G)| / 5` of Conjecture 10. The paper proves that the
  Petersen Colouring Conjecture gives it (Theorem 6).

`main` proves the target from `H1` and `H2`: `reduce_to_connected` leaves connected graphs,
`class_one` does the 3-edge-colourable ones, and `cover_of_cdc` turns the cover that `H1` and
`H2` give into the four parity subgraphs.
-/

namespace OMA.R_arxiv_2504_19201_R1

open OMA.S_arxiv_2504_19201

/-- The 5-Cycle Double Cover Conjecture for connected bridgeless cubic multigraphs that have no
proper 3-edge-colouring. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    ∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)

/-- The open direction of Conjecture 11 of the paper for one cubic graph, for the same graphs:
a 5-cycle double cover can be replaced by one whose first even subgraph misses at most a tenth
of the vertices. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    (∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    ∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2) ∧
      10 * {v : Fin n | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard ≤ G.vertexSet.ncard

/-! ### Counting at a vertex of degree three -/

/-- The number of elements of a set among three different elements. -/
theorem ncard_triple_inter {β : Type} [DecidableEq β] (a b c : β) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (X : Set β) [DecidablePred (· ∈ X)] :
    (({a, b, c} : Set β) ∩ X).ncard =
      (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0) + (if c ∈ X then 1 else 0) := by
  have h : (({a, b, c} : Set β) ∩ X) = ↑((({a, b, c} : Finset β)).filter (· ∈ X)) := by
    ext e
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]

/-- The degree of a vertex with incident edges `a`, `b`, `c` in an edge set. -/
theorem degreeIn_eq {n m : ℕ} (G : Graph (Fin n) (Fin m)) (v : Fin n) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv : G.incidenceSet v = {a, b, c})
    (X : Set (Fin m)) [DecidablePred (· ∈ X)] :
    degreeIn G X v =
      (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0) + (if c ∈ X then 1 else 0) := by
  unfold degreeIn
  rw [hv]
  exact ncard_triple_inter a b c hab hac hbc X

/-- A point that is not a vertex has degree zero. -/
theorem degreeIn_eq_zero {n m : ℕ} (G : Graph (Fin n) (Fin m)) (v : Fin n)
    (hv : v ∉ G.vertexSet) (X : Set (Fin m)) : degreeIn G X v = 0 := by
  unfold degreeIn
  have h : G.incidenceSet v = ∅ := by
    ext e
    simp only [Graph.mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
    exact fun he => hv he.vertex_mem
  rw [h, Set.empty_inter, Set.ncard_empty]

/-- The number of indices with a property, as a sum. -/
theorem ncard_setOf_fin {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    {i : Fin k | P i}.ncard = ∑ i : Fin k, (if P i then (1 : ℕ) else 0) := by
  have h : {i : Fin k | P i} = ↑(Finset.univ.filter P) := by
    ext i
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter]

/-! ### Propositional facts used at one vertex or one edge -/

/-- If two edge sets have even degree at a vertex of degree three, the set of edges on which
they agree has odd degree there. -/
theorem parity_aux (p0 q0 r0 p q r : Prop) [Decidable p0] [Decidable q0] [Decidable r0]
    [Decidable p] [Decidable q] [Decidable r] [Decidable (p0 ↔ p)] [Decidable (q0 ↔ q)]
    [Decidable (r0 ↔ r)]
    (h0 : ((if p0 then (1 : ℕ) else 0) + (if q0 then 1 else 0) + (if r0 then 1 else 0)) % 2 = 0)
    (h1 : ((if p then (1 : ℕ) else 0) + (if q then 1 else 0) + (if r then 1 else 0)) % 2 = 0) :
    ((if (p0 ↔ p) then (1 : ℕ) else 0) + (if (q0 ↔ q) then 1 else 0) +
      (if (r0 ↔ r) then 1 else 0)) % 2 = 1 := by
  by_cases hp0 : p0 <;> by_cases hq0 : q0 <;> by_cases hr0 : r0 <;>
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    simp [hp0, hq0, hr0, hp, hq, hr] at h0 h1 ⊢

/-- An edge set with even degree at a vertex of degree three contains none or two of the
three edges. -/
theorem even_aux (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (h : ((if p then (1 : ℕ) else 0) + (if q then 1 else 0) + (if r then 1 else 0)) % 2 = 0) :
    (p → q ∨ r) ∧ (q → p ∨ r) ∧ (r → p ∨ q) ∧ ¬ (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr] at h ⊢

/-- An edge in exactly two of five sets: the first set agrees on this edge with one or two of
the other four. -/
theorem cover_aux (P : Fin 5 → Prop) (h : {j : Fin 5 | P j}.ncard = 2) :
    (∃ i : Fin 4, (P 0 ↔ P i.succ)) ∧ {i : Fin 4 | (P 0 ↔ P i.succ)}.ncard ≤ 2 := by
  classical
  have e0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl
  have e1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl
  have e2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
  have e3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
  rw [ncard_setOf_fin, Fin.sum_univ_five] at h
  constructor
  · by_contra hne
    have a0 := fun hi => hne ⟨0, hi⟩
    have a1 := fun hi => hne ⟨1, hi⟩
    have a2 := fun hi => hne ⟨2, hi⟩
    have a3 := fun hi => hne ⟨3, hi⟩
    rw [e0] at a0
    rw [e1] at a1
    rw [e2] at a2
    rw [e3] at a3
    by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
      by_cases h4 : P 4 <;> simp [h0, h1, h2, h3, h4] at h a0 a1 a2 a3
  · rw [ncard_setOf_fin, Fin.sum_univ_four, e0, e1, e2, e3]
    by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
      by_cases h4 : P 4 <;> simp [h0, h1, h2, h3, h4] at h ⊢

/-- Three different colours: each colour class has exactly one of the three edges. -/
theorem color_aux : ∀ (x y z : Fin 3) (i : Fin 4), x ≠ y → x ≠ z → y ≠ z →
    (x.val = i.val % 3 ∧ y.val ≠ i.val % 3 ∧ z.val ≠ i.val % 3) ∨
    (x.val ≠ i.val % 3 ∧ y.val = i.val % 3 ∧ z.val ≠ i.val % 3) ∨
    (x.val ≠ i.val % 3 ∧ y.val ≠ i.val % 3 ∧ z.val = i.val % 3) := by decide

/-- Each of the three colours is used by at most two of the four matchings. -/
theorem count_aux (k : Fin 3) : {i : Fin 4 | k.val = i.val % 3}.ncard ≤ 2 := by
  rw [ncard_setOf_fin, Fin.sum_univ_four]
  revert k
  decide

/-! ### Class one: a proper 3-edge-colouring gives four perfect matchings -/

/-- A cubic graph with a proper 3-edge-colouring has four perfect matchings that cover every
edge once or twice. -/
theorem class_one {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hcub : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (c : Fin m → Fin 3) (hc : ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) :
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, degreeIn G (J i) v = 1) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Fin 4 → Set (Fin m),
      ∀ i e, e ∈ J i ↔ (e ∈ G.edgeSet ∧ (c e).val = i.val % 3) :=
    ⟨fun i => {e | e ∈ G.edgeSet ∧ (c e).val = i.val % 3}, fun i e => Iff.rfl⟩
  refine ⟨J, fun i e he => ((hJ i e).mp he).1, ?_, ?_⟩
  · intro i v hv
    obtain ⟨a, b, d, hab, had, hbd, hABC⟩ := Set.ncard_eq_three.mp (hcub v hv)
    have haI : a ∈ G.incidenceSet v := by rw [hABC]; simp
    have hbI : b ∈ G.incidenceSet v := by rw [hABC]; simp
    have hdI : d ∈ G.incidenceSet v := by rw [hABC]; simp
    have haE : a ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v haI
    have hbE : b ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v hbI
    have hdE : d ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v hdI
    have hcab : c a ≠ c b := fun h => hab (hc v hv haI hbI h)
    have hcad : c a ≠ c d := fun h => had (hc v hv haI hdI h)
    have hcbd : c b ≠ c d := fun h => hbd (hc v hv hbI hdI h)
    rw [degreeIn_eq G v a b d hab had hbd hABC]
    rcases color_aux (c a) (c b) (c d) i hcab hcad hcbd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ <;> simp [hJ, haE, hbE, hdE, h1, h2, h3]
  · intro e he
    have hlt := (c e).isLt
    refine ⟨⟨⟨(c e).val, by omega⟩, (hJ _ e).mpr ⟨he, ?_⟩⟩, ?_⟩
    · show (c e).val = (c e).val % 3
      omega
    · have hset : {i : Fin 4 | e ∈ J i} = {i : Fin 4 | (c e).val = i.val % 3} := by
        ext i
        simp [hJ, he]
      rw [hset]
      exact count_aux (c e)

/-! ### Theorem 5 of the paper: from a 5-cycle double cover to four parity subgraphs -/

/-- An edge `z` at a vertex is not in `C 0`, the other two edges `x`, `y` are in `C 0` and in
`C k`. Then a third even subgraph through `z` uses `x` or `y`, which is then in three of the
five subgraphs. -/
theorem no_third_cycle {m : ℕ} (C : Fin 5 → Set (Fin m)) (k : Fin 5) (hk : k ≠ 0)
    (x y z : Fin m)
    (hx : {j : Fin 5 | x ∈ C j}.ncard = 2) (hy : {j : Fin 5 | y ∈ C j}.ncard = 2)
    (hz : {j : Fin 5 | z ∈ C j}.ncard = 2)
    (hx0 : x ∈ C 0) (hy0 : y ∈ C 0) (hz0 : z ∉ C 0)
    (fx : x ∈ C 0 → x ∈ C k) (fy : y ∈ C 0 → y ∈ C k) (fz : z ∈ C k → z ∈ C 0)
    (hzj : ∀ j, z ∈ C j → x ∈ C j ∨ y ∈ C j) : False := by
  have hne : {j : Fin 5 | z ∈ C j}.Nonempty := by
    rw [← Set.ncard_pos]
    omega
  obtain ⟨j, hj⟩ := hne
  have hzj' : z ∈ C j := hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hz0 hzj'
  have hjk : j ≠ k := by
    rintro rfl
    exact hz0 (fz hzj')
  have key : ∀ w : Fin m, w ∈ C 0 → w ∈ C k → w ∈ C j →
      {t : Fin 5 | w ∈ C t}.ncard = 2 → False := by
    intro w w0 wk wj hw
    have hsub : ({0, k, j} : Set (Fin 5)) ⊆ {t : Fin 5 | w ∈ C t} := by
      intro t ht
      rcases ht with rfl | rfl | rfl
      · exact w0
      · exact wk
      · exact wj
    have h3 : ({0, k, j} : Set (Fin 5)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨0, k, j, hk.symm, hj0.symm, hjk.symm, rfl⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  rcases hzj j hzj' with h | h
  · exact key x hx0 (fx hx0) h hx
  · exact key y hy0 (fy hy0) h hy

/-- Theorem 5 of the paper for one cubic graph: five even subgraphs that cover every edge
exactly twice give four parity subgraphs that cover every edge once or twice, and every vertex
with degree three in one of them is a vertex that `C 0` misses. -/
theorem cover_of_cdc {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hcub : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (C : Fin 5 → Set (Fin m))
    (heven : ∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v))
    (hdbl : ∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2) :
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      (∀ v, (∃ i, degreeIn G (J i) v = 3) → v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Fin 4 → Set (Fin m),
      ∀ i e, e ∈ J i ↔ (e ∈ G.edgeSet ∧ (e ∈ C 0 ↔ e ∈ C i.succ)) :=
    ⟨fun i => {e | e ∈ G.edgeSet ∧ (e ∈ C 0 ↔ e ∈ C i.succ)}, fun i e => Iff.rfl⟩
  refine ⟨J, fun i e he => ((hJ i e).mp he).1, ?_, ?_, ?_⟩
  · intro i v hv
    obtain ⟨a, b, d, hab, had, hbd, hABC⟩ := Set.ncard_eq_three.mp (hcub v hv)
    have haE : a ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)
    have hbE : b ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)
    have hdE : d ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)
    have h0 := Nat.even_iff.mp (heven 0 v hv)
    have h1 := Nat.even_iff.mp (heven i.succ v hv)
    rw [degreeIn_eq G v a b d hab had hbd hABC] at h0 h1
    rw [Nat.odd_iff, degreeIn_eq G v a b d hab had hbd hABC]
    simp only [hJ, haE, hbE, hdE, true_and]
    exact parity_aux _ _ _ _ _ _ h0 h1
  · intro e he
    obtain ⟨⟨i, hi⟩, hle⟩ := cover_aux (fun j => e ∈ C j) (hdbl e he)
    refine ⟨⟨i, (hJ i e).mpr ⟨he, hi⟩⟩, ?_⟩
    have hset : {i : Fin 4 | e ∈ J i} = {i : Fin 4 | (e ∈ C 0 ↔ e ∈ C i.succ)} := by
      ext i
      simp [hJ, he]
    rw [hset]
    exact hle
  · rintro v ⟨i, hi⟩
    have hv : v ∈ G.vertexSet := by
      by_contra hv
      rw [degreeIn_eq_zero G v hv] at hi
      omega
    refine ⟨hv, ?_⟩
    obtain ⟨a, b, d, hab, had, hbd, hABC⟩ := Set.ncard_eq_three.mp (hcub v hv)
    have haE : a ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)
    have hbE : b ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)
    have hdE : d ∈ G.edgeSet := G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)
    rw [degreeIn_eq G v a b d hab had hbd hABC] at hi ⊢
    have hall : a ∈ J i ∧ b ∈ J i ∧ d ∈ J i := by
      by_cases ha : a ∈ J i <;> by_cases hb : b ∈ J i <;> by_cases hd : d ∈ J i <;>
        simp [ha, hb, hd] at hi ⊢
    obtain ⟨ha, hb, hd⟩ := hall
    have fa := ((hJ i a).mp ha).2
    have fb := ((hJ i b).mp hb).2
    have fd := ((hJ i d).mp hd).2
    have ev : ∀ j : Fin 5, (a ∈ C j → b ∈ C j ∨ d ∈ C j) ∧ (b ∈ C j → a ∈ C j ∨ d ∈ C j) ∧
        (d ∈ C j → a ∈ C j ∨ b ∈ C j) ∧ ¬ (a ∈ C j ∧ b ∈ C j ∧ d ∈ C j) := by
      intro j
      have hj := Nat.even_iff.mp (heven j v hv)
      rw [degreeIn_eq G v a b d hab had hbd hABC] at hj
      exact even_aux _ _ _ hj
    have hk : (i.succ : Fin 5) ≠ 0 := Fin.succ_ne_zero i
    have hda := hdbl a haE
    have hdb := hdbl b hbE
    have hdd := hdbl d hdE
    obtain ⟨e1, e2, e3, e4⟩ := ev 0
    have Sab : a ∈ C 0 → b ∈ C 0 → d ∉ C 0 → False := fun p q r =>
      no_third_cycle C i.succ hk a b d hda hdb hdd p q r fa.mp fb.mp fd.mpr
        (fun j hj => (ev j).2.2.1 hj)
    have Sad : a ∈ C 0 → d ∈ C 0 → b ∉ C 0 → False := fun p q r =>
      no_third_cycle C i.succ hk a d b hda hdd hdb p q r fa.mp fd.mp fb.mpr
        (fun j hj => (ev j).2.1 hj)
    have Sbd : b ∈ C 0 → d ∈ C 0 → a ∉ C 0 → False := fun p q r =>
      no_third_cycle C i.succ hk b d a hdb hdd hda p q r fb.mp fd.mp fa.mpr
        (fun j hj => (ev j).1 hj)
    have hnone : a ∉ C 0 ∧ b ∉ C 0 ∧ d ∉ C 0 := by
      by_cases pa : a ∈ C 0 <;> by_cases pb : b ∈ C 0 <;> by_cases pd : d ∈ C 0
      · exact absurd ⟨pa, pb, pd⟩ e4
      · exact (Sab pa pb pd).elim
      · exact (Sad pa pd pb).elim
      · exact absurd (e1 pa) (not_or.mpr ⟨pb, pd⟩)
      · exact (Sbd pb pd pa).elim
      · exact absurd (e2 pb) (not_or.mpr ⟨pa, pd⟩)
      · exact absurd (e3 pd) (not_or.mpr ⟨pa, pb⟩)
      · exact ⟨pa, pb, pd⟩
    simp [hnone.1, hnone.2.1, hnone.2.2]

/-! ### Induced graphs on vertex sets closed under adjacency -/

/-- At a vertex of a closed set, the induced graph has the same incident edges. -/
theorem induce_incidenceSet {n m : ℕ} (G : Graph (Fin n) (Fin m)) (T : Set (Fin n))
    (hT : ∀ e x y, G.IsLink e x y → x ∈ T → y ∈ T) (v : Fin n) (hv : v ∈ T) :
    (G.induce T).incidenceSet v = G.incidenceSet v := by
  ext e
  rw [Graph.mem_incidenceSet, Graph.mem_incidenceSet]
  constructor
  · rintro ⟨y, hy⟩
    rw [Graph.induce_isLink] at hy
    exact ⟨y, hy.1⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [Graph.induce_isLink]
    exact ⟨hy, hv, hT e v y hy hv⟩

/-- An edge of an induced graph has both ends in the set. -/
theorem induce_edge_ends {n m : ℕ} (G : Graph (Fin n) (Fin m)) (T : Set (Fin n)) (e : Fin m)
    (he : e ∈ (G.induce T).edgeSet) : ∃ x y, G.IsLink e x y ∧ x ∈ T ∧ y ∈ T := by
  obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
  rw [Graph.induce_isLink] at h
  exact ⟨x, y, h⟩

/-- An edge of the induced graph on `T` is not incident with a vertex outside `T`. -/
theorem not_inc_of_mem_induce_edgeSet {n m : ℕ} (G : Graph (Fin n) (Fin m)) (T : Set (Fin n))
    (e : Fin m) (v : Fin n) (he : e ∈ (G.induce T).edgeSet) (hv : v ∉ T) : ¬ G.Inc e v := by
  obtain ⟨x, y, hl, hx, hy⟩ := induce_edge_ends G T e he
  intro hinc
  rcases hinc.eq_or_eq_of_isLink hl with h | h
  · exact hv (h ▸ hx)
  · exact hv (h ▸ hy)

/-- The induced graph on a closed set is bridgeless when the graph is. -/
theorem induce_bridgeless {n m : ℕ} (G : Graph (Fin n) (Fin m)) (T : Set (Fin n))
    (hT : ∀ e x y, G.IsLink e x y → x ∈ T → y ∈ T) (hbr : Bridgeless G) :
    Bridgeless (G.induce T) := by
  unfold Bridgeless at hbr ⊢
  intro S
  have h : {e : Fin m | ∃ x ∈ S, ∃ y ∉ S, (G.induce T).IsLink e x y} =
      {e : Fin m | ∃ x ∈ S ∩ T, ∃ y ∉ S ∩ T, G.IsLink e x y} := by
    ext e
    constructor
    · rintro ⟨x, hx, y, hy, hl⟩
      rw [Graph.induce_isLink] at hl
      exact ⟨x, ⟨hx, hl.2.1⟩, y, fun h => hy h.1, hl.1⟩
    · rintro ⟨x, hx, y, hy, hl⟩
      have hyT : y ∈ T := hT e x y hl hx.2
      refine ⟨x, hx.1, y, fun h => hy ⟨h, hyT⟩, ?_⟩
      rw [Graph.induce_isLink]
      exact ⟨hl, hx.2, hyT⟩
  rw [h]
  exact hbr (S ∩ T)

/-- Degree in `G` and in the induced graph on a closed set `T`, at a vertex of `T`: edges that
are not incident with the vertex do not count. -/
theorem degreeIn_union_induce {n m : ℕ} (G : Graph (Fin n) (Fin m)) (T : Set (Fin n))
    (hT : ∀ e x y, G.IsLink e x y → x ∈ T → y ∈ T) (v : Fin n) (hv : v ∈ T)
    (X Y : Set (Fin m)) (hY : ∀ e ∈ Y, ¬ G.Inc e v) :
    degreeIn G (X ∪ Y) v = degreeIn (G.induce T) X v := by
  unfold degreeIn
  rw [induce_incidenceSet G T hT v hv]
  congr 1
  ext e
  constructor
  · rintro ⟨he, hx | hy⟩
    · exact ⟨he, hx⟩
    · exact absurd ((G.mem_incidenceSet v e).mp he) (hY e hy)
  · rintro ⟨he, hx⟩
    exact ⟨he, Or.inl hx⟩

/-- Component additivity: if `S` is closed under adjacency, the target for the induced graphs
on `S` and on `V(G) \ S` gives the target for `G`. -/
theorem split_closed {n m : ℕ} (G : Graph (Fin n) (Fin m)) (S : Set (Fin n))
    (hSV : S ⊆ G.vertexSet) (hS : ∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S)
    (h1 : ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ (G.induce S).edgeSet) ∧
      (∀ i, ∀ v ∈ S, Odd (degreeIn (G.induce S) (J i) v)) ∧
      (∀ e ∈ (G.induce S).edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, degreeIn (G.induce S) (J i) v = 3}.ncard ≤ S.ncard)
    (h2 : ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ (G.induce (G.vertexSet \ S)).edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet \ S, Odd (degreeIn (G.induce (G.vertexSet \ S)) (J i) v)) ∧
      (∀ e ∈ (G.induce (G.vertexSet \ S)).edgeSet,
        (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, degreeIn (G.induce (G.vertexSet \ S)) (J i) v = 3}.ncard ≤
        (G.vertexSet \ S).ncard) :
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard := by
  obtain ⟨J1, a1, b1, c1, d1⟩ := h1
  obtain ⟨J2, a2, b2, c2, d2⟩ := h2
  have hS' : ∀ e x y, G.IsLink e x y → x ∈ G.vertexSet \ S → y ∈ G.vertexSet \ S := by
    intro e x y hl hx
    exact ⟨hl.right_mem, fun hy => hx.2 (hS e y x hl.symm hy)⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin 4 → Set (Fin m), ∀ i, J i = J1 i ∪ J2 i :=
    ⟨fun i => J1 i ∪ J2 i, fun i => rfl⟩
  have deg1 : ∀ i, ∀ v ∈ S, degreeIn G (J i) v = degreeIn (G.induce S) (J1 i) v := by
    intro i v hv
    rw [hJ i]
    exact degreeIn_union_induce G S hS v hv (J1 i) (J2 i)
      (fun e he => not_inc_of_mem_induce_edgeSet G _ e v (a2 i he) (fun h => h.2 hv))
  have deg2 : ∀ i, ∀ v ∈ G.vertexSet \ S,
      degreeIn G (J i) v = degreeIn (G.induce (G.vertexSet \ S)) (J2 i) v := by
    intro i v hv
    rw [hJ i, Set.union_comm]
    exact degreeIn_union_induce G _ hS' v hv (J2 i) (J1 i)
      (fun e he => not_inc_of_mem_induce_edgeSet G _ e v (a1 i he) hv.2)
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · intro i e he
    rw [hJ i] at he
    rcases he with he | he
    · obtain ⟨x, y, hl, -, -⟩ := induce_edge_ends G _ e (a1 i he)
      exact hl.edge_mem
    · obtain ⟨x, y, hl, -, -⟩ := induce_edge_ends G _ e (a2 i he)
      exact hl.edge_mem
  · intro i v hv
    by_cases hvS : v ∈ S
    · rw [deg1 i v hvS]
      exact b1 i v hvS
    · rw [deg2 i v ⟨hv, hvS⟩]
      exact b2 i v ⟨hv, hvS⟩
  · intro e he
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    by_cases hxS : x ∈ S
    · have heS : e ∈ (G.induce S).edgeSet := by
        rw [Graph.edgeSet_induce]
        exact ⟨x, y, hl, hxS, hS e x y hl hxS⟩
      have hnot : ∀ i, e ∉ J2 i := fun i hi =>
        not_inc_of_mem_induce_edgeSet G _ e x (a2 i hi) (fun h => h.2 hxS) hl.inc_left
      obtain ⟨⟨i, hi⟩, hcard⟩ := c1 e heS
      refine ⟨⟨i, by rw [hJ i]; exact Or.inl hi⟩, ?_⟩
      have hset : {i : Fin 4 | e ∈ J i} = {i : Fin 4 | e ∈ J1 i} := by
        ext i
        simp [hJ i, hnot i]
      rw [hset]
      exact hcard
    · have hxS' : x ∈ G.vertexSet \ S := ⟨hl.left_mem, hxS⟩
      have heS : e ∈ (G.induce (G.vertexSet \ S)).edgeSet := by
        rw [Graph.edgeSet_induce]
        exact ⟨x, y, hl, hxS', hS' e x y hl hxS'⟩
      have hnot : ∀ i, e ∉ J1 i := fun i hi =>
        not_inc_of_mem_induce_edgeSet G _ e x (a1 i hi) hxS hl.inc_left
      obtain ⟨⟨i, hi⟩, hcard⟩ := c2 e heS
      refine ⟨⟨i, by rw [hJ i]; exact Or.inr hi⟩, ?_⟩
      have hset : {i : Fin 4 | e ∈ J i} = {i : Fin 4 | e ∈ J2 i} := by
        ext i
        simp [hJ i, hnot i]
      rw [hset]
      exact hcard
  · have hsub : {v : Fin n | ∃ i, degreeIn G (J i) v = 3} ⊆
        {v : Fin n | ∃ i, degreeIn (G.induce S) (J1 i) v = 3} ∪
          {v : Fin n | ∃ i, degreeIn (G.induce (G.vertexSet \ S)) (J2 i) v = 3} := by
      rintro v ⟨i, hi⟩
      by_cases hv : v ∈ G.vertexSet
      · by_cases hvS : v ∈ S
        · left
          exact ⟨i, by rw [← deg1 i v hvS]; exact hi⟩
        · right
          exact ⟨i, by rw [← deg2 i v ⟨hv, hvS⟩]; exact hi⟩
      · rw [degreeIn_eq_zero G v hv] at hi
        omega
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hun := Set.ncard_union_le {v : Fin n | ∃ i, degreeIn (G.induce S) (J1 i) v = 3}
      {v : Fin n | ∃ i, degreeIn (G.induce (G.vertexSet \ S)) (J2 i) v = 3}
    have hV : (G.vertexSet \ S).ncard + S.ncard = G.vertexSet.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hSV
    omega

/-- The target follows from its restriction to connected graphs. Connected is written as: the
only nonempty vertex set that is closed under adjacency is the whole vertex set. -/
theorem reduce_to_connected
    (hconn : ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
      (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
      Bridgeless G →
      (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
        (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
      ∃ J : Fin 4 → Set (Fin m),
        (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
        (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
        10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard) :
    ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
      (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
      Bridgeless G →
      ∃ J : Fin 4 → Set (Fin m),
        (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
        (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
        10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard := by
  intro n m
  suffices h : ∀ (k : ℕ) (G : Graph (Fin n) (Fin m)), G.vertexSet.ncard = k →
      (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
      (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
      Bridgeless G →
      ∃ J : Fin 4 → Set (Fin m),
        (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
        (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
        10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard from
    fun G => h _ G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hk hloop hcub hbr
    by_cases hc : ∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
        (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet
    · exact hconn n m G hloop hcub hbr hc
    · push Not at hc
      obtain ⟨S, hSV, hSne, hS, hSneq⟩ := hc
      have hS' : ∀ e x y, G.IsLink e x y → x ∈ G.vertexSet \ S → y ∈ G.vertexSet \ S := by
        intro e x y hl hx
        exact ⟨hl.right_mem, fun hy => hx.2 (hS e y x hl.symm hy)⟩
      have hV : (G.vertexSet \ S).ncard + S.ncard = G.vertexSet.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hSV
      have hpos1 : 0 < S.ncard := hSne.ncard_pos
      have hne2 : (G.vertexSet \ S).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact hSneq (Set.Subset.antisymm hSV hempty)
      have hpos2 : 0 < (G.vertexSet \ S).ncard := hne2.ncard_pos
      have loop1 : ∀ (T : Set (Fin n)) (e : Fin m) (v : Fin n), ¬ (G.induce T).IsLoopAt e v := by
        intro T e v h
        have h' : (G.induce T).IsLink e v v := h
        rw [Graph.induce_isLink] at h'
        exact hloop e v h'.1
      have cub1 : ∀ v ∈ (G.induce S).vertexSet, ((G.induce S).incidenceSet v).ncard = 3 := by
        intro v hv
        have hvS : v ∈ S := hv
        rw [induce_incidenceSet G S hS v hvS]
        exact hcub v (hSV hvS)
      have cub2 : ∀ v ∈ (G.induce (G.vertexSet \ S)).vertexSet,
          ((G.induce (G.vertexSet \ S)).incidenceSet v).ncard = 3 := by
        intro v hv
        have hvS : v ∈ G.vertexSet \ S := hv
        rw [induce_incidenceSet G _ hS' v hvS]
        exact hcub v hvS.1
      have r1 := ih S.ncard (by omega) (G.induce S) rfl (loop1 S) cub1
        (induce_bridgeless G S hS hbr)
      have r2 := ih (G.vertexSet \ S).ncard (by omega) (G.induce (G.vertexSet \ S)) rfl
        (loop1 _) cub2 (induce_bridgeless G _ hS' hbr)
      exact split_closed G S hSV hS r1 r2

/-- Conjecture 8 of the paper from the 5-Cycle Double Cover Conjecture and the cubic case of
Conjecture 11, both for connected graphs with no proper 3-edge-colouring. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_19201.main := by
  intro h1 h2
  apply reduce_to_connected
  intro n m G hloop hcub hbr hconn
  by_cases h3 : ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)
  · obtain ⟨c, hc⟩ := h3
    obtain ⟨J, hJE, hJdeg, hJcov⟩ := class_one G hcub c hc
    refine ⟨J, hJE, fun i v hv => by rw [hJdeg i v hv]; exact odd_one, hJcov, ?_⟩
    have hempty : {v : Fin n | ∃ i, degreeIn G (J i) v = 3} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨i, hi⟩
      by_cases hv : v ∈ G.vertexSet
      · rw [hJdeg i v hv] at hi
        omega
      · rw [degreeIn_eq_zero G v hv] at hi
        omega
    rw [hempty, Set.ncard_empty]
    omega
  · obtain ⟨C, -, hCeven, hCdbl, hCbig⟩ :=
      h2 n m G hloop hcub hbr hconn h3 (h1 n m G hloop hcub hbr hconn h3)
    obtain ⟨J, hJE, hJodd, hJcov, hJbad⟩ := cover_of_cdc G hcub C hCeven hCdbl
    refine ⟨J, hJE, hJodd, hJcov, ?_⟩
    have hsub : {v : Fin n | ∃ i, degreeIn G (J i) v = 3} ⊆
        {v : Fin n | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0} := fun v hv => hJbad v hv
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

end OMA.R_arxiv_2504_19201_R1
