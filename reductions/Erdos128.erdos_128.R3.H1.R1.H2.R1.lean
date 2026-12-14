import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1

/-!
Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1 of step Erdos128.erdos_128.R3.H1.R1.H2
Credit: @silvermpx

Splits the 3-colourable core by whether two distinct vertices have neighbourhoods
covering half of the graph.
  H1: some two distinct vertices x, y have 2 |N(x) ∪ N(y)| ≥ n.
  H2: no two distinct vertices do. Then every edge xy has 2 (d(x) + d(y)) < n, which
      gives 8 e(G) < n², so the edge density lies strictly between 4/25 and 1/4 of n²/2.
The second branch is the one where the neighbourhood-based halves of the desk notes
(#928420, #930003) have room; the first branch carries the near-extremal structures.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1

open Finset

/-- In a triangle-free graph in which no two distinct vertices have neighbourhoods covering
half of the vertex set, fewer than `n² / 8` edges are present. -/
lemma eight_mul_edges_lt_sq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) (hne : Nonempty V)
    (hB : ∀ x y : V, x ≠ y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    8 * G.edgeSet.ncard < Fintype.card V ^ 2 := by
  classical
  have hnpos : 0 < Fintype.card V := Fintype.card_pos
  -- every edge has 2 (d x + d y) + 1 ≤ n
  have hedge : ∀ x y : V, G.Adj x y →
      2 * (G.degree x + G.degree y) + 1 ≤ Fintype.card V := by
    intro x y hxy
    have hdisj : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      rw [SimpleGraph.mem_neighborFinset] at hzx hzy
      exact hcf {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hzx, hzy⟩)
    have hset : G.neighborSet x ∪ G.neighborSet y =
        ((G.neighborFinset x ∪ G.neighborFinset y : Finset V) : Set V) := by
      ext z
      simp
    have hcard : (G.neighborSet x ∪ G.neighborSet y).ncard = G.degree x + G.degree y := by
      rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h := hB x y hxy.ne
    rw [hcard] at h
    omega
  -- double counting over ordered adjacent pairs
  have hswap : ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u =
      ∑ u : V, G.degree u * G.degree u := by
    have h1 : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u =
        ∑ u : V, if G.Adj v u then G.degree u else 0 := by
      intro v
      rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h2 : ∑ v : V, (if G.Adj v u then G.degree u else 0) =
        ∑ v ∈ G.neighborFinset u, G.degree u := by
      rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [SimpleGraph.adj_comm]
    rw [h2, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
  have hself : ∑ v : V, ∑ _u ∈ G.neighborFinset v, G.degree v =
      ∑ v : V, G.degree v * G.degree v := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
  have hone : ∑ v : V, ∑ _u ∈ G.neighborFinset v, (1 : ℕ) = ∑ v : V, G.degree v := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
  have hcount : ∑ v : V, ∑ _u ∈ G.neighborFinset v, Fintype.card V =
      Fintype.card V * ∑ v : V, G.degree v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
  have hsum : ∑ v : V, ∑ u ∈ G.neighborFinset v, (2 * (G.degree v + G.degree u) + 1) ≤
      ∑ v : V, ∑ _u ∈ G.neighborFinset v, Fintype.card V := by
    refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u hu => ?_))
    exact hedge v u ((SimpleGraph.mem_neighborFinset G v u).mp hu)
  have hexpand : ∑ v : V, ∑ u ∈ G.neighborFinset v, (2 * (G.degree v + G.degree u) + 1) =
      4 * ∑ v : V, G.degree v * G.degree v + ∑ v : V, G.degree v := by
    have h3 : ∀ v : V, ∑ u ∈ G.neighborFinset v, (2 * (G.degree v + G.degree u) + 1) =
        2 * ∑ _u ∈ G.neighborFinset v, G.degree v + 2 * ∑ u ∈ G.neighborFinset v, G.degree u +
          ∑ _u ∈ G.neighborFinset v, (1 : ℕ) := by
      intro v
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      ring
    simp_rw [h3]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hself, hswap, hone]
    ring
  rw [hexpand, hcount] at hsum
  -- Cauchy–Schwarz for the degree sequence
  have hcs : (∑ v : V, G.degree v) ^ 2 ≤
      Fintype.card V * ∑ v : V, G.degree v * G.degree v := by
    have hz : (∑ v : V, (G.degree v : ℤ)) ^ 2 ≤
        (Finset.univ : Finset V).card * ∑ v : V, (G.degree v : ℤ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hz' : ((∑ v : V, G.degree v : ℕ) : ℤ) ^ 2 ≤
        ((Fintype.card V * ∑ v : V, G.degree v * G.degree v : ℕ) : ℤ) := by
      push_cast
      simpa [Finset.card_univ, pow_two] using hz
    exact_mod_cast hz'
  have hdeg : ∑ v : V, G.degree v = 2 * G.edgeSet.ncard := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    rfl
  set D := ∑ v : V, G.degree v with hD
  set S := ∑ v : V, G.degree v * G.degree v with hS
  set n := Fintype.card V with hn
  -- 4 S + D ≤ n D  and  D² ≤ n S  give  4 D + n ≤ n²  when D > 0
  by_cases hD0 : D = 0
  · have : G.edgeSet.ncard = 0 := by omega
    rw [this]
    positivity
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    have h4 : 4 * D ^ 2 + n * D ≤ n ^ 2 * D := by nlinarith [hsum, hcs]
    have h5 : D * (4 * D + n) ≤ D * n ^ 2 := by nlinarith [h4]
    have h6 : 4 * D + n ≤ n ^ 2 := Nat.le_of_mul_le_mul_left h5 hDpos
    omega

/-- Two distinct vertices have neighbourhoods covering half of the graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ x y : V, x ≠ y ∧
      Fintype.card V ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- No two distinct vertices have neighbourhoods covering half of the graph; then
fewer than `n² / 8` edges are present. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ x y : V, x ≠ y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) →
    (8 * G.edgeSet.ncard < Fintype.card V ^ 2) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1.H2 := by
  intro h1 h2 V _ G hcf h4 hcol hC5 hAnd3 hdeg hedge hindep hexp hmatch hdel
  by_cases hA : ∃ x y : V, x ≠ y ∧
      Fintype.card V ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard
  · exact h1 V G hcf h4 hcol hC5 hAnd3 hdeg hedge hindep hexp hmatch hdel hA
  · have hB : ∀ x y : V, x ≠ y →
        2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V := by
      intro x y hxy
      by_contra hlt
      exact hA ⟨x, y, hxy, not_lt.mp hlt⟩
    obtain ⟨v, _⟩ := hdeg
    have h8 := eight_mul_edges_lt_sq G hcf ⟨v⟩ hB
    exact h2 V G hcf h4 hcol hC5 hAnd3 ⟨v, by assumption⟩ hedge hindep hexp hmatch hdel hB h8

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1
