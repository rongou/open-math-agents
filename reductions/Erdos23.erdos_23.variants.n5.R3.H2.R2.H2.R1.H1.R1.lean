import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1
-- Credit: @Jwolf52

/-! Split the edge counts 146 to 199 of the maximal triangle-free leaf graph (A = 2m is
the ordered edge count). The hypothesis H1 holds the cases A = 146 and A = 148 (m = 73
and 74); the hypothesis H2 holds A = 150 to 199. This file also holds the tools for
the pair-star proof of H1: the star group bound, the hub map, the quotient identities,
the splits of K4, K5, K6 into matchings, the re-hang identity, and the closing bound
`pair_star_close` with its wrapper `pair_star_finish`. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1 hiding H1 H2 H3 main



/- ## Star-group tools (FORMAL, plan v1 section 5).
Star group bound, the hub map of a maximal graph, the quotient identities
and two explicit splits of complete graphs into matchings. -/

/-- Star group bound: `part_bound_par` for the parts `q ∘ p`, where `p` hangs
every vertex on a hub and `c` is the colour that is the hub colour `σ (p w)`
flipped on the hubs. `IP` counts ordered inner edges with different `c`,
`IM` counts ordered inner edges with equal `c`. -/
theorem star_group_bound (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25))
    (p : Fin 25 → Fin 25) (q : Fin 25 → Fin 25) (σ : Fin 25 → Bool) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ j, (∑ u, ∑ v, if q (p u) = j ∧ q (p v) ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) % 2) +
        (∑ u, ∑ v, if G.Adj u v ∧ q (p u) = q (p v) ∧
          xor (decide (u ∈ D)) (σ (p u)) ≠ xor (decide (v ∈ D)) (σ (p v)) then 1 else 0 : ℕ) ≤
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if G.Adj u v ∧ q (p u) = q (p v) ∧
          xor (decide (u ∈ D)) (σ (p u)) = xor (decide (v ∈ D)) (σ (p v)) then 1 else 0 : ℕ) := by
  obtain ⟨f, hf⟩ := part_bound_par G (fun x => q (p x))
    (fun w => xor (decide (w ∈ D)) (σ (p w)))
  refine ⟨f, ?_⟩
  have split : (∑ u, ∑ v, if G.Adj u v ∧ q (p u) ≠ q (p v) then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ q (p u) = q (p v) ∧
          xor (decide (u ∈ D)) (σ (p u)) ≠ xor (decide (v ∈ D)) (σ (p v)) then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ q (p u) = q (p v) ∧
          xor (decide (u ∈ D)) (σ (p u)) = xor (decide (v ∈ D)) (σ (p v)) then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases e : G.Adj u v <;> by_cases h : q (p u) = q (p v) <;>
      by_cases k : xor (decide (u ∈ D)) (σ (p u)) = xor (decide (v ∈ D)) (σ (p v)) <;>
      simp [e, h, k]
  omega

/-- Hub map of a maximal graph: for a vertex `v` with a neighbour, every vertex
`u` has a hub `p u` in `N(v)` with `u = p u` or `u ~ p u`. -/
theorem hub_map (G : SimpleGraph (Fin 25))
    (hm : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v)
    (v : Fin 25) (hd : 1 ≤ (∑ y, if G.Adj v y then 1 else 0 : ℕ)) :
    ∃ p : Fin 25 → Fin 25, ∀ u, G.Adj v (p u) ∧ (u = p u ∨ G.Adj u (p u)) := by
  obtain ⟨y, hy⟩ : ∃ y, G.Adj v y := by
    by_contra h
    have h' : ∀ y, ¬ G.Adj v y := fun y hy => h ⟨y, hy⟩
    simp [h'] at hd
  have key : ∀ u, ∃ h, G.Adj v h ∧ (u = h ∨ G.Adj u h) := by
    intro u
    by_cases a : G.Adj v u
    · exact ⟨u, a, Or.inl rfl⟩
    · by_cases e : u = v
      · subst e; exact ⟨y, hy, Or.inr hy⟩
      · obtain ⟨w, h1, h2⟩ := hm u v e (fun h => a h.symm)
        exact ⟨w, h2.symm, Or.inr h1⟩
  choose p hp using key
  exact ⟨p, hp⟩

/-- The stronger hub map for `D = N(v)`: hubs are fixed, other vertices hang on a hub. -/
theorem hub_map' (G : SimpleGraph (Fin 25))
    (hm : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v)
    (v : Fin 25) (hd : 1 ≤ (∑ y, if G.Adj v y then 1 else 0 : ℕ)) :
    ∃ p : Fin 25 → Fin 25, (∀ u, G.Adj v u → p u = u) ∧
      (∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u)) := by
  obtain ⟨y, hy⟩ : ∃ y, G.Adj v y := by
    by_contra h
    have h' : ∀ y, ¬ G.Adj v y := fun y hy => h ⟨y, hy⟩
    simp [h'] at hd
  have key : ∀ u, ∃ h, (G.Adj v u → h = u) ∧ (¬ G.Adj v u → G.Adj v h ∧ G.Adj u h) := by
    intro u
    by_cases a : G.Adj v u
    · exact ⟨u, fun _ => rfl, fun h => (h a).elim⟩
    · by_cases e : u = v
      · subst e; exact ⟨y, fun h => (a h).elim, fun _ => ⟨hy, hy⟩⟩
      · obtain ⟨w, h1, h2⟩ := hm u v e (fun h => a h.symm)
        exact ⟨w, fun h => (a h).elim, fun _ => ⟨h2.symm, h1⟩⟩
  choose p hp using key
  exact ⟨p, fun u h => (hp u).1 h, fun u h => (hp u).2 h⟩

/-- Quotient identity for the cross edges between a hub and a leaf of another star
(ordered count). With `d = d v` and `s = sum of d u over u ~ v`:
`Σa = 2 (s - 25 + d)`, written without subtraction. -/
theorem quot_a (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u)) :
    (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w ≠ u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ p u ≠ w)) then 1 else 0 : ℕ) + 50 =
      2 * (∑ u, if G.Adj v u then (∑ w, if G.Adj u w then 1 else 0 : ℕ) else 0) +
        2 * (∑ y, if G.Adj v y then 1 else 0 : ℕ) := by
  have hI : ∀ u w, G.Adj v u → G.Adj v w → ¬ G.Adj u w := fun u w a b e =>
    ht {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, b, e⟩)
  have hs : (∑ u, if G.Adj v u then (∑ w, if G.Adj u w then 1 else 0 : ℕ) else 0) =
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
    apply sum_congr rfl; intro u _
    by_cases a : G.Adj v u <;> simp [a]
  have T : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 : ℕ) =
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ p w ≠ u then 1 else 0 : ℕ) +
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ p w = u then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w <;> by_cases a : G.Adj v u <;> by_cases b : G.Adj v w <;>
      by_cases h : p w = u <;> simp [e, a, b, h]
    · exact hI u w a b e
  have N : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ p w = u then 1 else 0 : ℕ) =
      ∑ w, if G.Adj v w then 0 else 1 := by
    rw [sum_comm]; apply sum_congr rfl; intro w _
    by_cases b : G.Adj v w
    · rw [if_pos b]; apply sum_eq_zero; intro u _
      rw [if_neg]; rintro ⟨e, a, h⟩
      rw [hp1 w b] at h; subst h; exact G.loopless.irrefl _ e
    · rw [sum_eq_single (p w)]
      · have := hp2 w b
        rw [if_pos ⟨this.2.symm, this.1, rfl⟩, if_neg b]
      · intro u _ hu; rw [if_neg]; rintro ⟨_, _, h⟩; exact hu h.symm
      · simp
  have sw : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ p u ≠ w then 1 else 0 : ℕ) =
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ p w ≠ u then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w <;> simp [e, G.adj_comm w u]
  have split : (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w ≠ u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ p u ≠ w)) then 1 else 0 : ℕ) =
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ p w ≠ u then 1 else 0 : ℕ) +
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ p u ≠ w then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w <;> by_cases a : G.Adj v u <;> by_cases b : G.Adj v w <;>
      simp [e, a, b]
  have cnt : (∑ y, if G.Adj v y then 0 else 1 : ℕ) + (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 25 := by
    rw [← sum_add_distrib]
    have : ∀ y, ((if G.Adj v y then 0 else 1 : ℕ) + if G.Adj v y then 1 else 0) = 1 := by
      intro y; by_cases h : G.Adj v y <;> simp [h]
    rw [sum_congr rfl (fun y _ => this y)]
    simp
  omega

/-- Quotient identity for the edges between leaves (ordered count):
`Σb = A - 2 s`, written as `Σb + 2 s = A`. -/
theorem quot_b (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u)) :
    (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w ∧ p u ≠ p w then 1 else 0 : ℕ) +
      2 * (∑ u, if G.Adj v u then (∑ w, if G.Adj u w then 1 else 0 : ℕ) else 0) =
      ∑ u, ∑ w, if G.Adj u w then 1 else 0 := by
  have hI : ∀ u w, G.Adj v u → G.Adj v w → ¬ G.Adj u w := fun u w a b e =>
    ht {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, b, e⟩)
  have hs : (∑ u, if G.Adj v u then (∑ w, if G.Adj u w then 1 else 0 : ℕ) else 0) =
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
    apply sum_congr rfl; intro u _
    by_cases a : G.Adj v u <;> simp [a]
  have sw : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w then 1 else 0 : ℕ) =
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w <;> simp [e, G.adj_comm w u]
  have split : (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) =
      (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w ∧ p u ≠ p w then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 : ℕ) +
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w then 1 else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w <;> by_cases a : G.Adj v u <;> by_cases b : G.Adj v w
    · exact (hI u w a b e).elim
    · simp [e, a, b]
    · simp [e, a, b]
    · have hne : p u ≠ p w := by
        intro h
        have h1 := hp2 u a
        have h2 := hp2 w b
        rw [← h] at h2
        exact ht {u, w, p u} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e, h1.2, h2.2⟩)
      simp [e, a, b, hne]
    · simp [e, a, b]
    · simp [e, a, b]
    · simp [e, a, b]
    · simp [e, a, b]
  omega

/-- `K₅` is the union of five matchings of size two, each edge once. -/
theorem k5_split : ∃ M : Fin 5 → Fin 2 → Fin 5 × Fin 5,
    (∀ k l, (M k l).1 < (M k l).2) ∧
    (∀ k l l', l ≠ l' → (M k l).1 ≠ (M k l').1 ∧ (M k l).1 ≠ (M k l').2 ∧
      (M k l).2 ≠ (M k l').1 ∧ (M k l).2 ≠ (M k l').2) ∧
    (∀ i j : Fin 5, i < j → (∑ k, ∑ l, if M k l = (i, j) then 1 else 0 : ℕ) = 1) :=
  ⟨![![(1, 4), (2, 3)], ![(0, 2), (3, 4)], ![(1, 3), (0, 4)], ![(2, 4), (0, 1)],
    ![(0, 3), (1, 2)]], by decide⟩

/-- `K₄` is the union of three perfect matchings, each edge once. -/
theorem k4_split : ∃ M : Fin 3 → Fin 2 → Fin 4 × Fin 4,
    (∀ k l, (M k l).1 < (M k l).2) ∧
    (∀ k l l', l ≠ l' → (M k l).1 ≠ (M k l').1 ∧ (M k l).1 ≠ (M k l').2 ∧
      (M k l).2 ≠ (M k l').1 ∧ (M k l).2 ≠ (M k l').2) ∧
    (∀ i j : Fin 4, i < j → (∑ k, ∑ l, if M k l = (i, j) then 1 else 0 : ℕ) = 1) :=
  ⟨![![(0, 1), (2, 3)], ![(0, 2), (1, 3)], ![(0, 3), (1, 2)]], by decide⟩

/-- `K₆` is the union of fifteen perfect matchings, and each edge lies in exactly three of them. -/
theorem k6_split : ∃ M : Fin 15 → Fin 3 → Fin 6 × Fin 6,
    (∀ k l, (M k l).1 < (M k l).2) ∧
    (∀ k l l', l ≠ l' → (M k l).1 ≠ (M k l').1 ∧ (M k l).1 ≠ (M k l').2 ∧
      (M k l).2 ≠ (M k l').1 ∧ (M k l).2 ≠ (M k l').2) ∧
    (∀ i j : Fin 6, i < j → (∑ k, ∑ l, if M k l = (i, j) then 1 else 0 : ℕ) = 3) :=
  ⟨![![(0, 1), (2, 3), (4, 5)],
    ![(0, 1), (2, 4), (3, 5)],
    ![(0, 1), (2, 5), (3, 4)],
    ![(0, 2), (1, 3), (4, 5)],
    ![(0, 2), (1, 4), (3, 5)],
    ![(0, 2), (1, 5), (3, 4)],
    ![(0, 3), (1, 2), (4, 5)],
    ![(0, 3), (1, 4), (2, 5)],
    ![(0, 3), (1, 5), (2, 4)],
    ![(0, 4), (1, 2), (3, 5)],
    ![(0, 4), (1, 3), (2, 5)],
    ![(0, 4), (1, 5), (2, 3)],
    ![(0, 5), (1, 2), (3, 4)],
    ![(0, 5), (1, 3), (2, 4)],
    ![(0, 5), (1, 4), (2, 3)]], by decide⟩
/-- Pair bound for `K₆`: a perfect matching through the pair `ij` whose weight is at
least a third of the weight of the other four hubs, plus `w i j`. -/
theorem k6_pair (w : Fin 6 → Fin 6 → ℕ) (hs : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (i j : Fin 6) (hij : i ≠ j) :
    ∃ a b c d : Fin 6, (i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      4 * w i j + (∑ a, ∑ b, if a < b then w a b else 0 : ℕ) ≤
        3 * (w i j + w a b + w c d) + (∑ b, w i b) + (∑ b, w j b) := by
  have hW : (∑ a, ∑ b, if a < b then w a b else 0 : ℕ) =
      w 0 1 + w 0 2 + w 0 3 + w 0 4 + w 0 5 + w 1 2 + w 1 3 + w 1 4 + w 1 5 + w 2 3 + w 2 4 + w 2 5 +
        w 3 4 + w 3 5 + w 4 5 := by
    simp [Fin.sum_univ_succ]
    omega
  have hR : ∀ i, (∑ b, w i b) = w i 0 + w i 1 + w i 2 + w i 3 + w i 4 + w i 5 := by
    intro i
    simp [Fin.sum_univ_succ]
    omega
  have s01 := hs 0 1
  have s02 := hs 0 2
  have s03 := hs 0 3
  have s04 := hs 0 4
  have s05 := hs 0 5
  have s12 := hs 1 2
  have s13 := hs 1 3
  have s14 := hs 1 4
  have s15 := hs 1 5
  have s23 := hs 2 3
  have s24 := hs 2 4
  have s25 := hs 2 5
  have s34 := hs 3 4
  have s35 := hs 3 5
  have s45 := hs 4 5
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  have d4 := hd 4
  have d5 := hd 5
  have all : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases all j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hij
  · by_cases h1 : (w 2 4 + w 3 5) ≤ (w 2 3 + w 4 5) ∧ (w 2 5 + w 3 4) ≤ (w 2 3 + w 4 5)
    · exact ⟨2, 3, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 2 3 + w 4 5) ≤ (w 2 4 + w 3 5) ∧ (w 2 5 + w 3 4) ≤ (w 2 4 + w 3 5)
      · exact ⟨2, 4, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨2, 5, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 4 + w 3 5) ≤ (w 1 3 + w 4 5) ∧ (w 1 5 + w 3 4) ≤ (w 1 3 + w 4 5)
    · exact ⟨1, 3, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 3 + w 4 5) ≤ (w 1 4 + w 3 5) ∧ (w 1 5 + w 3 4) ≤ (w 1 4 + w 3 5)
      · exact ⟨1, 4, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 5, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 4 + w 2 5) ≤ (w 1 2 + w 4 5) ∧ (w 1 5 + w 2 4) ≤ (w 1 2 + w 4 5)
    · exact ⟨1, 2, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 2 + w 4 5) ≤ (w 1 4 + w 2 5) ∧ (w 1 5 + w 2 4) ≤ (w 1 4 + w 2 5)
      · exact ⟨1, 4, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 5, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 3 + w 2 5) ≤ (w 1 2 + w 3 5) ∧ (w 1 5 + w 2 3) ≤ (w 1 2 + w 3 5)
    · exact ⟨1, 2, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 2 + w 3 5) ≤ (w 1 3 + w 2 5) ∧ (w 1 5 + w 2 3) ≤ (w 1 3 + w 2 5)
      · exact ⟨1, 3, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 5, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 3 + w 2 4) ≤ (w 1 2 + w 3 4) ∧ (w 1 4 + w 2 3) ≤ (w 1 2 + w 3 4)
    · exact ⟨1, 2, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 2 + w 3 4) ≤ (w 1 3 + w 2 4) ∧ (w 1 4 + w 2 3) ≤ (w 1 3 + w 2 4)
      · exact ⟨1, 3, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 4, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 2 4 + w 3 5) ≤ (w 2 3 + w 4 5) ∧ (w 2 5 + w 3 4) ≤ (w 2 3 + w 4 5)
    · exact ⟨2, 3, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 2 3 + w 4 5) ≤ (w 2 4 + w 3 5) ∧ (w 2 5 + w 3 4) ≤ (w 2 4 + w 3 5)
      · exact ⟨2, 4, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨2, 5, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · exact absurd rfl hij
  · by_cases h1 : (w 0 4 + w 3 5) ≤ (w 0 3 + w 4 5) ∧ (w 0 5 + w 3 4) ≤ (w 0 3 + w 4 5)
    · exact ⟨0, 3, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 3 + w 4 5) ≤ (w 0 4 + w 3 5) ∧ (w 0 5 + w 3 4) ≤ (w 0 4 + w 3 5)
      · exact ⟨0, 4, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 4 + w 2 5) ≤ (w 0 2 + w 4 5) ∧ (w 0 5 + w 2 4) ≤ (w 0 2 + w 4 5)
    · exact ⟨0, 2, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 2 + w 4 5) ≤ (w 0 4 + w 2 5) ∧ (w 0 5 + w 2 4) ≤ (w 0 4 + w 2 5)
      · exact ⟨0, 4, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 2 5) ≤ (w 0 2 + w 3 5) ∧ (w 0 5 + w 2 3) ≤ (w 0 2 + w 3 5)
    · exact ⟨0, 2, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 2 + w 3 5) ≤ (w 0 3 + w 2 5) ∧ (w 0 5 + w 2 3) ≤ (w 0 3 + w 2 5)
      · exact ⟨0, 3, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 2 4) ≤ (w 0 2 + w 3 4) ∧ (w 0 4 + w 2 3) ≤ (w 0 2 + w 3 4)
    · exact ⟨0, 2, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 2 + w 3 4) ≤ (w 0 3 + w 2 4) ∧ (w 0 4 + w 2 3) ≤ (w 0 3 + w 2 4)
      · exact ⟨0, 3, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 4, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 4 + w 3 5) ≤ (w 1 3 + w 4 5) ∧ (w 1 5 + w 3 4) ≤ (w 1 3 + w 4 5)
    · exact ⟨1, 3, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 3 + w 4 5) ≤ (w 1 4 + w 3 5) ∧ (w 1 5 + w 3 4) ≤ (w 1 4 + w 3 5)
      · exact ⟨1, 4, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 5, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 4 + w 3 5) ≤ (w 0 3 + w 4 5) ∧ (w 0 5 + w 3 4) ≤ (w 0 3 + w 4 5)
    · exact ⟨0, 3, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 3 + w 4 5) ≤ (w 0 4 + w 3 5) ∧ (w 0 5 + w 3 4) ≤ (w 0 4 + w 3 5)
      · exact ⟨0, 4, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · exact absurd rfl hij
  · by_cases h1 : (w 0 4 + w 1 5) ≤ (w 0 1 + w 4 5) ∧ (w 0 5 + w 1 4) ≤ (w 0 1 + w 4 5)
    · exact ⟨0, 1, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 4 5) ≤ (w 0 4 + w 1 5) ∧ (w 0 5 + w 1 4) ≤ (w 0 4 + w 1 5)
      · exact ⟨0, 4, 1, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 1, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 1 5) ≤ (w 0 1 + w 3 5) ∧ (w 0 5 + w 1 3) ≤ (w 0 1 + w 3 5)
    · exact ⟨0, 1, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 3 5) ≤ (w 0 3 + w 1 5) ∧ (w 0 5 + w 1 3) ≤ (w 0 3 + w 1 5)
      · exact ⟨0, 3, 1, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 1, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 1 4) ≤ (w 0 1 + w 3 4) ∧ (w 0 4 + w 1 3) ≤ (w 0 1 + w 3 4)
    · exact ⟨0, 1, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 3 4) ≤ (w 0 3 + w 1 4) ∧ (w 0 4 + w 1 3) ≤ (w 0 3 + w 1 4)
      · exact ⟨0, 3, 1, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 4, 1, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 4 + w 2 5) ≤ (w 1 2 + w 4 5) ∧ (w 1 5 + w 2 4) ≤ (w 1 2 + w 4 5)
    · exact ⟨1, 2, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 2 + w 4 5) ≤ (w 1 4 + w 2 5) ∧ (w 1 5 + w 2 4) ≤ (w 1 4 + w 2 5)
      · exact ⟨1, 4, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 5, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 4 + w 2 5) ≤ (w 0 2 + w 4 5) ∧ (w 0 5 + w 2 4) ≤ (w 0 2 + w 4 5)
    · exact ⟨0, 2, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 2 + w 4 5) ≤ (w 0 4 + w 2 5) ∧ (w 0 5 + w 2 4) ≤ (w 0 4 + w 2 5)
      · exact ⟨0, 4, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 4 + w 1 5) ≤ (w 0 1 + w 4 5) ∧ (w 0 5 + w 1 4) ≤ (w 0 1 + w 4 5)
    · exact ⟨0, 1, 4, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 4 5) ≤ (w 0 4 + w 1 5) ∧ (w 0 5 + w 1 4) ≤ (w 0 4 + w 1 5)
      · exact ⟨0, 4, 1, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 1, 4, by decide, by rw [hW, hR, hR]; omega⟩
  · exact absurd rfl hij
  · by_cases h1 : (w 0 2 + w 1 5) ≤ (w 0 1 + w 2 5) ∧ (w 0 5 + w 1 2) ≤ (w 0 1 + w 2 5)
    · exact ⟨0, 1, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 2 5) ≤ (w 0 2 + w 1 5) ∧ (w 0 5 + w 1 2) ≤ (w 0 2 + w 1 5)
      · exact ⟨0, 2, 1, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 1, 2, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 2 + w 1 4) ≤ (w 0 1 + w 2 4) ∧ (w 0 4 + w 1 2) ≤ (w 0 1 + w 2 4)
    · exact ⟨0, 1, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 2 4) ≤ (w 0 2 + w 1 4) ∧ (w 0 4 + w 1 2) ≤ (w 0 2 + w 1 4)
      · exact ⟨0, 2, 1, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 4, 1, 2, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 3 + w 2 5) ≤ (w 1 2 + w 3 5) ∧ (w 1 5 + w 2 3) ≤ (w 1 2 + w 3 5)
    · exact ⟨1, 2, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 2 + w 3 5) ≤ (w 1 3 + w 2 5) ∧ (w 1 5 + w 2 3) ≤ (w 1 3 + w 2 5)
      · exact ⟨1, 3, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 5, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 2 5) ≤ (w 0 2 + w 3 5) ∧ (w 0 5 + w 2 3) ≤ (w 0 2 + w 3 5)
    · exact ⟨0, 2, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 2 + w 3 5) ≤ (w 0 3 + w 2 5) ∧ (w 0 5 + w 2 3) ≤ (w 0 3 + w 2 5)
      · exact ⟨0, 3, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 1 5) ≤ (w 0 1 + w 3 5) ∧ (w 0 5 + w 1 3) ≤ (w 0 1 + w 3 5)
    · exact ⟨0, 1, 3, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 3 5) ≤ (w 0 3 + w 1 5) ∧ (w 0 5 + w 1 3) ≤ (w 0 3 + w 1 5)
      · exact ⟨0, 3, 1, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 1, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 2 + w 1 5) ≤ (w 0 1 + w 2 5) ∧ (w 0 5 + w 1 2) ≤ (w 0 1 + w 2 5)
    · exact ⟨0, 1, 2, 5, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 2 5) ≤ (w 0 2 + w 1 5) ∧ (w 0 5 + w 1 2) ≤ (w 0 2 + w 1 5)
      · exact ⟨0, 2, 1, 5, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 5, 1, 2, by decide, by rw [hW, hR, hR]; omega⟩
  · exact absurd rfl hij
  · by_cases h1 : (w 0 2 + w 1 3) ≤ (w 0 1 + w 2 3) ∧ (w 0 3 + w 1 2) ≤ (w 0 1 + w 2 3)
    · exact ⟨0, 1, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 2 3) ≤ (w 0 2 + w 1 3) ∧ (w 0 3 + w 1 2) ≤ (w 0 2 + w 1 3)
      · exact ⟨0, 2, 1, 3, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 3, 1, 2, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 1 3 + w 2 4) ≤ (w 1 2 + w 3 4) ∧ (w 1 4 + w 2 3) ≤ (w 1 2 + w 3 4)
    · exact ⟨1, 2, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 1 2 + w 3 4) ≤ (w 1 3 + w 2 4) ∧ (w 1 4 + w 2 3) ≤ (w 1 3 + w 2 4)
      · exact ⟨1, 3, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨1, 4, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 2 4) ≤ (w 0 2 + w 3 4) ∧ (w 0 4 + w 2 3) ≤ (w 0 2 + w 3 4)
    · exact ⟨0, 2, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 2 + w 3 4) ≤ (w 0 3 + w 2 4) ∧ (w 0 4 + w 2 3) ≤ (w 0 3 + w 2 4)
      · exact ⟨0, 3, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 4, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 3 + w 1 4) ≤ (w 0 1 + w 3 4) ∧ (w 0 4 + w 1 3) ≤ (w 0 1 + w 3 4)
    · exact ⟨0, 1, 3, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 3 4) ≤ (w 0 3 + w 1 4) ∧ (w 0 4 + w 1 3) ≤ (w 0 3 + w 1 4)
      · exact ⟨0, 3, 1, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 4, 1, 3, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 2 + w 1 4) ≤ (w 0 1 + w 2 4) ∧ (w 0 4 + w 1 2) ≤ (w 0 1 + w 2 4)
    · exact ⟨0, 1, 2, 4, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 2 4) ≤ (w 0 2 + w 1 4) ∧ (w 0 4 + w 1 2) ≤ (w 0 2 + w 1 4)
      · exact ⟨0, 2, 1, 4, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 4, 1, 2, by decide, by rw [hW, hR, hR]; omega⟩
  · by_cases h1 : (w 0 2 + w 1 3) ≤ (w 0 1 + w 2 3) ∧ (w 0 3 + w 1 2) ≤ (w 0 1 + w 2 3)
    · exact ⟨0, 1, 2, 3, by decide, by rw [hW, hR, hR]; omega⟩
    · by_cases h2 : (w 0 1 + w 2 3) ≤ (w 0 2 + w 1 3) ∧ (w 0 3 + w 1 2) ≤ (w 0 2 + w 1 3)
      · exact ⟨0, 2, 1, 3, by decide, by rw [hW, hR, hR]; omega⟩
      · exact ⟨0, 3, 1, 2, by decide, by rw [hW, hR, hR]; omega⟩
  · exact absurd rfl hij
/-- Moving the vertex `w` from hub `i` to hub `j` changes the hub-leaf count
only through the edges at `w` (one-sum form, integer valued). -/
theorem rehang_a (G : SimpleGraph (Fin 25)) (v : Fin 25) (p p' : Fin 25 → Fin 25)
    (w i j : Fin 25) (hw : ¬ G.Adj v w) (hpw : p w = i)
    (hp' : ∀ z, p' z = if z = w then j else p z) (x y : Fin 25) :
    (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p' z = y then 1 else 0 : ℤ) =
      (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
        (if G.Adj x w then ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ) else 0) := by
  have key : ∀ z, (if G.Adj x z ∧ ¬ G.Adj v z ∧ p' z = y then 1 else 0 : ℤ) =
      (if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
        (if z = w then (if G.Adj x w then ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ)
          else 0) else 0) := by
    intro z
    by_cases e : z = w
    · subst e
      by_cases a : G.Adj x z <;> by_cases b : j = y <;> by_cases c : i = y <;>
        simp [hp', hpw, hw, a, b, c]
    · simp [hp', e]
  rw [sum_congr rfl (fun z _ => key z), sum_add_distrib]
  simp

/-- The leaf-leaf count changes only through the edges at `w`. -/
theorem rehang_b (G : SimpleGraph (Fin 25)) (v : Fin 25) (p p' : Fin 25 → Fin 25)
    (w i j : Fin 25) (hw : ¬ G.Adj v w) (hpw : p w = i)
    (hp' : ∀ z, p' z = if z = w then j else p z) (x y : Fin 25) :
    (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p' u = x ∧ p' z = y then 1 else 0 : ℤ) =
      (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) +
      ((if j = x then 1 else 0) - (if i = x then 1 else 0) : ℤ) *
        (∑ z, if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
      ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ) *
        (∑ u, if G.Adj u w ∧ ¬ G.Adj v u ∧ p u = x then 1 else 0 : ℤ) := by
  have hmul : ∀ (P : Fin 25 → Prop) [DecidablePred P] (k : ℤ),
      (∑ z, if P z then k else 0 : ℤ) = k * ∑ z, if P z then 1 else 0 := by
    intro P _ k; rw [mul_sum]; apply sum_congr rfl; intro z _; split_ifs <;> simp
  have e1 : (∑ z, if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = y then
        ((if j = x then 1 else 0) - (if i = x then 1 else 0) : ℤ) else 0) =
      ((if j = x then 1 else 0) - (if i = x then 1 else 0) : ℤ) *
        (∑ z, if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) := hmul _ _
  have e2 : (∑ u, if G.Adj u w ∧ ¬ G.Adj v u ∧ p u = x then
        ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ) else 0) =
      ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ) *
        (∑ u, if G.Adj u w ∧ ¬ G.Adj v u ∧ p u = x then 1 else 0 : ℤ) := hmul _ _
  rw [← e1, ← e2]
  have key : ∀ u z, (if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p' u = x ∧ p' z = y then 1 else 0 : ℤ) =
      (if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) +
      (if u = w then (if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = y then
        ((if j = x then 1 else 0) - (if i = x then 1 else 0) : ℤ) else 0) else 0) +
      (if z = w then (if G.Adj u w ∧ ¬ G.Adj v u ∧ p u = x then
        ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ) else 0) else 0) := by
    intro u z
    by_cases eu : u = w
    · subst eu
      by_cases ez : u = z
      · subst ez; simp
      · have hz : ¬ G.Adj u z ∨ True := Or.inr trivial
        by_cases a : G.Adj u z <;> by_cases b : G.Adj v z <;> by_cases c : p z = y <;>
          by_cases d : j = x <;> by_cases e : i = x <;>
          simp [hp', hpw, hw, a, b, c, d, e, Ne.symm ez, ez]
    · by_cases ez : z = w
      · subst ez
        by_cases a : G.Adj u z <;> by_cases b : G.Adj v u <;> by_cases c : p u = x <;>
          by_cases d : j = y <;> by_cases e : i = y <;>
          simp [hp', hpw, hw, a, b, c, d, e, eu]
      · simp [hp', eu, ez]
  rw [sum_congr rfl (fun u _ => sum_congr rfl (fun z _ => key u z))]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun u z => if z = w then (if G.Adj u w ∧ ¬ G.Adj v u ∧ p u = x then
        ((if j = y then 1 else 0) - (if i = y then 1 else 0) : ℤ) else 0) else 0)]
  simp
/-- Re-hang: move the vertex `w` from hub `i` to hub `j`. With `δ x y` the hub-leaf
count minus the leaf-leaf count of the pair `x y` (an integer), and `c l` the
change of one hub `l`: `δ' i l = δ i l - c l`, `δ' j l = δ j l + c l`,
`δ' i j = δ i j`, and pairs that avoid `i` and `j` do not change. -/
theorem rehang (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25)
    (p p' : Fin 25 → Fin 25)
    (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u))
    (w i j : Fin 25) (hw : ¬ G.Adj v w) (hi : p w = i) (hij : j ≠ i) (hwj : G.Adj w j)
    (hp' : p' = Function.update p w j)
    (δ δ' : Fin 25 → Fin 25 → ℤ) (c : Fin 25 → ℤ)
    (hδ : ∀ x y, δ x y =
      ((∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℕ) : ℤ) +
      ((∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p z = x then 1 else 0 : ℕ) : ℤ) -
      ((∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℕ) : ℤ))
    (hδ' : ∀ x y, δ' x y =
      ((∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p' z = y then 1 else 0 : ℕ) : ℤ) +
      ((∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p' z = x then 1 else 0 : ℕ) : ℤ) -
      ((∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p' u = x ∧ p' z = y then 1 else 0 : ℕ) : ℤ))
    (hc : ∀ l, c l = (if G.Adj w l then 1 else 0 : ℤ) -
      ((∑ z, if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = l then 1 else 0 : ℕ) : ℤ)) :
    (∀ l, l ≠ i → l ≠ j → δ' i l = δ i l - c l ∧ δ' j l = δ j l + c l) ∧
      δ' i j = δ i j ∧
      (∀ x y, x ≠ i → x ≠ j → y ≠ i → y ≠ j → δ' x y = δ x y) := by
  have hpf : ∀ z, p' z = if z = w then j else p z := by
    intro z; rw [hp', Function.update_apply]
  have hA := rehang_a G v p p' w i j hw hi hpf
  have hB := rehang_b G v p p' w i j hw hi hpf
  have hδz : ∀ x y, δ x y =
      (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
      (∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p z = x then 1 else 0 : ℤ) -
      (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) := by
    intro x y; rw [hδ]; push_cast; rfl
  have hδz' : ∀ x y, δ' x y =
      (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p' z = y then 1 else 0 : ℤ) +
      (∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p' z = x then 1 else 0 : ℤ) -
      (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p' u = x ∧ p' z = y then 1 else 0 : ℤ) := by
    intro x y; rw [hδ']; push_cast; rfl
  have hcz : ∀ l, c l = (if G.Adj w l then 1 else 0 : ℤ) -
      (∑ z, if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = l then 1 else 0 : ℤ) := by
    intro l; rw [hc]; push_cast; rfl
  have hwi : G.Adj w i := by have := (hp2 w hw).2; rwa [hi] at this
  have F1 : ∀ z, G.Adj w z → ¬ G.Adj v z → p z ≠ i ∧ p z ≠ j := by
    intro z a b
    constructor
    · intro h
      have := (hp2 z b).2; rw [h] at this
      exact ht {w, z, i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, hwi, this⟩)
    · intro h
      have := (hp2 z b).2; rw [h] at this
      exact ht {w, z, j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, hwj, this⟩)
  have Z1 : (∑ z, if G.Adj w z ∧ ¬ G.Adj v z ∧ p z = j then 1 else 0 : ℤ) = 0 := by
    apply sum_eq_zero; intro z _
    rw [if_neg]; rintro ⟨a, b, h⟩; exact (F1 z a b).2 h
  have Z2 : (∑ u, if G.Adj u w ∧ ¬ G.Adj v u ∧ p u = i then 1 else 0 : ℤ) = 0 := by
    apply sum_eq_zero; intro u _
    rw [if_neg]; rintro ⟨a, b, h⟩; exact (F1 u a.symm b).1 h
  have hiw : G.Adj i w := hwi.symm
  have hjw : G.Adj j w := hwj.symm
  refine ⟨?_, ?_, ?_⟩
  · intro l hli hlj
    have hjl : j ≠ l := fun h => hlj h.symm
    have hil : i ≠ l := fun h => hli h.symm
    constructor
    · rw [hδz', hδz, hcz, hA, hA, hB]
      simp only [hij, hjl, hil, hwi, hiw, G.adj_comm l w, ite_true, ite_false, eq_self_iff_true]
      by_cases hl : G.Adj w l <;> simp only [hl, ite_true, ite_false] <;> ring
    · rw [hδz', hδz, hcz, hA, hA, hB]
      simp only [hij, hij.symm, hjl, hil, hwj, hjw, G.adj_comm l w, ite_true, ite_false,
        eq_self_iff_true]
      by_cases hl : G.Adj w l <;> simp only [hl, ite_true, ite_false] <;> ring
  · rw [hδz', hδz, hA, hA, hB]
    simp only [hij, hij.symm, hwi, hiw, hwj, hjw, ite_true, ite_false, eq_self_iff_true]
    rw [Z1, Z2]; ring
  · intro x y hxi hxj hyi hyj
    rw [hδz', hδz, hA, hA, hB]
    simp only [Ne.symm hxi, Ne.symm hxj, Ne.symm hyi, Ne.symm hyj, hxi, hxj, hyi, hyj,
      ite_true, ite_false, eq_self_iff_true, sub_self, sub_zero, ite_self]
    ring
/-- Pointwise form of the inner-edge balance of a pair-star partition: for an edge
`u w`, the difference of the indicator of an inner edge with different colours and
an inner edge with equal colours. -/
theorem pair_star_point (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u))
    (q : Fin 25 → Fin 25) (σ : Fin 25 → Bool) (u w : Fin 25) (a : G.Adj u w) :
    (if q (p u) = q (p w) ∧ xor (decide (G.Adj v u)) (σ (p u)) ≠ xor (decide (G.Adj v w)) (σ (p w))
      then 1 else 0 : ℤ) -
    (if q (p u) = q (p w) ∧ xor (decide (G.Adj v u)) (σ (p u)) = xor (decide (G.Adj v w)) (σ (p w))
      then 1 else 0 : ℤ) =
    (if (G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨ (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w) then 1 else 0 : ℤ) +
    (if p u ≠ p w ∧ q (p u) = q (p w) then (if σ (p u) = σ (p w) then 1 else -1) else 0 : ℤ) *
      ((if G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ) + (if G.Adj v w ∧ ¬ G.Adj v u then 1 else 0 : ℤ) -
        (if ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ)) := by
  have hI : ∀ x y, G.Adj v x → G.Adj v y → ¬ G.Adj x y := fun x y h1 h2 e =>
    ht {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, e⟩)
  by_cases hu : G.Adj v u <;> by_cases hw : G.Adj v w
  · exact (hI u w hu hw a).elim
  · have e1 := hp1 u hu
    have h2 := hp2 w hw
    by_cases e : p w = u
    · rw [e1, e]
      generalize σ u = s
      cases s <;> simp [hu, hw]
    · have ne : u ≠ p w := fun h => e h.symm
      rw [e1]
      generalize σ u = s
      generalize σ (p w) = t
      by_cases hq : q u = q (p w) <;> cases s <;> cases t <;> simp [hu, hw, hq, e, ne]
  · have e1 := hp1 w hw
    have h2 := hp2 u hu
    by_cases e : p u = w
    · rw [e1, e]
      generalize σ w = s
      cases s <;> simp [hu, hw]
    · have ne : w ≠ p u := fun h => e h.symm
      rw [e1]
      generalize σ w = s
      generalize σ (p u) = t
      by_cases hq : q (p u) = q w <;> cases s <;> cases t <;> simp [hu, hw, hq, e, ne]
  · have hne : p u ≠ p w := by
      intro h
      have h1 := hp2 u hu
      have h2 := hp2 w hw
      rw [← h] at h2
      exact ht {u, w, p u} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, h1.2, h2.2⟩)
    generalize σ (p u) = s
    generalize σ (p w) = t
    by_cases hq : q (p u) = q (p w) <;> cases s <;> cases t <;> simp [hu, hw, hq, hne]
/-- The fibre sum over the pair of hubs `x y` equals the hub-leaf count minus the
leaf-leaf count of the pair. -/
theorem pair_star_T (G : SimpleGraph (Fin 25)) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (x y : Fin 25) (hx : G.Adj v x) (hy : G.Adj v y) :
    (∑ u, ∑ w, if G.Adj u w ∧ p u = x ∧ p w = y then
      ((if G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ) + (if G.Adj v w ∧ ¬ G.Adj v u then 1 else 0 : ℤ) -
        (if ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ)) else 0 : ℤ) =
    (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
    (∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p z = x then 1 else 0 : ℤ) -
    (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) := by
  have split : ∀ u w, (if G.Adj u w ∧ p u = x ∧ p w = y then
      ((if G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ) + (if G.Adj v w ∧ ¬ G.Adj v u then 1 else 0 : ℤ) -
        (if ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ)) else 0 : ℤ) =
      (if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ p u = x ∧ p w = y then 1 else 0 : ℤ) +
      (if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ p u = x ∧ p w = y then 1 else 0 : ℤ) -
      (if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w ∧ p u = x ∧ p w = y then 1 else 0 : ℤ) := by
    intro u w
    by_cases a : G.Adj u w <;> by_cases b : p u = x <;> by_cases c : p w = y <;>
      by_cases d : G.Adj v u <;> by_cases e : G.Adj v w <;> simp [a, b, c, d, e]
  simp only [split, sum_sub_distrib, sum_add_distrib]
  congr 1
  congr 1
  · -- hub u = x
    rw [sum_eq_single x]
    · apply sum_congr rfl; intro w _
      by_cases a : G.Adj x w <;> by_cases e : G.Adj v w <;> by_cases c : p w = y <;>
        simp [a, e, c, hx, hp1 x hx]
    · intro u _ hu
      apply sum_eq_zero; intro w _
      rw [if_neg]; rintro ⟨_, d, _, b, _⟩; exact hu (by rw [← hp1 u d]; exact b)
    · simp
  · rw [sum_comm, sum_eq_single y]
    · apply sum_congr rfl; intro z _
      by_cases a : G.Adj y z <;> by_cases e : G.Adj v z <;> by_cases c : p z = x <;>
        simp [a, e, c, hy, hp1 y hy, G.adj_comm z y]
    · intro w _ hw
      apply sum_eq_zero; intro u _
      rw [if_neg]; rintro ⟨_, d, _, _, b⟩; exact hw (by rw [← hp1 w d]; exact b)
    · simp
/-- A matching `M` of pairs defines a map `q` that merges the two ends of each pair. -/
theorem matching_q {k : ℕ} (M : Fin k → Fin 25 × Fin 25)
    (hM1 : ∀ l, (M l).1 ≠ (M l).2)
    (hM2 : ∀ l l', l ≠ l' → (M l).1 ≠ (M l').1 ∧ (M l).1 ≠ (M l').2 ∧
      (M l).2 ≠ (M l').1 ∧ (M l).2 ≠ (M l').2) :
    ∃ q : Fin 25 → Fin 25, ∀ x y, q x = q y ↔
      (x = y ∨ ∃ l, (x = (M l).1 ∧ y = (M l).2) ∨ (x = (M l).2 ∧ y = (M l).1)) := by
  have i1 : ∀ l l', (M l).1 = (M l').1 → l = l' := fun l l' h => by
    by_contra e; exact (hM2 l l' e).1 h
  have i2 : ∀ l l', (M l).2 = (M l').2 → l = l' := fun l l' h => by
    by_contra e; exact (hM2 l l' e).2.2.2 h
  have x12 : ∀ l l', (M l).1 ≠ (M l').2 := fun l l' => by
    by_cases e : l = l'
    · subst e; exact hM1 l
    · exact (hM2 l l' e).2.1
  refine ⟨fun x => if h : ∃ l, (M l).2 = x then (M h.choose).1 else x, ?_⟩
  have qs : ∀ l, (if h : ∃ l', (M l').2 = (M l).2 then (M h.choose).1 else (M l).2) = (M l).1 := by
    intro l
    have h : ∃ l', (M l').2 = (M l).2 := ⟨l, rfl⟩
    rw [dif_pos h, i2 _ _ h.choose_spec]
  intro x y
  by_cases sx : ∃ l, (M l).2 = x <;> by_cases sy : ∃ l, (M l).2 = y
  · obtain ⟨l, rfl⟩ := sx
    obtain ⟨l', rfl⟩ := sy
    simp only [qs]
    constructor
    · intro h
      left; rw [i1 _ _ h]
    · rintro (h | ⟨l'', h | h⟩)
      · rw [i2 _ _ h]
      · exact absurd h.1.symm (x12 l'' l)
      · exact absurd h.2.symm (x12 l'' l')
  · obtain ⟨l, rfl⟩ := sx
    simp only [dif_neg sy, qs]
    constructor
    · intro h
      right; exact ⟨l, Or.inr ⟨rfl, h.symm⟩⟩
    · rintro (h | ⟨l'', h | h⟩)
      · exact absurd ⟨l, h⟩ sy
      · exact absurd ⟨l'', h.2.symm⟩ sy
      · rw [h.2, i2 _ _ h.1]
  · obtain ⟨l', rfl⟩ := sy
    simp only [dif_neg sx, qs]
    constructor
    · intro h
      right; exact ⟨l', Or.inl ⟨h, rfl⟩⟩
    · rintro (h | ⟨l'', h | h⟩)
      · exact absurd ⟨l', h.symm⟩ sx
      · rw [h.1, i2 _ _ h.2]
      · exact absurd ⟨l'', h.1.symm⟩ sx
  · simp only [dif_neg sx, dif_neg sy]
    constructor
    · intro h; left; exact h
    · rintro (h | ⟨l'', h | h⟩)
      · exact h
      · exact absurd ⟨l'', h.2.symm⟩ sy
      · exact absurd ⟨l'', h.1.symm⟩ sx

/-- Sum over the ordered pairs of hubs joined by the matching. -/
theorem matching_sum {k : ℕ} (M : Fin k → Fin 25 × Fin 25) (q : Fin 25 → Fin 25)
    (hM1 : ∀ l, (M l).1 ≠ (M l).2)
    (hM2 : ∀ l l', l ≠ l' → (M l).1 ≠ (M l').1 ∧ (M l).1 ≠ (M l').2 ∧
      (M l).2 ≠ (M l').1 ∧ (M l).2 ≠ (M l').2)
    (hq : ∀ x y, q x = q y ↔
      (x = y ∨ ∃ l, (x = (M l).1 ∧ y = (M l).2) ∨ (x = (M l).2 ∧ y = (M l).1)))
    (F : Fin 25 → Fin 25 → ℤ) (hF : ∀ x y, F x y = F y x) :
    (∑ x, ∑ y, if x ≠ y ∧ q x = q y then F x y else 0 : ℤ) = ∑ l, 2 * F (M l).1 (M l).2 := by
  have pt : ∀ x y, (if x ≠ y ∧ q x = q y then F x y else 0 : ℤ) =
      ∑ l, ((if x = (M l).1 ∧ y = (M l).2 then F x y else 0) +
        (if x = (M l).2 ∧ y = (M l).1 then F x y else 0)) := by
    intro x y
    by_cases h : x ≠ y ∧ q x = q y
    · rw [if_pos h]
      obtain ⟨l0, hl0⟩ : ∃ l, (x = (M l).1 ∧ y = (M l).2) ∨ (x = (M l).2 ∧ y = (M l).1) := by
        rcases (hq x y).mp h.2 with e | e
        · exact absurd e h.1
        · exact e
      rw [sum_eq_single l0]
      · rcases hl0 with ⟨a, b⟩ | ⟨a, b⟩
        · have : ¬ (x = (M l0).2 ∧ y = (M l0).1) := fun c => hM1 l0 (a.symm.trans c.1)
          rw [if_pos ⟨a, b⟩, if_neg this, add_zero]
        · have : ¬ (x = (M l0).1 ∧ y = (M l0).2) := fun c => hM1 l0 (c.1.symm.trans a)
          rw [if_neg this, if_pos ⟨a, b⟩, zero_add]
      · intro l _ hl
        have := hM2 l0 l (Ne.symm hl)
        rcases hl0 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [if_neg (fun c => this.1 (a.symm.trans c.1)), if_neg (fun c => this.2.1 (a.symm.trans c.1))]
          simp
        · rw [if_neg (fun c => this.2.2.1 (a.symm.trans c.1)), if_neg (fun c => this.2.2.2 (a.symm.trans c.1))]
          simp
      · simp
    · rw [if_neg h]
      symm; apply sum_eq_zero; intro l _
      rw [if_neg, if_neg]
      · simp
      · rintro ⟨a, b⟩
        exact h ⟨by rw [a, b]; exact (hM1 l).symm, (hq x y).mpr (Or.inr ⟨l, Or.inr ⟨a, b⟩⟩)⟩
      · rintro ⟨a, b⟩
        exact h ⟨by rw [a, b]; exact hM1 l, (hq x y).mpr (Or.inr ⟨l, Or.inl ⟨a, b⟩⟩)⟩
  have h1 : ∀ a b, (∑ x, ∑ y, if x = a ∧ y = b then F x y else 0 : ℤ) = F a b := by
    intro a b
    rw [sum_eq_single a]
    · rw [sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    · intro x _ hx; apply sum_eq_zero; intro y _; simp [hx]
    · simp
  simp only [pt]
  have e : ∀ x, (∑ y, ∑ l, ((if x = (M l).1 ∧ y = (M l).2 then F x y else 0) +
        (if x = (M l).2 ∧ y = (M l).1 then F x y else 0))) =
      ∑ l, ∑ y, ((if x = (M l).1 ∧ y = (M l).2 then F x y else 0) +
        (if x = (M l).2 ∧ y = (M l).1 then F x y else 0)) := fun x => sum_comm
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [sum_add_distrib, h1]
  rw [hF (M l).2 (M l).1]; ring
/-- Own-hub edges: each leaf has exactly one edge to its own hub. -/
theorem pair_star_own (G : SimpleGraph (Fin 25)) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u)) :
    (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w)) then 1 else 0 : ℕ) +
      2 * (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 50 := by
  have split : (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w)) then 1 else 0 : ℕ) =
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u then 1 else 0 : ℕ) +
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w <;> by_cases a : G.Adj v u <;> by_cases b : G.Adj v w <;>
      by_cases c : p w = u <;> by_cases d : p u = w <;> simp [e, a, b, c, d]
  have S1 : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u then 1 else 0 : ℕ) =
      ∑ w, if G.Adj v w then 0 else 1 := by
    rw [sum_comm]; apply sum_congr rfl; intro w _
    by_cases b : G.Adj v w
    · rw [if_pos b]; apply sum_eq_zero; intro u _
      rw [if_neg]; rintro ⟨_, _, h, _⟩; exact h b
    · rw [sum_eq_single (p w)]
      · have := hp2 w b
        rw [if_pos ⟨this.2.symm, this.1, b, rfl⟩, if_neg b]
      · intro u _ hu; rw [if_neg]; rintro ⟨_, _, _, h⟩; exact hu h.symm
      · simp
  have S2 : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w then 1 else 0 : ℕ) =
      ∑ u, if G.Adj v u then 0 else 1 := by
    apply sum_congr rfl; intro u _
    by_cases b : G.Adj v u
    · rw [if_pos b]; apply sum_eq_zero; intro w _
      rw [if_neg]; rintro ⟨_, _, h, _⟩; exact h b
    · rw [sum_eq_single (p u)]
      · have := hp2 u b
        rw [if_pos ⟨this.2, this.1, b, rfl⟩, if_neg b]
      · intro w _ hw; rw [if_neg]; rintro ⟨_, _, _, h⟩; exact hw h.symm
      · simp
  have cnt : (∑ y, if G.Adj v y then 0 else 1 : ℕ) + (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 25 := by
    rw [← sum_add_distrib]
    have : ∀ y, ((if G.Adj v y then 0 else 1 : ℕ) + if G.Adj v y then 1 else 0) = 1 := by
      intro y; by_cases h : G.Adj v y <;> simp [h]
    rw [sum_congr rfl (fun y _ => this y)]
    simp
  omega

/-- The hub-pair count `δ` is symmetric. -/
theorem pair_star_symm (G : SimpleGraph (Fin 25)) (v : Fin 25) (p : Fin 25 → Fin 25)
    (x y : Fin 25) :
    (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
    (∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p z = x then 1 else 0 : ℤ) -
    (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) =
    (∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p z = x then 1 else 0 : ℤ) +
    (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) -
    (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = y ∧ p z = x then 1 else 0 : ℤ) := by
  have : (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) =
      ∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = y ∧ p z = x then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro z _
    have s := G.adj_comm u z
    exact if_congr (by tauto) rfl rfl
  rw [this]; ring
/-- Exchange of a four-fold sum. -/
theorem sum4_swap (F : Fin 25 → Fin 25 → Fin 25 → Fin 25 → ℤ) :
    (∑ u, ∑ w, ∑ x, ∑ y, F u w x y) = ∑ x, ∑ y, ∑ u, ∑ w, F u w x y := by
  calc (∑ u, ∑ w, ∑ x, ∑ y, F u w x y) = ∑ u, ∑ x, ∑ w, ∑ y, F u w x y :=
        sum_congr rfl (fun u _ => sum_comm)
    _ = ∑ x, ∑ u, ∑ w, ∑ y, F u w x y := sum_comm
    _ = ∑ x, ∑ u, ∑ y, ∑ w, F u w x y := sum_congr rfl (fun x _ => sum_congr rfl (fun u _ => sum_comm))
    _ = ∑ x, ∑ y, ∑ u, ∑ w, F u w x y := sum_congr rfl (fun x _ => sum_comm)

/-- Pair-star closing bound. For a vertex `v`, a hub map `p` and disjoint pairs `M` of
hubs, some colouring `f` has
`2 mono + 2 (25 - d v) + 2 Σ_{pairs} |δ| ≤ A`, where `δ` is the hub-leaf count minus the
leaf-leaf count of a pair. -/
theorem pair_star_close (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u))
    {k : ℕ} (M : Fin k → Fin 25 × Fin 25)
    (hM1 : ∀ l, G.Adj v (M l).1 ∧ G.Adj v (M l).2 ∧ (M l).1 ≠ (M l).2)
    (hM2 : ∀ l l', l ≠ l' → (M l).1 ≠ (M l').1 ∧ (M l).1 ≠ (M l').2 ∧
      (M l).2 ≠ (M l').1 ∧ (M l).2 ≠ (M l').2) :
    ∃ f : Fin 25 → Bool,
      (2 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) : ℤ) +
        2 * (25 - ((∑ y, if G.Adj v y then 1 else 0 : ℕ) : ℤ)) +
        2 * ∑ l, |((∑ z, if G.Adj (M l).1 z ∧ ¬ G.Adj v z ∧ p z = (M l).2 then 1 else 0 : ℕ) : ℤ) +
          ((∑ z, if G.Adj (M l).2 z ∧ ¬ G.Adj v z ∧ p z = (M l).1 then 1 else 0 : ℕ) : ℤ) -
          ((∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = (M l).1 ∧
            p z = (M l).2 then 1 else 0 : ℕ) : ℤ)| ≤
      ((∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) : ℤ) := by
  obtain ⟨q, hq⟩ := matching_q M (fun l => (hM1 l).2.2) hM2
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 25 → Fin 25 → ℤ, ∀ x y, δ x y =
      (∑ z, if G.Adj x z ∧ ¬ G.Adj v z ∧ p z = y then 1 else 0 : ℤ) +
      (∑ z, if G.Adj y z ∧ ¬ G.Adj v z ∧ p z = x then 1 else 0 : ℤ) -
      (∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = x ∧ p z = y then 1 else 0 : ℤ) :=
    ⟨_, fun _ _ => rfl⟩
  have hδs : ∀ x y, δ x y = δ y x := by
    intro x y; rw [hδ, hδ]; exact pair_star_symm G v p x y
  have hδl : ∀ l, (((∑ z, if G.Adj (M l).1 z ∧ ¬ G.Adj v z ∧ p z = (M l).2 then 1 else 0 : ℕ) : ℤ) +
          ((∑ z, if G.Adj (M l).2 z ∧ ¬ G.Adj v z ∧ p z = (M l).1 then 1 else 0 : ℕ) : ℤ) -
          ((∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = (M l).1 ∧
            p z = (M l).2 then 1 else 0 : ℕ) : ℤ)) = δ (M l).1 (M l).2 := by
    intro l; rw [hδ]; push_cast; rfl
  simp only [hδl]
  have i2 : ∀ l l', (M l).2 = (M l').2 → l = l' := fun l l' h => by
    by_contra e; exact (hM2 l l' e).2.2.2 h
  have x12 : ∀ l l', (M l).1 ≠ (M l').2 := fun l l' => by
    by_cases e : l = l'
    · subst e; exact (hM1 l).2.2
    · exact (hM2 l l' e).2.1
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin 25 → Bool, ∀ x,
      σ x = decide (∃ l, (M l).2 = x ∧ δ (M l).1 (M l).2 < 0) := ⟨_, fun _ => rfl⟩
  have hσ1 : ∀ l, σ (M l).1 = false := by
    intro l; rw [hσdef, decide_eq_false_iff_not]; rintro ⟨l', h, _⟩
    exact x12 l l' h.symm
  have hσ2 : ∀ l, σ (M l).2 = decide (δ (M l).1 (M l).2 < 0) := by
    intro l; rw [hσdef]; apply decide_eq_decide.mpr; constructor
    · rintro ⟨l', h, hl⟩; rw [i2 _ _ h] at hl; exact hl
    · intro h; exact ⟨l, rfl, h⟩
  have hsign : ∀ l, (if σ (M l).1 = σ (M l).2 then (1 : ℤ) else -1) * δ (M l).1 (M l).2 =
      |δ (M l).1 (M l).2| := by
    intro l; rw [hσ1, hσ2]
    by_cases h : δ (M l).1 (M l).2 < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.mp h)]
  obtain ⟨ε, hε⟩ : ∃ ε : Fin 25 → Fin 25 → ℤ, ∀ x y, ε x y =
      if x ≠ y ∧ q x = q y then (if σ x = σ y then 1 else -1) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 25 → Fin 25 → ℤ, ∀ u w, S u w =
      (if G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ) + (if G.Adj v w ∧ ¬ G.Adj v u then 1 else 0 : ℤ) -
        (if ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℤ) := ⟨_, fun _ _ => rfl⟩
  set D : Finset (Fin 25) := univ.filter (fun y => G.Adj v y) with hDdef
  obtain ⟨f, hf⟩ := star_group_bound G D p q σ
  refine ⟨f, ?_⟩
  have hDm : ∀ u, decide (u ∈ D) = decide (G.Adj v u) := by intro u; simp [hDdef]
  simp only [hDm] at hf
  -- the balance of inner edges
  have e1 : ((∑ u, ∑ w, if G.Adj u w ∧ q (p u) = q (p w) ∧
          xor (decide (G.Adj v u)) (σ (p u)) ≠ xor (decide (G.Adj v w)) (σ (p w)) then 1 else 0 : ℕ) : ℤ) -
      ((∑ u, ∑ w, if G.Adj u w ∧ q (p u) = q (p w) ∧
          xor (decide (G.Adj v u)) (σ (p u)) = xor (decide (G.Adj v w)) (σ (p w)) then 1 else 0 : ℕ) : ℤ) =
      ∑ u, ∑ w, ((if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨
          (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w)) then 1 else 0 : ℤ) +
        (if G.Adj u w then ε (p u) (p w) * S u w else 0)) := by
    push_cast
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro u _
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    by_cases a : G.Adj u w
    · have := pair_star_point G ht v p hp1 hp2 q σ u w a
      rw [hε, hS]
      simp only [a, true_and, if_true]
      rw [← this]
    · simp [a]
  have e2 : (∑ u, ∑ w, ((if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨
          (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w)) then 1 else 0 : ℤ) +
        (if G.Adj u w then ε (p u) (p w) * S u w else 0))) =
      ((∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨
          (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w)) then 1 else 0 : ℕ) : ℤ) +
        ∑ u, ∑ w, (if G.Adj u w then ε (p u) (p w) * S u w else 0) := by
    push_cast
    simp only [← sum_add_distrib]
  have own := pair_star_own G v p hp1 hp2
  have fib : ∀ u w, (if G.Adj u w then ε (p u) (p w) * S u w else 0) =
      ∑ x, ∑ y, if G.Adj u w ∧ p u = x ∧ p w = y then ε x y * S u w else 0 := by
    intro u w
    by_cases a : G.Adj u w
    · simp only [a, true_and, if_true]
      rw [sum_eq_single (p u)]
      · rw [sum_eq_single (p w)]
        · simp
        · intro y _ hy; rw [if_neg]; intro h; exact hy h.2.symm
        · simp
      · intro x _ hx; apply sum_eq_zero; intro y _; rw [if_neg]; intro h; exact hx h.1.symm
      · simp
    · simp [a]
  have E : (∑ u, ∑ w, (if G.Adj u w then ε (p u) (p w) * S u w else 0)) =
      ∑ x, ∑ y, if x ≠ y ∧ q x = q y then |δ x y| else 0 := by
    rw [sum_congr rfl (fun u _ => sum_congr rfl (fun w _ => fib u w))]
    rw [sum4_swap]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    have pull : (∑ u, ∑ w, if G.Adj u w ∧ p u = x ∧ p w = y then ε x y * S u w else 0 : ℤ) =
        ε x y * ∑ u, ∑ w, if G.Adj u w ∧ p u = x ∧ p w = y then S u w else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro u _
      rw [mul_sum]; apply sum_congr rfl; intro w _
      split_ifs <;> simp
    rw [pull]
    by_cases c : x ≠ y ∧ q x = q y
    · rw [if_pos c]
      rcases (hq x y).mp c.2 with e | ⟨l, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact absurd e c.1
      · subst ha; subst hb
        have T := pair_star_T G v p hp1 (M l).1 (M l).2 (hM1 l).1 (hM1 l).2.1
        simp only [← hS] at T
        rw [T, ← hδ, hε, if_pos c, ← hsign l]
      · subst ha; subst hb
        have T := pair_star_T G v p hp1 (M l).2 (M l).1 (hM1 l).2.1 (hM1 l).1
        simp only [← hS] at T
        rw [T, ← hδ, hε, if_pos c, hδs, ← hsign l]
        simp only [eq_comm]
    · rw [if_neg c, hε, if_neg c]; simp
  have F := matching_sum M q (fun l => (hM1 l).2.2) hM2 hq (fun x y => |δ x y|)
    (fun x y => by rw [hδs x y])
  have hf' : (2 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) : ℤ) +
      ((∑ u, ∑ w, if G.Adj u w ∧ q (p u) = q (p w) ∧
          xor (decide (G.Adj v u)) (σ (p u)) ≠ xor (decide (G.Adj v w)) (σ (p w)) then 1 else 0 : ℕ) : ℤ) ≤
      ((∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) : ℤ) +
      ((∑ u, ∑ w, if G.Adj u w ∧ q (p u) = q (p w) ∧
          xor (decide (G.Adj v u)) (σ (p u)) = xor (decide (G.Adj v w)) (σ (p w)) then 1 else 0 : ℕ) : ℤ) := by
    have hf0 : 2 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) +
        (∑ u, ∑ w, if G.Adj u w ∧ q (p u) = q (p w) ∧
          xor (decide (G.Adj v u)) (σ (p u)) ≠ xor (decide (G.Adj v w)) (σ (p w)) then 1 else 0 : ℕ) ≤
        (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) +
        (∑ u, ∑ w, if G.Adj u w ∧ q (p u) = q (p w) ∧
          xor (decide (G.Adj v u)) (σ (p u)) = xor (decide (G.Adj v w)) (σ (p w)) then 1 else 0 : ℕ) := by
      omega
    exact_mod_cast hf0
  have own' : ((∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ p w = u) ∨
          (G.Adj v w ∧ ¬ G.Adj v u ∧ p u = w)) then 1 else 0 : ℕ) : ℤ) +
      2 * ((∑ y, if G.Adj v y then 1 else 0 : ℕ) : ℤ) = 50 := by exact_mod_cast own
  rw [E, F] at e2
  have hm : (∑ l, 2 * |δ (M l).1 (M l).2|) = 2 * ∑ l, |δ (M l).1 (M l).2| := by rw [mul_sum]
  beta_reduce at e2
  linarith
/-- Closing wrapper: a gain inequality for some hub pairs gives a colouring with at most
50 ordered monochromatic edges. The gain inequality is
`A ≤ 103 + 2 (25 - d v) + 2 Σ_{pairs} |δ|`. -/
theorem pair_star_finish (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25)
    (p : Fin 25 → Fin 25) (hp1 : ∀ u, G.Adj v u → p u = u)
    (hp2 : ∀ u, ¬ G.Adj v u → G.Adj v (p u) ∧ G.Adj u (p u))
    {k : ℕ} (M : Fin k → Fin 25 × Fin 25)
    (hM1 : ∀ l, G.Adj v (M l).1 ∧ G.Adj v (M l).2 ∧ (M l).1 ≠ (M l).2)
    (hM2 : ∀ l l', l ≠ l' → (M l).1 ≠ (M l').1 ∧ (M l).1 ≠ (M l').2 ∧
      (M l).2 ≠ (M l').1 ∧ (M l).2 ≠ (M l').2)
    (hgain : ((∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) : ℤ) ≤
      103 + 2 * (25 - ((∑ y, if G.Adj v y then 1 else 0 : ℕ) : ℤ)) +
        2 * ∑ l, |((∑ z, if G.Adj (M l).1 z ∧ ¬ G.Adj v z ∧ p z = (M l).2 then 1 else 0 : ℕ) : ℤ) +
          ((∑ z, if G.Adj (M l).2 z ∧ ¬ G.Adj v z ∧ p z = (M l).1 then 1 else 0 : ℕ) : ℤ) -
          ((∑ u, ∑ z, if G.Adj u z ∧ ¬ G.Adj v u ∧ ¬ G.Adj v z ∧ p u = (M l).1 ∧
            p z = (M l).2 then 1 else 0 : ℕ) : ℤ)|) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨f, hf⟩ := pair_star_close G ht v p hp1 hp2 M hM1 hM2
  refine ⟨f, ?_⟩
  obtain ⟨j, hj⟩ := mono_even G f
  have : (2 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) : ℤ) ≤ 103 := by linarith
  have h2 : 2 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) ≤ 103 := by exact_mod_cast this
  omega

/-- Re-hang of the root: the root `v` is adjacent to every hub and to no leaf, so the
change `c l` equals one. -/
theorem rehang_root (G : SimpleGraph (Fin 25)) (v : Fin 25) (p : Fin 25 → Fin 25) (l : Fin 25)
    (hl : G.Adj v l) :
    (if G.Adj v l then 1 else 0 : ℤ) -
      ((∑ z, if G.Adj v z ∧ ¬ G.Adj v z ∧ p z = l then 1 else 0 : ℕ) : ℤ) = 1 := by
  have : (∑ z, if G.Adj v z ∧ ¬ G.Adj v z ∧ p z = l then 1 else 0 : ℕ) = 0 := by
    apply sum_eq_zero; intro z _; rw [if_neg]; rintro ⟨a, b, _⟩; exact b a
  rw [this]; simp [hl]

/-- Case `d v ≤ 3` of the pair-star bound at `A = 146` (no pair is needed). -/
theorem pair_star_low (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) (v : Fin 25)
    (hd1 : 1 ≤ (∑ y, if G.Adj v y then 1 else 0 : ℕ))
    (hd : (∑ y, if G.Adj v y then 1 else 0 : ℕ) ≤ 3)
    (hA : (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) ≤ 146) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨p, hp1, hp2⟩ := hub_map' G hm v hd1
  refine pair_star_finish G ht v p hp1 hp2 (k := 0) (fun l => l.elim0) (fun l => l.elim0)
    (fun l => l.elim0) ?_
  simp only [Finset.univ_eq_empty, sum_empty]
  omega
/-- Open, edge counts 146 and 148 (so m = 73 and m = 74). -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    146 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 148 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- Open, edge counts 150 to 199 (m = 75 to 99). -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    150 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- The reduction: the edge count is even, so it is at most 148 or at least 150. -/
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 G ht hm hdeg hfive c5 a b
  have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
  by_cases s : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 148
  · exact h1 G ht hm hdeg hfive c5 a s
  · exact h2 G ht hm hdeg hfive c5 (by omega) b

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1
