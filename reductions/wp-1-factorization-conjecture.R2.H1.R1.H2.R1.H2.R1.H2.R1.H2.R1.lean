import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: odd n, n-regular graphs on 2n vertices that are not near-two-clique, not near-bipartite, not clustered
-- near-two-clique, and have no spread matching-defect split with an untouched matching edge. Split off the spread
-- matching-defect splits whose alternating cycles fall into two groups with a matching edge avoiding each group.
--   H1: a balanced split A | Aᶜ whose missing internal edges form a matching on each side, with a cross perfect
--       matching f : A → Aᶜ. The missing internal edges and the other cross edges form alternating cycles; grp
--       splits them into two groups (it is constant along missing internal edges and along cross edges y ≠ f x).
--       Two distinct matching edges a0–f a0 and a1–f a1 are given, neither end of the one at a0 touched by group
--       false and neither end of the one at a1 touched by group true. On each side, fewer than n - 1 vertices are
--       touched (h < (n - 1)/2 defects) or both of that side's ends are touched. Provable: index both halves by A
--       through f; label each half by ZMod n so that the defect pairs of each group have a common midpoint, the label
--       of that group's matching edge (an alternating path packing of the residues 0, 1, -1, 2, -2, ...); colour each
--       half by (a, b) ↦ (a + b)/2, give a–f a the colour a and every other cross edge the colour of its group's edge.
--   H2: the remaining graphs. Open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (grp : Fin (2 * n) → Bool)
        (a0 a1 : Fin (2 * n)),
        A.card = n →
        (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) → Set.InjOn f A →
        (∀ x y w, (x ∈ A ↔ y ∈ A) → (x ∈ A ↔ w ∈ A) → x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w →
          y = w) →
        (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y ≠ f x → grp x = grp y) →
        (∀ x y, (x ∈ A ↔ y ∈ A) → x ≠ y → ¬ G.Adj x y → grp x = grp y ∧
          (x = a0 ∨ x = f a0 → grp x = true) ∧ (x = a1 ∨ x = f a1 → grp x = false)) →
        a0 ∈ A → a1 ∈ A → a0 ≠ a1 →
        ((A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∈ A, ∃ w ∈ A, y ≠ a0 ∧ w ≠ a1 ∧ ¬ G.Adj a0 y ∧ ¬ G.Adj a1 w) →
        ((Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∉ A, ∃ w ∉ A, y ≠ f a0 ∧ w ≠ f a1 ∧ ¬ G.Adj (f a0) y ∧ ¬ G.Adj (f a1) w) →
          Nonempty (G.lineGraph.Coloring (Fin n))

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card + 4) →
      (¬ ∃ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (z : Fin (2 * n)), A.card = n ∧
        (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) ∧ Set.InjOn f A ∧
        (∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) ∧
        (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, ∀ w ∈ Aᶜ, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) ∧
        z ∈ A ∧ (∀ y ∈ A, y ≠ z → G.Adj z y) ∧ (∀ y ∈ Aᶜ, y ≠ f z → G.Adj (f z) y)) →
      (¬ ∃ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (grp : Fin (2 * n) → Bool)
        (a0 a1 : Fin (2 * n)),
        A.card = n ∧ (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) ∧ Set.InjOn f A ∧
        (∀ x y w, (x ∈ A ↔ y ∈ A) → (x ∈ A ↔ w ∈ A) → x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w →
          y = w) ∧
        (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y ≠ f x → grp x = grp y) ∧
        (∀ x y, (x ∈ A ↔ y ∈ A) → x ≠ y → ¬ G.Adj x y → grp x = grp y ∧
          (x = a0 ∨ x = f a0 → grp x = true) ∧ (x = a1 ∨ x = f a1 → grp x = false)) ∧
        a0 ∈ A ∧ a1 ∈ A ∧ a0 ≠ a1 ∧
        ((A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∈ A, ∃ w ∈ A, y ≠ a0 ∧ w ≠ a1 ∧ ¬ G.Adj a0 y ∧ ¬ G.Adj a1 w) ∧
        ((Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∉ A, ∃ w ∉ A, y ≠ f a0 ∧ w ≠ f a1 ∧ ¬ G.Adj (f a0) y ∧ ¬ G.Adj (f a1) w)) →
          Nonempty (G.lineGraph.Coloring (Fin n))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hodd hn G _ hreg hc1 hc2 hc3 hc4
  by_cases hX : ∃ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (grp : Fin (2 * n) → Bool)
        (a0 a1 : Fin (2 * n)),
        A.card = n ∧ (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) ∧ Set.InjOn f A ∧
        (∀ x y w, (x ∈ A ↔ y ∈ A) → (x ∈ A ↔ w ∈ A) → x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w →
          y = w) ∧
        (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y ≠ f x → grp x = grp y) ∧
        (∀ x y, (x ∈ A ↔ y ∈ A) → x ≠ y → ¬ G.Adj x y → grp x = grp y ∧
          (x = a0 ∨ x = f a0 → grp x = true) ∧ (x = a1 ∨ x = f a1 → grp x = false)) ∧
        a0 ∈ A ∧ a1 ∈ A ∧ a0 ≠ a1 ∧
        ((A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∈ A, ∃ w ∈ A, y ≠ a0 ∧ w ≠ a1 ∧ ¬ G.Adj a0 y ∧ ¬ G.Adj a1 w) ∧
        ((Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∉ A, ∃ w ∉ A, y ≠ f a0 ∧ w ≠ f a1 ∧ ¬ G.Adj (f a0) y ∧ ¬ G.Adj (f a1) w)
  · obtain ⟨A, f, grp, a0, a1, hA, hf, hinj, hm, hgC, hg, ha0, ha1, hne, hcA, hcB⟩ := hX
    exact h1 n hodd hn G hreg A f grp a0 a1 hA hf hinj hm hgC hg ha0 ha1 hne hcA hcB
  · exact h2 n hodd hn G hreg hc1 hc2 hc3 hc4 hX

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
