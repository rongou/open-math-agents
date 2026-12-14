import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: odd n, n-regular graphs on 2n vertices that are not near-two-clique, not near-bipartite and not
-- clustered near-two-clique. Split off near-two-clique graphs whose missing internal edges are SPREAD as a matching.
--   H1: a balanced split A | Aᶜ whose missing internal edges form a matching on each side (every vertex has at most
--       one non-neighbour in its own half), with a cross perfect matching f : A → Aᶜ and a vertex z ∈ A such that z
--       and f z are both untouched. Provable for all n, for every defect size up to (n - 1)/2: the cross matching
--       indexes both halves by one set I, and a rotational colouring of each half by ZMod n, with the defect pairs
--       labelled by opposite residues, combines with the cross edges into a proper n-edge-colouring.
--   H2: the remaining graphs. Open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (z : Fin (2 * n)), A.card = n →
        (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) → Set.InjOn f A →
        (∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) →
        (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, ∀ w ∈ Aᶜ, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) →
        z ∈ A → (∀ y ∈ A, y ≠ z → G.Adj z y) → (∀ y ∈ Aᶜ, y ≠ f z → G.Adj (f z) y) →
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
          Nonempty (G.lineGraph.Coloring (Fin n))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hodd hn G _ hreg hc1 hc2 hc3
  by_cases hX : ∃ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (z : Fin (2 * n)), A.card = n ∧
      (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) ∧ Set.InjOn f A ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) ∧
      (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, ∀ w ∈ Aᶜ, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) ∧
      z ∈ A ∧ (∀ y ∈ A, y ≠ z → G.Adj z y) ∧ (∀ y ∈ Aᶜ, y ≠ f z → G.Adj (f z) y)
  · obtain ⟨A, f, z, hA, hf, hinj, hmA, hmB, hz, hzA, hzB⟩ := hX
    exact h1 n hodd hn G hreg A f z hA hf hinj hmA hmB hz hzA hzB
  · exact h2 n hodd hn G hreg hc1 hc2 hc3 hX

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1
