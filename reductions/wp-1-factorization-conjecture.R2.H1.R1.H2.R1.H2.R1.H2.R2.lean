import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R2 of step wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: odd n ≥ 3, n-regular graphs on 2n vertices with no sparse balanced cut, no near-bipartite split and no
-- clustered split. The critical split-vertex graphs survive: a vertex w with about n/2 neighbours on each side of a
-- balanced split, so that its half misses a star of (n - 1)/2 edges at w and has (n + 1)/2 touched vertices.
--   H1: a balanced split A | Aᶜ and w ∈ Aᶜ such that w has exactly (n - 1)/2 non-neighbours in Aᶜ, every
--       vertex of Aᶜ incident with a missing edge of Aᶜ is w or a non-neighbour of w (the missing edges of Aᶜ are the
--       star at w plus k edges among the non-neighbours of w), and the half A has at most t touched vertices with
--       3·cross + 4t + 9 ≤ 8n (equivalently 2t + 3k + 3 ≤ n). Provable for all n: the boundary pairs every
--       untouched vertex of Aᶜ with an edge at w and an edge at a non-neighbour of w (one Hall matching), so that
--       every boundary colour meets more touched than untouched vertices of Aᶜ; then both halves satisfy the
--       hypotheses of the detachment side lemma of R2.H1.R1.H1.
--   H2: the remaining graphs. Open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R2

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ A : Finset (Fin (2 * n)), A.card = n → ∀ w ∈ Aᶜ, ∀ t : ℕ,
        2 * (Aᶜ.filter (fun x => x ≠ w ∧ ¬ G.Adj w x)).card + 1 = n →
        (∀ x ∈ Aᶜ, (∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y) → x = w ∨ ¬ G.Adj w x) →
        (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card ≤ t →
        3 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 4 * t + 9 ≤ 8 * n →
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
      (∀ A : Finset (Fin (2 * n)), A.card = n → ∀ w ∈ Aᶜ,
        2 * (Aᶜ.filter (fun x => x ≠ w ∧ ¬ G.Adj w x)).card + 1 = n →
        (∀ x ∈ Aᶜ, (∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y) → x = w ∨ ¬ G.Adj w x) →
        8 * n < 3 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card + 9) →
          Nonempty (G.lineGraph.Coloring (Fin n))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hodd hn G _ hreg hcross hin hclu
  by_cases hA : ∃ A : Finset (Fin (2 * n)), A.card = n ∧ ∃ w ∈ Aᶜ,
      2 * (Aᶜ.filter (fun x => x ≠ w ∧ ¬ G.Adj w x)).card + 1 = n ∧
      (∀ x ∈ Aᶜ, (∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y) → x = w ∨ ¬ G.Adj w x) ∧
      3 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
        4 * (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card + 9 ≤ 8 * n
  · obtain ⟨A, hAc, w, hw, hL, hT, hc⟩ := hA
    exact h1 n hodd hn G hreg A hAc w hw _ hL hT le_rfl hc
  · push Not at hA
    refine h2 n hodd hn G hreg hcross hin hclu ?_
    intro A hAc w hw hL hT
    exact hA A hAc w hw hL hT

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R2
