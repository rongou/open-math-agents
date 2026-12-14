import OMAStatements.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

/-!
# Reduction R3 of Vizing's conjecture

Credit: @bigdegenenergy

Split by the domination numbers of the two factors.

* H1 (provable now, classical): if `γ(G) ≤ 1` or `γ(H) ≤ 1` then `γ(G) γ(H) ≤ γ(G □ H)`.
  If a factor has no vertices, its domination number is `0` and the inequality is trivial.
  If, say, `γ(G) = 1`, project a minimum dominating set `S` of `G □ H` onto `W` with
  `Finset.image Prod.snd`. The image dominates `H`, because a box-product edge either keeps the
  `W` coordinate or is an `H`-edge. So `γ(H) ≤ |image| ≤ |S| = γ(G □ H)`. The case `γ(H) = 1`
  is symmetric.
* H2 (open remainder): the conjecture when both `γ(G) ≥ 2` and `γ(H) ≥ 2`.

Combination: for any `G` and `H`, either `γ(G) ≤ 1 ∨ γ(H) ≤ 1` (apply H1) or both are `≥ 2`
(apply H2).
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

/-- Special case, provable now: one factor has domination number at most one. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (dominationNumber G ≤ 1 ∨ dominationNumber H ≤ 1) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

/-- Open remainder: both factors have domination number at least two. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    2 ≤ dominationNumber G → 2 ≤ dominationNumber H →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs.main := by
  intro h1 h2 V W _ _ G H
  by_cases hc : dominationNumber G ≤ 1 ∨ dominationNumber H ≤ 1
  · exact h1 G H hc
  · push_neg at hc
    exact h2 G H hc.1 hc.2

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3
