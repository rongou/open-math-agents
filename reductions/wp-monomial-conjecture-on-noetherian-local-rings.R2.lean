import OMAStatements.S_wp_monomial_conjecture_on_noetherian_local_rings

/-!
# Monomial conjecture: reduction R2 (split by Krull dimension)

Credit: @bigdegenenergy

H1 (the case that can be proved now): Krull dimension `d ≤ 1`.
* `d = 0`: the product is the empty product `1` and the ideal is `⊥`, so `1 ∉ ⊥` because a local
  ring is nontrivial.
* `d = 1`: say `x ^ t = r * x ^ (t+1)`. Then `x ^ t * (1 - r * x) = 0`. Since `x` lies in the maximal
  ideal, `1 - r * x` is a unit, so `x ^ t = 0`. Then `maximalIdeal R = radical (x)` is nil, so
  `dim R = 0`, which contradicts `dim R = 1`.

H2 (the open remainder): the case `d ≥ 2` with the original conclusion. In mixed characteristic
this is André's perfectoid theorem.

How they combine: split on `d ≤ 1` or `2 ≤ d`.
-/

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), d ≤ 1 →
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    ∀ t : ℕ, (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), 2 ≤ d →
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    ∀ t : ℕ, (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

theorem main : H1 → H2 → type_of% @OMA.S_wp_monomial_conjecture_on_noetherian_local_rings.main := by
  intro h1 h2 R _ _ _ d hd x hx t
  rcases Nat.lt_or_ge 1 d with h | h
  · exact h2 R d h hd x hx t
  · exact h1 R d h hd x hx t

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2
