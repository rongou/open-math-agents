import OMAReductions.R_opg_erdos_szekeres_conjecture_R1

-- Reduction opg-erdos-szekeres-conjecture.R1.H2.R1 of step opg-erdos-szekeres-conjecture.R1.H2
-- Credit: @Jivatmanx

/-!
# Erdős–Szekeres in normalized form, split by `n`

The step `R1.H2` asks, for every `n ≥ 4`, that a set of exactly `2 ^ (n - 2) + 1` points of the
plane in general position, with pairwise distinct first coordinates, contains `n` points in convex
position. This reduction splits it by the value of `n`; each hypothesis keeps the hypotheses of the
parent step unchanged.

* `H1` is `n = 4`: five points in general position contain four points in convex position. This
  is the theorem of Esther Klein (1933) that started the happy ending problem.
* `H2` is `n = 5`: nine points in general position contain a convex pentagon. This is a theorem of
  E. Makai, first published by J. D. Kalbfleisch, J. G. Kalbfleisch and R. G. Stanton (1970).
* `H3` is `n = 6`: seventeen points in general position contain a convex hexagon. This was proved
  by G. Szekeres and L. Peters (2006) with an exhaustive computer search.
* `H4` is `n ≥ 7`, which is open.
-/

open OMA.S_opg_erdos_szekeres_conjecture

namespace OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1

/-- `n = 4`: five points in general position contain a convex quadrilateral (Klein). -/
def H1 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 5 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = 4 ∧ InConvexPosition T

/-- `n = 5`: nine points in general position contain a convex pentagon (Makai; Kalbfleisch,
Kalbfleisch and Stanton). -/
def H2 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 9 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = 5 ∧ InConvexPosition T

/-- `n = 6`: seventeen points in general position contain a convex hexagon (Szekeres and
Peters). -/
def H3 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 17 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = 6 ∧ InConvexPosition T

/-- `n ≥ 7`: the open part of the conjecture. -/
def H4 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_erdos_szekeres_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 n hn S hS hcard hx
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | rfl | h7
  · exact h1 S hS (by simpa using hcard) hx
  · exact h2 S hS (by simpa using hcard) hx
  · exact h3 S hS (by simpa using hcard) hx
  · exact h4 n h7 S hS hcard hx

end OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1
