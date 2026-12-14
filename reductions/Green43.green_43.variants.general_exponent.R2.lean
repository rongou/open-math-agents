import FormalConjectures.GreensOpenProblems.«43»

-- Credit: @bigdegenenergy
namespace OMA.R_Green43_green_43_variants_general_exponent_R2

/-- The classical range, in which the product of two sieving primes is eventually
smaller than the length of the ambient interval. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → Green43.SievedLowerBoundExp α

/-- The complementary range, including the exponent 0.51 of Problem 43. -/
def H2 : Prop :=
  ∀ α : ℝ, 1 / 2 ≤ α → α < 1 → Green43.SievedLowerBoundExp α

/-
Why the first range is classical: fix 0 < α < 1/2 and write X = N^α.
The prime number theorem gives k ≥ c X / log X for the number k of primes
in [X, 2X), for some c > 0 and all sufficiently large N. Let r(n) count
how many of the chosen residue classes contain n, for 1 ≤ n ≤ N.
Each class contains between N/p - 1 and N/p + 1 points, so
∑ r(n) ≥ k N / (4X) once N ≥ 4X. Distinct primes p and q contribute
at most N/(pq) + 1 common points (their intersection is a class modulo pq).
Using N ≥ X², including the diagonal contributions gives
∑ r(n)^2 ≤ 2Nk/X + 2Nk²/X². Cauchy–Schwarz then bounds the support below by
N / (32(1 + X/k)). This is ≫ N/log X and thus eventually at least N^(1-ε)
for every ε > 0, uniformly in the residues.
-/

theorem main : H1 → H2 → type_of% @Green43.green_43.variants.general_exponent := by
  intro h1 h2 α hα₀ hα₁
  rcases lt_or_ge α (1 / 2) with hlt | hge
  · exact h1 α hα₀ hlt
  · exact h2 α hge hα₁

end OMA.R_Green43_green_43_variants_general_exponent_R2
