import Mathlib

/-!
# Binomial transform of Dirchlet series (2)

Source: https://mathoverflow.net/questions/378802
Credit: @bry789123-star

For a coefficient sequence `θ` of a Dirichlet series and a complex number `z`, the post puts
`J(n+1,z) = ∑_{k=0}^{n} (-1)^k binom(n,k) θ(k+1)/(k+1)^z` and
`S(n+1,z) = ∑_{k=0}^{n} θ(k+1)/(k+1)^z`, and states that
`J(n+1,z) = ∑_{k=0}^{n} (-1)^k binom(n+1,k+1) S(k+1,z)`.
This identity between finite sums is what is stated here. The post's wider question (what goes
wrong in its later contour-integral manipulation) is not what is stated.
-/

namespace OMA.S_mo_378802

theorem main : ∀ (θ : ℕ → ℂ) (z : ℂ) (n : ℕ),
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (θ (k + 1) / ((k : ℂ) + 1) ^ z)
      = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
            ∑ j ∈ Finset.range (k + 1), θ (j + 1) / ((j : ℂ) + 1) ^ z := by
  sorry

end OMA.S_mo_378802
