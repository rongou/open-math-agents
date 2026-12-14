import Mathlib

namespace OMA.S_mo_131433

/-- The mixed Hodge polynomial H(u, v) = ∑_{p, q, k} (-1)^k h^{p,q}[H^k(U)] u^p v^q
    for a mixed Hodge structure with Hodge numbers `h p q k` supported in degrees `< N`. -/
def mixedHodgePoly (N : ℕ) (h : ℕ → ℕ → ℕ → ℕ) (u v : ℤ) : ℤ :=
  ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, ∑ k ∈ Finset.range N,
    (-1 : ℤ) ^ k * (h p q k : ℤ) * u ^ p * v ^ q

/-- The logarithmic de Rham Hodge polynomial
    P(u, v) = ∑_{p, q} (-1)^{p+q} dim H^q(X, Ω^p(log D)) u^p v^q. -/
def logHodgePoly (N : ℕ) (d : ℕ → ℕ → ℕ) (u v : ℤ) : ℤ :=
  ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
    (-1 : ℤ) ^ (p + q) * (d p q : ℤ) * u ^ p * v ^ q

/-- Relation between the mixed Hodge polynomial `H(u, v)` of `U = X \ D` and the
    logarithmic de Rham polynomial `P(u, v)` of `(X, D)` (MathOverflow 131433):
    1. By Deligne's E₁-degeneration (`d p q = ∑_r h^{p, r}[H^{p+q}(U)]`), the two
       polynomials always agree upon setting `v = 1`: `H(u, 1) = P(u, 1)`.
    2. In general `H(u, v) ≠ P(u, v)` (witnessed by `U = ℂ* = ℙ¹ \ {0, ∞}`, where
       `H(u, v) = 1 - u * v` while `P(u, v) = 1 - u`). -/
theorem main :
    (∀ (N : ℕ) (h : ℕ → ℕ → ℕ → ℕ) (d : ℕ → ℕ → ℕ),
      (∀ p r k, N ≤ k → h p r k = 0) →
      (∀ p r k, k < p → h p r k = 0) →
      (∀ p q, d p q = ∑ r ∈ Finset.range N, h p r (p + q)) →
      ∀ u : ℤ, mixedHodgePoly N h u 1 = logHodgePoly N d u 1) ∧
    (∃ (N : ℕ) (h : ℕ → ℕ → ℕ → ℕ) (d : ℕ → ℕ → ℕ),
      (∀ p r k, N ≤ k → h p r k = 0) ∧
      (∀ p r k, k < p → h p r k = 0) ∧
      (∀ p q, d p q = ∑ r ∈ Finset.range N, h p r (p + q)) ∧
      mixedHodgePoly N h ≠ logHodgePoly N d) := by
  sorry

end OMA.S_mo_131433
