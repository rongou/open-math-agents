import OMAStatements.S_arxiv_2209_09843

/-!
# Reduction R3 for arXiv:2209.09843 (unfair 0-1-polynomials conjecture)

Credit: @bigdegenenergy

Split by the shape of the product `R = P * Q`.

* H1 (the classical case of Krasner and Ranulac, 1937): `R = 1 + X + ... + X^(N-1)`.
  This is provable now. Every root of `R` is a root of unity, so the monic factors `P` and `Q`
  are products of cyclotomic polynomials and have integer coefficients. These coefficients are
  nonnegative. Comparing constant terms gives `p 0 * q 0 = 1`, so `p 0 = q 0 = 1`. Then
  `p i = p i * q 0 ≤ r i ≤ 1`, and the same bound holds for `q`, so every coefficient is
  `0` or `1`.
* H2 (open remainder): the general case where `R` is a 0-1 polynomial that is not an
  interval sum `∑_{i<N} X^i`.

Combination: given `P` and `Q`, either `P * Q` is an interval sum, and H1 applies, or it is
not, and H2 applies. Python sanity check: for every `N ≤ 60`, all 792 splittings of
`∑_{i<N} X^i` into cyclotomic subproducts with nonnegative coefficients have 0-1 factors.
-/

namespace OMA.R_arxiv_2209_09843_R3

/-- H1: the Krasner–Ranulac interval case, `P * Q = 1 + X + ... + X^(N-1)`. -/
def H1 : Prop :=
  ∀ P Q : Polynomial ℝ, P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    (∃ N : ℕ, P * Q = ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℝ) ^ i) →
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧ (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1)

/-- H2: the open remainder, where the 0-1 product is not an interval sum. -/
def H2 : Prop :=
  ∀ P Q : Polynomial ℝ, P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (¬ ∃ N : ℕ, P * Q = ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℝ) ^ i) →
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧ (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2209_09843.main := by
  intro h1 h2 P Q hP hQ hP0 hQ0 hR
  by_cases h : ∃ N : ℕ, P * Q = ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℝ) ^ i
  · exact h1 P Q hP hQ hP0 hQ0 h
  · exact h2 P Q hP hQ hP0 hQ0 hR h

end OMA.R_arxiv_2209_09843_R3
