import Mathlib

/-!
# Commutation of structural minors with right-cleared columns

Jian-Rong Li, Michael Oren Perlstein, and Ran J. Tessler,
*Plabic promotions beyond cluster: quantum cluster structures and the dual canonical basis*,
Proposition A.4, equation (A.8).
https://arxiv.org/abs/2610.31655

Work componentwise in the quantum matrix algebra. Equations (A.2), (A.4), and (A.5)
are the input minor and entry relations. For the numerator from the recursion (3.11),
the commutation factor is inverse q when the minor index is at most the column
index, and q otherwise.
-/

namespace OMA.S_arxiv_2610_31655

def numerator {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (q : K) (X E : ℕ → A) : ℕ → A
  | 0 => 0
  | j + 1 => X j * E j - q⁻¹ • numerator q X E j

theorem main : ∀ {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (m : ℕ) (q : K) (X E : ℕ → A), q ≠ 0 →
    (∀ i j, i < j → j < m → E i * E j = q⁻¹ • (E j * E i)) →
    (∀ i j, i < m → j < m → i ≠ j → E i * X j = X j * E i) →
    (∀ j, j < m →
      E j * X j = q⁻¹ • (X j * E j) + (1 - q⁻¹ * q⁻¹) • numerator q X E j) →
    ∀ i j, i < m → j < m →
      E i * numerator q X E (j + 1) =
        (if i ≤ j then q⁻¹ else q) • (numerator q X E (j + 1) * E i) := by
  sorry

end OMA.S_arxiv_2610_31655
