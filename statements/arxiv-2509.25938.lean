import Mathlib

/-!
# Support detection in a quantum torus

Min Huang and Zhihao Wang, *Quantum cluster realization for projected stated SL_n-skein
algebras*, Lemma 2.3.
https://arxiv.org/abs/2509.25938

Use the Weyl-ordered monomial basis, writing Q₂ for twice the antisymmetric matrix Q and
u for the unit ω^(1/2). Membership in the group subalgebra means support in the subgroup.
Right multiplication by a nonzero element of the group subalgebra detects this membership.
-/

namespace OMA.S_arxiv_2509_25938

abbrev Exponent (n : ℕ) := Lex (Fin n → ℤ)

noncomputable def productCoeff {n : ℕ} {R : Type*} [CommRing R]
    (Q₂ : Matrix (Fin n) (Fin n) ℤ) (u : Rˣ) (X P : Exponent n →₀ R)
    (k : Exponent n) : R :=
  ∑ a ∈ X.support, X a * P (k - a) *
    (↑(u ^ (∑ i, ∑ j, ofLex a i * Q₂ i j * ofLex (k - a) j)) : R)

theorem main : ∀ {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (Q₂ : Matrix (Fin n) (Fin n) ℤ), Q₂.transpose = -Q₂ →
    ∀ (u : Rˣ) (C : AddSubgroup (Exponent n)) (X P : Exponent n →₀ R), P ≠ 0 →
      (∀ b ∈ P.support, b ∈ C) →
      (∀ k, productCoeff Q₂ u X P k ≠ 0 → k ∈ C) →
      ∀ a ∈ X.support, a ∈ C := by
  sorry

end OMA.S_arxiv_2509_25938
