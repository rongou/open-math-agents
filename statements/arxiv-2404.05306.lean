import Mathlib

/-!
# Factorization of an additional Gaussian conditional independence constraint

Mathias Drton, Leonard Henckel, Benjamin Hollering and Pratik Misra,
*Faithlessness in Gaussian graphical models*, Theorem 3.4.
https://arxiv.org/abs/2404.05306

The vertices are numbered in topological order. The inverse of I minus
the edge matrix is its finite geometric sum because the edge matrix is
strictly upper triangular. By Theorem 2.4 and Lemma 2.5, the failure of
d-separation is expressed by the existence of a positive definite
covariance with a nonzero almost-principal minor. The model where this
minor vanishes is the union of the positive definite images of the
zero sets of the irreducible factors of its pullback.
-/

namespace OMA.S_arxiv_2404_05306

open scoped BigOperators

abbrev Parameters {n : ℕ} (E : Fin n → Fin n → Prop) :=
  Sum {e : Fin n × Fin n // E e.1 e.2} (Fin n)

noncomputable def covariancePolynomial {n : ℕ} (E : Fin n → Fin n → Prop)
    [DecidableRel E] : Matrix (Fin n) (Fin n) (MvPolynomial (Parameters E) ℝ) :=
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Parameters E) ℝ) :=
    fun i j => if h : E i j then MvPolynomial.X (Sum.inl ⟨(i, j), h⟩) else 0
  let S := ∑ l ∈ Finset.range n, B ^ l
  S.transpose * Matrix.diagonal (fun i => MvPolynomial.X (Sum.inr i)) * S

noncomputable def covariance {n : ℕ} {E : Fin n → Fin n → Prop} [DecidableRel E]
    (t : Parameters E → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (MvPolynomial.eval t).mapMatrix (covariancePolynomial E)

theorem main : ∀ (n k m : ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E],
    (∀ ⦃a b⦄, E a b → a < b) →
    ∀ (i j : Fin n) (K : Fin k ↪ Fin n),
    i ≠ j → i ∉ Set.range K → j ∉ Set.range K →
    (∃ t : Parameters E → ℝ, (covariance t).PosDef ∧
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det ≠ 0) →
    ∀ (f : Fin m → MvPolynomial (Parameters E) ℝ),
    (∀ l, Irreducible (f l)) →
    ((covariancePolynomial E).submatrix (Fin.cons i K) (Fin.cons j K)).det = (∏ l, f l) →
    {A : Matrix (Fin n) (Fin n) ℝ | A.PosDef ∧
      (∃ t : Parameters E → ℝ, covariance t = A) ∧
      (A.submatrix (Fin.cons i K) (Fin.cons j K)).det = 0} =
      (⋃ l, covariance '' {t : Parameters E → ℝ | MvPolynomial.eval t (f l) = 0}) ∩
        {A | A.PosDef} := by
  sorry

end OMA.S_arxiv_2404_05306
