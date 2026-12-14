import Mathlib

/-!
# McMullen's g-conjecture for simplicial spheres

Source: https://mathoverflow.net/questions/240401
Credit: MathOverflow question; the positive result uses the g-theorem for simplicial spheres.
See https://arxiv.org/abs/1812.10454, cited in the question's edit.

The question asks whether all simplicial spheres under some vertex bounds
satisfy the g-conjecture. The theorem removes the vertex bound. For a
simplicial sphere of dimension `n`, write `d = n + 1` for the number of
vertices of a facet. The coefficients of the h-polynomial are indexed
starting at its constant coefficient. The g-vector consists of the first
`d / 2 + 1` successive differences, with the constant coefficient taken
as its first entry. An M-sequence is represented by the counts of
monomials of each degree in a finite set closed under divisibility.
-/

namespace OMA.S_mo_240401

abbrev Complex (m : ℕ) := Finset (Fin m) → Prop

def PureComplex {m : ℕ} (X : Complex m) (n : ℕ) : Prop :=
  X ∅ ∧ (∀ i, X {i}) ∧
    (∀ s t, s ⊆ t → X t → X s) ∧
    (∃ s, X s ∧ s.card = n + 1) ∧
    (∀ s, X s → ∃ t, X t ∧ t.card = n + 1 ∧ s ⊆ t)

noncomputable def realization {m : ℕ} (X : Complex m) : Set (Fin m → ℝ) := by
  classical
  exact {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧
    X (Finset.univ.filter fun v => x v ≠ 0)}

abbrev Sphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

noncomputable def hPolynomial {m : ℕ} (X : Complex m) (d : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = j).card : ℤ) *
      Polynomial.X ^ j * ((1 : Polynomial ℤ) - Polynomial.X) ^ (d - j)

noncomputable def gEntry (h : Polynomial ℤ) : ℕ → ℤ
  | 0 => h.coeff 0
  | i + 1 => h.coeff (i + 1) - h.coeff i

def degree {q : ℕ} (a : Fin q → ℕ) : ℕ := ∑ v, a v

theorem main :
    ∀ (n m : ℕ) (X : Complex m), PureComplex X n →
      Nonempty (↥(realization X) ≃ₜ Sphere n) →
    ∃ (q : ℕ) (M : Finset (Fin q → ℕ)),
      (∀ a ∈ M, ∀ b, (∀ v, b v ≤ a v) → b ∈ M) ∧
      (∀ a ∈ M, degree a ≤ (n + 1) / 2) ∧
      (∀ i ≤ (n + 1) / 2,
        (↑(M.filter fun a => degree a = i).card : ℤ) =
          gEntry (hPolynomial X (n + 1)) i) := by
  sorry

end OMA.S_mo_240401
