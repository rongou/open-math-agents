import Mathlib

/-!
# The shuffle derivation and its filtration shift

Shivang Jindal and Andrei Neguţ, *BPS Lie algebras, perverse filtrations
and shuffle algebras*, Proposition 2.6, v2.
https://arxiv.org/abs/2604.00124v2

The operation in (29) multiplies by the sum of the variables. It obeys the
Leibniz rule for (14), expressed by its finite permutation sum with the
normalized product of the shuffle kernels as a weight. In Definition 2.3,
the site pairing is the pairing of the unit vectors of the sites' colors.
Grouping the sites by a surjection encodes the nonempty parts of (16).
-/

open scoped BigOperators

namespace OMA.S_arxiv_2604_00124

def shuffle {L R K : Type*} [Field K]
    (P : Finset (Equiv.Perm (L ⊕ R))) (weight : (L ⊕ R → K) → K)
    (f : (L → K) → K) (g : (R → K) → K) (z : L ⊕ R → K) : K :=
  ∑ σ ∈ P, weight (z ∘ σ) *
    f (fun i ↦ z (σ (Sum.inl i))) * g (fun j ↦ z (σ (Sum.inr j)))

def multiplyBySum {ι K : Type*} [Fintype ι] [Field K]
    (f : (ι → K) → K) (z : ι → K) : K :=
  f z * ∑ i, z i

noncomputable def translate {ι R : Type*} [CommRing R] {k : ℕ} (p : ι → Fin k) :
    MvPolynomial ι R →+* MvPolynomial (Fin k) (MvPolynomial ι R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i ↦ MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X (p i))

def inFiltration {ι R : Type*} [Fintype ι] [CommRing R]
    (pairing : ι → ι → ℤ) (d : ℤ) (f : MvPolynomial ι R) : Prop :=
  ∀ (k : ℕ) (p : ι → Fin k), 0 < k → Function.Surjective p → translate p f ≠ 0 →
    2 * ((translate p f).totalDegree : ℤ) ≤
      d - k - 2 * ∑ i, ∑ j, if p i < p j then pairing i j else 0

theorem main :
    (∀ {L R K : Type*} [Fintype L] [Fintype R] [Field K]
      (P : Finset (Equiv.Perm (L ⊕ R))) (weight : (L ⊕ R → K) → K)
      (f : (L → K) → K) (g : (R → K) → K) (z : L ⊕ R → K),
      multiplyBySum (shuffle P weight f g) z =
        shuffle P weight (multiplyBySum f) g z + shuffle P weight f (multiplyBySum g) z) ∧
    (∀ {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] (pairing : ι → ι → ℤ) (d : ℤ)
      (f : MvPolynomial ι R), 1 ≤ d → inFiltration pairing d f →
        inFiltration pairing (d + 2) (f * ∑ i, MvPolynomial.X i)) := by
  sorry

end OMA.S_arxiv_2604_00124
