import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Matrix
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.Polynomial.Basic

namespace OMA.S_mo_434332

abbrev Ugl (n : ℕ) (k : Type*) [CommRing k] : Type _ :=
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra k (Matrix (Fin n) (Fin n) k)

noncomputable def glE (n : ℕ) (k : Type*) [CommRing k] (i j : Fin n) : Ugl n k :=
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.ι k (Matrix.single i j (1 : k))

noncomputable def cartanEmbed (n : ℕ) (k : Type*) [CommRing k]
    (p : MvPolynomial (Fin n) k) : Ugl n k :=
  ∑ d ∈ p.support,
    algebraMap k (Ugl n k) (p.coeff d) *
      ((List.finRange n).map fun i => (glE n k i i) ^ d i).prod

def hcKernel (n : ℕ) (k : Type*) [CommRing k] : Submodule k (Ugl n k) :=
  Submodule.span k
    ({z | ∃ (i j : Fin n) (u : Ugl n k), j < i ∧ z = glE n k i j * u} ∪
     {z | ∃ (i j : Fin n) (u : Ugl n k), i < j ∧ z = u * glE n k i j})

noncomputable def rhoShift (n : ℕ) (k : Type*) [CommRing k] :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun i : Fin n =>
    MvPolynomial.X i - MvPolynomial.C ((n - 1 - i.1 : ℕ) : k)

noncomputable def capelliDet (n : ℕ) (k : Type*) [CommRing k] :
    Polynomial (Ugl n k) :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) •
      ((List.finRange n).map fun j =>
        if σ j = j then
          Polynomial.X + Polynomial.C (((n - 1 - j.1 : ℕ) : Ugl n k) + glE n k j j)
        else
          Polynomial.C (glE n k (σ j) j)).prod

noncomputable def capelliCoeff (n : ℕ) (k : Type*) [CommRing k] (r : ℕ) : Ugl n k :=
  (capelliDet n k).coeff (n - r)

noncomputable def harishChandraInv (n : ℕ) (k : Type*) [CommRing k]
    (p : MvPolynomial (Fin n) k) (hp : (rhoShift n k p).IsSymmetric) : Ugl n k :=
  let q : MvPolynomial (Fin n) k :=
    (MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n)).symm ⟨rhoShift n k p, hp⟩
  ∑ d ∈ q.support,
    algebraMap k (Ugl n k) (q.coeff d) *
      ((List.finRange n).map fun r => (capelliCoeff n k (r.1 + 1)) ^ d r).prod

theorem main :
    (∀ (n : ℕ) (k : Type*) [CommRing k] (r : ℕ),
      capelliCoeff n k r ∈ Subalgebra.center k (Ugl n k)) ∧
    (∀ (n : ℕ) (k : Type*) [CommRing k] (p : MvPolynomial (Fin n) k)
      (hp : (rhoShift n k p).IsSymmetric),
      harishChandraInv n k p hp ∈ Subalgebra.center k (Ugl n k) ∧
      harishChandraInv n k p hp - cartanEmbed n k p ∈ hcKernel n k) ∧
    (∀ (n : ℕ) (k : Type*) [CommRing k] [IsDomain k] [CharZero k]
      (p₁ p₂ : MvPolynomial (Fin n) k),
      cartanEmbed n k p₁ - cartanEmbed n k p₂ ∈ hcKernel n k → p₁ = p₂) ∧
    (∀ (k : Type*) [CommRing k],
      let p2 : MvPolynomial (Fin 2) k :=
        (MvPolynomial.X 0 + MvPolynomial.C 1) * MvPolynomial.X 1
      ∃ (hp2 : (rhoShift 2 k p2).IsSymmetric),
        harishChandraInv 2 k p2 hp2 =
          (glE 2 k 0 0 + 1) * glE 2 k 1 1 - glE 2 k 1 0 * glE 2 k 0 1) := by
  sorry

end OMA.S_mo_434332
