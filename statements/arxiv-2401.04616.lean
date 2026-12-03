import Mathlib

/-!
# A Laurent monomial identity for simply-laced root systems

Christof Geiss, David Hernandez, and Bernard Leclerc,
*Representations of shifted quantum affine algebras and cluster algebras I.
The simply-laced case*, Lemma 5.1.
https://arxiv.org/abs/2401.04616

The identity relates the root monomials to ratios of the tilde Psi monomials.
Monomials are represented additively by their integer exponents, with one
summand for Psi variables and one for the weight lattice. The definitions
use only the simply-laced Cartan entries, so the identity is stated for
any finite simple graph, including the paper's Dynkin diagrams. A
spectral parameter a times q to the r is written as a base and a shift.
-/

namespace OMA.S_arxiv_2401_04616

abbrev Monomial (I : Type*) := (I × ℂˣ →₀ ℤ) × (I →₀ ℤ)

noncomputable def psi {I : Type*} (q a : ℂˣ) (i : I) (r : ℤ) : Monomial I :=
  (Finsupp.single (i, a * q ^ r) 1, 0)

noncomputable def weight {I : Type*} (i : I) : Monomial I :=
  (0, Finsupp.single i 1)

noncomputable def simpleRoot {I : Type*} [Fintype I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (i : I) : Monomial I :=
  2 • weight i - ∑ j ∈ Finset.univ.filter (G.Adj i), weight j

noncomputable def y {I : Type*} (q a : ℂˣ) (i : I) (r : ℤ) : Monomial I :=
  weight i + (psi q a i (r - 1) - psi q a i (r + 1))

noncomputable def rootMonomial {I : Type*} [Fintype I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (q a : ℂˣ) (i : I) (r : ℤ) : Monomial I :=
  y q a i (r - 1) + y q a i (r + 1) -
    ∑ j ∈ Finset.univ.filter (G.Adj i), y q a j r

noncomputable def tildePsi {I : Type*} [Fintype I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (q a : ℂˣ) (i : I) (r : ℤ) : Monomial I :=
  -psi q a i r + ∑ j ∈ Finset.univ.filter (G.Adj i), psi q a j (r + 1)

theorem main :
    ∀ {I : Type} [Fintype I] (G : SimpleGraph I) [DecidableRel G.Adj]
      (q a : ℂˣ) (_ : ¬ IsOfFinOrder q) (i : I),
      y q a i 0 - rootMonomial G q a i (-1) =
        (weight i - simpleRoot G i) +
          (tildePsi G q a i (-3) - tildePsi G q a i (-1)) := by
  sorry

end OMA.S_arxiv_2401_04616
