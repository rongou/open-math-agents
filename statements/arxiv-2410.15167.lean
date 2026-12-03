import Mathlib

/-!
# Product bases and trace-dual bases in a tower of Frobenius extensions

Elijah Bodish, Jonathan Brundan and Ben Elias, *Cyclotomic nil-Brauer and Singular Soergel
bimodules of type D*, Lemma 3.1, the basis and dual basis assertions.
https://arxiv.org/abs/2410.15167

Write R, S and A for the three invariant rings in the Frobenius tower and use the composite
trace identified in Lemma 3.1. Products of the successive bases give a basis for the tower.
The corresponding products of the successive trace-dual bases are dual under the composite.
-/

namespace OMA.S_arxiv_2410_15167

theorem main : ∀ {R S A ι κ : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (b : Module.Basis ι R S) (a : Module.Basis κ S A)
    (bDual : ι → S) (aDual : κ → A)
    (trSR : S →ₗ[R] R) (trAS : A →ₗ[S] S) [DecidableEq ι] [DecidableEq κ],
    (∀ i j, trSR (b i * bDual j) = if i = j then 1 else 0) →
    (∀ i j, trAS (a i * aDual j) = if i = j then 1 else 0) →
    ∃ c : Module.Basis (ι × κ) R A,
      (∀ i, c i = algebraMap S A (b i.1) * a i.2) ∧
      ∀ i j, trSR (trAS (c i * (algebraMap S A (bDual j.1) * aDual j.2))) =
        if i = j then 1 else 0 := by
  sorry

end OMA.S_arxiv_2410_15167
