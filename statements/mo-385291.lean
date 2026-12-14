import Mathlib

namespace OMA.S_mo_385291

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

def projectiveSpace (k : Type u) [Field k] (d : ℕ) : Over (Spec (.of k)) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  let constants : k →+* grading 0 :=
    (GradedRing.projZeroRingHom' grading).comp MvPolynomial.C
  Over.mk (Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants))

def IsProjective {k : Type u} [Field k] (C : Over (Spec (.of k))) : Prop :=
  ∃ (d : ℕ) (e : C ⟶ projectiveSpace k d), IsClosedImmersion e.left

abbrev cartesianPower {S : Scheme.{u}} (C : Over S) (m : ℕ) : Over S :=
  ∏ᶜ (fun _ : Fin m => C)

def permute {S : Scheme.{u}} (C : Over S) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    cartesianPower C m ⟶ cartesianPower C m :=
  Pi.lift (fun j => Pi.π (fun _ : Fin m => C) (σ j))

structure SymmetricPower {S : Scheme.{u}} (C : Over S) (m : ℕ) where
  scheme : Over S
  quotient : cartesianPower C m ⟶ scheme
  invariant : ∀ σ, permute C σ ≫ quotient = quotient
  universal : ∀ (T : Over S) (f : cartesianPower C m ⟶ T),
    (∀ σ, permute C σ ≫ f = f) → ∃! g : scheme ⟶ T, quotient ≫ g = f

def appendPoint {S : Scheme.{u}} {C : Over S} (p : Over.mk (𝟙 S) ⟶ C) (m : ℕ) :
    cartesianPower C m ⟶ cartesianPower C (m + 1) :=
  Pi.lift (Fin.lastCases
    (Over.homMk (cartesianPower C m).hom ≫ p)
    (Pi.π (fun _ : Fin m => C)))

def thickenings {X Y : Scheme.{u}} (j : X ⟶ Y) : ℕ ⥤ Scheme.{u} :=
  let powers : ℕ → (Y.IdealSheafData)ᵒᵈ := fun n => OrderDual.toDual (j.ker ^ (n + 1))
  let decreasing : Monotone powers := fun m n h => show j.ker ^ (n + 1) ≤ j.ker ^ (m + 1) from
    pow_le_pow_right_of_le_one' (by simp) (Nat.succ_le_succ h)
  decreasing.functor ⋙ (orderDualEquivalence Y.IdealSheafData).functor ⋙
    Scheme.IdealSheafData.subschemeFunctor Y ⋙ Over.forget Y

/--
MathOverflow question by user127776.
https://mathoverflow.net/questions/385291

For each positive i, add a fixed point of a smooth projective curve to
embed its (i − 1)-st symmetric product in its i-th symmetric product.
The infinitesimal neighborhoods of that embedding have a colimit in schemes.

The opening hypothesis of a smooth projective curve uses the integral curve
convention (Stacks Project, Tag 0A22), with smoothness of relative dimension
one and a closed embedding over the field into a finite-dimensional projective
space. The linked general question also describes the ambient scheme as a
projective variety. The product-of-curves paragraph identifies the transverse
completion with Spec(k[[t]]) over the arbitrary base field k. Adding the
point raises the degree by one, so the point is a section over Spec(k).
With this rational point, a smooth integral curve is geometrically integral
(Stacks Project, Tag 05AX). The inclusion from Sym^{i-1}(C) to Sym^i(C)
gives i ≥ 1, encoded by i = m + 1. Its description by adding a point and
then taking the symmetric group quotient gives the commutative square with
the two quotient maps. The n-th infinitesimal neighborhood uses the
(n + 1)-st power of the ideal of the given closed immersion, starting at
n = 0 with the embedded symmetric product. The phrase category of schemes
gives the category Scheme for the colimit.

Controls. For the projective line with fixed point zero, used the affine
charts A¹ at i = 1 and Sym²(A¹) = A² at i = 2. Over the dual numbers of
F₃, checked that (x + y, xy) was permutation invariant and that inserting
zero sent a to (a, 0). Compared points cut out by the ideal generator and
its square, with counts 1 and 3 at i = 1 and 9 and 27 at i = 2.

Not stated here: smoothness of the colimit, which is asked separately if
it exists, and the product and gluing questions, which concern a proposed
construction of the colimit.
-/
theorem main :
    ∀ (k : Type u) [Field k] (C : Over (Spec (.of k))),
      IsIntegral C.left → SmoothOfRelativeDimension 1 C.hom → IsProjective C →
      ∀ (p : Over.mk (𝟙 (Spec (.of k))) ⟶ C) (m : ℕ)
        (A : SymmetricPower C m) (B : SymmetricPower C (m + 1))
        (j : A.scheme ⟶ B.scheme),
        IsClosedImmersion j.left →
        A.quotient ≫ j = appendPoint p m ≫ B.quotient →
        HasColimit (thickenings j.left) := by
  sorry

end

end OMA.S_mo_385291
