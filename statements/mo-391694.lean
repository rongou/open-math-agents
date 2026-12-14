import Mathlib

/-!
# Rigidity lemma up to cover

Source: https://mathoverflow.net/questions/391694
Credit: @bufoproover

Let X, Y, and Z be normal proper varieties over ℂ, let p : W → X × Y
be finite, flat, and surjective, and let f : W → Z be a morphism.
Fix a point x of X and suppose that f contracts the fiber of p over
{x} × Y to a point z of Z. If p is an isomorphism, the usual rigidity
lemma gives a factorization through X. The question asks whether the
analogous factorization exists after passing to a finite flat cover of W
and a cover of X.

Here a variety is an integral scheme of finite type over ℂ, and normality
means that all its local rings are integrally closed domains. The product
and all morphisms are over Spec ℂ. The points x and z are closed points,
equivalently ℂ-points. Writing q : W → X for p followed by the first
projection, contraction means that every point of the scheme-theoretic
fiber of q at x maps to z; no condition on nilpotents is imposed.

The replacement a : W' → W is required to be surjective as well as finite
and flat, so that it covers all of W. The source does not specify a class
of covers of X; here b : X' → X is taken to be finite and surjective,
without a flatness requirement. A solution is a pair of morphisms
u : W' → X' and v : X' → Z such that v ∘ u = f ∘ a and
b ∘ u = q ∘ a.
-/

namespace OMA.S_mo_391694

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable def complexBase : Scheme :=
  Spec (CommRingCat.of ℂ)

def NormalScheme (X : Scheme) : Prop :=
  ∀ x : X, IsDomain ↥(X.presheaf.stalk x) ∧
    IsIntegrallyClosed ↥(X.presheaf.stalk x)

theorem main :
    ∀ (X Y Z W : Scheme) (sX : X ⟶ complexBase) (sY : Y ⟶ complexBase)
      (sZ : Z ⟶ complexBase) (p : W ⟶ pullback sX sY) (f : W ⟶ Z)
      (x : X) (z : Z),
      let q : W ⟶ X := p ≫ pullback.fst sX sY;
      AlgebraicGeometry.IsIntegral X → AlgebraicGeometry.IsIntegral Y →
      AlgebraicGeometry.IsIntegral Z →
      NormalScheme X → NormalScheme Y → NormalScheme Z →
      IsProper sX → IsProper sY → IsProper sZ →
      IsFinite p → Flat p → AlgebraicGeometry.Surjective p →
      f ≫ sZ = q ≫ sX →
      IsClosed ({x} : Set X) → IsClosed ({z} : Set Z) →
      (∀ w : q.fiber x, f ((q.fiberι x) w) = z) →
      ∃ (W' X' : Scheme) (a : W' ⟶ W) (b : X' ⟶ X)
        (u : W' ⟶ X') (v : X' ⟶ Z),
        IsFinite a ∧ Flat a ∧ AlgebraicGeometry.Surjective a ∧
        IsFinite b ∧ AlgebraicGeometry.Surjective b ∧
        u ≫ b = a ≫ q ∧ u ≫ v = a ≫ f ∧ v ≫ sZ = b ≫ sX := by
  sorry

end OMA.S_mo_391694
