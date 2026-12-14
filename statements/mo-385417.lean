import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Does isomorphism on local rings imply global isomorphism?
Source: https://mathoverflow.net/questions/385417
Credit: @yhay81

The question asks whether a morphism of schemes `f : X → Y` inducing
isomorphisms on the local rings `O_{Y, f(x)} → O_{X, x}` (and hence on all
algebraic K-groups of local rings) for every point `x ∈ X` must induce a
global isomorphism on `X` and `Y` (e.g. on global sections or `K_n`).
As pointed out in the comments (`Y = X ⊔ Z` with canonical inclusion `X ↪ Y`),
this is false: for an affine morphism `Spec(S) → Spec(R)` corresponding to
`φ : R →+* S`, even if the induced local ring homomorphism
`Localization.localRingHom (p.comap φ) p φ rfl : R_{p.comap φ} →+* S_p`
is bijective for every prime ideal `p` of `S`, `R` and `S` need not be
isomorphic as rings (taking `R = ℚ × ℚ`, `S = ℚ`, `φ = RingHom.fst ℚ ℚ`).
We state the positive implication to be disproved.
-/
namespace OMA.S_mo_385417

theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S),
      (∀ (p : Ideal S) [p.IsPrime],
        Function.Bijective (Localization.localRingHom (p.comap φ) p φ rfl)) →
      Nonempty (R ≃+* S) := by
  sorry

end OMA.S_mo_385417
