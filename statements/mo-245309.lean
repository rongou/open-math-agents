import Mathlib

/-!
# Universal bundle of grassmannian of planes and projective bundle over grassmannian of lines

Source: https://mathoverflow.net/questions/245309
Asked by pi_1. Credit: @evnsnclr.

The first displayed isomorphism asks whether the relative O(1) of the universal
family of lines in planes is isomorphic to the pullback of the Plücker
polarization from the Grassmannian of lines. The statement asserts this isomorphism.

The opening sentence places lines and planes in projective n-space. Accordingly
the ambient vector space is k^(n+1), with n ≥ 2 so that planes exist. The post
leaves the base field unspecified, so k is arbitrary. The phrase universal family
of hyperplanes identifies Y with flags U₂ ⊂ U₃ of vector ranks 2 and 3, with q
forgetting U₃. A hyperplane gives a line in U₃ dual by taking its annihilator.
With this projectivization by lines, relative O(1) is the dual of that
annihilator, namely U₃/U₂. The phrase Plücker polarization specifies
(det U₂) dual on the flag variety after pulling back by q.

The statement uses algebraic descent along the cover of Y by adapted ambient
frames. The first two columns span U₂ and the first three span U₃.
An isomorphism in these frames is a unit coefficient, natural over affine
k-algebras. This naturality encodes a regular invertible function on the frame
scheme. Frames of the same flag differ by right multiplication by a matrix
preserving the standard flag. Under this change the generator of U₃/U₂ scales
by the third diagonal entry, and the generator of (det U₂) dual scales by the
inverse of the leading 2-by-2 determinant. The coefficient must therefore
scale by the product of the third diagonal entry and that determinant. This
compatibility gives descent to an isomorphism of algebraic line bundles on Y.

Control checks over ℚ in dimensions n = 2, 3, 4 compared the change of the quotient
basis and the exterior-square basis, obtaining factors 3 and 1 for an adapted
frame change. In dimensions n = 3 and 4, a product of six elementary shears on
the third and fourth coordinates gave a same-flag change with quotient factor
−1 and Plücker factor 1.

Not stated here: the projective-bundle description over the Grassmannian of
lines, its twist exponent, and the canonical class formulas. They motivate the
question about the first displayed isomorphism.
-/

namespace OMA.S_mo_245309

open Matrix

universe u

/-- The change of ambient frame preserves the first two and the first three
coordinate submodules. -/
def PreservesStandardFlag {n : ℕ} {R : Type u} [CommRing R]
    (B : GL (Fin (n + 1)) R) : Prop :=
  (∀ i j : Fin (n + 1), 2 ≤ i.val → j.val < 2 → B i j = 0) ∧
  (∀ i j : Fin (n + 1), 3 ≤ i.val → j.val < 3 → B i j = 0)

/-- The basis multiplier on the rank-one quotient of the standard flag. -/
def quotientBasisMultiplier {n : ℕ} (hn : 2 ≤ n) {R : Type u} [CommRing R]
    (B : GL (Fin (n + 1)) R) : R :=
  let third : Fin (n + 1) := ⟨2, by omega⟩
  B third third

/-- The basis multiplier on the determinant of the rank-two member of the flag. -/
def determinantBasisMultiplier {n : ℕ} (hn : 2 ≤ n) {R : Type u} [CommRing R]
    (B : GL (Fin (n + 1)) R) : R :=
  let firstTwo : Fin 2 → Fin (n + 1) := Fin.castLE (by omega)
  Matrix.det (fun i j => B (firstTwo i) (firstTwo j))

theorem main :
    ∀ (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n),
    ∃ coefficient : ∀ (R : Type u) [CommRing R] [Algebra k R],
        GL (Fin (n + 1)) R → Rˣ,
      (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
          (f : R →ₐ[k] S) (A : GL (Fin (n + 1)) R),
        coefficient S (GeneralLinearGroup.map f.toRingHom A) =
          Units.map f.toRingHom.toMonoidHom (coefficient R A)) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] (A B : GL (Fin (n + 1)) R),
        PreservesStandardFlag B →
          (coefficient R (A * B) : R) =
            quotientBasisMultiplier hn B * determinantBasisMultiplier hn B *
              (coefficient R A : R)) := by
  sorry

end OMA.S_mo_245309
