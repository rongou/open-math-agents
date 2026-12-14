import Mathlib

/-!
# k-th Pontryagin class of Λ^{2k}_± on an oriented 4k-manifold

Source: https://mathoverflow.net/questions/297712
Credit: @pankajarm

What is stated: the case k = 2 that the asker says they attempted. For an oriented rank 8
real vector bundle (e.g. the tangent bundle of an oriented 8-manifold) with Pontryagin classes
p1, p2 and Euler class e, the bundles Λ^4_+ and Λ^4_- (rank 35 each) satisfy
p2(Λ^4_±) = 45 p1^2 - 8 p2 ∓ 48 e.
By the splitting principle this is the universal identity below in the formal Chern roots
a, b, c, d of the tangent bundle (the complexified tangent bundle has weights ±a, ±b, ±c, ±d,
so p1 = e1(a^2,..,d^2), p2 = e2(a^2,..,d^2), e = abcd). The nonzero weights of the
complexification of Λ^4_+ come in pairs ±w, with one representative w from each pair being
a±b±c±d with an even number of minus signs (4 pairs) and the twelve weights x_i ± x_j for i < j;
its remaining 3 weights are 0. For Λ^4_- the first four use an odd number of minus signs.
Hence p2 of the bundle is the second elementary symmetric function e2 of the sixteen squares w^2,
written below as the sum over i < j of wsq i * wsq j.
Reading choices: identity in an arbitrary commutative ring R (equivalently in the polynomial
ring over the integers in a, b, c, d, i.e. in rational cohomology of BSO(8) pulled back by the
splitting map). Which of the two half bundles is called + depends on the orientation and
Hodge star conventions; flipping it just swaps the sign of the e term, and both are stated.
For k = 1 the same recipe gives p1(Λ^2_±) = p1 ± 2e, matching the asker's 2χ ± p1.
Asks left out: general k, and the other Pontryagin classes and other form bundles.
How it is settled: proved by direct expansion (ring normalisation) in the proof file.
-/

namespace OMA.S_mo_297712

/-- Second elementary symmetric function of sixteen ring elements. -/
def e2 {R : Type} [CommRing R] (w : Fin 16 → R) : R :=
  ∑ i : Fin 16, ∑ j : Fin 16, if i < j then w i * w j else 0

theorem main : ∀ (R : Type) [CommRing R] (a b c d : R),
    e2 ![(a + b + c + d) ^ 2, (a + b - c - d) ^ 2, (a - b + c - d) ^ 2, (a - b - c + d) ^ 2,
      (a + b) ^ 2, (a - b) ^ 2, (a + c) ^ 2, (a - c) ^ 2, (a + d) ^ 2, (a - d) ^ 2,
      (b + c) ^ 2, (b - c) ^ 2, (b + d) ^ 2, (b - d) ^ 2, (c + d) ^ 2, (c - d) ^ 2]
      = 45 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2
        - 8 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2
          + c ^ 2 * d ^ 2) - 48 * (a * b * c * d) ∧
    e2 ![(a + b + c - d) ^ 2, (a + b - c + d) ^ 2, (a - b + c + d) ^ 2, (a - b - c - d) ^ 2,
      (a + b) ^ 2, (a - b) ^ 2, (a + c) ^ 2, (a - c) ^ 2, (a + d) ^ 2, (a - d) ^ 2,
      (b + c) ^ 2, (b - c) ^ 2, (b + d) ^ 2, (b - d) ^ 2, (c + d) ^ 2, (c - d) ^ 2]
      = 45 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2
        - 8 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2
          + c ^ 2 * d ^ 2) + 48 * (a * b * c * d) := by sorry

end OMA.S_mo_297712
