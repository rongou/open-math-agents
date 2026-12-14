import Mathlib

namespace OMA.S_mo_263547

open scoped BigOperators

variable {L : Type*} [Field L] [Algebra ℂ L]

def branchInverses {N : ℕ} (x : L) (t : Fin N → ℂ) : Set L :=
  Set.range fun i => (x - algebraMap ℂ L (t i))⁻¹

def affineChart (x : L) : Subalgebra ℂ L :=
  Algebra.adjoin ℂ {x}

def unbranchedChart {N : ℕ} (x : L) (t : Fin N → ℂ) : Subalgebra ℂ L :=
  Algebra.adjoin ℂ (branchInverses x t)

def overlapChart {N : ℕ} (x : L) (t : Fin N → ℂ) : Subalgebra ℂ L :=
  Algebra.adjoin ℂ (insert x (branchInverses x t))

def InvariantRegularDerivation (σ : L ≃ₐ[ℂ] L) (R : Subalgebra ℂ L)
    (d : Derivation ℂ L L) : Prop :=
  (∀ z : L, d (σ z) = σ (d z)) ∧
    ∀ z : L, IsIntegral R z → IsIntegral R (d z)

noncomputable def branchVelocity {N : ℕ} (x : L) (t v : Fin N → ℂ) : L :=
  ∑ i, algebraMap ℂ L (v i) * ∏ j ∈ Finset.univ.erase i,
    (x - algebraMap ℂ L (t j)) / algebraMap ℂ L (t i - t j)

/--
Darius Math, https://mathoverflow.net/questions/263547

At every ordered tuple of distinct branch points, the equivariant Kodaira–Spencer
map for Moonen's family of cyclic covers of the complex projective line is
surjective. Every invariant tangent cohomology class comes from moving the
branch points to first order.

The question specifies the complex projective line, so the field `k` in its
point and deformation notation is taken to be `ℂ`. The question writes the
configuration space as the locus of ordered tuples with distinct entries. Its
reference to Moonen's Lemma 5.5(ii) fixes the family. Sections 2.1–2.3 of
https://arxiv.org/pdf/1006.3400 give the defining equation, the action, and the
conditions on the positive exponents. Here `x` is the transcendental coordinate
on the projective line, `x` and `y` generate the function field of the normalized
cover, and `σ` is the action of a primitive `m`th root of unity. The question
specifically cites Lemma 5.5(ii), so the branch count is `N ≥ 4` as in §5.4.
The tangent space at each tuple in this open configuration space is `Fin N → ℂ`.

The target in the question is the fibre group `H¹(C_t, Θ_{C_t/ℂ})^G`, as indicated
by its description in terms of deformations of `C_t`. The two affine opens in
the base are the affine line and the complement of the branch set in the
projective line. Their intersection is the affine line minus the branch set.
The integral closures of the three coordinate rings in `L` are the coordinate
rings upstairs. Derivations of these rings extend uniquely to `L`. The affine
Čech description of `H¹` therefore takes overlap derivations modulo the sum of
the derivations from the two charts. Taking invariants is exact over `ℂ` by
averaging, and commuting with `σ` is equivalent to invariance under `μ_m`.

For the tangent vector `v`, the branch point `t i` moves to `t i + ε v i`.
On the affine chart a trivialization substitutes `x + ε p(x)` for the moving
coordinate, where `p` interpolates the velocities at the branch points. The
substitution carries each moving branch factor to the original factor times a
unit congruent to one. Rescaling `y` by the first-order root of their weighted
product carries each basis element `y^j / ∏ᵢ (x - tᵢ)^⌊j aᵢ / m⌋` of the
normalized chart to the corresponding element times a unit. On the
unbranched chart the cover trivializes over the identity by étaleness. The
transition from the unbranched trivialization to the affine one thus has
derivation with value `p(x)` on `x`. This determines the derivation on `L`
because `L` is separable algebraic over `ℂ(x)`. `branchVelocity` gives this value
by Lagrange interpolation. The conclusion says that each invariant overlap
derivation differs from such a representative by a Čech coboundary.

Exact rational controls compared the interpolant at each branch point with the
given velocity and compared the directly expanded first-order Kummer equation
with the rescaling and transition formulas. The cases had `(m, N) = (3, 2),
(3, 3), (2, 4), (4, 5)`, including exponents `(1, 1, 2, 2, 2)` in degree four.

Not stated here: The validity of the proposed argument about the marked quotient.
The theorem states the surjectivity that the question asks that argument to show.
-/
theorem main :
    ∀ (m N : ℕ) (hm : 2 ≤ m) (hN : 4 ≤ N) (a : Fin N → ℕ)
    (ha : ∀ i, 0 < a i ∧ ¬ m ∣ a i) (hcoprime : Nat.Coprime m (Finset.univ.gcd a))
    (hsum : m ∣ ∑ i, a i) (t : Fin N → ℂ) (ht : Function.Injective t)
    (x y : L) (hx : Transcendental ℂ x)
    (hgen : IntermediateField.adjoin ℂ ({x, y} : Set L) = ⊤)
    (hy : y ^ m = ∏ i, (x - algebraMap ℂ L (t i)) ^ a i)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (σ : L ≃ₐ[ℂ] L)
    (hσx : σ x = x) (hσy : σ y = algebraMap ℂ L ζ * y)
    (d : Derivation ℂ L L) (hd : InvariantRegularDerivation σ (overlapChart x t) d),
    ∃ (v : Fin N → ℂ) (dFamily dAffine dUnbranched : Derivation ℂ L L),
      InvariantRegularDerivation σ (overlapChart x t) dFamily ∧
      dFamily x = branchVelocity x t v ∧
      InvariantRegularDerivation σ (affineChart x) dAffine ∧
      InvariantRegularDerivation σ (unbranchedChart x t) dUnbranched ∧
      d = dFamily + dAffine + dUnbranched := by
  sorry

end OMA.S_mo_263547
