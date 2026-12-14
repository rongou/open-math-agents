import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1
import Mathlib

/-!
# Analytic transfer for the central Euler products of an elliptic curve over a number field

Step `H2` of the reduction `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1`
(@perturbedmuffin). Let `E` be an elliptic curve over a number field `K`, `P_v` Mathlib's local
Euler polynomial at the finite place `v`, `q_v = N(v)`, and `L` a meromorphic function on `ℂ`
that agrees with `E.LSeries` on `Re s > 3/2`. If

  `(∑_{q_v ≤ X} log P_v(1/q_v)) / log log X → c`,

then `L (1 + 2^(-n)) ≠ 0` for infinitely many `n` and
`log ‖L (1 + 2^(-n))‖ / (n log 2) → -c`. No functional equation, no hypothesis on zeros and no
leading constant of the partial products is used.

## The argument

1. *Coefficients* (`BSDCoeff`). With `b n = ∑_{q_v = n} log P_v(1/q_v)`, the hypothesis is
   `(b 0 + … + b N) / log log N → c`. Since `P_v(z) = (1 - a z)(1 - b z)` with
   `‖a‖, ‖b‖ ≤ √q_v`, one has `P_v(1/q_v) > 0` and `|log P_v(1/q_v)| ≤ 7 / √q_v`, so the
   Dirichlet series of `b` converges absolutely on `Re w > 1/2`, where it equals
   `∑_v log P_v(1/q_v) q_v^(-w)`.
2. *Abstract transfer* (`FableBridge.transfer`). By Abel summation the Dirichlet series of `b`
   extends to a holomorphic function on `Re w > 0` of size `c log (1/t)` at `w = t → 0+`. If
   `L s = exp (-(Dirichlet series of b at s - 1) + Δ s)` on `Re s > 3/2`, with `Δ` holomorphic
   on `Re s > 1` and `Re Δ (1 + 2^(-n)) = o(n)`, the identity theorem carries the formula to
   `Re s > 1` and gives the conclusion.
3. *Euler product* (`FableBridge.LSeries_eq_exp_tsum_placeLog`). On `Re s > 3/2`,
   `E.LSeries s = exp (∑_v ℓ_v(s))`, where `exp (ℓ_v(s)) · P_v(q_v^(-s)) = 1`. Each local
   L-series is the inverse Euler factor by Dirichlet convolution, and the finite products
   converge to `E.LSeries s` because their weighted coefficient sums are bounded uniformly at an
   exponent between `3/2` and `Re s`.
4. *Error term* (`BSDLocal.Delta`). `Δ s = ∑_v (ℓ_v(s) - q_v^(1-s) ℓ_v(1))` converges normally
   on `Re s ≥ σ > 1`, each term being `O(q_v^(-σ))`, so `Δ` is holomorphic on `Re s > 1`, and
   `ℓ_v(1) = -log P_v(1/q_v)`. On the real ray `‖Δ (1 + t)‖ ≤ 8 ∑_v q_v^(-1-t) (1 - q_v^(-t))`.
5. *Prime sum* (`BSDTransferPrimes.prime_sq_error_le`). That sum is at most `[K : ℚ] log 4` for
   every `t > 0`, by comparison with `log ζ(1 + t) - log ζ(1 + 2t)`. So `Δ` is bounded at the
   dyadic points.

## Sources

* D. Goldfeld, Sur les produits partiels eulériens attachés aux courbes elliptiques,
  C. R. Acad. Sci. Paris Sér. I Math. 294 (1982), 471-474.
* K. Conrad, Partial Euler products on the critical line, Canad. J. Math. 57 (2005), 267-297,
  sections 3 to 5 (the source named by the reduction).
* B. J. Birch and H. P. F. Swinnerton-Dyer, Notes on elliptic curves. II,
  J. Reine Angew. Math. 218 (1965), 79-108, for the products themselves.

## Provenance

The first part of this file, up to the marker `end BSD/HasseEuler.lean`, reproduces the merged
proof `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean` of this repository by
@carterleffen: Hasse's bound for every finite field (ATLAS: Adam Kiezun, Muse Spark 1.3, @toskua,
Avocado, Codex), the residue fields of the completions (EllipticCurves: Michael Stoll and
contributors), and the local library `BSDResearch` of @carterleffen (ideal norms, reciprocal
roots of the local polynomials). Its own header, with the exact commits and the list of changes
made to those sources, follows as a comment, and the license text it reproduces is kept at the
end of this file. Two things are left out of it: its last block `BSD/AbsoluteConvergence.lean`
and its three-line `OMA.solution`. The weighted-sum lemmas of that block are private there; they
reappear below in `FableBridge` (block `EulerBound.lean`), restated so that the bound can be
used at an intermediate exponent. No kept proof is edited.

Everything after that marker is written for this step. Each module is a block between
`begin` / `end` marker comments, wrapped in a `section`. The import lines, one `open private`
line and one axiom-report line are dropped, and the module docstrings of the modules become plain
comments, so that this is the only module docstring of the file. Nothing else is changed.
-/

/- ===== begin header of proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean (@carterleffen) =====
Reproduced as a comment. Of the steps and blocks it describes, step 5 (the block
`BSD/AbsoluteConvergence.lean`) and `OMA.solution` are not part of the present file.

# The L-series of an elliptic curve over `ℚ` converges absolutely on `Re s > 3/2`

Step `H1` of the reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1`: for every elliptic
curve `E` over `ℚ` and every `s` with `3/2 < Re s`, the Dirichlet series with coefficients
`WeierstrassCurve.LFunction E` is absolutely summable at `s`. The proof works for every
Weierstrass curve over every number field and is specialised in the last line.

Credit: @carterleffen

## The argument

1. *Hasse bound* (`MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound`).
   For an elliptic curve over a finite field with `q` elements, `(q + 1 - N)² ≤ 4q`. This is
   Manin's elementary proof (degrees of the `x`-coordinates of `P₀ + nQ` on a quadratic twist over
   the rational function field), in odd characteristic and in characteristic two separately.
2. *Local coefficients* (`BSDResearch.local_coefficient_hasse`). At a place of good reduction
   the local polynomial `1 - a T + q T²` has reciprocal roots of absolute value `√q` by step 1;
   at a place of bad reduction the reciprocal roots are `0` or `±1`. So coefficient `m` of the
   inverse power series is at most `(m + 1) q^(m/2) ≤ (2 √q)^m` in absolute value.
3. *Residue fields* (`BSDResearch.local_card_eq_norm`). The residue field of the ring of integers
   of the completion at `v` is the residue field of `v`, so the `q` of Mathlib's local Euler
   factor is the absolute norm of `v`.
4. *Sum over the primes* (`BSDResearch.prime_norm_summable`). `∑ N(v)^(-t)` converges for
   `t > 1`, since the Dedekind zeta function has a simple pole with nonzero residue at `1`.
5. *Euler product* (`BSDResearch.eulerProduct_summable_of_hasse`). With weights
   `|f n| / n^t`, `t = Re s`, every finite sum of a Dirichlet convolution is at most the product
   of the bounds of the factors; the local factor at `v` is bounded by `1 + C N(v)^(1/2 - t)`,
   and finite products of these by `exp (C ∑ N(v)^(1/2 - t))`, finite by step 4 because
   `t - 1/2 > 1`. Each coefficient of Mathlib's `eulerProduct` is the coefficient of a finite
   product, so the same bound holds for the L-function, which is absolute summability.

## Provenance

This file is assembled by a script from three sources.

**(a) ATLAS**, https://github.com/facebookresearch/atlas-lean, commit
805f71dcbadd5ebf8f380f156391fc82ded8979a, directory
`MathlibExt/AlgebraicGeometry/EllipticCurve`, the seven modules

  ManinSequence.lean, ManinProjectiveDegree.lean, PointCount.lean, VariableChangePoint.lean,
  ManinTwist.lean, ManinTwistCharTwo.lean, HasseBound.lean

Authors, as stated in the modules: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex. They
supply step 1 and nothing else. Mathlib has no Hasse bound. The license file of that repository
opens with the sentence

  Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop
  ML models

and continues with the Apache License, Version 2.0.

**(b) EllipticCurves**, by Michael Stoll and the other contributors to that repository,
https://github.com/MichaelStollBayreuth/EllipticCurves, commit
c4c72f486112ab61eca3b1a69135ec06789897f8, licensed under the Apache License, Version 2.0. Six
declarations are taken:

  EllipticCurves/MordellWeil.lean: `den_duplication_eq`, `den_duplication_eq_zero_iff`,
    `addX_self_of_Y_ne` (the duplication formula for the `x`-coordinate, used once in
    `ManinTwist`)
  EllipticCurves/Mathlib/Basic.lean: `comap_maximalIdeal_adicCompletionIntegers`
  EllipticCurves/Mathlib/AdicCompletionExtension.lean: `exists_valued_sub_lt_one`,
    `residueFieldEquivAdicCompletionIntegers` (step 3)

**(c) A local library on the Birch and Swinnerton-Dyer conjecture** by @carterleffen (not
published; namespace `BSDResearch`), modules `BSD/IdealNorms.lean` (steps 3 and 4),
`BSD/HasseEuler.lean` (step 2) and `BSD/AbsoluteConvergence.lean` (step 5).

Written for this file: the statement and three-line proof of `OMA.solution`.

## Changes made to the sources

All changes are made by the assembling script. No kept declaration changes its statement.

* Each source module becomes one block between `begin` / `end` marker comments, in dependency
  order, wrapped in a `section`, so that `open`, `variable` and `universe` lines stay inside
  their block.
* The module-system lines are dropped: `module`, the imports, `@[expose] public section`, and
  the modifier `public` of `hasse_bound`. Private declarations stay private.
* The seven ATLAS modules are otherwise whole, as they stand in the local library. Its copies of
  `ManinTwist` and `ManinTwistCharTwo` differ from the cited commit in one name: four
  occurrences of `FiniteField.expand_card`, the name of that lemma in the pinned Mathlib. The
  one-line comment recording this in the local copies is dropped.
* From the three EllipticCurves modules only the six declarations above are kept, each with its
  docstring, under the `namespace`, `open` and `variable` lines they need.
* From the local library: `local_polynomial_coefficient_hasse` (end of `HasseEuler`) and
  `elliptic_abscissa_le`, `elliptic_LSeries_tendsto_one` (end of `AbsoluteConvergence`) are
  not used and are left out; with the last two goes the dependency on `BSD/EulerSeries.lean`.
* The module docstrings of the source modules become plain comments, so that this is the
  only module docstring of the file.
* No proof is edited.

The portions of this file taken from ATLAS and from EllipticCurves are licensed under the Apache
License, Version 2.0 (the "License"); you may not use them except in compliance with the License.
You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0. Unless
required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.
===== end header ===== -/

/- ===== begin EllipticCurves/MordellWeil.lean (EllipticCurves @ c4c72f486112), three lemmas ===== -/
section

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

variable {F : Type*} [Field F] {W : Affine F} [DecidableEq F]

lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end WeierstrassCurve.Affine

end
/- ===== end EllipticCurves/MordellWeil.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/ManinSequence.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-
# Integer sequences in Manin's proof

This file contains the elementary arithmetic at the end of Manin's proof of the Hasse bound.
-/

namespace Int

/-- A two-sided integer sequence with constant second difference two is the expected monic
quadratic once its values at `0` and `-1` are known. -/
theorem eq_quadratic_of_recurrence (d : ℤ → ℤ) (q N : ℤ)
    (hrec : ∀ n, d (n - 1) + d (n + 1) = 2 * d n + 2)
    (hzero : d 0 = q) (hnegOne : d (-1) = N) (n : ℤ) :
    d n = n ^ 2 + (q + 1 - N) * n + q := by
  let p : ℤ → ℤ := fun m ↦ m ^ 2 + (q + 1 - N) * m + q
  have hp (m : ℤ) : p (m - 1) + p (m + 1) = 2 * p m + 2 := by
    simp only [p]
    ring
  have hpzero : p 0 = q := by
    simp [p]
  have hpnegOne : p (-1) = N := by
    simp [p]
    ring
  have hpair : ∀ m : ℤ, d m = p m ∧ d (m - 1) = p (m - 1) := by
    intro m
    refine Int.inductionOn' m 0 ?_ ?_ ?_
    · exact ⟨hzero.trans hpzero.symm, by simpa using hnegOne.trans hpnegOne.symm⟩
    · intro k _ hk
      refine ⟨?_, ?_⟩
      · linarith [hrec k, hp k]
      · simpa only [add_sub_cancel_right] using hk.1
    · intro k _ hk
      refine ⟨hk.2, ?_⟩
      have hd := hrec (k - 1)
      have hpd := hp (k - 1)
      rw [show k - 1 + 1 = k by ring] at hd hpd
      linarith
  exact (hpair n).1

/-- An integral monic quadratic that is nonnegative at every integer and does not vanish at two
consecutive integers has nonpositive discriminant. -/
theorem sq_le_four_mul_of_quadratic_nonnegative {a q : ℤ}
    (hnonneg : ∀ n : ℤ, 0 ≤ n ^ 2 + a * n + q)
    (hnotTwoZeros : ∀ n : ℤ,
      n ^ 2 + a * n + q = 0 → (n + 1) ^ 2 + a * (n + 1) + q = 0 → False) :
    a ^ 2 ≤ 4 * q := by
  by_contra hle
  have hbad : 4 * q < a ^ 2 := lt_of_not_ge hle
  rcases Int.even_or_odd a with ha | ha
  · obtain ⟨k, hk⟩ := ha
    have h := hnonneg (-k)
    rw [hk] at hbad h
    nlinarith
  · obtain ⟨k, hk⟩ := ha
    have hleft := hnonneg (-k - 1)
    have hright := hnonneg (-k)
    have hzleft : (-k - 1) ^ 2 + a * (-k - 1) + q = 0 := by
      rw [hk] at hbad hleft hright ⊢
      nlinarith
    have hzright : (-k) ^ 2 + a * (-k) + q = 0 := by
      rw [hk] at hbad hleft hright ⊢
      nlinarith
    apply hnotTwoZeros (-k - 1) hzleft
    convert hzright using 1
    ring

end Int

namespace MathlibExt.AlgebraicGeometry.EllipticCurve

/-- The four properties of the polynomial-degree sequence used in Manin's proof. -/
structure ManinDegreeData (q N : ℕ) where
  /-- The numerator degree attached to the point indexed by an integer. -/
  d : ℤ → ℕ
  /-- Frobenius has degree `q`. -/
  zero : d 0 = q
  /-- Frobenius minus the identity has degree equal to the rational point count. -/
  negOne : d (-1) = N
  /-- The degree sequence has constant second difference two. -/
  recurrence : ∀ n, d (n - 1) + d (n + 1) = 2 * d n + 2
  /-- Consecutive points in the sequence cannot both have degree zero. -/
  noAdjacentZeros : ∀ n, d n = 0 → d (n + 1) = 0 → False

namespace ManinDegreeData

/-- Build Manin degree data from its nonnegative quadratic formula, provided consecutive integer
values do not both vanish. -/
def ofQuadratic (q N : ℕ) (a : ℤ) (ha : a = (q : ℤ) + 1 - (N : ℤ))
    (hnonneg : ∀ n, 0 ≤ n ^ 2 + a * n + q)
    (hnoAdjacent : ∀ n, n ^ 2 + a * n + q = 0 →
      (n + 1) ^ 2 + a * (n + 1) + q = 0 → False) : ManinDegreeData q N where
  d n := (n ^ 2 + a * n + q).toNat
  zero := by simp
  negOne := by
    have h := hnonneg (-1)
    apply Int.ofNat_injective
    change (((-1 : ℤ) ^ 2 + a * (-1) + q).toNat : ℤ) = (N : ℤ)
    rw [Int.toNat_of_nonneg h]
    simp [ha]
    ring
  recurrence n := by
    have hm := hnonneg (n - 1)
    have hn := hnonneg n
    have hp := hnonneg (n + 1)
    apply Int.ofNat_injective
    change ((((n - 1) ^ 2 + a * (n - 1) + q).toNat : ℕ) : ℤ) +
        (((n + 1) ^ 2 + a * (n + 1) + q).toNat : ℕ) =
      2 * (((n ^ 2 + a * n + q).toNat : ℕ) : ℤ) + 2
    rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hp]
    ring
  noAdjacentZeros n hn hn1 := by
    apply hnoAdjacent n
    · exact le_antisymm (Int.toNat_eq_zero.mp hn) (hnonneg n)
    · exact le_antisymm (Int.toNat_eq_zero.mp hn1) (hnonneg (n + 1))

/-- Manin degree data implies the integral squared form of the Hasse bound. -/
theorem hasse_bound {q N : ℕ} (data : ManinDegreeData q N) :
    (((q : ℤ) + 1 - (N : ℤ)) ^ 2 ≤ 4 * (q : ℤ)) := by
  let dInt : ℤ → ℤ := fun n ↦ data.d n
  have hrec : ∀ n, dInt (n - 1) + dInt (n + 1) = 2 * dInt n + 2 := by
    intro n
    dsimp only [dInt]
    exact_mod_cast data.recurrence n
  have hzero : dInt 0 = q := by
    dsimp only [dInt]
    exact_mod_cast data.zero
  have hnegOne : dInt (-1) = N := by
    dsimp only [dInt]
    exact_mod_cast data.negOne
  have hquadratic (n : ℤ) :
      dInt n = n ^ 2 + ((q : ℤ) + 1 - (N : ℤ)) * n + q :=
    Int.eq_quadratic_of_recurrence dInt q N hrec hzero hnegOne n
  apply Int.sq_le_four_mul_of_quadratic_nonnegative
  · intro n
    rw [← hquadratic]
    exact Int.natCast_nonneg _
  · intro n hn hn1
    apply data.noAdjacentZeros n
    · apply Int.ofNat_injective
      simpa [dInt, hquadratic n] using hn
    · apply Int.ofNat_injective
      simpa [dInt, hquadratic (n + 1)] using hn1

end ManinDegreeData

end MathlibExt.AlgebraicGeometry.EllipticCurve

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/ManinSequence.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/ManinProjectiveDegree.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-
# Projective numerator degrees for Manin's proof

This file isolates the characteristic-free commutative algebra used to recover the numerator
degrees of two rational functions from primitive projective product and sum coordinates.
-/

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

noncomputable section

open Polynomial

universe u

variable {K : Type u} [Field K]

private local instance : DecidableEq K := Classical.decEq K
private local instance : DecidableEq K[X] := Classical.decEq K[X]

/-- Three homogeneous coordinates are primitive when they generate the unit ideal. -/
def PrimitiveTriple (a b c : K[X]) : Prop :=
  ∃ u v w : K[X], u * a + v * b + w * c = 1

private lemma common_dvd_isUnit_of_isCoprime {p a b : K[X]}
    (hab : IsCoprime a b) (hpa : p ∣ a) (hpb : p ∣ b) : IsUnit p := by
  rcases hpa with ⟨a', ha⟩
  rcases hpb with ⟨b', hb⟩
  rcases hab with ⟨u, v, huv⟩
  refine isUnit_iff_exists_inv.mpr ⟨u * a' + v * b', ?_⟩
  calc
    p * (u * a' + v * b') = u * (p * a') + v * (p * b') := by ring
    _ = 1 := by rw [← ha, ← hb, huv]

private lemma gcd_three_isUnit_of_no_common_irreducible {a b c : K[X]}
    (hc : c ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ a → p ∣ b → p ∣ c → False) :
    IsUnit (EuclideanDomain.gcd a (EuclideanDomain.gcd b c)) := by
  by_contra hunit
  have hg0 : EuclideanDomain.gcd a (EuclideanDomain.gcd b c) ≠ 0 := by
    simp only [ne_eq, EuclideanDomain.gcd_eq_zero_iff]
    tauto
  obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hunit hg0
  apply h p hp
  · exact hpg.trans (EuclideanDomain.gcd_dvd_left _ _)
  · exact hpg.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
      (EuclideanDomain.gcd_dvd_left _ _))
  · exact hpg.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
      (EuclideanDomain.gcd_dvd_right _ _))

/-- Three polynomials are primitive if no irreducible polynomial divides all three. -/
theorem primitiveTriple_of_no_common_irreducible {a b c : K[X]}
    (hc : c ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ a → p ∣ b → p ∣ c → False) :
    PrimitiveTriple a b c := by
  have hgcd := gcd_three_isUnit_of_no_common_irreducible hc h
  rcases isUnit_iff_exists_inv.mp hgcd with ⟨z, hz⟩
  refine ⟨EuclideanDomain.gcdA a (EuclideanDomain.gcd b c) * z,
    EuclideanDomain.gcdA b c *
      EuclideanDomain.gcdB a (EuclideanDomain.gcd b c) * z,
    EuclideanDomain.gcdB b c *
      EuclideanDomain.gcdB a (EuclideanDomain.gcd b c) * z, ?_⟩
  rw [← hz]
  rw [EuclideanDomain.gcd_eq_gcd_ab a (EuclideanDomain.gcd b c),
    EuclideanDomain.gcd_eq_gcd_ab b c]
  ring

private lemma primitiveTriple_linearCombination {a b c : K[X]}
    (h : PrimitiveTriple a b c) :
    ∃ u v w : K[X], u * a + v * b + w * c = 1 := by
  exact h

private lemma dvd_of_primitiveTriple {a b c p x : K[X]}
    (h : PrimitiveTriple a b c)
    (ha : p ∣ x * a) (hb : p ∣ x * b) (hc : p ∣ x * c) : p ∣ x := by
  obtain ⟨u, v, w, huv⟩ := primitiveTriple_linearCombination h
  have hdvd : p ∣ u * (x * a) + v * (x * b) + w * (x * c) :=
    ((ha.mul_left u).add (hb.mul_left v)).add (hc.mul_left w)
  have heq : u * (x * a) + v * (x * b) + w * (x * c) = x := by
    calc
      u * (x * a) + v * (x * b) + w * (x * c) =
          x * (u * a + v * b + w * c) := by ring
      _ = x := by rw [huv, mul_one]
  rwa [heq] at hdvd

private lemma primitive_numeratorTriple {a b c d : K[X]}
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    PrimitiveTriple (a * c) (a * d + b * c) (b * d) := by
  apply primitiveTriple_of_no_common_irreducible (mul_ne_zero hb hd)
  intro p hp hpac hpsum hpbd
  have hprime := hp.prime
  rcases hprime.dvd_mul.mp hpac with hpa | hpc
  · rcases hprime.dvd_mul.mp hpbd with hpb | hpd
    · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hab hpa hpb)
    · have hpad : p ∣ a * d := hpa.mul_right d
      have hpbc : p ∣ b * c := by
        have hdvd := hpsum.sub hpad
        have heq : (a * d + b * c) - a * d = b * c := by ring
        rwa [heq] at hdvd
      rcases hprime.dvd_mul.mp hpbc with hpb | hpc
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hab hpa hpb)
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hcd hpc hpd)
  · rcases hprime.dvd_mul.mp hpbd with hpb | hpd
    · have hpbc : p ∣ b * c := hpb.mul_right c
      have hpad : p ∣ a * d := by
        have hdvd := hpsum.sub hpbc
        have heq : (a * d + b * c) - b * c = a * d := by ring
        rwa [heq] at hdvd
      rcases hprime.dvd_mul.mp hpad with hpa | hpd
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hab hpa hpb)
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hcd hpc hpd)
    · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hcd hpc hpd)

private lemma ratFunc_num_denom_mul (x y : RatFunc K) :
    algebraMap K[X] (RatFunc K) (x.num * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) = x * y := by
  rw [map_mul, map_mul, ← div_mul_div_comm]
  rw [RatFunc.num_div_denom, RatFunc.num_div_denom]

private lemma ratFunc_num_denom_add (x y : RatFunc K) :
    algebraMap K[X] (RatFunc K)
          (x.num * y.denom + x.denom * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) = x + y := by
  rw [map_add, map_mul, map_mul, map_mul]
  calc
    _ = algebraMap K[X] (RatFunc K) x.num /
          algebraMap K[X] (RatFunc K) x.denom +
        algebraMap K[X] (RatFunc K) y.num /
          algebraMap K[X] (RatFunc K) y.denom := by
      field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x),
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)]
    _ = x + y := by
      rw [RatFunc.num_div_denom, RatFunc.num_div_denom]

/-- A primitive projective presentation of the product and sum of two nonzero rational
functions has first-coordinate degree equal to the sum of their numerator degrees. -/
theorem projective_first_natDegree {u v h : K[X]}
    (hprimitive : PrimitiveTriple u v h)
    (hh : h ≠ 0) {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hprod : algebraMap K[X] (RatFunc K) u /
      algebraMap K[X] (RatFunc K) h = x * y)
    (hsum : algebraMap K[X] (RatFunc K) v /
      algebraMap K[X] (RatFunc K) h = x + y) :
    u.natDegree = x.num.natDegree + y.num.natDegree := by
  let a := x.num
  let b := x.denom
  let c := y.num
  let d := y.denom
  have ha : a ≠ 0 := RatFunc.num_ne_zero hx
  have hb : b ≠ 0 := RatFunc.denom_ne_zero x
  have hc : c ≠ 0 := RatFunc.num_ne_zero hy
  have hd : d ≠ 0 := RatFunc.denom_ne_zero y
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hfractionProd :
      algebraMap K[X] (RatFunc K) (a * c) /
          algebraMap K[X] (RatFunc K) (b * d) =
        algebraMap K[X] (RatFunc K) u /
          algebraMap K[X] (RatFunc K) h := by
    rw [ratFunc_num_denom_mul]
    exact hprod.symm
  have hfractionSum :
      algebraMap K[X] (RatFunc K) (a * d + b * c) /
          algebraMap K[X] (RatFunc K) (b * d) =
        algebraMap K[X] (RatFunc K) v /
          algebraMap K[X] (RatFunc K) h := by
    rw [ratFunc_num_denom_add]
    exact hsum.symm
  have hcross0 : (a * c) * h = u * (b * d) := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul] using
      (div_eq_div_iff (RatFunc.algebraMap_ne_zero hbd)
        (RatFunc.algebraMap_ne_zero hh)).mp hfractionProd
  have hcross1 : (a * d + b * c) * h = v * (b * d) := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul] using
      (div_eq_div_iff (RatFunc.algebraMap_ne_zero hbd)
        (RatFunc.algebraMap_ne_zero hh)).mp hfractionSum
  have hnumPrimitive :
      PrimitiveTriple (a * c) (a * d + b * c) (b * d) :=
    primitive_numeratorTriple (RatFunc.isCoprime_num_denom x)
      (RatFunc.isCoprime_num_denom y) hb hd
  have hh_dvd_bd : h ∣ b * d := by
    apply dvd_of_primitiveTriple hprimitive
    · refine ⟨a * c, ?_⟩
      calc
        (b * d) * u = u * (b * d) := by ring
        _ = (a * c) * h := hcross0.symm
        _ = h * (a * c) := by ring
    · refine ⟨a * d + b * c, ?_⟩
      calc
        (b * d) * v = v * (b * d) := by ring
        _ = (a * d + b * c) * h := hcross1.symm
        _ = h * (a * d + b * c) := by ring
    · exact ⟨b * d, by ring⟩
  have hbd_dvd_h : b * d ∣ h := by
    apply dvd_of_primitiveTriple hnumPrimitive
    · refine ⟨u, ?_⟩
      calc
        h * (a * c) = (a * c) * h := by ring
        _ = u * (b * d) := hcross0
        _ = (b * d) * u := by ring
    · refine ⟨v, ?_⟩
      calc
        h * (a * d + b * c) = (a * d + b * c) * h := by ring
        _ = v * (b * d) := hcross1
        _ = (b * d) * v := by ring
    · exact ⟨h, by ring⟩
  have hdegreeH : h.natDegree = (b * d).natDegree := by
    have hdegree := Polynomial.degree_eq_degree_of_associated
      (associated_of_dvd_dvd hh_dvd_bd hbd_dvd_h)
    rw [degree_eq_natDegree hh, degree_eq_natDegree hbd] at hdegree
    exact WithBot.coe_eq_coe.mp hdegree
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at hcross0
    exact mul_ne_zero (mul_ne_zero ha hc) hh hcross0
  have hdegreeCross := congrArg Polynomial.natDegree hcross0
  rw [Polynomial.natDegree_mul (mul_ne_zero ha hc) hh,
    Polynomial.natDegree_mul hu hbd,
    Polynomial.natDegree_mul ha hc,
    Polynomial.natDegree_mul hb hd] at hdegreeCross
  rw [Polynomial.natDegree_mul hb hd] at hdegreeH
  dsimp only [a, b, c, d] at hdegreeCross hdegreeH ⊢
  omega

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/ManinProjectiveDegree.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/PointCount.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
# Point counts of elliptic curves over finite fields

This file defines the Frobenius trace of an elliptic curve over a finite field through its rational
point count. It also supplies a finiteness instance for the canonical affine point type.
-/

open Polynomial

namespace WeierstrassCurve.Affine

universe u

variable {R : Type u} [CommRing R] (W : Affine R)

namespace Point

/-- The nonsingular points of a Weierstrass curve over a finite commutative ring form a finite
type. The point at infinity is included. -/
instance instFinitePoint [Finite R] : Finite W.Point := by
  let _ : Finite (WithZero {xy : R × R // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : R × R // W.Nonsingular xy.1 xy.2}))
  exact Finite.of_injective W.nonsingularPointEquiv W.nonsingularPointEquiv.injective

end Point

variable {F : Type u} [Field F]

/-- The Frobenius trace of an elliptic curve over a finite field, defined by
`a_q(E) = q + 1 - #E(𝔽_q)`. The point at infinity belongs to `W.Point`. -/
noncomputable def frobeniusTrace (W : Affine F) [Finite F] : ℤ :=
  (Nat.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)

variable (W : Affine F)

theorem frobeniusTrace_eq [Finite F] :
    W.frobeniusTrace = (Nat.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) :=
  rfl

/-- The rational-point count is one plus the number of affine solutions to the Weierstrass
equation; the extra point is the point at infinity. -/
theorem natCard_point_eq_natCard_affineSolutions_add_one [Finite F] [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  calc
    Nat.card W.Point =
        Nat.card (WithZero {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_congr W.pointEquiv
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
      change Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) = _
      exact Finite.card_option

private noncomputable def equationPolynomial (x : F) : F[X] :=
  X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

private lemma equationPolynomial_ne_zero (x : F) : equationPolynomial W x ≠ 0 := by
  apply Polynomial.Monic.ne_zero
  unfold equationPolynomial
  monicity <;> norm_num

private lemma equationPolynomial_natDegree (x : F) :
    (equationPolynomial W x).natDegree = 2 := by
  unfold equationPolynomial
  compute_degree <;> norm_num

private lemma equation_iff_eval_equationPolynomial (x y : F) :
    W.Equation x y ↔ (equationPolynomial W x).eval y = 0 := by
  rw [equation_iff]
  simp only [equationPolynomial, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  constructor <;> intro h <;> linear_combination h

private lemma equationFiber_natCard_le_two [Finite F] (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  rw [show Nat.card {y : F // W.Equation x y} =
      Set.ncard {y : F | W.Equation x y} from rfl]
  rw [show {y : F | W.Equation x y} = (equationPolynomial W x).rootSet F by
    ext y
    rw [Polynomial.mem_rootSet, and_iff_right (equationPolynomial_ne_zero W x)]
    simpa [aeval_def] using equation_iff_eval_equationPolynomial W x y]
  calc
    ((equationPolynomial W x).rootSet F).ncard ≤
        (equationPolynomial W x).natDegree :=
      Polynomial.ncard_rootSet_le _ _
    _ = 2 := equationPolynomial_natDegree W x

private def affineSolutionsEquivSigma :
    {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} where
  toFun xy := ⟨xy.1.1, xy.1.2, xy.2⟩
  invFun xy := ⟨(xy.1, xy.2.1), xy.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A Weierstrass equation over a finite field has at most two affine points over each
`x`-coordinate, plus the point at infinity. -/
theorem natCard_point_le_two_mul_natCard_add_one [Finite F] :
    Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 :=
      Finite.card_option
    _ =
        (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr (affineSolutionsEquivSigma W), Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

/-- The point-count formula rearranged as `#E(𝔽_q) = q + 1 - a_q(E)`. -/
theorem natCard_point_eq_natCard_add_one_sub_frobeniusTrace [Finite F] :
    (Nat.card W.Point : ℤ) = (Nat.card F : ℤ) + 1 - W.frobeniusTrace := by
  rw [frobeniusTrace]
  ring

/-- The point count and Frobenius trace sum to `q + 1`. -/
theorem natCard_point_add_frobeniusTrace_eq [Finite F] :
    (Nat.card W.Point : ℤ) + W.frobeniusTrace = (Nat.card F : ℤ) + 1 := by
  rw [frobeniusTrace]
  ring

end WeierstrassCurve.Affine

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/PointCount.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-
# Variable changes on affine Weierstrass points

This file transports affine solutions and rational points along an admissible variable change.
-/

namespace WeierstrassCurve.VariableChange

universe u

variable {F : Type u} [Field F]

/-- The affine-coordinate map associated to an admissible Weierstrass variable change. -/
def mapAffineCoordinates (C : VariableChange F) (xy : F × F) : F × F :=
  (C.u ^ 2 * xy.1 + C.r,
    C.u ^ 3 * xy.2 + C.u ^ 2 * C.s * xy.1 + C.t)

@[simp]
theorem mapAffineCoordinates_one (xy : F × F) :
    mapAffineCoordinates (1 : VariableChange F) xy = xy := by
  ext <;> simp [mapAffineCoordinates, one_def]

theorem mapAffineCoordinates_mul (C C' : VariableChange F) (xy : F × F) :
    mapAffineCoordinates (C * C') xy =
      mapAffineCoordinates C' (mapAffineCoordinates C xy) := by
  ext <;> simp only [mapAffineCoordinates, mul_def, Units.val_mul]
  · ring
  · ring

@[simp]
theorem mapAffineCoordinates_inv_apply (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C⁻¹ (mapAffineCoordinates C xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

@[simp]
theorem mapAffineCoordinates_apply_inv (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C (mapAffineCoordinates C⁻¹ xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

/-- Affine coordinates form an equivalence under an admissible Weierstrass variable change. -/
def affineCoordinatesEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun := mapAffineCoordinates C
  invFun := mapAffineCoordinates C⁻¹
  left_inv := mapAffineCoordinates_inv_apply C
  right_inv := mapAffineCoordinates_apply_inv C

/-- The affine-coordinate map carries the changed Weierstrass equation to the original one. -/
theorem equation_mapAffineCoordinates_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (mapAffineCoordinates C xy).1
        (mapAffineCoordinates C xy).2 := by
  rcases xy with ⟨x, y⟩
  change (C • W).toAffine.Equation x y ↔
    W.toAffine.Equation
      (C.u ^ 2 * x + C.r)
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
  rw [(C • W).toAffine.equation_iff_variableChange,
    W.toAffine.equation_iff_variableChange]
  rw [← mul_smul]
  simp only [Affine.equation_zero, variableChange_a₆]
  simp only [mul_def, one_mul, mul_zero, zero_add, Units.val_inv_eq_inv_val,
    inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
    Units.val_one, one_pow]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

/-- Affine solutions of Weierstrass equations are equivalent under a variable change. -/
def affineEquationEquiv (C : VariableChange F) (W : WeierstrassCurve F) :
    {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun xy :=
    ⟨mapAffineCoordinates C xy.1,
      (equation_mapAffineCoordinates_iff C W xy.1).mp xy.2⟩
  invFun xy :=
    ⟨mapAffineCoordinates C⁻¹ xy.1, by
      rw [equation_mapAffineCoordinates_iff]
      simpa using xy.2⟩
  left_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_inv_apply C xy.1
  right_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_apply_inv C xy.1

/-- Rational points of elliptic Weierstrass equations are equivalent under a variable change. -/
noncomputable def pointEquiv (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv |>.trans
    ((affineEquationEquiv C W).optionCongr.trans W.toAffine.pointEquiv.symm)

/-- An admissible variable change preserves the number of rational points of an elliptic
Weierstrass equation over a finite field. -/
theorem natCard_point_eq [Finite F] (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card ((C • W).toAffine.Point) = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquiv C W)

end WeierstrassCurve.VariableChange

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/ManinTwist.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-
# Manin's elementary proof in odd characteristic

This file develops Manin's quadratic-twist proof of the Hasse bound over finite fields of odd
characteristic.
-/

open Polynomial
open MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist

noncomputable section

universe u

variable {F : Type u} [Field F]

private def cubic (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

private lemma cubic_ne_zero (W : WeierstrassCurve F) : cubic W ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : F[X] ↦ p.coeff 3) h
  simp [cubic] at hcoeff

private lemma cubic_monic (W : WeierstrassCurve F) : (cubic W).Monic := by
  unfold cubic
  monicity <;> norm_num

private lemma cubic_natDegree (W : WeierstrassCurve F) : (cubic W).natDegree = 3 := by
  unfold cubic
  compute_degree <;> norm_num

private lemma cubic_degree (W : WeierstrassCurve F) : (cubic W).degree = 3 := by
  rw [degree_eq_natDegree (cubic_ne_zero W), cubic_natDegree]
  norm_num

private lemma cubic_discr (W : WeierstrassCurve F) :
    (cubic W).discr =
      W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ -
        27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three (cubic_degree W)]
  norm_num [cubic]

private def duplicationNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 - C (2 * W.a₄) * X ^ 2 - C (8 * W.a₆) * X +
    C (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆)

private lemma duplicationNumerator_eq (W : WeierstrassCurve F) :
    duplicationNumerator W =
      (cubic W).derivative ^ 2 -
        C 4 * (C W.a₂ + C 2 * X) * cubic W := by
  simp only [duplicationNumerator, cubic, derivative_add, derivative_pow,
    derivative_X, derivative_C, derivative_mul, map_ofNat]
  simp only [C_eq_natCast, C_ofNat, map_mul, map_sub, map_pow]
  ring

private lemma delta_eq_sixteen_mul_cubic_discr
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    W.Δ = 16 * (cubic W).discr := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF, cubic_discr]
  ring

private lemma cubic_discr_ne_zero (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : (cubic W).discr ≠ 0 := by
  intro h
  have hΔ : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact Units.ne_zero W.Δ'
  apply hΔ
  rw [delta_eq_sixteen_mul_cubic_discr, h, mul_zero]

private lemma cubic_separable (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : (cubic W).Separable := by
  rw [Polynomial.separable_def]
  have hdegDeriv : (cubic W).derivative.natDegree ≤ 2 := by
    simpa [cubic_natDegree] using Polynomial.natDegree_derivative_le (cubic W)
  have hres :
      Polynomial.resultant (cubic W) (cubic W).derivative 3 2 =
        -(cubic W).discr := by
    have h := Polynomial.resultant_deriv (f := cubic W) (by
      rw [cubic_degree]
      norm_num)
    rw [cubic_natDegree] at h
    norm_num [cubic_monic W] at h
    exact h
  have hresne :
      Polynomial.resultant (cubic W) (cubic W).derivative 3 2 ≠ 0 := by
    rw [hres]
    exact neg_ne_zero.mpr (cubic_discr_ne_zero W)
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant
      (cubic W) (cubic W).derivative (m := 3) (n := 2)
        (cubic_natDegree W).le hdegDeriv (by omega)
  refine ⟨C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * p,
    C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * q, ?_⟩
  calc
    (C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * p) *
          cubic W +
        (C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * q) *
          (cubic W).derivative =
        C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ *
          (cubic W * p + (cubic W).derivative * q) := by ring
    _ = 1 := by rw [hpq, ← map_mul, inv_mul_cancel₀ hresne, map_one]

private lemma isCoprime_cubic_duplicationNumerator
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    IsCoprime (cubic W) (duplicationNumerator W) := by
  have hc : IsCoprime (cubic W) ((cubic W).derivative ^ 2) :=
    ((Polynomial.separable_def (cubic W)).mp (cubic_separable W)).pow_right
  obtain ⟨u, v, huv⟩ := hc
  let k : F[X] := C 4 * (C W.a₂ + C 2 * X)
  refine ⟨u + v * k, v, ?_⟩
  rw [duplicationNumerator_eq]
  change (u + v * k) * cubic W +
    v * ((cubic W).derivative ^ 2 - k * cubic W) = 1
  calc
    (u + v * k) * cubic W +
        v * ((cubic W).derivative ^ 2 - k * cubic W) =
      u * cubic W + v * (cubic W).derivative ^ 2 := by ring
    _ = 1 := huv

private lemma product_formula {R : Type*} [CommRing R]
    (a b c t f g : R) :
    let cubicAtT := t ^ 3 + a * t ^ 2 + b * t + c
    let common :=
      (t * g + f) * (b * g + t * f) + 2 * g * (a * t * f + c * g)
    common ^ 2 -
        4 * cubicAtT * g * (f ^ 3 + a * f ^ 2 * g + b * f * g ^ 2 + c * g ^ 3) =
      (t * g - f) ^ 2 *
        ((t * f - b * g) ^ 2 - 4 * c * g * ((t + a) * g + f)) := by
  dsimp only
  ring

private def cubicRat (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (cubic W)

private lemma cubicRat_ne_zero (W : WeierstrassCurve F) : cubicRat W ≠ 0 := by
  exact RatFunc.algebraMap_ne_zero (cubic_ne_zero W)

private lemma cubicRat_eq (W : WeierstrassCurve F) :
    cubicRat W = RatFunc.X ^ 3 + RatFunc.C W.a₂ * RatFunc.X ^ 2 +
      RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆ := by
  simp [cubicRat, cubic, RatFunc.algebraMap_X]

private lemma intDegree_cubicRat (W : WeierstrassCurve F) :
    (cubicRat W).intDegree = 3 := by
  rw [cubicRat, RatFunc.intDegree_polynomial, cubic_natDegree]
  norm_num

private lemma intDegree_pow {x : RatFunc F} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

private lemma intDegree_add_le_of_le {x y : RatFunc F} {m : ℤ}
    (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m) :
    (x + y).intDegree ≤ m := by
  by_cases hxy : x + y = 0
  · simp [hxy, hm]
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)

private lemma intDegree_add_sub_le_of_le {x y z : RatFunc F} {m : ℤ}
    (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m)
    (hz : z.intDegree ≤ m) : (x + y - z).intDegree ≤ m := by
  rw [sub_eq_add_neg]
  apply intDegree_add_le_of_le (x := x + y) (y := -z) hm
  · exact intDegree_add_le_of_le (x := x) (y := y) hm hx hy
  · rw [RatFunc.intDegree_neg]
    exact hz

private lemma intDegree_mul_le_of_le {x y : RatFunc F} {m n : ℤ}
    (hmn : 0 ≤ m + n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
    (x * y).intDegree ≤ m + n := by
  by_cases hx0 : x = 0
  · simp [hx0, hmn]
  by_cases hy0 : y = 0
  · simp [hy0, hmn]
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add hx hy

private def twist (W : WeierstrassCurve F) : WeierstrassCurve (RatFunc F) :=
  ⟨0, RatFunc.C W.a₂ * cubicRat W, 0, RatFunc.C W.a₄ * cubicRat W ^ 2,
    RatFunc.C W.a₆ * cubicRat W ^ 3⟩

private instance (W : WeierstrassCurve F) : (twist W).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

private lemma twist_discriminant (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    (twist W).Δ = cubicRat W ^ 6 * RatFunc.C W.Δ := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF,
    WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [twist, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
  ring

private instance (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (twist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, twist_discriminant, isUnit_iff_ne_zero]
  apply mul_ne_zero (pow_ne_zero 6 (cubicRat_ne_zero W))
  have hΔ : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact Units.ne_zero W.Δ'
  simpa using RatFunc.C_injective.ne hΔ

private lemma q_equation (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    (twist W).toAffine.Equation
      (cubicRat W * RatFunc.X) (cubicRat W ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twist]
  rw [cubicRat_eq]
  ring

private def Q (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (twist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (q_equation W)

private lemma card_odd [Finite F] (hchar : ringChar F ≠ 2) : Odd (Nat.card F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  obtain ⟨p, hpF, n, hp, hcard⟩ := @FiniteField.card' F _ fintypeF
  let _ : CharP F p := hpF
  have hpne : p ≠ 2 := by
    intro h
    apply hchar
    rw [ringChar.eq F p, h]
  rw [hcard]
  exact hp.odd_of_ne_two hpne |>.pow

private lemma twice_half_card_add_three [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F + 3) / 2) = Nat.card F + 3 := by
  obtain ⟨k, hk⟩ := card_odd hchar
  omega

private lemma aeval_cubic_X_pow_card [Finite F] (W : WeierstrassCurve F) :
    aeval (RatFunc.X ^ Nat.card F) (cubic W) = cubicRat W ^ Nat.card F := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  calc
    aeval (RatFunc.X ^ Fintype.card F) (cubic W) =
        aeval RatFunc.X (Polynomial.expand F (Fintype.card F) (cubic W)) := by
      rw [Polynomial.expand_aeval]
    _ = aeval RatFunc.X (cubic W ^ Fintype.card F) := by
      rw [FiniteField.expand_card]
    _ = cubicRat W ^ Fintype.card F := by
      simp [cubicRat, RatFunc.aeval_X_left_eq_algebraMap]

private def pZeroX [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  cubicRat W * RatFunc.X ^ Nat.card F

private def pZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  cubicRat W ^ ((Nat.card F + 3) / 2)

private lemma pZero_equation [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    (twist W).toAffine.Equation (pZeroX W) (pZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twist, pZeroX, pZeroY]
  have hcubic := aeval_cubic_X_pow_card W
  simp only [cubic, map_add, map_mul, map_pow, aeval_X, aeval_C] at hcubic
  rw [← pow_mul]
  rw [show (Nat.card F + 3) / 2 * 2 = Nat.card F + 3 by
    rw [mul_comm, twice_half_card_add_three hchar]]
  simp only [zero_mul, add_zero]
  calc
    cubicRat W ^ (Nat.card F + 3) =
        cubicRat W ^ 3 * cubicRat W ^ Nat.card F := by
      rw [pow_add]
      ring
    _ = cubicRat W ^ 3 *
        ((RatFunc.X ^ Nat.card F) ^ 3 +
          algebraMap F (RatFunc F) W.a₂ * (RatFunc.X ^ Nat.card F) ^ 2 +
          algebraMap F (RatFunc F) W.a₄ * RatFunc.X ^ Nat.card F +
          algebraMap F (RatFunc F) W.a₆) := by
      rw [← hcubic]
    _ = _ := by
      simp only [RatFunc.algebraMap_eq_C]
      ring

private def P₀ [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (twist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (pZero_equation hchar W)

private local instance : DecidableEq F := Classical.decEq F

private def point [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
    (twist W).toAffine.Point :=
  P₀ hchar W + n • Q W

private def paperX (W : WeierstrassCurve F) (x : RatFunc F) : RatFunc F :=
  x / cubicRat W

private def paperY (W : WeierstrassCurve F) (y : RatFunc F) : RatFunc F :=
  y / cubicRat W ^ 2

private def badAtInfinity (W : WeierstrassCurve F) :
    (twist W).toAffine.Point → Prop
  | 0 => False
  | .some x _ _ => (paperX W x).intDegree ≤ 0

private lemma paper_coordinates_equation (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (twist W).toAffine.Nonsingular x y) :
    cubicRat W * paperY W y ^ 2 =
      paperX W x ^ 3 + RatFunc.C W.a₂ * paperX W x ^ 2 +
        RatFunc.C W.a₄ * paperX W x + RatFunc.C W.a₆ := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [twist] at heq
  unfold paperX paperY
  field_simp [cubicRat_ne_zero W]
  linear_combination heq

private lemma intDegree_pow_le_zero {x : RatFunc F} (hx : x.intDegree ≤ 0) (n : ℕ) :
    (x ^ n).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · cases n <;> simp [hx0]
  rw [intDegree_pow hx0]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx

private lemma intDegree_cubic_paperX_le_zero (W : WeierstrassCurve F)
    {x : RatFunc F} (hx : x.intDegree ≤ 0) :
    (x ^ 3 + RatFunc.C W.a₂ * x ^ 2 + RatFunc.C W.a₄ * x +
      RatFunc.C W.a₆).intDegree ≤ 0 := by
  have hx3 : (x ^ 3).intDegree ≤ 0 := intDegree_pow_le_zero hx 3
  have hx2 : (x ^ 2).intDegree ≤ 0 := intDegree_pow_le_zero hx 2
  have ha2 : (RatFunc.C W.a₂ * x ^ 2).intDegree ≤ 0 := by
    simpa using intDegree_mul_le_of_le (x := RatFunc.C W.a₂) (y := x ^ 2)
      (m := 0) (n := 0) (by norm_num) (by simp) hx2
  have ha4 : (RatFunc.C W.a₄ * x).intDegree ≤ 0 := by
    simpa using intDegree_mul_le_of_le (x := RatFunc.C W.a₄) (y := x)
      (m := 0) (n := 0) (by norm_num) (by simp) hx
  have h₁ := intDegree_add_le_of_le (m := 0) (by norm_num) hx3 ha2
  have h₂ := intDegree_add_le_of_le (m := 0) (by norm_num) h₁ ha4
  exact intDegree_add_le_of_le (m := 0) (by norm_num) h₂ (by simp)

private lemma intDegree_cubicRat_mul_paperY_le_one
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    {x y : RatFunc F} (hxy : (twist W).toAffine.Nonsingular x y)
    (hx : (paperX W x).intDegree ≤ 0) :
    (cubicRat W * paperY W y).intDegree ≤ 1 := by
  let r := paperX W x
  let s := paperY W y
  change (cubicRat W * s).intDegree ≤ 1
  by_cases hs0 : s = 0
  · simp [s, hs0]
  have hA : cubicRat W ≠ 0 := cubicRat_ne_zero W
  have hAs : cubicRat W * s ≠ 0 := mul_ne_zero hA hs0
  have heq := paper_coordinates_equation W hxy
  change cubicRat W * s ^ 2 =
    r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r + RatFunc.C W.a₆ at heq
  have hr : r.intDegree ≤ 0 := hx
  have hcubic := intDegree_cubic_paperX_le_zero W hr
  have hproduct :
      (cubicRat W *
        (r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
          RatFunc.C W.a₆)).intDegree ≤ 3 := by
    have := intDegree_mul_le_of_le (x := cubicRat W)
      (y := r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
        RatFunc.C W.a₆) (m := 3) (n := 0) (by norm_num)
      (by rw [intDegree_cubicRat]) hcubic
    norm_num at this ⊢
    exact this
  have hsquare : (cubicRat W * s) ^ 2 =
      cubicRat W *
        (r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
          RatFunc.C W.a₆) := by
    calc
      (cubicRat W * s) ^ 2 = cubicRat W * (cubicRat W * s ^ 2) := by ring
      _ = _ := by rw [heq]
  rw [← hsquare, intDegree_pow hAs] at hproduct
  norm_num at hproduct ⊢
  omega

private lemma paperX_Q_coordinate (W : WeierstrassCurve F) :
    paperX W (cubicRat W * RatFunc.X) = RatFunc.X := by
  unfold paperX
  field_simp [cubicRat_ne_zero W]

private lemma paperX_addX_Q_eq (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hx : x ≠ cubicRat W * RatFunc.X) :
    paperX W
        ((twist W).toAffine.addX x (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope x (cubicRat W * RatFunc.X) y
            (cubicRat W ^ 2))) =
      cubicRat W *
          ((paperY W y - 1) / (paperX W x - RatFunc.X)) ^ 2 -
        RatFunc.C W.a₂ - paperX W x - RatFunc.X := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX, twist]
  unfold paperX paperY
  field_simp [cubicRat_ne_zero W, hx]
  ring

private lemma paperX_addX_Q_canceled (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (twist W).toAffine.Nonsingular x y)
    (hx : x ≠ cubicRat W * RatFunc.X) :
    paperX W
        ((twist W).toAffine.addX x (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope x (cubicRat W * RatFunc.X) y
            (cubicRat W ^ 2))) =
      ((RatFunc.X + paperX W x) *
          (RatFunc.C W.a₄ + RatFunc.X * paperX W x) +
        2 * (RatFunc.C W.a₂ * RatFunc.X * paperX W x + RatFunc.C W.a₆) -
        2 * cubicRat W * paperY W y) /
      (RatFunc.X - paperX W x) ^ 2 := by
  rw [paperX_addX_Q_eq W hx]
  have heq := paper_coordinates_equation W hxy
  have hden : paperX W x - RatFunc.X ≠ 0 := by
    intro h
    apply hx
    have hpaper : paperX W x = RatFunc.X := sub_eq_zero.mp h
    unfold paperX at hpaper
    calc
      x = RatFunc.X * cubicRat W := (div_eq_iff (cubicRat_ne_zero W)).mp hpaper
      _ = cubicRat W * RatFunc.X := mul_comm _ _
  rw [cubicRat_eq W] at heq ⊢
  field_simp [hden, sub_ne_zero.mpr (Ne.symm <| sub_ne_zero.mp hden)]
  linear_combination (paperX W x - RatFunc.X) ^ 2 * heq

set_option maxHeartbeats 500000 in
-- The expanded three-term rational-function bound needs extra elaboration budget.
private lemma intDegree_canceled_numerator_le_two
    (A r s : RatFunc F) (a b c : F) (hr : r.intDegree ≤ 0)
    (hAs : (A * s).intDegree ≤ 1) :
    ((RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r) +
      2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) -
      2 * A * s).intDegree ≤ 2 := by
  have hXr : (RatFunc.X * r).intDegree ≤ 1 := by
    simpa using intDegree_mul_le_of_le (x := RatFunc.X) (y := r)
      (m := 1) (n := 0) (by norm_num) (by simp) hr
  have hXadd : (RatFunc.X + r).intDegree ≤ 1 :=
    intDegree_add_le_of_le (m := 1) (by norm_num) (by simp) (hr.trans (by norm_num))
  have hbXr : (RatFunc.C b + RatFunc.X * r).intDegree ≤ 1 :=
    intDegree_add_le_of_le (m := 1) (by norm_num) (by simp) hXr
  have hfirst :
      ((RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r)).intDegree ≤ 2 := by
    simpa using intDegree_mul_le_of_le
      (x := RatFunc.X + r) (y := RatFunc.C b + RatFunc.X * r)
      (m := 1) (n := 1) (by norm_num) hXadd hbXr
  have haXr : (RatFunc.C a * RatFunc.X * r).intDegree ≤ 1 := by
    have haX : (RatFunc.C a * RatFunc.X).intDegree ≤ 1 := by
      simpa using intDegree_mul_le_of_le (x := RatFunc.C a) (y := RatFunc.X)
        (m := 0) (n := 1) (by norm_num) (by simp) (by simp)
    simpa [mul_assoc] using intDegree_mul_le_of_le
      (x := RatFunc.C a * RatFunc.X) (y := r)
      (m := 1) (n := 0) (by norm_num) haX hr
  have hmiddleInside :
      (RatFunc.C a * RatFunc.X * r + RatFunc.C c).intDegree ≤ 1 :=
    intDegree_add_le_of_le (m := 1) (by norm_num) haXr (by simp)
  have hmiddle :
      (2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c)).intDegree ≤ 1 := by
    rw [show 2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) =
      (RatFunc.C a * RatFunc.X * r + RatFunc.C c) +
        (RatFunc.C a * RatFunc.X * r + RatFunc.C c) by ring]
    exact intDegree_add_le_of_le (m := 1) (by norm_num) hmiddleInside hmiddleInside
  have hlast : (2 * A * s).intDegree ≤ 1 := by
    rw [show 2 * A * s = A * s + A * s by ring]
    exact intDegree_add_le_of_le (m := 1) (by norm_num) hAs hAs
  exact intDegree_add_sub_le_of_le
    (x := (RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r))
    (y := 2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c))
    (z := 2 * A * s) (m := 2) (by norm_num) hfirst
      (hmiddle.trans (by norm_num)) (hlast.trans (by norm_num))

private lemma intDegree_X_sub_eq_one {r : RatFunc F} (hr : r.intDegree ≤ 0) :
    (RatFunc.X - r).intDegree = 1 := by
  have hneg : (-r).intDegree ≤ 1 := by
    rw [RatFunc.intDegree_neg]
    exact hr.trans (by norm_num)
  have hdiffLe : (RatFunc.X - r).intDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact intDegree_add_le_of_le (x := RatFunc.X) (y := -r)
      (m := 1) (by norm_num) (by simp) hneg
  have hdiffNotLe : ¬(RatFunc.X - r).intDegree ≤ 0 := by
    intro hdiff
    have hbad : (RatFunc.X : RatFunc F).intDegree ≤ 0 := by
      rw [show (RatFunc.X : RatFunc F) = (RatFunc.X - r) + r by ring]
      exact intDegree_add_le_of_le (x := RatFunc.X - r) (y := r)
        (m := 0) (by norm_num) hdiff hr
    norm_num at hbad
  omega

private lemma intDegree_canceled_expression_le_zero
    (A r s : RatFunc F) (a b c : F) (hr : r.intDegree ≤ 0)
    (hAs : (A * s).intDegree ≤ 1) :
    (((RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r) +
      2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) - 2 * A * s) /
      (RatFunc.X - r) ^ 2).intDegree ≤ 0 := by
  let numerator :=
    (RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r) +
      2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) - 2 * A * s
  have hnumerator : numerator.intDegree ≤ 2 := by
    dsimp only [numerator]
    exact intDegree_canceled_numerator_le_two A r s a b c hr hAs
  have hdiffDegree : (RatFunc.X - r).intDegree = 1 := intDegree_X_sub_eq_one hr
  have hdiffNe : RatFunc.X - r ≠ 0 := by
    intro h
    rw [h] at hdiffDegree
    simp at hdiffDegree
  have hdenDegree : ((RatFunc.X - r) ^ 2).intDegree = 2 := by
    rw [intDegree_pow hdiffNe, hdiffDegree]
    norm_num
  change (numerator / (RatFunc.X - r) ^ 2).intDegree ≤ 0
  by_cases hn0 : numerator = 0
  · simp [hn0]
  rw [RatFunc.intDegree_div hn0 (pow_ne_zero 2 hdiffNe), hdenDegree]
  omega

private lemma intDegree_paperX_addX_Q_le_zero
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    {x y : RatFunc F} (hxy : (twist W).toAffine.Nonsingular x y)
    (hx : x ≠ cubicRat W * RatFunc.X)
    (hdegree : (paperX W x).intDegree ≤ 0) :
    (paperX W
      ((twist W).toAffine.addX x (cubicRat W * RatFunc.X)
        ((twist W).toAffine.slope x (cubicRat W * RatFunc.X) y
          (cubicRat W ^ 2)))).intDegree ≤ 0 := by
  rw [paperX_addX_Q_canceled W hxy hx]
  exact intDegree_canceled_expression_le_zero
    (cubicRat W) (paperX W x) (paperY W y) W.a₂ W.a₄ W.a₆ hdegree
      (intDegree_cubicRat_mul_paperY_le_one W hxy hdegree)

private lemma badAtInfinity_neg (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (P : (twist W).toAffine.Point) :
    badAtInfinity W (-P) ↔ badAtInfinity W P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      rfl

private lemma badAtInfinity_add_Q (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {P : (twist W).toAffine.Point}
    (hP : badAtInfinity W P) : badAtInfinity W (P + Q W) := by
  cases P with
  | zero => simp [badAtInfinity] at hP
  | some x y hxy =>
      change (paperX W x).intDegree ≤ 0 at hP
      have hx : x ≠ cubicRat W * RatFunc.X := by
        intro hx
        have hpaper : paperX W x = RatFunc.X := by
          rw [hx, paperX_Q_coordinate]
        rw [hpaper] at hP
        norm_num at hP
      have hvertical :
          ¬(x = cubicRat W * RatFunc.X ∧
            y = (twist W).toAffine.negY (cubicRat W * RatFunc.X)
              (cubicRat W ^ 2)) := fun h ↦ hx h.1
      rw [show Q W = .some (cubicRat W * RatFunc.X) (cubicRat W ^ 2) _ from rfl]
      rw [WeierstrassCurve.Affine.Point.add_some hvertical]
      exact intDegree_paperX_addX_Q_le_zero W hxy hx hP

private lemma badAtInfinity_sub_Q (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {P : (twist W).toAffine.Point}
    (hP : badAtInfinity W P) : badAtInfinity W (P - Q W) := by
  have hnegP : badAtInfinity W (-P) := (badAtInfinity_neg W P).mpr hP
  have hadd := badAtInfinity_add_Q W hnegP
  rw [show P - Q W = -(-P + Q W) by abel]
  exact (badAtInfinity_neg W (-P + Q W)).mpr hadd

private lemma badAtInfinity_add_Q_iff (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (P : (twist W).toAffine.Point) :
    badAtInfinity W (P + Q W) ↔ badAtInfinity W P := by
  refine ⟨fun h ↦ ?_, badAtInfinity_add_Q W⟩
  have hsub := badAtInfinity_sub_Q W h
  simpa using hsub

private lemma point_add_one [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
    point hchar W (n + 1) = point hchar W n + Q W := by
  rw [point, point, add_one_zsmul]
  abel

private lemma paperX_pZeroX [Finite F] (W : WeierstrassCurve F) :
    paperX W (pZeroX W) = RatFunc.X ^ Nat.card F := by
  unfold paperX pZeroX
  field_simp [cubicRat_ne_zero W]

private lemma pZero_not_badAtInfinity [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    ¬badAtInfinity W (P₀ hchar W) := by
  intro hbad
  change (paperX W (pZeroX W)).intDegree ≤ 0 at hbad
  rw [paperX_pZeroX, intDegree_pow RatFunc.X_ne_zero] at hbad
  simp only [RatFunc.intDegree_X, mul_one] at hbad
  have hcard : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos
  omega

private lemma point_not_badAtInfinity [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
    ¬badAtInfinity W (point hchar W n) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simpa [point] using pZero_not_badAtInfinity hchar W
  · intro k _ hk hbad
    apply hk
    apply (badAtInfinity_add_Q_iff W (point hchar W k)).mp
    rw [← point_add_one hchar W k]
    exact hbad
  · intro k _ hk hbad
    apply hk
    have hstep := point_add_one hchar W (k - 1)
    rw [show k - 1 + 1 = k by ring] at hstep
    rw [hstep]
    exact (badAtInfinity_add_Q_iff W (point hchar W (k - 1))).mpr hbad

private lemma Q_ne_zero (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    Q W ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

private def d [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) : ℕ :=
  match point hchar W n with
  | 0 => 0
  | .some x _ _ => (RatFunc.num (x / cubicRat W)).natDegree

private lemma num_natDegree_gt_denom_natDegree [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} {x y : RatFunc F}
    {hxy : (twist W).toAffine.Nonsingular x y}
    (hn : point hchar W n = .some x y hxy) :
    (RatFunc.denom (x / cubicRat W)).natDegree <
      (RatFunc.num (x / cubicRat W)).natDegree := by
  have hnotBad := point_not_badAtInfinity hchar W n
  have hnotLe : ¬(paperX W x).intDegree ≤ 0 := by
    intro hdegree
    apply hnotBad
    rw [hn]
    exact hdegree
  have hpos : 0 < (paperX W x).intDegree := lt_of_not_ge hnotLe
  unfold paperX RatFunc.intDegree at hpos
  omega

private lemma d_zero [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    d hchar W 0 = Nat.card F := by
  rw [d, point]
  simp only [zero_zsmul, add_zero, P₀, WeierstrassCurve.Affine.Point.mk]
  have hx : pZeroX W / cubicRat W = RatFunc.X ^ Nat.card F := by
    rw [div_eq_iff (cubicRat_ne_zero W)]
    simp only [pZeroX]
    ring
  rw [hx]
  change
    (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
      Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]

private lemma d_eq_zero_iff_point_eq_zero [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (n : ℤ) :
    d hchar W n = 0 ↔ point hchar W n = 0 := by
  cases hp : point hchar W n with
  | zero =>
      constructor
      · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
      · intro _
        simp [d, hp]
  | some x y hxy =>
      have hdeg := num_natDegree_gt_denom_natDegree hchar W hp
      constructor
      · intro hd
        simp only [d, hp] at hd
        omega
      · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim

private lemma noAdjacentZeros [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    ∀ n, d hchar W n = 0 → d hchar W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (d_eq_zero_iff_point_eq_zero hchar W n).mp hn
  have hp1 := (d_eq_zero_iff_point_eq_zero hchar W (n + 1)).mp hn1
  apply Q_ne_zero W
  have hs := point_add_one hchar W n
  rw [hp, hp1] at hs
  simpa using hs.symm

private def frobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X

private def eulerPolynomial [Finite F] (W : WeierstrassCurve F) : F[X] :=
  cubic W ^ ((Nat.card F - 1) / 2)

private def minusOneNumerator [Finite F] (W : WeierstrassCurve F) : F[X] :=
  cubic W * (eulerPolynomial W + 1) ^ 2 -
    (C W.a₂ + X ^ Nat.card F + X) * frobeniusPolynomial ^ 2

private lemma card_gt_three [Finite F] (hchar : ringChar F ≠ 2)
    (hcard : Nat.card F ≠ 3) : 3 < Nat.card F := by
  obtain ⟨k, hk⟩ := card_odd hchar
  have hlarge := Finite.one_lt_card (α := F)
  omega

private lemma twice_half_card_sub_one [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F - 1) / 2) = Nat.card F - 1 := by
  obtain ⟨k, hk⟩ := card_odd hchar
  omega

private lemma twice_half_card_add_one [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F + 1) / 2) = Nat.card F + 1 := by
  obtain ⟨k, hk⟩ := card_odd hchar
  omega

private lemma cubic_pow_card [Finite F] (W : WeierstrassCurve F) :
    cubic W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₂ * X ^ (2 * Nat.card F) +
        C W.a₄ * X ^ Nat.card F + C W.a₆ := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rw [← FiniteField.expand_card]
  simp only [cubic, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring

private lemma minusOneNumerator_eq [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    minusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
        C (2 * W.a₂) * X ^ (Nat.card F + 1) +
        C W.a₄ * X ^ Nat.card F +
        C 2 * cubic W ^ ((Nat.card F + 1) / 2) + C W.a₄ * X +
        C (2 * W.a₆) := by
  have heven := twice_half_card_sub_one (F := F) hchar
  have hpower :
      cubic W * eulerPolynomial W ^ 2 = cubic W ^ Nat.card F := by
    rw [eulerPolynomial, ← pow_mul]
    rw [show (Nat.card F - 1) / 2 * 2 = Nat.card F - 1 by
      rw [mul_comm, heven]]
    calc
      cubic W * cubic W ^ (Nat.card F - 1) =
          cubic W ^ (Nat.card F - 1 + 1) := (pow_succ' _ _).symm
      _ = cubic W ^ Nat.card F := by
        congr
        have hpos := Nat.card_pos (α := F)
        omega
  have hmiddle :
      cubic W * (C 2 * eulerPolynomial W) =
        C 2 * cubic W ^ ((Nat.card F + 1) / 2) := by
    rw [eulerPolynomial]
    have hadd : (Nat.card F - 1) / 2 + 1 = (Nat.card F + 1) / 2 := by
      obtain ⟨k, hk⟩ := card_odd hchar
      omega
    rw [show cubic W * (C 2 * cubic W ^ ((Nat.card F - 1) / 2)) =
      C 2 * cubic W ^ ((Nat.card F - 1) / 2 + 1) by ring]
    rw [hadd]
  unfold minusOneNumerator
  rw [show (eulerPolynomial W + 1) ^ 2 =
    eulerPolynomial W ^ 2 + C 2 * eulerPolynomial W + 1 by
      rw [Polynomial.C_ofNat]
      ring]
  rw [mul_add, mul_add, hpower, hmiddle, mul_one, cubic_pow_card]
  unfold frobeniusPolynomial
  simp only [cubic, map_mul, map_ofNat]
  ring

private lemma natDegree_add_le_of_le {p q : F[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n :=
  (Polynomial.natDegree_add_le p q).trans (max_le hp hq)

private lemma minusOneNumerator_natDegree [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (hcard : Nat.card F ≠ 3) :
    (minusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  have hq := card_gt_three (F := F) hchar hcard
  have hhalf := twice_half_card_add_one (F := F) hchar
  let remainder : F[X] :=
    X ^ (Nat.card F + 2) +
      (C (2 * W.a₂) * X ^ (Nat.card F + 1) +
        (C W.a₄ * X ^ Nat.card F +
          (C 2 * cubic W ^ ((Nat.card F + 1) / 2) +
            (C W.a₄ * X + C (2 * W.a₆)))))
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    dsimp only [remainder]
    apply natDegree_add_le_of_le
    · rw [Polynomial.natDegree_X_pow]
      omega
    apply natDegree_add_le_of_le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    apply natDegree_add_le_of_le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    apply natDegree_add_le_of_le
    · calc
        (C 2 * cubic W ^ ((Nat.card F + 1) / 2)).natDegree ≤
            (cubic W ^ ((Nat.card F + 1) / 2)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ = (Nat.card F + 1) / 2 * 3 := by
          rw [Polynomial.natDegree_pow, cubic_natDegree]
        _ ≤ 2 * Nat.card F := by omega
    apply natDegree_add_le_of_le
    · simpa only [pow_one] using
        (Polynomial.natDegree_C_mul_X_pow_le W.a₄ 1).trans (by omega)
    · rw [Polynomial.natDegree_C]
      omega
  have heq :
      minusOneNumerator W = X ^ (2 * Nat.card F + 1) + remainder := by
    rw [minusOneNumerator_eq hchar]
    dsimp only [remainder]
    ring
  rw [heq]
  have hlt :
      remainder.natDegree < (X ^ (2 * Nat.card F + 1) : F[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  calc
    (X ^ (2 * Nat.card F + 1) + remainder).natDegree =
        (X ^ (2 * Nat.card F + 1) : F[X]).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    _ = 2 * Nat.card F + 1 := Polynomial.natDegree_X_pow _

private lemma pZeroX_ne_qX [Finite F] (W : WeierstrassCurve F) :
    pZeroX W ≠ cubicRat W * RatFunc.X := by
  intro h
  have hpow : RatFunc.X ^ Nat.card F = RatFunc.X :=
    mul_left_cancel₀ (cubicRat_ne_zero W) h
  have hdegree := congrArg RatFunc.intDegree hpow
  rw [intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X] at hdegree
  simp only [mul_one] at hdegree
  have hcard := Finite.one_lt_card (α := F)
  omega

private lemma paperY_pZeroY [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    paperY W (pZeroY W) = cubicRat W ^ ((Nat.card F - 1) / 2) := by
  have hexponent :
      (Nat.card F + 3) / 2 = (Nat.card F - 1) / 2 + 2 := by
    obtain ⟨k, hk⟩ := card_odd hchar
    omega
  unfold paperY pZeroY
  rw [hexponent, pow_add]
  field_simp [cubicRat_ne_zero W]

private lemma cubic_mul_eulerPolynomial [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    cubic W * eulerPolynomial W = cubic W ^ ((Nat.card F + 1) / 2) := by
  unfold eulerPolynomial
  rw [show cubic W * cubic W ^ ((Nat.card F - 1) / 2) =
    cubic W ^ ((Nat.card F - 1) / 2 + 1) by
      exact (pow_succ' _ _).symm]
  congr 1
  obtain ⟨k, hk⟩ := card_odd hchar
  omega

private lemma minusOneNumerator_canceled_eq [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    minusOneNumerator W =
      (X + X ^ Nat.card F) * (C W.a₄ + X * X ^ Nat.card F) +
        C 2 * (C W.a₂ * X * X ^ Nat.card F + C W.a₆) +
        C 2 * cubic W * eulerPolynomial W := by
  rw [minusOneNumerator_eq hchar]
  rw [show C 2 * cubic W * eulerPolynomial W =
    C 2 * (cubic W * eulerPolynomial W) by ring]
  rw [cubic_mul_eulerPolynomial hchar]
  simp only [cubic, map_mul, map_ofNat]
  ring

private lemma paperY_neg_pZeroY [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    paperY W ((twist W).toAffine.negY (pZeroX W) (pZeroY W)) =
      -(cubicRat W ^ ((Nat.card F - 1) / 2)) := by
  simp only [WeierstrassCurve.Affine.negY, twist, zero_mul, sub_zero]
  rw [show paperY W (-pZeroY W) = -paperY W (pZeroY W) by
    unfold paperY
    exact neg_div _ _]
  rw [paperY_pZeroY hchar W]

private lemma algebraMap_frobeniusPolynomial [Finite F] :
    algebraMap F[X] (RatFunc F) (frobeniusPolynomial : F[X]) =
      RatFunc.X ^ Nat.card F - RatFunc.X := by
  simp [frobeniusPolynomial, RatFunc.algebraMap_X]

private lemma algebraMap_minusOneNumerator [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    algebraMap F[X] (RatFunc F) (minusOneNumerator W) =
      (RatFunc.X + RatFunc.X ^ Nat.card F) *
          (RatFunc.C W.a₄ + RatFunc.X * RatFunc.X ^ Nat.card F) +
        2 * (RatFunc.C W.a₂ * RatFunc.X * RatFunc.X ^ Nat.card F +
          RatFunc.C W.a₆) +
        2 * cubicRat W * cubicRat W ^ ((Nat.card F - 1) / 2) := by
  rw [minusOneNumerator_canceled_eq hchar]
  simp only [map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, cubicRat, eulerPolynomial]

private lemma paperX_negPZero_add_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] :
    paperX W
        ((twist W).toAffine.addX (pZeroX W) (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope (pZeroX W) (cubicRat W * RatFunc.X)
            ((twist W).toAffine.negY (pZeroX W) (pZeroY W))
            (cubicRat W ^ 2))) =
      algebraMap F[X] (RatFunc F) (minusOneNumerator W) /
        algebraMap F[X] (RatFunc F) (frobeniusPolynomial : F[X]) ^ 2 := by
  have hp : (twist W).toAffine.Nonsingular (pZeroX W) (pZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (pZero_equation hchar W)
  have hneg : (twist W).toAffine.Nonsingular (pZeroX W)
      ((twist W).toAffine.negY (pZeroX W) (pZeroY W)) :=
    ((twist W).toAffine.nonsingular_neg _ _).mpr hp
  rw [paperX_addX_Q_canceled W hneg (pZeroX_ne_qX W)]
  rw [paperX_pZeroX, paperY_neg_pZeroY hchar W]
  rw [algebraMap_minusOneNumerator hchar, algebraMap_frobeniusPolynomial]
  ring

private lemma point_neg_one_eq_some [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] :
    ∃ y hxy, point hchar W (-1) =
      .some
        ((twist W).toAffine.addX (pZeroX W) (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope (pZeroX W) (cubicRat W * RatFunc.X)
            ((twist W).toAffine.negY (pZeroX W) (pZeroY W))
            (cubicRat W ^ 2))) y hxy := by
  have hp : (twist W).toAffine.Nonsingular (pZeroX W) (pZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (pZero_equation hchar W)
  have hneg : (twist W).toAffine.Nonsingular (pZeroX W)
      ((twist W).toAffine.negY (pZeroX W) (pZeroY W)) :=
    ((twist W).toAffine.nonsingular_neg _ _).mpr hp
  have hnegP :
      -P₀ hchar W = .some (pZeroX W)
        ((twist W).toAffine.negY (pZeroX W) (pZeroY W)) hneg := by
    rw [show P₀ hchar W = .some (pZeroX W) (pZeroY W) hp from rfl]
    rw [WeierstrassCurve.Affine.Point.neg_some]
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (twist W).toAffine) (pZeroX_ne_qX W)
    (h₁ := hneg)
    (h₂ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp (q_equation W))
  rw [← hnegP, ← show Q W = .some (cubicRat W * RatFunc.X)
    (cubicRat W ^ 2) _ from rfl] at hadd
  have hpoint : point hchar W (-1) = -(-P₀ hchar W + Q W) := by
    unfold point
    simp only [neg_one_zsmul]
    abel
  rw [hpoint, hadd, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩

private def squareFiber (W : WeierstrassCurve F) (x : F) :=
  {y : F // y ^ 2 = (cubic W).eval x}

private instance squareFiberFinite [Finite F] (W : WeierstrassCurve F)
    (x : F) : Finite (squareFiber W x) := by
  unfold squareFiber
  infer_instance

private lemma two_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  intro htwo
  have hdvd : ringChar F ∣ 2 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 2).mp htwo
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hone | htwoChar
  · have hcast : ((1 : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F (ringChar F) 1).mpr (by simp [hone])
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa only [Nat.cast_one] using hcast)
  · exact hchar htwoChar

private lemma squareFiber_natCard_eq_one [Finite F] (W : WeierstrassCurve F)
    (x : F) (hzero : (cubic W).eval x = 0) :
    Nat.card (squareFiber W x) = 1 := by
  let _ : Nonempty (squareFiber W x) :=
    ⟨⟨0, by simp [hzero]⟩⟩
  let _ : Subsingleton (squareFiber W x) := ⟨by
    intro y z
    apply Subtype.ext
    have hy : y.1 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using y.2)
    have hz : z.1 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using z.2)
    rw [hy, hz]⟩
  exact Nat.card_unique

private lemma squareFiber_natCard_eq_two [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((cubic W).eval x)) :
    Nat.card (squareFiber W x) = 2 := by
  classical
  rcases hsquare with ⟨r, hr⟩
  have hrpow : r ^ 2 = (cubic W).eval x := by
    simpa [pow_two] using hr.symm
  have hrzero : r ≠ 0 := by
    intro hr0
    apply hzero
    rw [← hrpow, hr0]
    simp
  have hneg : -r ≠ r := by
    intro h
    have htwo := two_ne_zero_of_ringChar_ne_two (F := F) hchar
    have hadd : r + r = 0 := by
      calc
        r + r = -r + r := congrArg (fun z : F ↦ z + r) h.symm
        _ = 0 := neg_add_cancel r
    have hproduct : (2 : F) * r = 0 := by
      rw [two_mul]
      exact hadd
    exact hrzero ((mul_eq_zero.mp hproduct).resolve_left htwo)
  let e : squareFiber W x ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun b ↦ match b with
        | true => ⟨r, hrpow⟩
        | false => ⟨-r, by simpa using hrpow⟩
      left_inv := by
        intro y
        have hy : y.1 = r ∨ y.1 = -r :=
          (sq_eq_sq_iff_eq_or_eq_neg).mp (y.2.trans hrpow.symm)
        apply Subtype.ext
        rcases hy with hy | hy
        · simp [hy]
        · simp [hy, hneg]
      right_inv := by
        intro b
        cases b <;> simp [hneg] }
  simpa using Nat.card_congr e

private lemma squareFiber_natCard_eq_zero [Finite F]
    (W : WeierstrassCurve F) (x : F)
    (hsquare : ¬IsSquare ((cubic W).eval x)) :
    Nat.card (squareFiber W x) = 0 := by
  let _ : IsEmpty (squareFiber W x) := ⟨fun y ↦ hsquare ⟨y.1, by
    simpa [pow_two] using y.2.symm⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private lemma eval_eulerPolynomial [Fintype F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) (x : F) :
    (eulerPolynomial W).eval x =
      ((quadraticChar F) ((cubic W).eval x) : F) := by
  have hhalf :
      Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨k, hk⟩ := card_odd hchar
    omega
  have hcriterion :=
    quadraticChar_eq_pow_of_char_ne_two' hchar ((cubic W).eval x)
  rw [hhalf] at hcriterion
  unfold eulerPolynomial
  rw [eval_pow, Nat.card_eq_fintype_card]
  exact hcriterion.symm

private lemma eval_eulerPolynomial_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x = 0) :
    (eulerPolynomial W).eval x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [eval_eulerPolynomial hchar, hzero]
  simp

private lemma eval_eulerPolynomial_eq_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((cubic W).eval x)) :
    (eulerPolynomial W).eval x = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [eval_eulerPolynomial hchar]
  rw [(quadraticChar_one_iff_isSquare hzero).mpr hsquare]
  simp

private lemma eval_eulerPolynomial_eq_neg_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hsquare : ¬IsSquare ((cubic W).eval x)) :
    (eulerPolynomial W).eval x = -1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [eval_eulerPolynomial hchar]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsquare]
  simp

private lemma eval_frobeniusPolynomial [Finite F] (x : F) :
    (frobeniusPolynomial : F[X]).eval x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  unfold frobeniusPolynomial
  rw [eval_sub, eval_pow, eval_X, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

private lemma eval_minusOneNumerator [Finite F]
    (W : WeierstrassCurve F) (x : F) :
    (minusOneNumerator W).eval x =
      (cubic W).eval x * ((eulerPolynomial W).eval x + 1) ^ 2 := by
  unfold minusOneNumerator
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one]
  rw [eval_frobeniusPolynomial]
  ring

private lemma eval_derivative_minusOneNumerator_of_cubic_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x = 0) :
    (minusOneNumerator W).derivative.eval x = (cubic W).derivative.eval x := by
  have heuler := eval_eulerPolynomial_eq_zero hchar W x hzero
  have hfrobenius := eval_frobeniusPolynomial (F := F) x
  unfold minusOneNumerator
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add,
    derivative_one, eval_sub, eval_add, eval_mul, eval_pow, eval_one]
  rw [hzero, heuler, hfrobenius]
  ring

private lemma eval_derivative_cubic_ne_zero
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (x : F) (hzero : (cubic W).eval x = 0) :
    (cubic W).derivative.eval x ≠ 0 := by
  intro hderivative
  obtain ⟨u, v, huv⟩ :=
    (Polynomial.separable_def (cubic W)).mp (cubic_separable W)
  have heval := congrArg (Polynomial.eval x) huv
  simp only [eval_add, eval_mul, eval_one] at heval
  rw [hzero, hderivative] at heval
  simp at heval

private lemma eval_derivative_eq_zero_of_sq_dvd {p : F[X]} {x : F}
    (hdiv : (X - C x) ^ 2 ∣ p) : p.derivative.eval x = 0 := by
  rcases hdiv with ⟨q, rfl⟩
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_C, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  ring

private lemma minusOneNumerator_ne_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (hcard : Nat.card F ≠ 3) : minusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := minusOneNumerator_natDegree hchar W hcard
  rw [hzero] at hdegree
  simp at hdegree

private lemma rootMultiplicity_minusOneNumerator_eq_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3)
    (x : F) (hzero : (cubic W).eval x = 0) :
    Polynomial.rootMultiplicity x (minusOneNumerator W) = 1 := by
  have hB := minusOneNumerator_ne_zero hchar W hcard
  have hroot : (minusOneNumerator W).IsRoot x := by
    change (minusOneNumerator W).eval x = 0
    rw [eval_minusOneNumerator, hzero]
    ring
  have hlower : 1 ≤ Polynomial.rootMultiplicity x (minusOneNumerator W) := by
    rw [Polynomial.le_rootMultiplicity_iff hB]
    simpa using (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hupper : Polynomial.rootMultiplicity x (minusOneNumerator W) ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hB]
    intro hsquare
    have hderivative := eval_derivative_eq_zero_of_sq_dvd hsquare
    rw [eval_derivative_minusOneNumerator_of_cubic_eq_zero hchar W x hzero]
      at hderivative
    exact eval_derivative_cubic_ne_zero W x hzero hderivative
  omega

private lemma rootMultiplicity_minusOneNumerator_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (x : F) (hzero : (cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((cubic W).eval x)) :
    Polynomial.rootMultiplicity x (minusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heuler := eval_eulerPolynomial_eq_one hchar W x hzero hsquare
  have htwo := two_ne_zero_of_ringChar_ne_two (F := F) hchar
  have hsum : (1 + 1 : F) ≠ 0 := by
    intro h
    apply htwo
    norm_num at h ⊢
    exact h
  have heval : (minusOneNumerator W).eval x ≠ 0 := by
    rw [eval_minusOneNumerator, heuler]
    exact mul_ne_zero hzero (pow_ne_zero 2 hsum)
  exact heval hroot

private lemma sq_X_sub_C_dvd_minusOneNumerator [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (x : F) (hsquare : ¬IsSquare ((cubic W).eval x)) :
    (X - C x) ^ 2 ∣ minusOneNumerator W := by
  have heuler := eval_eulerPolynomial_eq_neg_one hchar W x hsquare
  have heulerRoot : (eulerPolynomial W + 1).IsRoot x := by
    simp only [IsRoot, eval_add, eval_one, heuler]
    ring
  have hfrobeniusRoot : (frobeniusPolynomial : F[X]).IsRoot x :=
    eval_frobeniusPolynomial x
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr heulerRoot
  obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.mpr hfrobeniusRoot
  refine ⟨cubic W * u ^ 2 - (C W.a₂ + X ^ Nat.card F + X) * v ^ 2, ?_⟩
  unfold minusOneNumerator
  rw [hu, hv]
  ring

private lemma count_roots_frobeniusPolynomial [Finite F] (x : F) :
    Multiset.count x (frobeniusPolynomial : F[X]).roots = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  unfold frobeniusPolynomial
  rw [Nat.card_eq_fintype_card, FiniteField.roots_X_pow_card_sub_X]
  simp

private lemma count_roots_frobeniusPolynomial_sq [Finite F] (x : F) :
    Multiset.count x ((frobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    count_roots_frobeniusPolynomial]

private lemma frobeniusPolynomial_ne_zero [Finite F] :
    (frobeniusPolynomial : F[X]) ≠ 0 := by
  intro hzero
  have hcount := count_roots_frobeniusPolynomial (F := F) 0
  rw [hzero] at hcount
  simp at hcount

private def minusOneGCD [Finite F] (W : WeierstrassCurve F) : F[X] :=
  gcd (minusOneNumerator W) (frobeniusPolynomial ^ 2)

private lemma count_roots_minusOneGCD [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3)
    (x : F) :
    Multiset.count x (minusOneGCD W).roots =
      2 - Nat.card (squareFiber W x) := by
  have hB := minusOneNumerator_ne_zero hchar W hcard
  have hL : (frobeniusPolynomial : F[X]) ≠ 0 :=
    frobeniusPolynomial_ne_zero
  have hLsq : (frobeniusPolynomial : F[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hG : minusOneGCD W ≠ 0 := by
    intro hzero
    unfold minusOneGCD at hzero
    exact hB ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivB : minusOneGCD W ∣ minusOneNumerator W := by
    unfold minusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : minusOneGCD W ∣ (frobeniusPolynomial : F[X]) ^ 2 := by
    unfold minusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (frobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact eval_frobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣ (frobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  by_cases hzero : (cubic W).eval x = 0
  · have hlinearB : X - C x ∣ minusOneNumerator W := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (minusOneNumerator W).eval x = 0
      rw [eval_minusOneNumerator, hzero]
      ring
    have hlinearL' : X - C x ∣ (frobeniusPolynomial : F[X]) ^ 2 := by
      exact hlinearL.trans ⟨frobeniusPolynomial, by ring⟩
    have hcommon : X - C x ∣ minusOneGCD W := by
      unfold minusOneGCD
      exact dvd_gcd hlinearB hlinearL'
    have hlower : 1 ≤ Polynomial.rootMultiplicity x (minusOneGCD W) := by
      rw [Polynomial.le_rootMultiplicity_iff hG]
      simpa using hcommon
    have hupper : Polynomial.rootMultiplicity x (minusOneGCD W) ≤ 1 := by
      calc
        Polynomial.rootMultiplicity x (minusOneGCD W) ≤
            Polynomial.rootMultiplicity x (minusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hB hGdivB x
        _ = 1 := rootMultiplicity_minusOneNumerator_eq_one
          hchar W hcard x hzero
    have hroot : Polynomial.rootMultiplicity x (minusOneGCD W) = 1 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot,
      squareFiber_natCard_eq_one W x hzero]
  · by_cases hsquare : IsSquare ((cubic W).eval x)
    · have hupper : Polynomial.rootMultiplicity x (minusOneGCD W) ≤ 0 := by
        calc
          Polynomial.rootMultiplicity x (minusOneGCD W) ≤
              Polynomial.rootMultiplicity x (minusOneNumerator W) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hB hGdivB x
          _ = 0 := rootMultiplicity_minusOneNumerator_eq_zero
            hchar W x hzero hsquare
      have hroot : Polynomial.rootMultiplicity x (minusOneGCD W) = 0 :=
        Nat.eq_zero_of_le_zero hupper
      rw [Polynomial.count_roots, hroot,
        squareFiber_natCard_eq_two hchar W x hzero hsquare]
    · have hcommon : (X - C x) ^ 2 ∣ minusOneGCD W := by
        unfold minusOneGCD
        exact dvd_gcd
          (sq_X_sub_C_dvd_minusOneNumerator hchar W x hsquare) hlinearLsq
      have hlower : 2 ≤ Polynomial.rootMultiplicity x (minusOneGCD W) :=
        (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
      have hrootL :
          Polynomial.rootMultiplicity x ((frobeniusPolynomial : F[X]) ^ 2) = 2 := by
        rw [← Polynomial.count_roots]
        exact count_roots_frobeniusPolynomial_sq x
      have hupper : Polynomial.rootMultiplicity x (minusOneGCD W) ≤ 2 := by
        calc
          Polynomial.rootMultiplicity x (minusOneGCD W) ≤
              Polynomial.rootMultiplicity x ((frobeniusPolynomial : F[X]) ^ 2) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
          _ = 2 := hrootL
      have hroot : Polynomial.rootMultiplicity x (minusOneGCD W) = 2 :=
        le_antisymm hupper hlower
      rw [Polynomial.count_roots, hroot,
        squareFiber_natCard_eq_zero W x hsquare]

private lemma squareFiber_natCard_le_two [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F) :
    Nat.card (squareFiber W x) ≤ 2 := by
  by_cases hzero : (cubic W).eval x = 0
  · rw [squareFiber_natCard_eq_one W x hzero]
    omega
  by_cases hsquare : IsSquare ((cubic W).eval x)
  · rw [squareFiber_natCard_eq_two hchar W x hzero hsquare]
  · rw [squareFiber_natCard_eq_zero W x hsquare]
    omega

private lemma frobeniusPolynomial_splits [Finite F] :
    (frobeniusPolynomial : F[X]).Splits := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold frobeniusPolynomial
  rw [Nat.card_eq_fintype_card, FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp

private lemma minusOneGCD_natDegree [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (minusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (squareFiber W x)) := by
  have hL : (frobeniusPolynomial : F[X]) ≠ 0 :=
    frobeniusPolynomial_ne_zero
  have hLsq : (frobeniusPolynomial : F[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hGdivL : minusOneGCD W ∣ (frobeniusPolynomial : F[X]) ^ 2 := by
    unfold minusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (minusOneGCD W).Splits :=
    (frobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (minusOneGCD W).roots) =
        (minusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (minusOneGCD W).roots) (by simp))
  calc
    (minusOneGCD W).natDegree = (minusOneGCD W).roots.card :=
      hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (minusOneGCD W).roots := hsum.symm
    _ = ∑ x : F, (2 - Nat.card (squareFiber W x)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact count_roots_minusOneGCD hchar W hcard x

private lemma minusOneGCD_natDegree_add_fiber_sum [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (minusOneGCD W).natDegree + ∑ x : F, Nat.card (squareFiber W x) =
      2 * Nat.card F := by
  rw [minusOneGCD_natDegree hchar W hcard]
  rw [← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (squareFiber W x) +
        Nat.card (squareFiber W x))) = ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (squareFiber_natCard_le_two hchar W x)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]

private lemma equation_iff_square (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 = (cubic W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharNeTwoNF,
    WeierstrassCurve.a₃_of_isCharNeTwoNF, zero_mul]
  simp only [cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp

private def affineSolutionsEquivSquareFibers (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, squareFiber W x where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (equation_iff_square W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (equation_iff_square W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl

private lemma pointCount_eq_fiber_sum [Fintype F]
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card (squareFiber W x)) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (affineSolutionsEquivSquareFibers W), Nat.card_sigma]

private lemma natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q)).natDegree =
      (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul :
      gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)

private lemma minusOneQuotient_natDegree [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (minusOneNumerator W / minusOneGCD W).natDegree =
      (∑ x : F, Nat.card (squareFiber W x)) + 1 := by
  have hB := minusOneNumerator_ne_zero hchar W hcard
  have hG : minusOneGCD W ≠ 0 := by
    intro hzero
    unfold minusOneGCD at hzero
    exact hB ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivB : minusOneGCD W ∣ minusOneNumerator W := by
    unfold minusOneGCD
    exact gcd_dvd_left _ _
  have hmulB :
      minusOneGCD W * (minusOneNumerator W / minusOneGCD W) =
        minusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivB
  have hquotB : minusOneNumerator W / minusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulB
    exact hB hmulB.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotB
  rw [hmulB, minusOneNumerator_natDegree hchar W hcard] at hdegreeProduct
  have hdegreeG := minusOneGCD_natDegree_add_fiber_sum hchar W hcard
  omega

private lemma num_natDegree_minusOneRat [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (minusOneNumerator W) /
        algebraMap F[X] (RatFunc F) (frobeniusPolynomial : F[X]) ^ 2)).natDegree =
      (∑ x : F, Nat.card (squareFiber W x)) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (frobeniusPolynomial : F[X]) 2]
  rw [natDegree_num_div _ _ (pow_ne_zero 2 frobeniusPolynomial_ne_zero)]
  exact minusOneQuotient_natDegree hchar W hcard

private lemma d_neg_one [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (hcard : Nat.card F ≠ 3) :
    d hchar W (-1) = Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hxy, hpoint⟩ := point_neg_one_eq_some hchar W
  unfold d
  rw [hpoint]
  change
    (RatFunc.num
      (paperX W
        ((twist W).toAffine.addX (pZeroX W) (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope (pZeroX W) (cubicRat W * RatFunc.X)
            ((twist W).toAffine.negY (pZeroX W) (pZeroY W))
            (cubicRat W ^ 2))))).natDegree = _
  rw [paperX_negPZero_add_Q hchar W]
  rw [num_natDegree_minusOneRat hchar W hcard]
  exact (pointCount_eq_fiber_sum W).symm

private def symmetricInput (f g : F[X]) : Fin 3 → F[X] :=
  ![X * f, X * g + f, g]

private def symmetricOutput (W : WeierstrassCurve F) (f g : F[X]) :
    Fin 3 → F[X] :=
  fun i ↦ MvPolynomial.eval (symmetricInput f g) ((W.map C).addSubMap i)

private lemma symmetricOutput_zero (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (f g : F[X]) :
    symmetricOutput W f g 0 =
      (X * f) ^ 2 - C (2 * W.a₄) * (X * f) * g -
        C (4 * W.a₆) * (X * g + f) * g -
          C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2 := by
  simp [symmetricOutput, symmetricInput, WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [C_ofNat]

private lemma symmetricOutput_one (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (f g : F[X]) :
    symmetricOutput W f g 1 =
      C 2 * (X * g + f) * (X * f) +
        C (4 * W.a₂) * (X * f) * g +
          C (2 * W.a₄) * (X * g + f) * g + C (4 * W.a₆) * g ^ 2 := by
  simp [symmetricOutput, symmetricInput, WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [C_ofNat]

private lemma symmetricOutput_two (W : WeierstrassCurve F)
    (f g : F[X]) :
    symmetricOutput W f g 2 = (X * g - f) ^ 2 := by
  simp [symmetricOutput, symmetricInput, WeierstrassCurve.addSubMap]
  ring

private lemma primitive_symmetricOutput (W : WeierstrassCurve F)
    [W.IsElliptic] {f g : F[X]} (hfg : IsCoprime f g)
    (hh : X * g - f ≠ 0) :
    PrimitiveTriple (symmetricOutput W f g 0)
      (symmetricOutput W f g 1) (symmetricOutput W f g 2) := by
  apply primitiveTriple_of_no_common_irreducible
  · rw [symmetricOutput_two]
    exact pow_ne_zero 2 hh
  · intro p hp hp0 hp1 hp2
    have hout : ∀ i : Fin 3, p ∣ symmetricOutput W f g i := by
      intro i
      fin_cases i
      · exact hp0
      · exact hp1
      · exact hp2
    have hinPow (i : Fin 3) : p ∣ symmetricInput f g i ^ 4 := by
      rw [← (W.map C).addSubMapCoeff_condition (symmetricInput f g) i]
      apply Finset.dvd_sum
      intro j _
      exact (hout j).mul_left _
    have hin (i : Fin 3) : p ∣ symmetricInput f g i :=
      hp.prime.dvd_of_dvd_pow (hinPow i)
    have hpg : p ∣ g := by simpa [symmetricInput] using hin 2
    have hpf : p ∣ f := by
      have hdiff := (hin 1).sub (hpg.mul_left X)
      simpa [symmetricInput] using hdiff
    exact hp.not_isUnit (hfg.isUnit_of_dvd' hpf hpg)

private lemma symmetricOutput_zero_natDegree (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] {f g : F[X]} (hf : f ≠ 0)
    (hdegree : g.natDegree < f.natDegree) :
    (symmetricOutput W f g 0).natDegree = 2 * f.natDegree + 2 := by
  let t₁ := C (2 * W.a₄) * (X * f) * g
  let t₂ := C (4 * W.a₆) * (X * g + f) * g
  let t₃ := C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2
  let remainder := t₁ + t₂ + t₃
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hXg : (X * g).natDegree ≤ f.natDegree := by
    calc
      (X * g).natDegree ≤ X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ f.natDegree := by rw [Polynomial.natDegree_X]; omega
  have hXgAdd : (X * g + f).natDegree ≤ f.natDegree :=
    (Polynomial.natDegree_add_le (X * g) f).trans (max_le hXg le_rfl)
  have ht₁ : t₁.natDegree ≤ 2 * f.natDegree := by
    dsimp only [t₁]
    calc
      (C (2 * W.a₄) * (X * f) * g).natDegree ≤
          (C (2 * W.a₄) * (X * f)).natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (X * f).natDegree + g.natDegree :=
        Nat.add_le_add_right
          (Polynomial.natDegree_C_mul_le (2 * W.a₄) (X * f)) g.natDegree
      _ ≤ 2 * f.natDegree := by rw [hXf]; omega
  have ht₂ : t₂.natDegree ≤ 2 * f.natDegree := by
    dsimp only [t₂]
    calc
      (C (4 * W.a₆) * (X * g + f) * g).natDegree ≤
          (C (4 * W.a₆) * (X * g + f)).natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (X * g + f).natDegree + g.natDegree :=
        Nat.add_le_add_right
          (Polynomial.natDegree_C_mul_le (4 * W.a₆) (X * g + f)) g.natDegree
      _ ≤ 2 * f.natDegree := by omega
  have ht₃ : t₃.natDegree ≤ 2 * f.natDegree := by
    dsimp only [t₃]
    calc
      (C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2).natDegree ≤
          (g ^ 2).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
      _ ≤ 2 * f.natDegree := by omega
  have hremainder : remainder.natDegree ≤ 2 * f.natDegree := by
    dsimp only [remainder]
    exact (Polynomial.natDegree_add_le (t₁ + t₂) t₃).trans
      (max_le
        ((Polynomial.natDegree_add_le t₁ t₂).trans (max_le ht₁ ht₂)) ht₃)
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  rw [symmetricOutput_zero]
  have heq :
      (X * f) ^ 2 - C (2 * W.a₄) * (X * f) * g -
          C (4 * W.a₆) * (X * g + f) * g -
            C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2 =
        (X * f) ^ 2 - remainder := by
    dsimp only [remainder, t₁, t₂, t₃]
    ring
  rw [heq]
  calc
    ((X * f) ^ 2 - remainder).natDegree = ((X * f) ^ 2).natDegree := by
      apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      rw [hmain]
      omega
    _ = 2 * f.natDegree + 2 := hmain

private def additionCommon (W : WeierstrassCurve F) (r : RatFunc F) : RatFunc F :=
  (RatFunc.X + r) * (RatFunc.C W.a₄ + RatFunc.X * r) +
    2 * (RatFunc.C W.a₂ * RatFunc.X * r + RatFunc.C W.a₆)

private def symmetricFirstRat (W : WeierstrassCurve F)
    (r : RatFunc F) : RatFunc F :=
  (RatFunc.X * r - RatFunc.C W.a₄) ^ 2 -
    4 * RatFunc.C W.a₆ * (RatFunc.X + RatFunc.C W.a₂ + r)

private def symmetricSecondRat (W : WeierstrassCurve F)
    (r : RatFunc F) : RatFunc F :=
  2 * additionCommon W r

private def symmetricDenominatorRat (r : RatFunc F) : RatFunc F :=
  (RatFunc.X - r) ^ 2

private lemma addition_product_identity (W : WeierstrassCurve F)
    {r s : RatFunc F}
    (heq : cubicRat W * s ^ 2 =
      r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
        RatFunc.C W.a₆) :
    (additionCommon W r - 2 * cubicRat W * s) *
        (additionCommon W r + 2 * cubicRat W * s) =
      symmetricDenominatorRat r * symmetricFirstRat W r := by
  have hsquare :
      (cubicRat W * s) ^ 2 =
        cubicRat W *
          (r ^ 3 + RatFunc.C W.a₂ * r ^ 2 +
            RatFunc.C W.a₄ * r + RatFunc.C W.a₆) := by
    calc
      (cubicRat W * s) ^ 2 = cubicRat W * (cubicRat W * s ^ 2) := by ring
      _ = _ := by rw [heq]
  have hproduct := product_formula
    (RatFunc.C W.a₂) (RatFunc.C W.a₄) (RatFunc.C W.a₆)
      RatFunc.X r 1
  rw [cubicRat_eq] at hsquare
  dsimp only at hproduct
  unfold additionCommon symmetricDenominatorRat symmetricFirstRat
  rw [cubicRat_eq W]
  calc
    _ = ((RatFunc.X + r) * (RatFunc.C W.a₄ + RatFunc.X * r) +
          2 * (RatFunc.C W.a₂ * RatFunc.X * r + RatFunc.C W.a₆)) ^ 2 -
        4 * ((RatFunc.X ^ 3 + RatFunc.C W.a₂ * RatFunc.X ^ 2 +
          RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆) * s) ^ 2 := by ring
    _ = _ := by
      rw [hsquare]
      linear_combination hproduct

private lemma algebraMap_symmetricOutput_zero (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (r : RatFunc F) :
    algebraMap F[X] (RatFunc F)
        (symmetricOutput W r.num r.denom 0) =
      algebraMap F[X] (RatFunc F) r.denom ^ 2 * symmetricFirstRat W r := by
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hr := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  rw [symmetricOutput_zero]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [hr]
  unfold symmetricFirstRat
  ring

private lemma algebraMap_symmetricOutput_one (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (r : RatFunc F) :
    algebraMap F[X] (RatFunc F)
        (symmetricOutput W r.num r.denom 1) =
      algebraMap F[X] (RatFunc F) r.denom ^ 2 * symmetricSecondRat W r := by
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hr := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  rw [symmetricOutput_one]
  simp only [map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [hr]
  unfold symmetricSecondRat additionCommon
  ring

private lemma algebraMap_symmetricOutput_two (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F)
        (symmetricOutput W r.num r.denom 2) =
      algebraMap F[X] (RatFunc F) r.denom ^ 2 * symmetricDenominatorRat r := by
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hr := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  rw [symmetricOutput_two]
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X]
  rw [hr]
  unfold symmetricDenominatorRat
  ring

private lemma symmetricOutput_zero_ratio (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 0) /
        algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 2) =
      symmetricFirstRat W r / symmetricDenominatorRat r := by
  rw [algebraMap_symmetricOutput_zero, algebraMap_symmetricOutput_two]
  field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)]

private lemma symmetricOutput_one_ratio (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 1) /
        algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 2) =
      symmetricSecondRat W r / symmetricDenominatorRat r := by
  rw [algebraMap_symmetricOutput_one, algebraMap_symmetricOutput_two]
  field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)]

private lemma symmetricOutput_pair_product (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] {r s : RatFunc F}
    (heq : cubicRat W * s ^ 2 =
      r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X - r ≠ 0) :
    algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 0) /
        algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 2) =
      (additionCommon W r - 2 * cubicRat W * s) /
          (RatFunc.X - r) ^ 2 *
        ((additionCommon W r + 2 * cubicRat W * s) /
          (RatFunc.X - r) ^ 2) := by
  rw [symmetricOutput_zero_ratio]
  unfold symmetricDenominatorRat
  have hproduct := addition_product_identity W heq
  unfold symmetricDenominatorRat at hproduct
  field_simp [hdiff]
  linear_combination -hproduct

private lemma symmetricOutput_pair_sum (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (r s : RatFunc F) (hdiff : RatFunc.X - r ≠ 0) :
    algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 1) /
        algebraMap F[X] (RatFunc F) (symmetricOutput W r.num r.denom 2) =
      (additionCommon W r - 2 * cubicRat W * s) /
          (RatFunc.X - r) ^ 2 +
        (additionCommon W r + 2 * cubicRat W * s) /
          (RatFunc.X - r) ^ 2 := by
  rw [symmetricOutput_one_ratio]
  unfold symmetricSecondRat symmetricDenominatorRat
  field_simp [hdiff]
  unfold additionCommon
  ring

private lemma paperY_negY (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (x y : RatFunc F) :
    paperY W ((twist W).toAffine.negY x y) = -paperY W y := by
  simp only [WeierstrassCurve.Affine.negY, twist, zero_mul, sub_zero]
  unfold paperY
  ring

private lemma paperX_addX_Q_common (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (twist W).toAffine.Nonsingular x y)
    (hx : x ≠ cubicRat W * RatFunc.X) :
    paperX W
        ((twist W).toAffine.addX x (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope x (cubicRat W * RatFunc.X) y
            (cubicRat W ^ 2))) =
      (additionCommon W (paperX W x) -
          2 * cubicRat W * paperY W y) /
        (RatFunc.X - paperX W x) ^ 2 := by
  rw [paperX_addX_Q_canceled W hxy hx]
  rfl

private lemma paperX_neg_addX_Q_common (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (twist W).toAffine.Nonsingular x y)
    (hx : x ≠ cubicRat W * RatFunc.X) :
    paperX W
        ((twist W).toAffine.addX x (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope x (cubicRat W * RatFunc.X)
            ((twist W).toAffine.negY x y) (cubicRat W ^ 2))) =
      (additionCommon W (paperX W x) +
          2 * cubicRat W * paperY W y) /
        (RatFunc.X - paperX W x) ^ 2 := by
  have hneg : (twist W).toAffine.Nonsingular x
      ((twist W).toAffine.negY x y) :=
    ((twist W).toAffine.nonsingular_neg x y).mpr hxy
  rw [paperX_addX_Q_common W hneg hx]
  rw [paperY_negY]
  ring

private def addQX (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (x y : RatFunc F) : RatFunc F :=
  (twist W).toAffine.addX x (cubicRat W * RatFunc.X)
    ((twist W).toAffine.slope x (cubicRat W * RatFunc.X) y
      (cubicRat W ^ 2))

private def subQX (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (x y : RatFunc F) : RatFunc F :=
  (twist W).toAffine.addX x (cubicRat W * RatFunc.X)
    ((twist W).toAffine.slope x (cubicRat W * RatFunc.X)
      ((twist W).toAffine.negY x y) (cubicRat W ^ 2))

private lemma X_sub_paperX_ne_zero (W : WeierstrassCurve F)
    {x : RatFunc F} (hx : x ≠ cubicRat W * RatFunc.X) :
    RatFunc.X - paperX W x ≠ 0 := by
  intro hzero
  apply hx
  have hpaper : paperX W x = RatFunc.X := by
    exact (sub_eq_zero.mp hzero).symm
  unfold paperX at hpaper
  calc
    x = RatFunc.X * cubicRat W :=
      (div_eq_iff (cubicRat_ne_zero W)).mp hpaper
    _ = cubicRat W * RatFunc.X := by ring

private lemma X_mul_denom_sub_num_ne_zero {r : RatFunc F}
    (h : RatFunc.X - r ≠ 0) : X * r.denom - r.num ≠ 0 := by
  intro hzero
  apply h
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  have hmap := congrArg (algebraMap F[X] (RatFunc F)) hzero
  simp only [map_sub, map_mul, map_zero, RatFunc.algebraMap_X] at hmap
  rw [hnum] at hmap
  apply (mul_eq_zero.mp ?_).resolve_right hden
  linear_combination hmap

private lemma ratFunc_ne_zero_of_num_degree_gt {r : RatFunc F}
    (hdegree : r.denom.natDegree < r.num.natDegree) : r ≠ 0 := by
  intro hzero
  rw [hzero] at hdegree
  simp at hdegree

private lemma four_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) :
    (4 : F) ≠ 0 := by
  have htwo := two_ne_zero_of_ringChar_ne_two (F := F) hchar
  intro hfour
  have hmul : (2 : F) * 2 = 0 := by
    calc
      (2 : F) * 2 = 4 := by norm_num
      _ = 0 := hfour
  rcases mul_eq_zero.mp hmul with hzero | hzero
  · exact htwo hzero
  · exact htwo hzero

private lemma Q_y_ne_negY [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    cubicRat W ^ 2 ≠
      (twist W).toAffine.negY (cubicRat W * RatFunc.X) (cubicRat W ^ 2) := by
  simp only [WeierstrassCurve.Affine.negY, twist, zero_mul, sub_zero]
  intro hneg
  have htwoF := two_ne_zero_of_ringChar_ne_two (F := F) hchar
  have htwo : (2 : RatFunc F) ≠ 0 := by
    intro hzero
    apply htwoF
    apply RatFunc.C_injective
    simpa only [map_ofNat, map_zero] using hzero
  have hsum : (2 : RatFunc F) * cubicRat W ^ 2 = 0 := by
    linear_combination hneg
  rcases mul_eq_zero.mp hsum with htwoZero | hcubicZero
  · exact htwo htwoZero
  · exact cubicRat_ne_zero W (sq_eq_zero_iff.mp hcubicZero)

private lemma paperX_doubleQ [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    paperX W
        ((twist W).toAffine.addX (cubicRat W * RatFunc.X)
          (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope (cubicRat W * RatFunc.X)
            (cubicRat W * RatFunc.X) (cubicRat W ^ 2) (cubicRat W ^ 2))) =
      algebraMap F[X] (RatFunc F) (duplicationNumerator W) /
        (4 * cubicRat W) := by
  have hnum :
      (cubicRat W * RatFunc.X) ^ 4 -
          (twist W).toAffine.b₄ * (cubicRat W * RatFunc.X) ^ 2 -
          2 * (twist W).toAffine.b₆ * (cubicRat W * RatFunc.X) -
          (twist W).toAffine.b₈ =
        cubicRat W ^ 4 *
          algebraMap F[X] (RatFunc F) (duplicationNumerator W) := by
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, twist]
    simp only [duplicationNumerator, map_add, map_sub, map_mul, map_pow,
      map_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    ring
  have hden :
      4 * (cubicRat W * RatFunc.X) ^ 3 +
          (twist W).toAffine.b₂ * (cubicRat W * RatFunc.X) ^ 2 +
          2 * (twist W).toAffine.b₄ * (cubicRat W * RatFunc.X) +
          (twist W).toAffine.b₆ =
        4 * cubicRat W ^ 4 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, twist]
    rw [cubicRat_eq W]
    ring
  have hfourRat : (4 : RatFunc F) ≠ 0 := by
    intro hzero
    apply four_ne_zero_of_ringChar_ne_two (F := F) hchar
    apply RatFunc.C_injective
    simpa only [map_ofNat, map_zero] using hzero
  rw [(twist W).toAffine.addX_self_of_Y_ne (q_equation W)
    (Q_y_ne_negY hchar W)]
  rw [hnum, hden]
  unfold paperX
  field_simp [cubicRat_ne_zero W, hfourRat]

private lemma duplicationNumerator_natDegree (W : WeierstrassCurve F) :
    (duplicationNumerator W).natDegree = 4 := by
  unfold duplicationNumerator
  compute_degree <;> norm_num

private lemma natDegree_num_div_of_isCoprime (p q : F[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) q)).natDegree = p.natDegree := by
  rw [natDegree_num_div p q hq]
  have hgUnit : IsUnit (gcd p q) :=
    hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hg : gcd p q ≠ 0 := hgUnit.ne_zero
  have hmul : gcd p q * (p / gcd p q) = p :=
    EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hquot : p / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hp hmul.symm
  have hdegree := Polynomial.natDegree_mul hg hquot
  rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hgUnit, zero_add] at hdegree
  exact hdegree.symm

private lemma num_natDegree_doubleQ [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (duplicationNumerator W) /
        (4 * cubicRat W))).natDegree = 4 := by
  have hfour := four_ne_zero_of_ringChar_ne_two (F := F) hchar
  have hCfour : C (4 : F) ≠ 0 := Polynomial.C_ne_zero.mpr hfour
  have hden : C (4 : F) * cubic W ≠ 0 :=
    mul_ne_zero hCfour (cubic_ne_zero W)
  have hcopFour : IsCoprime (duplicationNumerator W) (C (4 : F)) := by
    refine ⟨0, C (4 : F)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hfour, C_1]
  have hcop :
      IsCoprime (duplicationNumerator W) (C (4 : F) * cubic W) :=
    hcopFour.mul_right (isCoprime_cubic_duplicationNumerator W).symm
  have hmapDen :
      (4 : RatFunc F) * cubicRat W =
        algebraMap F[X] (RatFunc F) (C (4 : F) * cubic W) := by
    rw [map_mul, RatFunc.algebraMap_C]
    change (4 : RatFunc F) * cubicRat W = RatFunc.C (4 : F) * cubicRat W
    congr 1
    simp only [map_ofNat]
  rw [hmapDen]
  rw [natDegree_num_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := duplicationNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    hden hcop]
  exact duplicationNumerator_natDegree W

private lemma d_eq_one_of_point_eq_Q [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : point hchar W n = Q W) : d hchar W n = 1 := by
  have hQ : (twist W).toAffine.Nonsingular
      (cubicRat W * RatFunc.X) (cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (q_equation W)
  unfold d
  rw [hn]
  change (RatFunc.num (paperX W (cubicRat W * RatFunc.X))).natDegree = 1
  rw [paperX_Q_coordinate]
  change
    (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

private lemma d_eq_one_of_point_eq_neg_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : point hchar W n = -Q W) : d hchar W n = 1 := by
  have hQ : (twist W).toAffine.Nonsingular
      (cubicRat W * RatFunc.X) (cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (q_equation W)
  unfold d
  rw [hn]
  rw [show Q W = .some (cubicRat W * RatFunc.X) (cubicRat W ^ 2) hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num (paperX W (cubicRat W * RatFunc.X))).natDegree = 1
  rw [paperX_Q_coordinate]
  change
    (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

private lemma d_eq_four_of_point_eq_two_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : point hchar W n = Q W + Q W) : d hchar W n = 4 := by
  have hQ : (twist W).toAffine.Nonsingular
      (cubicRat W * RatFunc.X) (cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (q_equation W)
  unfold d
  rw [hn]
  rw [show Q W = .some (cubicRat W * RatFunc.X) (cubicRat W ^ 2) hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (Q_y_ne_negY hchar W)]
  change
    (RatFunc.num
      (paperX W
        ((twist W).toAffine.addX (cubicRat W * RatFunc.X)
          (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope (cubicRat W * RatFunc.X)
            (cubicRat W * RatFunc.X) (cubicRat W ^ 2)
            (cubicRat W ^ 2))))).natDegree = 4
  rw [paperX_doubleQ hchar W, num_natDegree_doubleQ hchar W]

private lemma d_eq_four_of_point_eq_neg_two_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : point hchar W n = -(Q W + Q W)) :
    d hchar W n = 4 := by
  have hQ : (twist W).toAffine.Nonsingular
      (cubicRat W * RatFunc.X) (cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (q_equation W)
  unfold d
  rw [hn]
  rw [show Q W = .some (cubicRat W * RatFunc.X) (cubicRat W ^ 2) hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (Q_y_ne_negY hchar W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      (paperX W
        ((twist W).toAffine.addX (cubicRat W * RatFunc.X)
          (cubicRat W * RatFunc.X)
          ((twist W).toAffine.slope (cubicRat W * RatFunc.X)
            (cubicRat W * RatFunc.X) (cubicRat W ^ 2)
            (cubicRat W ^ 2))))).natDegree = 4
  rw [paperX_doubleQ hchar W, num_natDegree_doubleQ hchar W]

private lemma point_sub_one [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
    point hchar W (n - 1) = point hchar W n - Q W := by
  have hstep := point_add_one hchar W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel

private lemma generic_neighbor_degree_identity (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (twist W).toAffine.Nonsingular x y}
    {hMinus : (twist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (twist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ cubicRat W * RatFunc.X)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (twist W).toAffine.Point) + Q W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (twist W).toAffine.Point) - Q W)
    (hdegree : (paperX W x).denom.natDegree <
      (paperX W x).num.natDegree)
    (hdegreeMinus : (paperX W xMinus).denom.natDegree <
      (paperX W xMinus).num.natDegree)
    (hdegreePlus : (paperX W xPlus).denom.natDegree <
      (paperX W xPlus).num.natDegree) :
    (paperX W xMinus).num.natDegree +
        (paperX W xPlus).num.natDegree =
      2 * (paperX W x).num.natDegree + 2 := by
  have hQ : (twist W).toAffine.Nonsingular
      (cubicRat W * RatFunc.X) (cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (q_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (twist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus = addQX W x y := by
    exact hplusEq.1
  have hneg : (twist W).toAffine.Nonsingular x
      ((twist W).toAffine.negY x y) :=
    ((twist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (twist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (twist W).toAffine.Point) - Q W =
    -(-(.some x y hxy : (twist W).toAffine.Point) + Q W) by abel] at hminusEq
  rw [show Q W = .some (cubicRat W * RatFunc.X) (cubicRat W ^ 2) hQ from rfl]
    at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus = subQX W x y := by
    exact hminusEq.1
  have hrPlus :
      paperX W xPlus =
        (additionCommon W (paperX W x) -
            2 * cubicRat W * paperY W y) /
          (RatFunc.X - paperX W x) ^ 2 := by
    rw [hxPlus]
    exact paperX_addX_Q_common W hxy hxQ
  have hrMinus :
      paperX W xMinus =
        (additionCommon W (paperX W x) +
            2 * cubicRat W * paperY W y) /
          (RatFunc.X - paperX W x) ^ 2 := by
    rw [hxMinus]
    exact paperX_neg_addX_Q_common W hxy hxQ
  have heq := paper_coordinates_equation W hxy
  have hdiff := X_sub_paperX_ne_zero W hxQ
  have hprod := symmetricOutput_pair_product W heq hdiff
  have hsum := symmetricOutput_pair_sum W (paperX W x) (paperY W y) hdiff
  rw [← hrPlus, ← hrMinus] at hprod hsum
  have hprod' :
      algebraMap F[X] (RatFunc F)
          (symmetricOutput W (paperX W x).num (paperX W x).denom 0) /
        algebraMap F[X] (RatFunc F)
          (symmetricOutput W (paperX W x).num (paperX W x).denom 2) =
        paperX W xMinus * paperX W xPlus := by
    simpa only [mul_comm] using hprod
  have hsum' :
      algebraMap F[X] (RatFunc F)
          (symmetricOutput W (paperX W x).num (paperX W x).denom 1) /
        algebraMap F[X] (RatFunc F)
          (symmetricOutput W (paperX W x).num (paperX W x).denom 2) =
        paperX W xMinus + paperX W xPlus := by
    simpa only [add_comm] using hsum
  have hpoly : X * (paperX W x).denom - (paperX W x).num ≠ 0 :=
    X_mul_denom_sub_num_ne_zero hdiff
  have hprimitive := primitive_symmetricOutput W
    (RatFunc.isCoprime_num_denom (paperX W x)) hpoly
  have hout2 :
      symmetricOutput W (paperX W x).num (paperX W x).denom 2 ≠ 0 := by
    rw [symmetricOutput_two]
    exact pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout2
    (ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod' hsum'
  have hcenter := symmetricOutput_zero_natDegree W
    (RatFunc.num_ne_zero (ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega

private lemma d_recurrence [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (n : ℤ) :
    d hchar W (n - 1) + d hchar W (n + 1) = 2 * d hchar W n + 2 := by
  cases hn : point hchar W n with
  | zero =>
      have hplus := point_add_one hchar W n
      have hminus := point_sub_one hchar W n
      rw [hn] at hplus hminus
      have hplusQ : point hchar W (n + 1) = Q W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : point hchar W (n - 1) = -Q W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := d_eq_one_of_point_eq_Q hchar W hplusQ
      have hdMinus := d_eq_one_of_point_eq_neg_Q hchar W hminusQ
      have hd : d hchar W n = 0 := by simp [d, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : point hchar W (n - 1) with
      | zero =>
          have hsub := point_sub_one hchar W n
          rw [hn, hminusPoint] at hsub
          have hnQ : point hchar W n = Q W := by
            have hxyQ :
                (.some x y hxy : (twist W).toAffine.Point) = Q W :=
              sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := point_add_one hchar W n
          rw [hnQ] at hplus
          have hd := d_eq_one_of_point_eq_Q hchar W hnQ
          have hdPlus := d_eq_four_of_point_eq_two_Q hchar W hplus
          have hdMinus : d hchar W (n - 1) = 0 := by
            simp [d, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : point hchar W (n + 1) with
          | zero =>
              have hadd := point_add_one hchar W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : point hchar W n = -Q W := by
                have htranslated := congrArg
                  (fun P : (twist W).toAffine.Point ↦ P - Q W) hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (twist W).toAffine.Point) = -Q W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := point_sub_one hchar W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  point hchar W (n - 1) = -(Q W + Q W) := by
                calc
                  point hchar W (n - 1) = -Q W - Q W := hminus
                  _ = -(Q W + Q W) := by abel
              have hd := d_eq_one_of_point_eq_neg_Q hchar W hnNegQ
              have hdMinus :=
                d_eq_four_of_point_eq_neg_two_Q hchar W hminusNegTwo
              have hdPlus : d hchar W (n + 1) = 0 := by
                simp [d, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := point_add_one hchar W n
              have hminus := point_sub_one hchar W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (twist W).toAffine.Point) ≠ Q W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (twist W).toAffine.Point) ≠ -Q W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (twist W).toAffine.Nonsingular
                  (cubicRat W * RatFunc.X) (cubicRat W ^ 2) :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (q_equation W)
              have hxQ : x ≠ cubicRat W * RatFunc.X := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show Q W = .some (cubicRat W * RatFunc.X)
                    (cubicRat W ^ 2) hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show Q W = .some (cubicRat W * RatFunc.X)
                    (cubicRat W ^ 2) hQ from rfl]
                  exact heq
              have hdegree :=
                num_natDegree_gt_denom_natDegree hchar W hn
              have hdegreeMinus :=
                num_natDegree_gt_denom_natDegree
                  hchar W hminusPoint
              have hdegreePlus :=
                num_natDegree_gt_denom_natDegree
                  hchar W hplusPoint
              have hgeneric := generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [d, hn, hminusPoint, hplusPoint, paperX] using hgeneric

private lemma ringChar_ne_two (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : ringChar F ≠ 2 := by
  intro hchar
  let _ : CharP F 2 := ringChar.of_eq hchar
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h16 : (16 : F) = 0 := by
    calc
      (16 : F) = (2 : F) * 8 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have h64 : (64 : F) = 0 := by
    calc
      (64 : F) = (2 : F) * 32 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have h288 : (288 : F) = 0 := by
    calc
      (288 : F) = (2 : F) * 144 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have h432 : (432 : F) = 0 := by
    calc
      (432 : F) = (2 : F) * 216 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have hdelta : W.Δ = 0 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF, h16, h64, h288, h432]
    ring
  rw [← W.coe_Δ'] at hdelta
  exact Units.ne_zero W.Δ' hdelta

private lemma degreeDataAtThree_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 7) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 3 N) := by
  let a : ℤ := 4 - N
  have hNpos : (1 : ℤ) ≤ N := by exact_mod_cast hpos
  have hNle : (N : ℤ) ≤ 7 := by exact_mod_cast hle
  have hdisc : a ^ 2 ≤ 9 := by
    dsimp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNpos) (sub_nonneg.mpr hNle)]
  refine ⟨MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData.ofQuadratic
    3 N a (by simp [a]) ?_ ?_⟩
  · intro n
    norm_num
    nlinarith [sq_nonneg (2 * n + a)]
  · intro n hn _
    norm_num at hn
    nlinarith [sq_nonneg (2 * n + a)]

/-- Over the three-element field, the elementary two-points-per-fiber bound supplies Manin degree
data for every Weierstrass equation. -/
theorem manin_degree_data_of_card_eq_three [Finite F] (hF : Nat.card F = 3)
    (W : WeierstrassCurve F) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using degreeDataAtThree_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)

/-- Manin's numerator-degree sequence in odd characteristic has the initial values, recurrence,
and zero separation needed for the Hasse bound. -/
theorem manin_degree_data_of_isCharNeTwoNF [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  by_cases hF : Nat.card F = 3
  · exact manin_degree_data_of_card_eq_three hF W
  · exact ⟨{
      d := d (ringChar_ne_two W) W
      zero := d_zero (ringChar_ne_two W) W
      negOne := d_neg_one (ringChar_ne_two W) W hF
      recurrence := d_recurrence (ringChar_ne_two W) W
      noAdjacentZeros := noAdjacentZeros (ringChar_ne_two W) W }⟩

/-- Hasse's bound for an elliptic Weierstrass equation in odd-characteristic normal form. -/
theorem hasse_bound_of_isCharNeTwoNF [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) :=
  (Classical.choice (manin_degree_data_of_isCharNeTwoNF W)).hasse_bound

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/ManinTwist.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/ManinTwistCharTwo.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-
# Manin's elementary proof in characteristic two

This file packages the ordinary and supersingular normal-form cases, following
Chahal--Soomro--Top, *Rocky Mountain J. Math.* 44 (2014).
-/

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

noncomputable section

open Polynomial
open scoped CharTwo
open MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

universe u

variable {F : Type u} [Field F]

private lemma ratFunc_ne_zero_of_num_degree_gt {r : RatFunc F}
    (hdegree : r.denom.natDegree < r.num.natDegree) : r ≠ 0 := by
  intro hzero
  rw [hzero] at hdegree
  simp at hdegree

private lemma intDegree_pow {x : RatFunc F} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

private lemma intDegree_pow_le_zero {x : RatFunc F} (hx : x.intDegree ≤ 0)
    (n : ℕ) : (x ^ n).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · cases n <;> simp [hx0]
  rw [intDegree_pow hx0]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx

private lemma intDegree_add_le_of_le {x y : RatFunc F} {m : ℤ}
    (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m) :
    (x + y).intDegree ≤ m := by
  by_cases hxy : x + y = 0
  · simp [hxy, hm]
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)

private lemma intDegree_mul_le_of_le {x y : RatFunc F} {m n : ℤ}
    (hmn : 0 ≤ m + n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
    (x * y).intDegree ≤ m + n := by
  by_cases hx0 : x = 0
  · simp [hx0, hmn]
  by_cases hy0 : y = 0
  · simp [hy0, hmn]
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add hx hy

private lemma intDegree_add_eq_left_of_lt {x y : RatFunc F}
    (hx0 : x ≠ 0) (hdegree : y.intDegree < x.intDegree) :
    (x + y).intDegree = x.intDegree := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hsum0 : x + y ≠ 0 := by
    intro hzero
    have hxy : x = -y := by linear_combination hzero
    have hdegrees := congrArg RatFunc.intDegree hxy
    rw [RatFunc.intDegree_neg] at hdegrees
    omega
  apply le_antisymm
  · exact (RatFunc.intDegree_add_le hy0 hsum0).trans
      (max_le le_rfl hdegree.le)
  · have hneg : -y ≠ 0 := neg_ne_zero.mpr hy0
    have hrecover : (x + y) + -y = x := by ring
    have hrecover0 : (x + y) + -y ≠ 0 := by rw [hrecover]; exact hx0
    have hbound := RatFunc.intDegree_add_le hneg hrecover0
    rw [hrecover, RatFunc.intDegree_neg] at hbound
    by_contra hnot
    have hlt : (x + y).intDegree < x.intDegree := lt_of_not_ge hnot
    omega

private def quadraticDegree (q : ℕ) (a n : ℤ) : ℤ :=
  n ^ 2 + a * n + q

private def nonnegativeQuadraticDegreeData (q N : ℕ) (a : ℤ)
    (ha : a = (q : ℤ) + 1 - (N : ℤ))
    (hnonneg : ∀ n, 0 ≤ quadraticDegree q a n)
    (hnoAdjacent : ∀ n, quadraticDegree q a n = 0 →
      quadraticDegree q a (n + 1) = 0 → False) :
    MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N :=
  MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData.ofQuadratic q N a ha
    (by simpa only [quadraticDegree] using hnonneg)
    (by simpa only [quadraticDegree] using hnoAdjacent)

private def positiveQuadraticDegreeData (q N : ℕ) (a : ℤ)
    (ha : a = (q : ℤ) + 1 - (N : ℤ)) (hpos : ∀ n, 0 < quadraticDegree q a n) :
    MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N :=
  nonnegativeQuadraticDegreeData q N a ha (fun n ↦ (hpos n).le)
    (fun n hn _ ↦ by nlinarith [hpos n])

private lemma degreeDataAtTwo_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 5) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 2 N) := by
  have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨positiveQuadraticDegreeData 2 1 2 (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (n + 1)])⟩
  · exact ⟨positiveQuadraticDegreeData 2 2 1 (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (2 * n + 1)])⟩
  · exact ⟨positiveQuadraticDegreeData 2 3 0 (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg n])⟩
  · exact ⟨positiveQuadraticDegreeData 2 4 (-1) (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (2 * n - 1)])⟩
  · exact ⟨positiveQuadraticDegreeData 2 5 (-2) (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (n - 1)])⟩

private lemma degreeDataAtFour_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 9) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 4 N) := by
  let a : ℤ := 5 - N
  have hNpos : (1 : ℤ) ≤ N := by exact_mod_cast hpos
  have hNle : (N : ℤ) ≤ 9 := by exact_mod_cast hle
  have hdisc : a ^ 2 ≤ 16 := by
    dsimp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNpos) (sub_nonneg.mpr hNle)]
  refine ⟨nonnegativeQuadraticDegreeData 4 N a (by simp [a]) ?_ ?_⟩
  · intro n
    norm_num [quadraticDegree]
    nlinarith [sq_nonneg (2 * n + a)]
  · intro n hn hn1
    norm_num [quadraticDegree] at hn hn1
    nlinarith [sq_nonneg (2 * n + a)]

/-- Over the two-element field, the elementary cardinality bound already supplies Manin degree
data for every Weierstrass equation. -/
theorem manin_degree_data_of_card_eq_two [Finite F] (hF : Nat.card F = 2)
    (W : WeierstrassCurve F) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using degreeDataAtTwo_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)

/-- Over the four-element field, the elementary two-points-per-fiber bound supplies Manin degree
data for every Weierstrass equation. -/
theorem manin_degree_data_of_card_eq_four [Finite F] (hF : Nat.card F = 4)
    (W : WeierstrassCurve F) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using degreeDataAtFour_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)

private def frobeniusTail (h k : F[X]) : ℕ → F[X]
  | 0 => 0
  | e + 1 => frobeniusTail h k e ^ 2 + k ^ (2 ^ (e + 1) - 2) * h

private lemma frobeniusTail_identity [CharP F 2] (h k : F[X]) (e : ℕ) :
    frobeniusTail h k e ^ 2 + k ^ (2 ^ e) * frobeniusTail h k e =
      h ^ (2 ^ e) + k ^ (2 * (2 ^ e - 1)) * h := by
  induction e with
  | zero => simp [frobeniusTail, CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hsq := congrArg (fun p : F[X] ↦ p ^ 2) ih
      rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow] at hsq
      have hB4 : (frobeniusTail h k e ^ 2) ^ 2 = frobeniusTail h k e ^ 4 := by
        ring
      have hk2q : (k ^ (2 ^ e)) ^ 2 = k ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hh2q : (h ^ (2 ^ e)) ^ 2 = h ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hk4q : (k ^ (2 * (2 ^ e - 1))) ^ 2 = k ^ (4 * q - 4) := by
        rw [← pow_mul]
        congr 1
        dsimp [q]
        omega
      rw [hB4, hk2q, hh2q, hk4q] at hsq
      have hsq' :
          frobeniusTail h k e ^ 4 + k ^ (2 * q) * frobeniusTail h k e ^ 2 =
            h ^ (2 * q) + k ^ (4 * q - 4) * h ^ 2 := hsq
      rw [frobeniusTail, hq, CharTwo.add_sq]
      rw [show (k ^ (2 * q - 2) * h) ^ 2 =
        k ^ (4 * q - 4) * h ^ 2 by
          rw [mul_pow, ← pow_mul]
          congr 2
          omega]
      rw [mul_add]
      rw [show k ^ (2 * q) * (k ^ (2 * q - 2) * h) =
        k ^ (4 * q - 2) * h by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega]
      rw [show h ^ (2 * q) = (h ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show k ^ (2 * (2 * q - 1)) = k ^ (4 * q - 2) by
        congr 1
        omega]
      have hcancel :
          k ^ (4 * q - 4) * h ^ 2 + k ^ (4 * q - 4) * h ^ 2 = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination hsq' + hcancel

private def charTwoExponent [Finite F] : ℕ := Nat.log 2 (Nat.card F)

private lemma card_eq_two_pow [Finite F] [CharP F 2] :
    Nat.card F = 2 ^ charTwoExponent (F := F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  obtain ⟨e, _, he⟩ := @FiniteField.card F _ fintypeF 2 _
  unfold charTwoExponent
  rw [@Nat.card_eq_fintype_card F fintypeF, he, Nat.log_pow (by norm_num)]

private def charTwoFiber (b c : F) :=
  {y : F // y ^ 2 + b * y = c}

private instance charTwoFiberFinite [Finite F] (b c : F) :
    Finite (charTwoFiber b c) := by
  unfold charTwoFiber
  infer_instance

private lemma charTwoFiber_card_eq_one [Finite F] [CharP F 2] (c : F) :
    Nat.card (charTwoFiber 0 c) = 1 := by
  have hsquareInjective : Function.Injective (fun y : F ↦ y ^ 2) := by
    intro y z hyz
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hyz) with hyz | hyz
    · exact hyz
    · simpa only [CharTwo.neg_eq] using hyz
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hsquareInjective c
  let _ : Nonempty (charTwoFiber 0 c) := ⟨⟨r, by simpa using hr⟩⟩
  let _ : Subsingleton (charTwoFiber 0 c) := ⟨by
    intro y z
    apply Subtype.ext
    apply hsquareInjective
    simpa using y.property.trans z.property.symm⟩
  exact Nat.card_unique

private lemma charTwoFiber_card_eq_two [Finite F] [CharP F 2]
    {b c r : F} (hb : b ≠ 0) (hr : r ^ 2 + b * r = c) :
    Nat.card (charTwoFiber b c) = 2 := by
  classical
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  have hrb : (r + b) ^ 2 + b * (r + b) = c := by
    linear_combination hr + (r * b + b ^ 2) * htwo
  have hbr : r + b ≠ r := by
    intro h
    apply hb
    linear_combination h
  let e : charTwoFiber b c ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun value ↦ match value with
        | true => ⟨r, hr⟩
        | false => ⟨r + b, hrb⟩
      left_inv := by
        intro y
        have hfactor : (y.1 + r) * (y.1 + r + b) = 0 := by
          linear_combination y.property + hr + (y.1 * r + c) * htwo
        have hy : y.1 = r ∨ y.1 = r + b := by
          rcases mul_eq_zero.mp hfactor with h | h
          · left
            simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
          · right
            have hyr : y.1 + r = b := by
              simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
            calc
              y.1 = (y.1 + r) + r := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = b + r := by rw [hyr]
              _ = r + b := add_comm _ _
        apply Subtype.ext
        rcases hy with hy | hy
        · simp [hy]
        · simp [hy, hbr]
      right_inv := by
        intro value
        cases value <;> simp [hbr] }
  simpa using Nat.card_congr e

private lemma charTwoFiber_card_eq_zero [Finite F] (b c : F)
    (hempty : ¬∃ y, y ^ 2 + b * y = c) :
    Nat.card (charTwoFiber b c) = 0 := by
  let _ : IsEmpty (charTwoFiber b c) := ⟨fun y ↦ hempty ⟨y.1, y.property⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private lemma charTwoFiber_card_le_two [Finite F] [CharP F 2]
    (b c : F) : Nat.card (charTwoFiber b c) ≤ 2 := by
  by_cases hb : b = 0
  · subst b
    rw [charTwoFiber_card_eq_one]
    omega
  by_cases hexists : ∃ y, y ^ 2 + b * y = c
  · obtain ⟨r, hr⟩ := hexists
    rw [charTwoFiber_card_eq_two hb hr]
  · rw [charTwoFiber_card_eq_zero b c hexists]
    omega

private def frobeniusValue (c b : F) : ℕ → F
  | 0 => 0
  | e + 1 => frobeniusValue c b e ^ 2 + b ^ (2 ^ (e + 1) - 2) * c

private lemma eval_frobeniusTail (h k : F[X]) (x : F) (e : ℕ) :
    (frobeniusTail h k e).eval x =
      frobeniusValue (h.eval x) (k.eval x) e := by
  induction e with
  | zero => simp [frobeniusTail, frobeniusValue]
  | succ e ih => simp [frobeniusTail, frobeniusValue, ih]

private lemma frobenius_pow_eq_linear_add_value [CharP F 2]
    {b c y : F} (hy : y ^ 2 + b * y = c) (e : ℕ) :
    y ^ (2 ^ e) = b ^ (2 ^ e - 1) * y + frobeniusValue c b e := by
  induction e with
  | zero => simp [frobeniusValue]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hy' : y ^ 2 = b * y + c := by
        calc
          y ^ 2 = c - b * y := eq_sub_of_add_eq hy
          _ = c + b * y := by
            simp only [sub_eq_add_neg, CharTwo.neg_eq]
          _ = b * y + c := add_comm _ _
      have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
        rw [← pow_mul]
        congr 1
        omega
      have hbnext : b ^ (2 * q - 2) * (b * y) = b ^ (2 * q - 1) * y := by
        calc
          b ^ (2 * q - 2) * (b * y) =
              (b ^ (2 * q - 2) * b) * y := by ring
          _ = b ^ (2 * q - 2 + 1) * y := by rw [pow_succ]
          _ = b ^ (2 * q - 1) * y := by congr 2; omega
      rw [hq]
      calc
        y ^ (2 * q) = (y ^ q) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        _ = (b ^ (q - 1) * y + frobeniusValue c b e) ^ 2 := by
          rw [show q = 2 ^ e by rfl, ih]
        _ = b ^ (2 * q - 2) * y ^ 2 + frobeniusValue c b e ^ 2 := by
          rw [CharTwo.add_sq, mul_pow, hbpow]
        _ = b ^ (2 * q - 2) * (b * y + c) +
              frobeniusValue c b e ^ 2 := by rw [hy']
        _ = b ^ (2 * q - 1) * y +
              (frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) := by
          rw [mul_add, hbnext]
          ring
        _ = b ^ (2 * q - 1) * y + frobeniusValue c b (e + 1) := by
          rw [frobeniusValue, hq]

private lemma frobeniusValue_eq_zero_of_mem_fiber [Finite F] [CharP F 2]
    {b c y : F} (hb : b ≠ 0) (hy : y ^ 2 + b * y = c) :
    frobeniusValue c b (charTwoExponent (F := F)) = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hyq : y ^ Nat.card F = y := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card y
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have h := frobenius_pow_eq_linear_add_value hy
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F), hyq, hbq1, one_mul] at h
  have hzero : (0 : F) = frobeniusValue c b (charTwoExponent (F := F)) :=
    add_left_cancel (by simpa only [add_zero] using h)
  exact hzero.symm

private lemma frobeniusValue_eq_zero_or_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0) :
    frobeniusValue c b (charTwoExponent (F := F)) = 0 ∨
      frobeniusValue c b (charTwoExponent (F := F)) = b := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq : b ^ Nat.card F = b := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card b
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hcq : c ^ Nat.card F = c := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card c
  have htail := congrArg (Polynomial.eval (0 : F))
    (frobeniusTail_identity (C c) (C b) (charTwoExponent (F := F)))
  simp only [eval_add, eval_mul, eval_pow, eval_C] at htail
  rw [eval_frobeniusTail, eval_C, eval_C,
    ← card_eq_two_pow (F := F), hbq, hcq] at htail
  rw [show b ^ (2 * (Nat.card F - 1)) = 1 by
    rw [mul_comm, pow_mul, hbq1, one_pow], one_mul] at htail
  rw [CharTwo.add_self_eq_zero] at htail
  have hfactor :
      frobeniusValue c b (charTwoExponent (F := F)) *
        (frobeniusValue c b (charTwoExponent (F := F)) + b) = 0 := by
    calc
      _ = frobeniusValue c b (charTwoExponent (F := F)) ^ 2 +
          b * frobeniusValue c b (charTwoExponent (F := F)) := by ring
      _ = 0 := htail
  rcases mul_eq_zero.mp hfactor with hzero | heq
  · exact Or.inl hzero
  · exact Or.inr (by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left heq)

private def charTwoQuadratic (b c : F) : F[X] :=
  X ^ 2 + C b * X + C c

private def frobeniusQuotient (b c : F) : ℕ → F[X]
  | 0 => 0
  | e + 1 =>
      charTwoQuadratic b c * frobeniusQuotient b c e ^ 2 +
        C (b ^ (2 ^ (e + 1) - 2))

private lemma frobenius_polynomial_mod_quadratic [CharP F 2]
    (b c : F) (e : ℕ) :
    X ^ (2 ^ e) + C (b ^ (2 ^ e - 1)) * X + C (frobeniusValue c b e) =
      charTwoQuadratic b c * frobeniusQuotient b c e := by
  induction e with
  | zero => simp [frobeniusValue, frobeniusQuotient,
      CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
        rw [← pow_mul]
        congr 1
        omega
      have hbnext : b ^ (2 * q - 2) * b = b ^ (2 * q - 1) := by
        calc
          b ^ (2 * q - 2) * b = b ^ (2 * q - 2 + 1) := (pow_succ _ _).symm
          _ = b ^ (2 * q - 1) := by congr 1; omega
      rw [frobeniusValue, frobeniusQuotient, hq]
      rw [show X ^ (2 * q) = (X ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show C (b ^ (2 * q - 1)) * X =
        C (b ^ (2 * q - 2)) * (C b * X) by
          calc
            C (b ^ (2 * q - 1)) * X =
                C (b ^ (2 * q - 2) * b) * X := by rw [hbnext]
            _ = (C (b ^ (2 * q - 2)) * C b) * X := by rw [map_mul]
            _ = C (b ^ (2 * q - 2)) * (C b * X) := by ring]
      rw [show C (frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) =
        C (frobeniusValue c b e) ^ 2 +
          C (b ^ (2 * q - 2)) * C c by simp]
      rw [show C (b ^ (2 * q - 2)) = C (b ^ (q - 1)) ^ 2 by
        rw [← map_pow, hbpow]]
      calc
        (X ^ q) ^ 2 + C (b ^ (q - 1)) ^ 2 * (C b * X) +
              (C (frobeniusValue c b e) ^ 2 +
                C (b ^ (q - 1)) ^ 2 * C c) =
            (X ^ q + C (b ^ (q - 1)) * X +
              C (frobeniusValue c b e)) ^ 2 +
                C (b ^ (q - 1)) ^ 2 * charTwoQuadratic b c := by
          rw [CharTwo.add_sq, CharTwo.add_sq]
          unfold charTwoQuadratic
          have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
          linear_combination
            -(X ^ 2 * C (b ^ (q - 1)) ^ 2) * htwo
        _ = (charTwoQuadratic b c * frobeniusQuotient b c e) ^ 2 +
              C (b ^ (q - 1)) ^ 2 * charTwoQuadratic b c := by
          rw [show X ^ q + C (b ^ (q - 1)) * X +
            C (frobeniusValue c b e) =
              charTwoQuadratic b c * frobeniusQuotient b c e by
                simpa only [q] using ih]
        _ = charTwoQuadratic b c *
              (charTwoQuadratic b c * frobeniusQuotient b c e ^ 2 +
                C (b ^ (q - 1)) ^ 2) := by ring

private def charTwoFrobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X

private lemma eval_charTwoFrobeniusPolynomial [Finite F] (x : F) :
    (charTwoFrobeniusPolynomial : F[X]).eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold charTwoFrobeniusPolynomial
  rw [eval_sub, eval_pow, eval_X, @Nat.card_eq_fintype_card F fintypeF,
    FiniteField.pow_card, sub_self]

private lemma charTwoFrobeniusPolynomial_ne_zero [Finite F] :
    (charTwoFrobeniusPolynomial : F[X]) ≠ 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hdegree := FiniteField.X_pow_card_sub_X_natDegree_eq F
    (@Fintype.one_lt_card F fintypeF _)
  intro hzero
  unfold charTwoFrobeniusPolynomial at hzero
  rw [@Nat.card_eq_fintype_card F fintypeF] at hzero
  rw [hzero] at hdegree
  simp only [natDegree_zero] at hdegree
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega

private lemma charTwoFrobeniusPolynomial_splits [Finite F] :
    (charTwoFrobeniusPolynomial : F[X]).Splits := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp

private lemma exists_mem_charTwoFiber_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    ∃ y, y ^ 2 + b * y = c := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hmod := frobenius_polynomial_mod_quadratic b c
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F), hbq1, hvalue] at hmod
  simp only [map_one, one_mul, map_zero, add_zero] at hmod
  have hmod' :
      charTwoFrobeniusPolynomial =
        charTwoQuadratic b c *
          frobeniusQuotient b c (charTwoExponent (F := F)) := by
    unfold charTwoFrobeniusPolynomial
    simpa only [sub_eq_add_neg, CharTwo.neg_eq] using hmod
  have hdiv : charTwoQuadratic b c ∣
      (charTwoFrobeniusPolynomial : F[X]) :=
    ⟨frobeniusQuotient b c (charTwoExponent (F := F)), hmod'⟩
  have hsplit : (charTwoQuadratic b c).Splits :=
    charTwoFrobeniusPolynomial_splits.of_dvd
      charTwoFrobeniusPolynomial_ne_zero hdiv
  have hnatDegree : (charTwoQuadratic b c).natDegree = 2 := by
    exact (Polynomial.isMonicOfDegree_add_add_two b c).natDegree_eq
  have hdegree : (charTwoQuadratic b c).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [hnatDegree]
    norm_num
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdegree
  refine ⟨y, ?_⟩
  unfold charTwoQuadratic at hy
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  have hy' : y ^ 2 + b * y = -c := eq_neg_of_add_eq_zero_left hy
  simpa only [CharTwo.neg_eq] using hy'

private lemma charTwoFiber_card_eq_two_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    Nat.card (charTwoFiber b c) = 2 := by
  obtain ⟨y, hy⟩ := exists_mem_charTwoFiber_of_value_eq_zero hb hvalue
  exact charTwoFiber_card_eq_two hb hy

private lemma charTwoFiber_card_eq_zero_of_value_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = b) :
    Nat.card (charTwoFiber b c) = 0 := by
  apply charTwoFiber_card_eq_zero
  rintro ⟨y, hy⟩
  have hzero := frobeniusValue_eq_zero_of_mem_fiber hb hy
  exact hb (hvalue ▸ hzero)

private def ordinaryH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₆

private def ordinaryU [Finite F] (W : WeierstrassCurve F) : F[X] :=
  X * frobeniusTail (ordinaryH W) X (charTwoExponent (F := F))

private lemma ordinaryH_pow_card [Finite F] (W : WeierstrassCurve F) :
    ordinaryH W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₂ * X ^ (2 * Nat.card F) + C W.a₆ := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  rw [← @FiniteField.expand_card F _ fintypeF]
  simp only [ordinaryH, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring

private lemma ordinaryU_identity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryU W ^ 2 + X ^ (Nat.card F + 1) * ordinaryU W =
      X ^ 2 * ordinaryH W ^ Nat.card F + X ^ (2 * Nat.card F) * ordinaryH W := by
  have htail := frobeniusTail_identity (ordinaryH W) X
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F)] at htail
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  have hterm :
      X ^ 2 * (X ^ (2 * (Nat.card F - 1)) * ordinaryH W) =
        X ^ (2 * Nat.card F) * ordinaryH W := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  unfold ordinaryU
  calc
    (X * frobeniusTail (ordinaryH W) X charTwoExponent) ^ 2 +
        X ^ (Nat.card F + 1) *
          (X * frobeniusTail (ordinaryH W) X charTwoExponent) =
      X ^ 2 * (frobeniusTail (ordinaryH W) X charTwoExponent ^ 2 +
        X ^ Nat.card F * frobeniusTail (ordinaryH W) X charTwoExponent) := by
          ring
    _ = X ^ 2 * (ordinaryH W ^ Nat.card F +
        X ^ (2 * (Nat.card F - 1)) * ordinaryH W) := by rw [htail]
    _ = _ := by rw [mul_add, hterm]

private def ordinaryTwist (W : WeierstrassCurve F) :
    WeierstrassCurve (RatFunc F) :=
  ⟨RatFunc.X, RatFunc.X ^ 3 + RatFunc.C W.a₆, 0, 0,
    RatFunc.C W.a₆ * RatFunc.X ^ 6⟩

private lemma ordinaryTwist_discriminant [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryTwist W).Δ = RatFunc.C W.a₆ * RatFunc.X ^ 12 := by
  simp only [ordinaryTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, zero_add, sub_zero, CharTwo.neg_eq]
  ring_nf

private instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (ordinaryTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ordinaryTwist_discriminant,
    isUnit_iff_ne_zero]
  apply mul_ne_zero
  · have hb : W.a₆ ≠ 0 := by
      have h := W.Δ'.ne_zero
      rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
      exact h
    intro hC
    apply hb
    apply RatFunc.C_injective
    simpa using hC
  · exact pow_ne_zero 12 RatFunc.X_ne_zero

private lemma ordinaryQ_equation [CharP F 2] (W : WeierstrassCurve F) :
    (ordinaryTwist W).toAffine.Equation (RatFunc.X ^ 3) 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [ordinaryTwist]
  ring_nf
  rw [CharTwo.two_eq_zero]
  simp

private def ordinaryQ [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (ordinaryTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (ordinaryQ_equation W)

private def ordinaryPZeroX [Finite F] : RatFunc F :=
  RatFunc.X ^ (Nat.card F + 2)

private def ordinaryPZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (X ^ 2 * ordinaryU W)

private lemma ordinary_pZero_polynomial_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (X ^ 2 * ordinaryU W) ^ 2 +
        X * X ^ (Nat.card F + 2) * (X ^ 2 * ordinaryU W) =
      (X ^ (Nat.card F + 2)) ^ 3 +
        (X ^ 3 + C W.a₆) * (X ^ (Nat.card F + 2)) ^ 2 +
        C W.a₆ * X ^ 6 := by
  have hu := ordinaryU_identity W
  have hh := ordinaryH_pow_card W
  rw [hh] at hu
  unfold ordinaryH at hu
  have hcancel :
      C W.a₂ * X ^ (2 * Nat.card F + 6) +
        C W.a₂ * X ^ (2 * Nat.card F + 6) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination X ^ 4 * hu + hcancel

private lemma ordinaryPZero_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryTwist W).toAffine.Equation (ordinaryPZeroX (F := F))
      (ordinaryPZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (algebraMap F[X] (RatFunc F))
    (ordinary_pZero_polynomial_equation W)
  simpa only [ordinaryTwist, ordinaryPZeroX, ordinaryPZeroY, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, add_zero] using h

private def ordinaryPZero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (ordinaryPZero_equation W)

private local instance : DecidableEq F := Classical.decEq F

private def ordinaryPoint [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    (ordinaryTwist W).toAffine.Point := ordinaryPZero W + n • ordinaryQ W

private lemma ordinaryPoint_add_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ordinaryPoint W (n + 1) = ordinaryPoint W n + ordinaryQ W := by
  rw [ordinaryPoint, ordinaryPoint, add_one_zsmul]
  abel

private def ordinaryPaperX (x : RatFunc F) : RatFunc F := x / RatFunc.X ^ 2

private def ordinaryPaperY (y : RatFunc F) : RatFunc F := y / RatFunc.X ^ 3

private def ordinaryBadAtInfinity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryTwist W).toAffine.Point → Prop
  | 0 => False
  | .some x _ _ => (ordinaryPaperX x).intDegree ≤ 0

private lemma ordinary_paper_coordinates_equation [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y) :
    ordinaryPaperY y ^ 2 + ordinaryPaperX x * ordinaryPaperY y =
      ordinaryPaperX x ^ 3 +
        (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * ordinaryPaperX x ^ 2 +
          RatFunc.C W.a₆ := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [ordinaryTwist] at heq
  unfold ordinaryPaperX ordinaryPaperY
  field_simp [RatFunc.X_ne_zero]
  linear_combination heq

private lemma intDegree_C_div_X_sq_le_zero (b : F) :
    (RatFunc.C b / RatFunc.X ^ 2).intDegree ≤ 0 := by
  by_cases hb : b = 0
  · simp [hb]
  have hCb : RatFunc.C b ≠ 0 := by
    intro hzero
    apply hb
    apply RatFunc.C_injective
    simpa using hzero
  rw [RatFunc.intDegree_div hCb (pow_ne_zero 2 RatFunc.X_ne_zero)]
  rw [intDegree_pow RatFunc.X_ne_zero]
  simp

private lemma ordinary_coefficient_intDegree_le_one (W : WeierstrassCurve F) :
    (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2).intDegree ≤ 1 := by
  exact intDegree_add_le_of_le (m := 1) (by norm_num) (by simp)
    ((intDegree_C_div_X_sq_le_zero W.a₆).trans (by norm_num))

private lemma ordinaryPaperY_intDegree_le_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hx : (ordinaryPaperX x).intDegree ≤ 0) :
    (ordinaryPaperY y).intDegree ≤ 0 := by
  let r := ordinaryPaperX x
  let s := ordinaryPaperY y
  by_contra hsnot
  have hspos : 0 < s.intDegree := lt_of_not_ge hsnot
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hspos
    simp at hspos
  have hs2 : (s ^ 2).intDegree = 2 * s.intDegree := by
    rw [intDegree_pow hs0]
    norm_num
  have hrs : (r * s).intDegree ≤ s.intDegree := by
    simpa using intDegree_mul_le_of_le (x := r) (y := s)
      (m := 0) (n := s.intDegree) (by simpa using hspos.le) hx le_rfl
  have hlhs : (s ^ 2 + r * s).intDegree = 2 * s.intDegree := by
    rw [intDegree_add_eq_left_of_lt (pow_ne_zero 2 hs0), hs2]
    omega
  have hr3 : (r ^ 3).intDegree ≤ 0 := intDegree_pow_le_zero hx 3
  have hr2 : (r ^ 2).intDegree ≤ 0 := intDegree_pow_le_zero hx 2
  have hmiddle :
      ((RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2).intDegree ≤ 1 :=
    intDegree_mul_le_of_le (m := 1) (n := 0) (by norm_num)
      (ordinary_coefficient_intDegree_le_one W) hr2
  have hrhs :
      (r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆).intDegree ≤ 1 := by
    have hfirst := intDegree_add_le_of_le (m := 1) (by norm_num)
      (hr3.trans (by norm_num)) hmiddle
    exact intDegree_add_le_of_le (m := 1) (by norm_num) hfirst (by simp)
  have heq := ordinary_paper_coordinates_equation W hxy
  change s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ at heq
  have hlhsLe : (s ^ 2 + r * s).intDegree ≤ 1 := by rw [heq]; exact hrhs
  rw [hlhs] at hlhsLe
  omega

private lemma ordinaryPaperX_addX_Q_eq [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hx : x ≠ RatFunc.X ^ 3) :
    ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0)) =
      (ordinaryPaperY y /
          (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX, ordinaryTwist, sub_zero]
  unfold ordinaryPaperX ordinaryPaperY
  field_simp [RatFunc.X_ne_zero, hx]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  simp only [sub_eq_add_neg, CharTwo.neg_eq]
  linear_combination RatFunc.X ^ 3 * (x + RatFunc.X ^ 3) ^ 2 * htwo

private lemma ordinaryPaperX_addX_Q_intDegree_le_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hx : (ordinaryPaperX x).intDegree ≤ 0) :
    (ordinaryPaperX
      ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).intDegree ≤ 0 := by
  let r := ordinaryPaperX x
  let s := ordinaryPaperY y
  change r.intDegree ≤ 0 at hx
  have hs : s.intDegree ≤ 0 := ordinaryPaperY_intDegree_le_zero W hxy hx
  have hdiff : r - RatFunc.X ≠ 0 := by
    intro hzero
    have hr : r = RatFunc.X := sub_eq_zero.mp hzero
    apply hxQ
    unfold r ordinaryPaperX at hr
    calc
      x = RatFunc.X * RatFunc.X ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp hr
      _ = RatFunc.X ^ 3 := by ring
  have hdiffDegree : (r - RatFunc.X).intDegree = 1 := by
    rw [show r - RatFunc.X = -RatFunc.X + r by ring]
    rw [intDegree_add_eq_left_of_lt (neg_ne_zero.mpr RatFunc.X_ne_zero)]
    · simp
    · rw [RatFunc.intDegree_neg]
      norm_num
      omega
  have hslope : (s / (r - RatFunc.X)).intDegree ≤ 0 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    rw [RatFunc.intDegree_div hs0 hdiff, hdiffDegree]
    omega
  have hslope2 : ((s / (r - RatFunc.X)) ^ 2).intDegree ≤ 0 :=
    intDegree_pow_le_zero hslope 2
  rw [ordinaryPaperX_addX_Q_eq W hxQ]
  change ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r).intDegree ≤ 0
  have hfirst := intDegree_add_le_of_le (m := 0) (by norm_num) hslope2 hslope
  have hsecond := intDegree_add_le_of_le (m := 0) (by norm_num) hfirst
    (intDegree_C_div_X_sq_le_zero W.a₆)
  exact intDegree_add_le_of_le (m := 0) (by norm_num) hsecond hx

private lemma ordinaryPaperX_Q_coordinate :
    ordinaryPaperX (RatFunc.X ^ 3 : RatFunc F) = RatFunc.X := by
  unfold ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]

private lemma ordinaryBadAtInfinity_neg [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (P : (ordinaryTwist W).toAffine.Point) :
    ordinaryBadAtInfinity W (-P) ↔ ordinaryBadAtInfinity W P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      rfl

private lemma ordinaryBadAtInfinity_add_Q [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {P : (ordinaryTwist W).toAffine.Point}
    (hP : ordinaryBadAtInfinity W P) :
    ordinaryBadAtInfinity W (P + ordinaryQ W) := by
  cases P with
  | zero => simp [ordinaryBadAtInfinity] at hP
  | some x y hxy =>
      change (ordinaryPaperX x).intDegree ≤ 0 at hP
      have hx : x ≠ RatFunc.X ^ 3 := by
        intro hx
        have hpaper : ordinaryPaperX x = RatFunc.X := by
          rw [hx, ordinaryPaperX_Q_coordinate]
        rw [hpaper] at hP
        norm_num at hP
      have hvertical :
          ¬(x = RatFunc.X ^ 3 ∧
            y = (ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0) :=
        fun h ↦ hx h.1
      rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 _ from rfl]
      rw [WeierstrassCurve.Affine.Point.add_some hvertical]
      exact ordinaryPaperX_addX_Q_intDegree_le_zero W hxy hx hP

private lemma ordinaryBadAtInfinity_sub_Q [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {P : (ordinaryTwist W).toAffine.Point}
    (hP : ordinaryBadAtInfinity W P) :
    ordinaryBadAtInfinity W (P - ordinaryQ W) := by
  have hnegP : ordinaryBadAtInfinity W (-P) :=
    (ordinaryBadAtInfinity_neg W P).mpr hP
  have hadd := ordinaryBadAtInfinity_add_Q W hnegP
  rw [show P - ordinaryQ W = -(-P + ordinaryQ W) by abel]
  exact (ordinaryBadAtInfinity_neg W (-P + ordinaryQ W)).mpr hadd

private lemma ordinaryBadAtInfinity_add_Q_iff [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (P : (ordinaryTwist W).toAffine.Point) :
    ordinaryBadAtInfinity W (P + ordinaryQ W) ↔ ordinaryBadAtInfinity W P := by
  refine ⟨fun h ↦ ?_, ordinaryBadAtInfinity_add_Q W⟩
  have hsub := ordinaryBadAtInfinity_sub_Q W h
  simpa using hsub

private lemma ordinaryPaperX_pZeroX [Finite F] :
    ordinaryPaperX (ordinaryPZeroX (F := F)) = RatFunc.X ^ Nat.card F := by
  unfold ordinaryPaperX ordinaryPZeroX
  rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
  field_simp [RatFunc.X_ne_zero]

private lemma ordinaryPZero_not_badAtInfinity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ¬ordinaryBadAtInfinity W (ordinaryPZero W) := by
  intro hbad
  change (ordinaryPaperX (ordinaryPZeroX (F := F))).intDegree ≤ 0 at hbad
  rw [ordinaryPaperX_pZeroX, intDegree_pow RatFunc.X_ne_zero] at hbad
  simp only [RatFunc.intDegree_X, mul_one] at hbad
  have hcard : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos
  omega

private lemma ordinaryPoint_not_badAtInfinity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ¬ordinaryBadAtInfinity W (ordinaryPoint W n) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simpa [ordinaryPoint] using ordinaryPZero_not_badAtInfinity W
  · intro k _ hk hbad
    apply hk
    apply (ordinaryBadAtInfinity_add_Q_iff W (ordinaryPoint W k)).mp
    rw [← ordinaryPoint_add_one W k]
    exact hbad
  · intro k _ hk hbad
    apply hk
    have hstep := ordinaryPoint_add_one W (k - 1)
    rw [show k - 1 + 1 = k by ring] at hstep
    rw [hstep]
    exact (ordinaryBadAtInfinity_add_Q_iff W (ordinaryPoint W (k - 1))).mpr hbad

private def ordinaryD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (n : ℤ) : ℕ :=
  match ordinaryPoint W n with
  | 0 => 0
  | .some x _ _ => (RatFunc.num (ordinaryPaperX x)).natDegree

private lemma ordinaryQ_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ordinaryQ W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma ordinaryD_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ordinaryD W 0 = Nat.card F := by
  rw [ordinaryD, ordinaryPoint]
  simp only [zero_zsmul, add_zero, ordinaryPZero,
    WeierstrassCurve.Affine.Point.mk]
  have hx : ordinaryPaperX (ordinaryPZeroX (F := F)) =
      RatFunc.X ^ Nat.card F := by
    unfold ordinaryPaperX ordinaryPZeroX
    rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
    field_simp [RatFunc.X_ne_zero]
  rw [hx]
  change (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
    Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]

private lemma ordinary_num_degree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} {x y : RatFunc F}
    {hxy : (ordinaryTwist W).toAffine.Nonsingular x y}
    (hn : ordinaryPoint W n = .some x y hxy) :
    (RatFunc.denom (ordinaryPaperX x)).natDegree <
      (RatFunc.num (ordinaryPaperX x)).natDegree := by
  have hnotBad := ordinaryPoint_not_badAtInfinity W n
  have hnotLe : ¬(ordinaryPaperX x).intDegree ≤ 0 := by
    intro hdegree
    apply hnotBad
    rw [hn]
    exact hdegree
  have hpos : 0 < (ordinaryPaperX x).intDegree := lt_of_not_ge hnotLe
  unfold RatFunc.intDegree at hpos
  omega

private lemma ordinaryD_eq_zero_iff [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (n : ℤ) :
    ordinaryD W n = 0 ↔ ordinaryPoint W n = 0 := by
  cases hp : ordinaryPoint W n with
  | zero =>
      constructor
      · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
      · intro _
        simp [ordinaryD, hp]
  | some x y hxy =>
      have hdeg := ordinary_num_degree W hp
      constructor
      · intro hd
        simp only [ordinaryD, hp] at hd
        omega
      · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim

private lemma ordinaryNoAdjacentZeros [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    : ∀ n, ordinaryD W n = 0 → ordinaryD W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (ordinaryD_eq_zero_iff W n).mp hn
  have hp1 := (ordinaryD_eq_zero_iff W (n + 1)).mp hn1
  apply ordinaryQ_ne_zero W
  have hs := ordinaryPoint_add_one W n
  rw [hp, hp1] at hs
  simpa using hs.symm

private def ordinaryMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + ordinaryU W

private lemma ordinaryH_derivative [CharP F 2] (W : WeierstrassCurve F) :
    (ordinaryH W).derivative = X ^ 2 := by
  unfold ordinaryH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [htwo, hthree, map_zero, map_one]
  norm_num

private lemma derivative_frobeniusTail_ordinary [CharP F 2]
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (ordinaryH W) X e).derivative = X ^ (2 ^ e) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [frobeniusTail]
  have hexponent : 2 ^ (e + 1) - 2 = 2 * (2 ^ e - 1) := by
    rw [pow_succ]
    omega
  rw [hexponent, show X ^ (2 * (2 ^ e - 1)) =
    (X ^ (2 ^ e - 1)) ^ 2 by
      rw [← pow_mul]
      congr 1
      omega]
  rw [derivative_add, derivative_pow, derivative_mul, derivative_pow,
    ordinaryH_derivative]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  rw [htwo, map_zero]
  norm_num
  rw [← pow_mul, ← pow_add]
  congr 1
  rw [pow_succ]
  have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
  omega

private lemma ordinaryU_derivative [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryU W).derivative =
      frobeniusTail (ordinaryH W) X (charTwoExponent (F := F)) +
        X ^ (Nat.card F + 1) := by
  have hexponent : 0 < charTwoExponent (F := F) := by
    have hcard : 1 < Nat.card F := Finite.one_lt_card
    rw [card_eq_two_pow (F := F)] at hcard
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  unfold ordinaryU
  rw [derivative_mul, derivative_X,
    derivative_frobeniusTail_ordinary W _ hexponent]
  rw [← card_eq_two_pow (F := F)]
  simp only [one_mul]
  rw [mul_comm, ← pow_succ]

private lemma ordinaryH_natDegree (W : WeierstrassCurve F) :
    (ordinaryH W).natDegree = 3 := by
  unfold ordinaryH
  compute_degree <;> norm_num

private lemma frobeniusTail_ordinary_natDegree
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (ordinaryH W) X e).natDegree = 3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusTail, ordinaryH_natDegree]
  | more e ih ih1 =>
      rw [frobeniusTail]
      have htail : frobeniusTail (ordinaryH W) X (e + 1) ≠ 0 := by
        intro hzero
        have hdegree := ih1 (by omega)
        rw [hzero] at hdegree
        simp at hdegree
      have hxpow : X ^ (2 ^ (e + 2) - 2) ≠ (0 : F[X]) :=
        pow_ne_zero _ X_ne_zero
      have hH : ordinaryH W ≠ 0 := by
        intro hzero
        have hdegree := ordinaryH_natDegree W
        rw [hzero] at hdegree
        simp at hdegree
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_pow, ih1 (by omega)]
        simp [pow_succ]
        ring
      · rw [natDegree_mul hxpow hH, natDegree_pow, natDegree_X,
          ordinaryH_natDegree, natDegree_pow, ih1 (by omega)]
        norm_num
        have hpow : 2 ≤ 2 ^ (e + 1) := by
          rw [pow_succ]
          have hpos : 0 < 2 ^ e := pow_pos (by norm_num) e
          omega
        rw [pow_succ]
        omega

private lemma charTwoExponent_pos [Finite F] [CharP F 2] :
    0 < charTwoExponent (F := F) := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  rw [card_eq_two_pow (F := F)] at hcard
  exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard

private lemma ordinaryU_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryU W).natDegree =
      1 + 3 * 2 ^ (charTwoExponent (F := F) - 1) := by
  unfold ordinaryU
  have htailDegree := frobeniusTail_ordinary_natDegree W
    (charTwoExponent (F := F)) (charTwoExponent_pos (F := F))
  have htail : frobeniusTail (ordinaryH W) X
      (charTwoExponent (F := F)) ≠ 0 := by
    intro hzero
    rw [hzero] at htailDegree
    simp at htailDegree
  rw [natDegree_mul X_ne_zero htail, natDegree_X, htailDegree]

private lemma ordinaryMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  let e := charTwoExponent (F := F)
  let half := 2 ^ (e - 1)
  have he : 0 < e := charTwoExponent_pos (F := F)
  have hcard : Nat.card F = 2 * half := by
    rw [card_eq_two_pow (F := F)]
    change 2 ^ e = 2 * half
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [half]
    rw [hk]
    rw [pow_succ, Nat.succ_sub_one]
    omega
  have hhalf : 1 ≤ half := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hU : (ordinaryU W).natDegree ≤ 2 * Nat.card F := by
    rw [ordinaryU_natDegree W]
    change 1 + 3 * half ≤ 2 * Nat.card F
    rw [hcard]
    omega
  let remainder := X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + ordinaryU W
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    dsimp only [remainder]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hfirst : (X ^ (Nat.card F + 2) : F[X]).natDegree ≤
        2 * Nat.card F := by
      rw [natDegree_X_pow]
      omega
    have hsecond : (X ^ (Nat.card F + 1) : F[X]).natDegree ≤
        2 * Nat.card F := by
      rw [natDegree_X_pow]
      omega
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le hfirst hsecond)) hU)
  have heq : ordinaryMinusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + remainder := by
    unfold ordinaryMinusOneNumerator remainder
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega

private lemma eval_ordinaryU [Finite F] (W : WeierstrassCurve F) (x : F) :
    (ordinaryU W).eval x =
      x * frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  simp only [ordinaryU, eval_mul, eval_X, eval_frobeniusTail]

private lemma eval_ordinaryMinusOneNumerator [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F) :
    (ordinaryMinusOneNumerator W).eval x =
      x ^ 2 + x * frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  simp only [ordinaryMinusOneNumerator, eval_add, eval_pow, eval_X,
    eval_ordinaryU, hx2q1, hxq2, hxq1]
  have hcancel : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel

private lemma eval_derivative_ordinaryMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) (x : F) :
    (ordinaryMinusOneNumerator W).derivative.eval x =
      x + frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hcoeff3 : (((Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  have hexponent3 : Nat.card F + 1 - 1 = Nat.card F := by omega
  unfold ordinaryMinusOneNumerator
  simp only [derivative_add, derivative_pow, derivative_X,
    ordinaryU_derivative, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, eval_frobeniusTail, hcoeff1, hcoeff2, hcoeff3, one_mul,
    zero_mul, hexponent1, hexponent3, hx2q, hxq, hxq1]
  have hcancel : x ^ 2 + x ^ 2 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel

private lemma frobeniusValue_zero_coefficient (c : F) (e : ℕ) (he : 0 < e) :
    frobeniusValue c 0 e = c ^ (2 ^ (e - 1)) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusValue]
  | more e ih ih1 =>
      rw [frobeniusValue, ih1 (by omega)]
      have hexponent : 0 < 2 ^ (e + 2) - 2 := by
        have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
        rw [show e + 2 = (e + 1) + 1 by omega, pow_succ, pow_succ]
        omega
      rw [zero_pow (Nat.ne_of_gt hexponent), zero_mul, add_zero, ← pow_mul]
      congr 1

private lemma ordinary_a₆_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    W.a₆ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  exact h

private lemma ordinaryTailValue_zero_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    frobeniusValue ((ordinaryH W).eval 0) 0
      (charTwoExponent (F := F)) ≠ 0 := by
  rw [frobeniusValue_zero_coefficient _ _ (charTwoExponent_pos (F := F))]
  simp only [ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add]
  exact pow_ne_zero _ (ordinary_a₆_ne_zero W)

private lemma ordinaryEquation_iff_fiber [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 + x * y = (ordinaryH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₄_of_isCharTwoJNeZeroNF, one_mul, zero_mul,
    add_zero, ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C]

private def affineSolutionsEquivOrdinaryFibers [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, charTwoFiber x ((ordinaryH W).eval x) where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (ordinaryEquation_iff_fiber W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (ordinaryEquation_iff_fiber W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl

private lemma ordinaryPointCount_eq_fiber_sum [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x))) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (affineSolutionsEquivOrdinaryFibers W), Nat.card_sigma]

private lemma ordinaryMinusOneNumerator_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) : ordinaryMinusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := ordinaryMinusOneNumerator_natDegree W
  rw [hzero] at hdegree
  have hcard : 0 < Nat.card F := Nat.card_pos
  simp at hdegree

private lemma rootMultiplicity_ordinaryNumerator_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) = 1 := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hroot : (ordinaryMinusOneNumerator W).IsRoot 0 := by
    change (ordinaryMinusOneNumerator W).eval 0 = 0
    rw [eval_ordinaryMinusOneNumerator]
    simp
  have hpositive : 0 <
      Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) :=
    (Polynomial.rootMultiplicity_pos hN).mpr hroot
  have hnotTwo : ¬1 <
      Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) := by
    intro htwo
    have hderivativeRoot :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mp htwo |>.2
    have hderivative := eval_derivative_ordinaryMinusOneNumerator W 0
    rw [show (ordinaryMinusOneNumerator W).derivative.eval 0 = 0 from
      hderivativeRoot] at hderivative
    simp only [zero_add] at hderivative
    exact ordinaryTailValue_zero_ne_zero W hderivative.symm
  omega

private lemma rootMultiplicity_ordinaryNumerator_eq_zero [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) (x : F) (hx : x ≠ 0)
    (hvalue : frobeniusValue ((ordinaryH W).eval x) x
      (charTwoExponent (F := F)) = 0) :
    Polynomial.rootMultiplicity x (ordinaryMinusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heval := eval_ordinaryMinusOneNumerator W x
  rw [hvalue, mul_zero, add_zero] at heval
  exact (pow_ne_zero 2 hx) (heval.symm.trans hroot)

private lemma ordinaryNumerator_sq_dvd_of_value_eq [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F)
    (hvalue : frobeniusValue ((ordinaryH W).eval x) x
      (charTwoExponent (F := F)) = x) :
    (X - C x) ^ 2 ∣ ordinaryMinusOneNumerator W := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hroot : (ordinaryMinusOneNumerator W).IsRoot x := by
    change (ordinaryMinusOneNumerator W).eval x = 0
    rw [eval_ordinaryMinusOneNumerator, hvalue]
    simpa only [pow_two] using CharTwo.add_self_eq_zero (x * x)
  have hderivativeRoot : (ordinaryMinusOneNumerator W).derivative.IsRoot x := by
    change (ordinaryMinusOneNumerator W).derivative.eval x = 0
    rw [eval_derivative_ordinaryMinusOneNumerator, hvalue]
    exact CharTwo.add_self_eq_zero x
  have hmult : 1 <
      Polynomial.rootMultiplicity x (ordinaryMinusOneNumerator W) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mpr
      ⟨hroot, hderivativeRoot⟩
  rw [← Polynomial.le_rootMultiplicity_iff hN]
  omega

private lemma count_roots_charTwoFrobeniusPolynomial [Finite F] (x : F) :
    Multiset.count x (charTwoFrobeniusPolynomial : F[X]).roots = 1 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X]
  simp

private lemma count_roots_charTwoFrobeniusPolynomial_sq [Finite F] (x : F) :
    Multiset.count x ((charTwoFrobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    count_roots_charTwoFrobeniusPolynomial]

private def ordinaryMinusOneGCD [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  gcd (ordinaryMinusOneNumerator W) (charTwoFrobeniusPolynomial ^ 2)

private lemma count_roots_ordinaryMinusOneGCD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (x : F) :
    Multiset.count x (ordinaryMinusOneGCD W).roots =
      2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x)) := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hG : ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold ordinaryMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : ordinaryMinusOneGCD W ∣ ordinaryMinusOneNumerator W := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : ordinaryMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (charTwoFrobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact eval_charTwoFrobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  by_cases hx : x = 0
  · subst x
    have hlinearN : X - C 0 ∣ ordinaryMinusOneNumerator W := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (ordinaryMinusOneNumerator W).eval 0 = 0
      rw [eval_ordinaryMinusOneNumerator]
      simp
    have hlinearL' : X - C 0 ∣
        (charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
      hlinearL.trans ⟨charTwoFrobeniusPolynomial, by ring⟩
    have hcommon : X - C 0 ∣ ordinaryMinusOneGCD W := by
      unfold ordinaryMinusOneGCD
      exact dvd_gcd hlinearN hlinearL'
    have hlower : 1 ≤
        Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) := by
      rw [Polynomial.le_rootMultiplicity_iff hG]
      simpa using hcommon
    have hupper :
        Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) ≤ 1 := by
      calc
        Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) ≤
            Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN 0
        _ = 1 := rootMultiplicity_ordinaryNumerator_zero W
    have hroot : Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) = 1 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot, charTwoFiber_card_eq_one]
  · rcases frobeniusValue_eq_zero_or_eq
        (c := (ordinaryH W).eval x) hx with hvalue | hvalue
    · have hupper :
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤ 0 := by
        calc
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤
              Polynomial.rootMultiplicity x (ordinaryMinusOneNumerator W) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN x
          _ = 0 := rootMultiplicity_ordinaryNumerator_eq_zero W x hx hvalue
      have hroot : Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) = 0 :=
        Nat.eq_zero_of_le_zero hupper
      rw [Polynomial.count_roots, hroot,
        charTwoFiber_card_eq_two_of_value_eq_zero hx hvalue]
    · have hcommon : (X - C x) ^ 2 ∣ ordinaryMinusOneGCD W := by
        unfold ordinaryMinusOneGCD
        exact dvd_gcd (ordinaryNumerator_sq_dvd_of_value_eq W x hvalue)
          hlinearLsq
      have hlower : 2 ≤
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) :=
        (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
      have hrootL : Polynomial.rootMultiplicity x
          ((charTwoFrobeniusPolynomial : F[X]) ^ 2) = 2 := by
        rw [← Polynomial.count_roots]
        exact count_roots_charTwoFrobeniusPolynomial_sq x
      have hupper : Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤ 2 :=
        calc
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤
              Polynomial.rootMultiplicity x
                ((charTwoFrobeniusPolynomial : F[X]) ^ 2) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
          _ = 2 := hrootL
      have hroot : Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) = 2 :=
        le_antisymm hupper hlower
      rw [Polynomial.count_roots, hroot,
        charTwoFiber_card_eq_zero_of_value_eq hx hvalue]

private lemma ordinaryMinusOneGCD_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryMinusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x))) := by
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hGdivL : ordinaryMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (ordinaryMinusOneGCD W).Splits :=
    (charTwoFrobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd
      hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (ordinaryMinusOneGCD W).roots) =
        (ordinaryMinusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (ordinaryMinusOneGCD W).roots) (by simp))
  calc
    (ordinaryMinusOneGCD W).natDegree =
        (ordinaryMinusOneGCD W).roots.card := hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (ordinaryMinusOneGCD W).roots := hsum.symm
    _ = ∑ x : F,
        (2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact count_roots_ordinaryMinusOneGCD W x

private lemma ordinaryMinusOneGCD_natDegree_add_fiber_sum
    [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryMinusOneGCD W).natDegree +
        ∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x)) =
      2 * Nat.card F := by
  rw [ordinaryMinusOneGCD_natDegree W, ← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x)) +
        Nat.card (charTwoFiber x ((ordinaryH W).eval x)))) =
        ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (charTwoFiber_card_le_two x _)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]

private lemma charTwo_natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) q)).natDegree =
      (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul : gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)

private lemma ordinaryMinusOneQuotient_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryMinusOneNumerator W / ordinaryMinusOneGCD W).natDegree =
      (∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x))) + 1 := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hG : ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold ordinaryMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : ordinaryMinusOneGCD W ∣ ordinaryMinusOneNumerator W := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_left _ _
  have hmulN : ordinaryMinusOneGCD W *
      (ordinaryMinusOneNumerator W / ordinaryMinusOneGCD W) =
        ordinaryMinusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivN
  have hquotN : ordinaryMinusOneNumerator W / ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulN
    exact hN hmulN.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotN
  rw [hmulN, ordinaryMinusOneNumerator_natDegree W] at hdegreeProduct
  have hdegreeG := ordinaryMinusOneGCD_natDegree_add_fiber_sum W
  omega

private lemma num_natDegree_ordinaryMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
      (∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x))) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (charTwoFrobeniusPolynomial : F[X]) 2]
  rw [charTwo_natDegree_num_div _ _
    (pow_ne_zero 2 charTwoFrobeniusPolynomial_ne_zero)]
  exact ordinaryMinusOneQuotient_natDegree W

private lemma ordinaryPZeroX_ne_QX [Finite F] :
    ordinaryPZeroX (F := F) ≠ RatFunc.X ^ 3 := by
  intro heq
  have hdegree := congrArg RatFunc.intDegree heq
  simp only [ordinaryPZeroX] at hdegree
  rw [intDegree_pow RatFunc.X_ne_zero,
    intDegree_pow RatFunc.X_ne_zero] at hdegree
  simp only [RatFunc.intDegree_X, mul_one] at hdegree
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega

private lemma ordinaryPaperY_neg_pZeroY [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryPaperY
        ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
          (ordinaryPZeroY W)) =
      algebraMap F[X] (RatFunc F) (ordinaryU W) / RatFunc.X +
        RatFunc.X ^ Nat.card F := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist,
    ordinaryPZeroX, ordinaryPZeroY, sub_eq_add_neg, CharTwo.neg_eq]
  unfold ordinaryPaperY
  rw [map_mul, map_pow, RatFunc.algebraMap_X]
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma algebraMap_charTwoFrobeniusPolynomial [Finite F] [CharP F 2] :
    algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial =
      RatFunc.X ^ Nat.card F + RatFunc.X := by
  simp only [charTwoFrobeniusPolynomial, sub_eq_add_neg, CharTwo.neg_eq,
    map_add, map_pow, RatFunc.algebraMap_X]

private lemma ordinaryPaperX_negPZero_add_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
              (ordinaryPZeroY W)) 0)) =
      algebraMap F[X] (RatFunc F) (ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2 := by
  rw [ordinaryPaperX_addX_Q_eq W ordinaryPZeroX_ne_QX]
  rw [ordinaryPaperX_pZeroX, ordinaryPaperY_neg_pZeroY W]
  rw [algebraMap_charTwoFrobeniusPolynomial]
  simp only [ordinaryMinusOneNumerator, map_add, map_pow,
    RatFunc.algebraMap_X, sub_eq_add_neg, CharTwo.neg_eq]
  let q := Nat.card F
  let t : RatFunc F := RatFunc.X
  let r := t ^ q
  let u := algebraMap F[X] (RatFunc F) (ordinaryU W)
  let a := RatFunc.C W.a₂
  let b := RatFunc.C W.a₆
  let s := u / t + r
  let L := r + t
  let n := t ^ (2 * q + 1) + t ^ (q + 2) + t ^ (q + 1) + u
  change (s / L) ^ 2 + s / L + b / t ^ 2 + r = n / L ^ 2
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hL : L ≠ 0 := by
    dsimp only [L, r, t, q]
    rw [← algebraMap_charTwoFrobeniusPolynomial (F := F)]
    exact RatFunc.algebraMap_ne_zero
      (charTwoFrobeniusPolynomial_ne_zero (F := F))
  have hu := congrArg (algebraMap F[X] (RatFunc F)) (ordinaryU_identity W)
  rw [ordinaryH_pow_card W] at hu
  simp only [ordinaryH, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C] at hu
  change u ^ 2 + t ^ (q + 1) * u =
    t ^ 2 * (t ^ (3 * q) + a * t ^ (2 * q) + b) +
      t ^ (2 * q) * (t ^ 3 + a * t ^ 2 + b) at hu
  have htq1 : t ^ (q + 1) = t * r := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have ht2q : t ^ (2 * q) = r ^ 2 := by
    dsimp only [r]
    calc
      t ^ (2 * q) = t ^ (q * 2) := by congr 1; omega
      _ = (t ^ q) ^ 2 := pow_mul t q 2
  have ht3q : t ^ (3 * q) = r ^ 3 := by
    dsimp only [r]
    calc
      t ^ (3 * q) = t ^ (q * 3) := by congr 1; omega
      _ = (t ^ q) ^ 3 := pow_mul t q 3
  rw [htq1, ht2q, ht3q] at hu
  have hu' : u ^ 2 + t * r * u =
      t ^ 2 * r ^ 3 + b * t ^ 2 + t ^ 3 * r ^ 2 + b * r ^ 2 := by
    have hcancel : a * t ^ 2 * r ^ 2 + a * t ^ 2 * r ^ 2 = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination hu + hcancel
  dsimp only [s, n]
  field_simp [ht, hL]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  linear_combination hu' +
    (u * t * t ^ q + t * t ^ q * b + t ^ 2 * t ^ (q * 2) +
      t ^ 2 * t ^ (q * 3) + t ^ 2 * b + t ^ 3 * t ^ (q * 2) +
        t ^ (q * 2) * b) * htwo

private lemma ordinaryPoint_neg_one_eq_some [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ∃ y hxy, ordinaryPoint W (-1) =
      .some
        ((ordinaryTwist W).toAffine.addX (ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
              (ordinaryPZeroY W)) 0)) y hxy := by
  have hp : (ordinaryTwist W).toAffine.Nonsingular
      (ordinaryPZeroX (F := F)) (ordinaryPZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (ordinaryPZero_equation W)
  have hneg : (ordinaryTwist W).toAffine.Nonsingular
      (ordinaryPZeroX (F := F))
      ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
        (ordinaryPZeroY W)) :=
    ((ordinaryTwist W).toAffine.nonsingular_neg _ _).mpr hp
  have hnegP :
      -ordinaryPZero W = .some (ordinaryPZeroX (F := F))
        ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
          (ordinaryPZeroY W)) hneg := by
    rw [show ordinaryPZero W =
      .some (ordinaryPZeroX (F := F)) (ordinaryPZeroY W) hp from rfl]
    rw [WeierstrassCurve.Affine.Point.neg_some]
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (ordinaryTwist W).toAffine) ordinaryPZeroX_ne_QX
    (h₁ := hneg)
    (h₂ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (ordinaryQ_equation W))
  rw [← hnegP, ← show ordinaryQ W = .some (RatFunc.X ^ 3) 0 _ from rfl]
    at hadd
  have hpoint : ordinaryPoint W (-1) =
      -(-ordinaryPZero W + ordinaryQ W) := by
    unfold ordinaryPoint
    simp only [neg_one_zsmul]
    abel
  rw [hpoint, hadd, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩

private lemma ordinaryD_neg_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ordinaryD W (-1) = Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hxy, hpoint⟩ := ordinaryPoint_neg_one_eq_some W
  unfold ordinaryD
  rw [hpoint]
  change
    (RatFunc.num
      (ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
              (ordinaryPZeroY W)) 0)))).natDegree = _
  rw [ordinaryPaperX_negPZero_add_Q W]
  rw [num_natDegree_ordinaryMinusOneRat W]
  exact (ordinaryPointCount_eq_fiber_sum W).symm

private lemma ordinary_product_formula {R : Type*} [CommRing R] [CharP R 2]
    (t f g b z : R)
    (curve : z ^ 2 + t * f * g * z + t ^ 2 * f ^ 3 * g +
      b * t ^ 2 * g ^ 4 + t ^ 3 * f ^ 2 * g ^ 2 + b * f ^ 2 * g ^ 2 = 0) :
    (t * f * (t * g + f) + t * f * g + z) *
        (t * f * (t * g + f) + z) =
      (t ^ 2 * f ^ 2 + b * g ^ 2) * (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination curve +
    (-t * f * g ^ 3 * b + t * f ^ 2 * z + t ^ 2 * f * g * z -
      t ^ 2 * g ^ 4 * b - f ^ 2 * g ^ 2 * b) * htwo

private def ordinaryNeighborFirst (W : WeierstrassCurve F) (f g : F[X]) : F[X] :=
  (X * f) ^ 2 + C W.a₆ * g ^ 2

private def ordinaryNeighborSecond (f g : F[X]) : F[X] :=
  X * f * g

private def neighborDenominator (f g : F[X]) : F[X] :=
  (X * g + f) ^ 2

private lemma ordinaryNeighborFirst_natDegree
    (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
    (hdegree : g.natDegree < f.natDegree) :
    (ordinaryNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  have hremainder : (C W.a₆ * g ^ 2).natDegree < 2 * f.natDegree + 2 := by
    calc
      (C W.a₆ * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
      _ < 2 * f.natDegree + 2 := by omega
  unfold ordinaryNeighborFirst
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hmain
  · rwa [hmain]

private lemma ordinaryNeighbor_primitive [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
    PrimitiveTriple (ordinaryNeighborFirst W f g)
      (ordinaryNeighborSecond f g) (neighborDenominator f g) := by
  have hb : W.a₆ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
    exact h
  apply primitiveTriple_of_no_common_irreducible
    (pow_ne_zero 2 hden)
  intro p hp hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpD : p ∣ X * g + f := hprime.dvd_of_dvd_pow hpDen
  have forceG (hpMain : p ∣ (X * f) ^ 2) : p ∣ g := by
    have hpRest : p ∣ C W.a₆ * g ^ 2 := by
      have hdifference := hpFirst.sub hpMain
      convert hdifference using 1
      unfold ordinaryNeighborFirst
      ring
    rcases hprime.dvd_mul.mp hpRest with hpC | hpg
    · have hCunit : IsUnit (C W.a₆) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
      exact (hprime.not_dvd_one
        (hpC.trans (isUnit_iff_dvd_one.mp hCunit))).elim
    · exact hprime.dvd_of_dvd_pow hpg
  have commonDvd (hpf : p ∣ f) (hpg : p ∣ g) : False :=
    hp.not_isUnit (hfg.isUnit_of_dvd' hpf hpg)
  rcases hprime.dvd_mul.mp hpSecond with hpXf | hpg
  · rcases hprime.dvd_mul.mp hpXf with hpX | hpf
    · have hpMain : p ∣ (X * f) ^ 2 := by
        simpa [pow_two] using (hpX.mul_right f).mul_right (X * f)
      have hpg := forceG hpMain
      have hpf : p ∣ f := by
        have hdifference := hpD.sub (hpX.mul_right g)
        convert hdifference using 1
        ring
      exact commonDvd hpf hpg
    · have hpMain : p ∣ (X * f) ^ 2 := by
        simpa [pow_two] using hpXf.mul_right (X * f)
      exact commonDvd hpf (forceG hpMain)
  · have hpf : p ∣ f := by
      have hdifference := hpD.sub (hpg.mul_left X)
      convert hdifference using 1
      ring
    exact commonDvd hpf hpg

private lemma ordinaryNeighborFirst_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (ordinaryNeighborFirst W r.num r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
        (RatFunc.X + r) ^ 2 := by
  simp only [ordinaryNeighborFirst, neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d := by
    exact (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    ((RatFunc.X * algebraMap F[X] (RatFunc F) r.num) ^ 2 +
        RatFunc.C W.a₆ * d ^ 2) /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show (RatFunc.X * (r * d)) ^ 2 + RatFunc.C W.a₆ * d ^ 2 =
      d ^ 2 * (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
      d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

private lemma ordinaryNeighborSecond_ratio (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (ordinaryNeighborSecond r.num r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  simp only [ordinaryNeighborSecond, neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d := by
    exact (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    RatFunc.X * algebraMap F[X] (RatFunc F) r.num * d /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show RatFunc.X * (r * d) * d = d ^ 2 * (RatFunc.X * r) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
      d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

private lemma ordinary_neighbor_plus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    (s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
      (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * s) /
        (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma ordinary_neighbor_minus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
      (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * r + RatFunc.X * s) /
        (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  have hsr2 : (s + r) ^ 2 =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆ + r * s + r ^ 2 := by
    calc
      (s + r) ^ 2 = s ^ 2 + r ^ 2 := by
        rw [add_sq, show (2 : RatFunc F) = 0 from CharTwo.two_eq_zero]
        ring
      _ = _ := by rw [hs2]
  rw [div_pow, hsr2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma ordinary_neighbor_pair_product [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) *
      (((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
        (RatFunc.X + r) ^ 2 := by
  rw [ordinary_neighbor_plus W heq hdiff,
    ordinary_neighbor_minus W heq hdiff]
  have heq' := heq
  field_simp [RatFunc.X_ne_zero] at heq'
  have heq'' :
      s * r * RatFunc.X ^ 2 + s ^ 2 * RatFunc.X ^ 2 =
        r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
          r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆ := by
    calc
      _ = s * (s + r) * RatFunc.X ^ 2 := by ring
      _ = r ^ 2 *
          (r * RatFunc.X ^ 2 + (RatFunc.X ^ 3 + RatFunc.C W.a₆)) +
            RatFunc.X ^ 2 * RatFunc.C W.a₆ := heq'
      _ = _ := by ring
  have hcurve :
      (RatFunc.X * s) ^ 2 + RatFunc.X * r * (RatFunc.X * s) +
        RatFunc.X ^ 2 * r ^ 3 + RatFunc.C W.a₆ * RatFunc.X ^ 2 +
          RatFunc.X ^ 3 * r ^ 2 + RatFunc.C W.a₆ * r ^ 2 = 0 := by
    calc
      _ = (s * r * RatFunc.X ^ 2 + s ^ 2 * RatFunc.X ^ 2) +
          (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
            r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) := by
            ring
      _ = (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
            r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) +
          (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
            r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) := by
              rw [heq'']
      _ = 0 := CharTwo.add_self_eq_zero _
  have hcurve' :
      (RatFunc.X * s) ^ 2 + RatFunc.X * r * 1 * (RatFunc.X * s) +
        RatFunc.X ^ 2 * r ^ 3 * 1 +
          RatFunc.C W.a₆ * RatFunc.X ^ 2 * 1 ^ 4 +
            RatFunc.X ^ 3 * r ^ 2 * 1 ^ 2 +
              RatFunc.C W.a₆ * r ^ 2 * 1 ^ 2 = 0 := by
    simpa using hcurve
  have hformula := ordinary_product_formula RatFunc.X r 1
    (RatFunc.C W.a₆) (RatFunc.X * s) hcurve'
  field_simp [hdiff]
  linear_combination hformula

private lemma ordinary_neighbor_pair_sum [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) +
      (((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
      RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff', RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero]
  ring

private lemma ordinaryPaperY_negY [CharP F 2]
    (W : WeierstrassCurve F) (x y : RatFunc F) :
    ordinaryPaperY ((ordinaryTwist W).toAffine.negY x y) =
      ordinaryPaperY y + ordinaryPaperX x := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist,
    sub_eq_add_neg, CharTwo.neg_eq]
  unfold ordinaryPaperY ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma neighborPolynomial_ne_zero (r : RatFunc F)
    (hdiff : RatFunc.X + r ≠ 0) : X * r.denom + r.num ≠ 0 := by
  intro hzero
  have hden : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num =
      r * algebraMap F[X] (RatFunc F) r.denom :=
    (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  have hmap := congrArg (algebraMap F[X] (RatFunc F)) hzero
  simp only [map_add, map_mul, RatFunc.algebraMap_X, map_zero] at hmap
  rw [hnum] at hmap
  apply hdiff
  exact (mul_eq_zero.mp (show
    (RatFunc.X + r) * algebraMap F[X] (RatFunc F) r.denom = 0 by
      linear_combination hmap)).resolve_right hden

private lemma ordinary_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (ordinaryTwist W).toAffine.Nonsingular x y}
    {hMinus : (ordinaryTwist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (ordinaryTwist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (ordinaryTwist W).toAffine.Point) + ordinaryQ W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (ordinaryTwist W).toAffine.Point) - ordinaryQ W)
    (hdegree : (ordinaryPaperX x).denom.natDegree <
      (ordinaryPaperX x).num.natDegree)
    (hdegreeMinus : (ordinaryPaperX xMinus).denom.natDegree <
      (ordinaryPaperX xMinus).num.natDegree)
    (hdegreePlus : (ordinaryPaperX xPlus).denom.natDegree <
      (ordinaryPaperX xPlus).num.natDegree) :
    (ordinaryPaperX xMinus).num.natDegree +
        (ordinaryPaperX xPlus).num.natDegree =
      2 * (ordinaryPaperX x).num.natDegree + 2 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (ordinaryTwist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus =
      (ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0) :=
    hplusEq.1
  have hneg : (ordinaryTwist W).toAffine.Nonsingular x
      ((ordinaryTwist W).toAffine.negY x y) :=
    ((ordinaryTwist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (ordinaryTwist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (ordinaryTwist W).toAffine.Point) - ordinaryQ W =
    -(-(.some x y hxy : (ordinaryTwist W).toAffine.Point) + ordinaryQ W) by
      abel] at hminusEq
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl] at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus =
      (ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.negY x y) 0) := hminusEq.1
  have hrPlus : ordinaryPaperX xPlus =
      (ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
    rw [hxPlus]
    exact ordinaryPaperX_addX_Q_eq W hxQ
  have hrMinus : ordinaryPaperX xMinus =
      ((ordinaryPaperY y + ordinaryPaperX x) /
          (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        (ordinaryPaperY y + ordinaryPaperX x) /
          (ordinaryPaperX x - RatFunc.X) +
            RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
    rw [hxMinus, ordinaryPaperX_addX_Q_eq W hxQ,
      ordinaryPaperY_negY W]
  have heq := ordinary_paper_coordinates_equation W hxy
  have hdiff : RatFunc.X + ordinaryPaperX x ≠ 0 := by
    intro hzero
    apply hxQ
    have hr : ordinaryPaperX x = RatFunc.X := by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
    unfold ordinaryPaperX at hr
    calc
      x = RatFunc.X * RatFunc.X ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp hr
      _ = RatFunc.X ^ 3 := by ring
  have hpairProd := ordinary_neighbor_pair_product W heq hdiff
  have hpairSum := ordinary_neighbor_pair_sum W
    (s := ordinaryPaperY y) hdiff
  rw [← hrPlus, ← hrMinus] at hpairProd hpairSum
  have hprod :
      algebraMap F[X] (RatFunc F)
          (ordinaryNeighborFirst W (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) /
        algebraMap F[X] (RatFunc F)
          (neighborDenominator (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) =
        ordinaryPaperX xMinus * ordinaryPaperX xPlus := by
    rw [ordinaryNeighborFirst_ratio]
    calc
      _ = ordinaryPaperX xPlus * ordinaryPaperX xMinus := hpairProd.symm
      _ = ordinaryPaperX xMinus * ordinaryPaperX xPlus := by ring
  have hsum :
      algebraMap F[X] (RatFunc F)
          (ordinaryNeighborSecond (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) /
        algebraMap F[X] (RatFunc F)
          (neighborDenominator (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) =
        ordinaryPaperX xMinus + ordinaryPaperX xPlus := by
    rw [ordinaryNeighborSecond_ratio]
    calc
      _ = ordinaryPaperX xPlus + ordinaryPaperX xMinus := hpairSum.symm
      _ = ordinaryPaperX xMinus + ordinaryPaperX xPlus := by ring
  have hpoly : X * (ordinaryPaperX x).denom + (ordinaryPaperX x).num ≠ 0 :=
    neighborPolynomial_ne_zero _ hdiff
  have hprimitive := ordinaryNeighbor_primitive W
    (RatFunc.isCoprime_num_denom (ordinaryPaperX x)) hpoly
  have hout : neighborDenominator (ordinaryPaperX x).num
      (ordinaryPaperX x).denom ≠ 0 := pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout
    (ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod hsum
  have hcenter := ordinaryNeighborFirst_natDegree W
    (RatFunc.num_ne_zero (ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega

private lemma num_natDegree_div_of_isCoprime (p q : F[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) q)).natDegree = p.natDegree := by
  rw [charTwo_natDegree_num_div p q hq]
  have hgUnit : IsUnit (gcd p q) :=
    hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hg : gcd p q ≠ 0 := hgUnit.ne_zero
  have hmul : gcd p q * (p / gcd p q) = p :=
    EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hquot : p / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hp hmul.symm
  have hdegree := Polynomial.natDegree_mul hg hquot
  rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hgUnit, zero_add] at hdegree
  exact hdegree.symm

private lemma ordinaryPoint_sub_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ordinaryPoint W (n - 1) = ordinaryPoint W n - ordinaryQ W := by
  have hstep := ordinaryPoint_add_one W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel

private lemma ordinaryD_eq_one_of_point_eq_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = ordinaryQ W) : ordinaryD W n = 1 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  change (RatFunc.num (ordinaryPaperX (RatFunc.X ^ 3))).natDegree = 1
  rw [ordinaryPaperX_Q_coordinate]
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

private lemma ordinaryD_eq_one_of_point_eq_neg_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = -ordinaryQ W) : ordinaryD W n = 1 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num (ordinaryPaperX (RatFunc.X ^ 3))).natDegree = 1
  rw [ordinaryPaperX_Q_coordinate]
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

private lemma ordinaryQ_y_ne_negY [CharP F 2]
    (W : WeierstrassCurve F) :
    (0 : RatFunc F) ≠
      (ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0 := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  simpa only [add_zero] using
    (mul_ne_zero (RatFunc.X_ne_zero (K := F))
      (pow_ne_zero 3 (RatFunc.X_ne_zero (K := F)))).symm

private def ordinaryDoubleNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 + C W.a₆

private lemma ordinaryPaperX_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)) =
      algebraMap F[X] (RatFunc F) (ordinaryDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (X ^ 2) := by
  rw [(ordinaryTwist W).toAffine.slope_of_Y_ne rfl
    (ordinaryQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    ordinaryTwist, ordinaryPaperX, map_add, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ordinaryDoubleNumerator, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  field_simp [RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma ordinaryDoubleNumerator_natDegree (W : WeierstrassCurve F) :
    (ordinaryDoubleNumerator W).natDegree = 4 := by
  unfold ordinaryDoubleNumerator
  compute_degree
  norm_num

private lemma ordinaryDoubleNumerator_coprime [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    IsCoprime (ordinaryDoubleNumerator W) (X ^ 2) := by
  have hb : W.a₆ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
    exact h
  refine ⟨C W.a₆⁻¹, C W.a₆⁻¹ * X ^ 2, ?_⟩
  unfold ordinaryDoubleNumerator
  have hinv : C W.a₆⁻¹ * C W.a₆ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hb, C_1]
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination hinv + X ^ 4 * C W.a₆⁻¹ * htwo

private lemma ordinary_num_natDegree_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (ordinaryDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (X ^ 2))).natDegree = 4 := by
  rw [num_natDegree_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := ordinaryDoubleNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (pow_ne_zero 2 X_ne_zero) (ordinaryDoubleNumerator_coprime W)]
  exact ordinaryDoubleNumerator_natDegree W

private lemma ordinaryD_eq_four_of_point_eq_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = ordinaryQ W + ordinaryQ W) :
    ordinaryD W n = 4 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (ordinaryQ_y_ne_negY W)]
  change
    (RatFunc.num
      (ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)))).natDegree = 4
  rw [ordinaryPaperX_doubleQ W, ordinary_num_natDegree_doubleQ W]

private lemma ordinaryD_eq_four_of_point_eq_neg_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = -(ordinaryQ W + ordinaryQ W)) :
    ordinaryD W n = 4 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (ordinaryQ_y_ne_negY W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      (ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)))).natDegree = 4
  rw [ordinaryPaperX_doubleQ W, ordinary_num_natDegree_doubleQ W]

private lemma ordinaryD_recurrence [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ∀ n, ordinaryD W (n - 1) + ordinaryD W (n + 1) = 2 * ordinaryD W n + 2 := by
  intro n
  cases hn : ordinaryPoint W n with
  | zero =>
      have hplus := ordinaryPoint_add_one W n
      have hminus := ordinaryPoint_sub_one W n
      rw [hn] at hplus hminus
      have hplusQ : ordinaryPoint W (n + 1) = ordinaryQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : ordinaryPoint W (n - 1) = -ordinaryQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := ordinaryD_eq_one_of_point_eq_Q W hplusQ
      have hdMinus := ordinaryD_eq_one_of_point_eq_neg_Q W hminusQ
      have hd : ordinaryD W n = 0 := by simp [ordinaryD, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : ordinaryPoint W (n - 1) with
      | zero =>
          have hsub := ordinaryPoint_sub_one W n
          rw [hn, hminusPoint] at hsub
          have hnQ : ordinaryPoint W n = ordinaryQ W := by
            have hxyQ :
                (.some x y hxy : (ordinaryTwist W).toAffine.Point) =
                  ordinaryQ W := sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := ordinaryPoint_add_one W n
          rw [hnQ] at hplus
          have hd := ordinaryD_eq_one_of_point_eq_Q W hnQ
          have hdPlus := ordinaryD_eq_four_of_point_eq_two_Q W hplus
          have hdMinus : ordinaryD W (n - 1) = 0 := by
            simp [ordinaryD, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : ordinaryPoint W (n + 1) with
          | zero =>
              have hadd := ordinaryPoint_add_one W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : ordinaryPoint W n = -ordinaryQ W := by
                have htranslated := congrArg
                  (fun P : (ordinaryTwist W).toAffine.Point ↦ P - ordinaryQ W)
                  hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (ordinaryTwist W).toAffine.Point) =
                      -ordinaryQ W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := ordinaryPoint_sub_one W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  ordinaryPoint W (n - 1) =
                    -(ordinaryQ W + ordinaryQ W) := by
                calc
                  ordinaryPoint W (n - 1) = -ordinaryQ W - ordinaryQ W :=
                    hminus
                  _ = -(ordinaryQ W + ordinaryQ W) := by abel
              have hd := ordinaryD_eq_one_of_point_eq_neg_Q W hnNegQ
              have hdMinus :=
                ordinaryD_eq_four_of_point_eq_neg_two_Q W hminusNegTwo
              have hdPlus : ordinaryD W (n + 1) = 0 := by
                simp [ordinaryD, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := ordinaryPoint_add_one W n
              have hminus := ordinaryPoint_sub_one W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (ordinaryTwist W).toAffine.Point) ≠
                    ordinaryQ W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (ordinaryTwist W).toAffine.Point) ≠
                    -ordinaryQ W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (ordinaryTwist W).toAffine.Nonsingular
                  (RatFunc.X ^ 3) 0 :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (ordinaryQ_equation W)
              have hxQ : x ≠ RatFunc.X ^ 3 := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
                  exact heq
              have hdegree := ordinary_num_degree W hn
              have hdegreeMinus := ordinary_num_degree W hminusPoint
              have hdegreePlus := ordinary_num_degree W hplusPoint
              have hgeneric := ordinary_generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [ordinaryD, hn, hminusPoint, hplusPoint] using hgeneric

private lemma ordinary_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  exact ⟨{
    d := ordinaryD W
    zero := ordinaryD_zero W
    negOne := ordinaryD_neg_one W
    recurrence := ordinaryD_recurrence W
    noAdjacentZeros := ordinaryNoAdjacentZeros W }⟩

private def superH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₄ * X + C W.a₆

private def superV [Finite F] (W : WeierstrassCurve F) : F[X] :=
  frobeniusTail (superH W) (C W.a₃) (charTwoExponent (F := F))

private lemma superH_pow_card [Finite F] (W : WeierstrassCurve F) :
    superH W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₄ * X ^ Nat.card F + C W.a₆ := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  rw [← @FiniteField.expand_card F _ fintypeF]
  simp only [superH, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring

private lemma superV_identity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superV W ^ 2 + C W.a₃ * superV W =
      superH W ^ Nat.card F + superH W := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    intro ha
    apply h
    simp [ha]
  let fintypeF : Fintype F := Fintype.ofFinite F
  have haq : W.a₃ ^ Nat.card F = W.a₃ := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact @FiniteField.pow_card F _ fintypeF W.a₃
  have haq1 : W.a₃ ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact @FiniteField.pow_card_sub_one_eq_one F _ fintypeF W.a₃ ha
  have htail := frobeniusTail_identity (superH W) (C W.a₃)
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F)] at htail
  have hCq : C W.a₃ ^ Nat.card F = C W.a₃ := by rw [← map_pow, haq]
  have hCq1 : C W.a₃ ^ (2 * (Nat.card F - 1)) = 1 := by
    rw [show 2 * (Nat.card F - 1) = (Nat.card F - 1) * 2 by omega,
      pow_mul, ← map_pow, haq1, map_one, one_pow]
  rw [hCq, hCq1, one_mul] at htail
  exact htail

private def superTwist (W : WeierstrassCurve F) : WeierstrassCurve (RatFunc F) :=
  ⟨0, 0, RatFunc.C W.a₃, RatFunc.C W.a₄,
    RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X⟩

private lemma superTwist_discriminant [CharP F 2]
    (W : WeierstrassCurve F) : (superTwist W).Δ = RatFunc.C W.a₃ ^ 4 := by
  simp only [superTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, sub_zero, CharTwo.neg_eq]
  ring_nf
  rw [CharTwo.neg_eq]

private instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] : (superTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, superTwist_discriminant,
    isUnit_iff_ne_zero]
  apply pow_ne_zero
  have ha : W.a₃ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    intro ha
    apply h
    simp [ha]
  intro hC
  apply ha
  apply RatFunc.C_injective
  simpa using hC

private lemma superQ_equation [CharP F 2] (W : WeierstrassCurve F) :
    (superTwist W).toAffine.Equation RatFunc.X 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [superTwist]

private def superQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (superQ_equation W)

private def superPZeroX [Finite F] : RatFunc F := RatFunc.X ^ Nat.card F

private def superPZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (superV W)

private lemma super_pZero_polynomial_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superV W ^ 2 + C W.a₃ * superV W =
      (X ^ Nat.card F) ^ 3 + C W.a₄ * X ^ Nat.card F +
        (X ^ 3 + C W.a₄ * X) := by
  rw [superV_identity W, superH_pow_card W]
  unfold superH
  ring_nf
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination C W.a₆ * htwo

private lemma superPZero_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.Equation (superPZeroX (F := F))
      (superPZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (algebraMap F[X] (RatFunc F))
    (super_pZero_polynomial_equation W)
  simpa only [superTwist, superPZeroX, superPZeroY, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, add_zero] using h

private def superPZero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (superPZero_equation W)

private def superPoint [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] (n : ℤ) :
    (superTwist W).toAffine.Point := superPZero W + n • superQ W

private def superD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (n : ℤ) : ℕ :=
  match superPoint W n with
  | 0 => 0
  | .some x _ _ => (RatFunc.num x).natDegree

private lemma superPoint_add_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] (n : ℤ) :
    superPoint W (n + 1) = superPoint W n + superQ W := by
  rw [superPoint, superPoint, add_one_zsmul]
  abel

private lemma superQ_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superQ W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma superD_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superD W 0 = Nat.card F := by
  rw [superD, superPoint]
  simp only [zero_zsmul, add_zero, superPZero, WeierstrassCurve.Affine.Point.mk,
    superPZeroX]
  change (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
    Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]

private lemma super_num_degree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {x y : RatFunc F} (hxy : (superTwist W).toAffine.Nonsingular x y) :
    (RatFunc.denom x).natDegree < (RatFunc.num x).natDegree := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    intro ha
    apply h
    simp [ha]
  have hCa : RatFunc.C W.a₃ ≠ 0 := by
    intro hzero
    apply ha
    apply RatFunc.C_injective
    simpa using hzero
  have heq :
      y ^ 2 + RatFunc.C W.a₃ * y =
        x ^ 3 + RatFunc.C W.a₄ * x +
          RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X := by
    have heq' := hxy.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq'
    simp only [superTwist, zero_mul, add_zero] at heq'
    linear_combination heq'
  have hxpos : 0 < x.intDegree := by
    by_contra hxnot
    have hx : x.intDegree ≤ 0 := le_of_not_gt hxnot
    let lower := x ^ 3 + RatFunc.C W.a₄ * x + RatFunc.C W.a₄ * RatFunc.X
    have hx3 : (x ^ 3).intDegree ≤ 0 := intDegree_pow_le_zero hx 3
    have hbx : (RatFunc.C W.a₄ * x).intDegree ≤ 0 := by
      simpa using intDegree_mul_le_of_le (x := RatFunc.C W.a₄) (y := x)
        (m := 0) (n := 0) (by norm_num) (by simp) hx
    have hbX : (RatFunc.C W.a₄ * RatFunc.X).intDegree ≤ 1 := by
      simpa using intDegree_mul_le_of_le
        (x := RatFunc.C W.a₄) (y := RatFunc.X)
        (m := 0) (n := 1) (by norm_num) (by simp) (by simp)
    have hlower : lower.intDegree ≤ 1 := by
      dsimp only [lower]
      have hfirst := intDegree_add_le_of_le (m := 1) (by norm_num)
        (hx3.trans (by norm_num)) (hbx.trans (by norm_num))
      exact intDegree_add_le_of_le (m := 1) (by norm_num) hfirst hbX
    have hX3 : (RatFunc.X ^ 3 : RatFunc F).intDegree = 3 := by
      rw [intDegree_pow RatFunc.X_ne_zero]
      norm_num
    have hrhs : (RatFunc.X ^ 3 + lower).intDegree = 3 := by
      rw [intDegree_add_eq_left_of_lt (pow_ne_zero 3 RatFunc.X_ne_zero)]
      · exact hX3
      · rw [hX3]
        omega
    have heq' :
        y ^ 2 + RatFunc.C W.a₃ * y = RatFunc.X ^ 3 + lower := by
      dsimp only [lower]
      linear_combination heq
    by_cases hy0 : y = 0
    · subst y
      have hrhs0 : RatFunc.X ^ 3 + lower = 0 := by
        simpa using heq'.symm
      rw [hrhs0] at hrhs
      norm_num at hrhs
    by_cases hy : y.intDegree ≤ 0
    · have hy2 : (y ^ 2).intDegree ≤ 0 := intDegree_pow_le_zero hy 2
      have hay : (RatFunc.C W.a₃ * y).intDegree ≤ 0 := by
        simpa using intDegree_mul_le_of_le (x := RatFunc.C W.a₃) (y := y)
          (m := 0) (n := 0) (by norm_num) (by simp) hy
      have hlhs : (y ^ 2 + RatFunc.C W.a₃ * y).intDegree ≤ 0 :=
        intDegree_add_le_of_le (m := 0) (by norm_num) hy2 hay
      have hdegrees := congrArg RatFunc.intDegree heq'
      rw [hrhs] at hdegrees
      omega
    · have hypos : 0 < y.intDegree := lt_of_not_ge hy
      have hy2 : (y ^ 2).intDegree = 2 * y.intDegree := by
        rw [intDegree_pow hy0]
        norm_num
      have hay : (RatFunc.C W.a₃ * y).intDegree = y.intDegree := by
        rw [RatFunc.intDegree_mul hCa hy0]
        simp
      have hlhs :
          (y ^ 2 + RatFunc.C W.a₃ * y).intDegree = 2 * y.intDegree := by
        rw [intDegree_add_eq_left_of_lt (pow_ne_zero 2 hy0), hy2]
        rw [hay]
        omega
      have hdegrees := congrArg RatFunc.intDegree heq'
      rw [hlhs, hrhs] at hdegrees
      omega
  unfold RatFunc.intDegree at hxpos
  omega

private lemma superD_eq_zero_iff [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (n : ℤ) :
    superD W n = 0 ↔ superPoint W n = 0 := by
  cases hp : superPoint W n with
  | zero =>
      constructor
      · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
      · intro _
        simp [superD, hp]
  | some x y hxy =>
      have hdeg := super_num_degree W hxy
      constructor
      · intro hd
        simp only [superD, hp] at hd
        omega
      · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim

private lemma superNoAdjacentZeros [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    : ∀ n, superD W n = 0 → superD W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (superD_eq_zero_iff W n).mp hn
  have hp1 := (superD_eq_zero_iff W (n + 1)).mp hn1
  apply superQ_ne_zero W
  have hs := superPoint_add_one W n
  rw [hp, hp1] at hs
  simpa using hs.symm

private lemma super_a₃_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    W.a₃ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
  intro ha
  apply h
  simp [ha]

private def superMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * superV W + C (W.a₃ ^ 2)

private lemma superH_natDegree (W : WeierstrassCurve F) :
    (superH W).natDegree = 3 := by
  unfold superH
  compute_degree <;> norm_num

private lemma frobeniusTail_super_natDegree
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (superH W) (C W.a₃) e).natDegree =
      3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusTail, superH_natDegree]
  | more e ih ih1 =>
      rw [frobeniusTail]
      have htail : frobeniusTail (superH W) (C W.a₃) (e + 1) ≠ 0 := by
        intro hzero
        have hdegree := ih1 (by omega)
        rw [hzero] at hdegree
        simp at hdegree
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_pow, ih1 (by omega)]
        simp [pow_succ]
        ring
      · calc
          (C W.a₃ ^ (2 ^ (e + 2) - 2) * superH W).natDegree =
              (C (W.a₃ ^ (2 ^ (e + 2) - 2)) * superH W).natDegree := by
                rw [map_pow]
          _ ≤ (superH W).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ = 3 := superH_natDegree W
          _ < (frobeniusTail (superH W) (C W.a₃) (e + 1) ^ 2).natDegree := by
            rw [natDegree_pow, ih1 (by omega)]
            rw [show e + 1 - 1 = e by omega]
            have hpow : 0 < 2 ^ e := pow_pos (by norm_num) e
            nlinarith

private lemma superV_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (superV W).natDegree = 3 * 2 ^ (charTwoExponent (F := F) - 1) :=
  frobeniusTail_super_natDegree W _ (charTwoExponent_pos (F := F))

private lemma superMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (superMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  let e := charTwoExponent (F := F)
  let half := 2 ^ (e - 1)
  have he : 0 < e := charTwoExponent_pos (F := F)
  have hcard : Nat.card F = 2 * half := by
    rw [card_eq_two_pow (F := F)]
    change 2 ^ e = 2 * half
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [half]
    rw [hk, pow_succ, Nat.succ_sub_one]
    omega
  have hhalf : 1 ≤ half := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hV : (superV W).natDegree ≤ 2 * Nat.card F := by
    rw [superV_natDegree W]
    change 3 * half ≤ 2 * Nat.card F
    rw [hcard]
    omega
  let remainder := X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * superV W + C (W.a₃ ^ 2)
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have h₁ : (X ^ (Nat.card F + 2) : F[X]).natDegree ≤
        2 * Nat.card F := by rw [natDegree_X_pow]; omega
    have h₂ : (C W.a₄ * (X ^ Nat.card F + X)).natDegree ≤
        2 * Nat.card F := by
      calc
        _ ≤ (X ^ Nat.card F + X : F[X]).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ ≤ max (Nat.card F) 1 := by
          exact (natDegree_add_le _ _).trans (max_le
            (by rw [natDegree_X_pow]; exact le_max_left _ _)
            (by rw [natDegree_X]; exact le_max_right _ _))
        _ ≤ 2 * Nat.card F := by omega
    have h₃ : (C W.a₃ * superV W).natDegree ≤ 2 * Nat.card F :=
      (Polynomial.natDegree_C_mul_le _ _).trans hV
    have h₄ : (C (W.a₃ ^ 2) : F[X]).natDegree ≤ 2 * Nat.card F := by
      rw [natDegree_C]
      omega
    dsimp only [remainder]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le h₁ h₂)) h₃)) h₄)
  have heq : superMinusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + remainder := by
    unfold superMinusOneNumerator remainder
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega

private lemma eval_superV [Finite F] (W : WeierstrassCurve F) (x : F) :
    (superV W).eval x =
      frobeniusValue ((superH W).eval x) W.a₃
        (charTwoExponent (F := F)) := by
  simp only [superV, eval_frobeniusTail, eval_C]

private lemma eval_superMinusOneNumerator [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F) :
    (superMinusOneNumerator W).eval x =
      W.a₃ * frobeniusValue ((superH W).eval x) W.a₃
        (charTwoExponent (F := F)) + W.a₃ ^ 2 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  simp only [superMinusOneNumerator, eval_add, eval_mul, eval_pow, eval_X,
    eval_C, eval_superV, hx2q1, hxq2, hxq]
  have hcancel₁ : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  have hcancel₂ : W.a₄ * (x + x) = 0 := by rw [CharTwo.add_self_eq_zero, mul_zero]
  linear_combination hcancel₁ + hcancel₂

private lemma superEquation_iff_fiber [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔
      y ^ 2 + W.a₃ * y = (superH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF,
    WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF, zero_mul, add_zero,
    superH, eval_add, eval_pow, eval_X, eval_mul, eval_C]

private def affineSolutionsEquivSuperFibers [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, charTwoFiber W.a₃ ((superH W).eval x) where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (superEquation_iff_fiber W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (superEquation_iff_fiber W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl

private lemma superPointCount_eq_fiber_sum [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (affineSolutionsEquivSuperFibers W), Nat.card_sigma]

private lemma superPZeroX_ne_QX [Finite F] :
    superPZeroX (F := F) ≠ RatFunc.X := by
  intro heq
  have hdegree := congrArg RatFunc.intDegree heq
  simp only [superPZeroX] at hdegree
  rw [intDegree_pow RatFunc.X_ne_zero] at hdegree
  simp only [RatFunc.intDegree_X, mul_one] at hdegree
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega

private lemma superX_negPZero_add_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.addX (superPZeroX (F := F)) RatFunc.X
        ((superTwist W).toAffine.slope (superPZeroX (F := F)) RatFunc.X
          ((superTwist W).toAffine.negY (superPZeroX (F := F))
            (superPZeroY W)) 0) =
      algebraMap F[X] (RatFunc F) (superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne superPZeroX_ne_QX]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    superTwist, superPZeroX, superPZeroY, zero_mul, add_zero,
    sub_eq_add_neg, CharTwo.neg_eq]
  rw [algebraMap_charTwoFrobeniusPolynomial]
  simp only [superMinusOneNumerator, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hL : (RatFunc.X ^ Nat.card F + RatFunc.X : RatFunc F) ≠ 0 := by
    rw [← algebraMap_charTwoFrobeniusPolynomial (F := F)]
    exact RatFunc.algebraMap_ne_zero
      (charTwoFrobeniusPolynomial_ne_zero (F := F))
  have hv := congrArg (algebraMap F[X] (RatFunc F)) (superV_identity W)
  rw [superH_pow_card W] at hv
  simp only [superH, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C] at hv
  field_simp [hL]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  linear_combination hv +
    ((algebraMap F[X] (RatFunc F)) (superV W) * RatFunc.C W.a₃ +
      RatFunc.X ^ (Nat.card F * 3) + RatFunc.C W.a₄ *
        RatFunc.X ^ Nat.card F + RatFunc.C W.a₆ + RatFunc.X ^ 3 +
      RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆) * htwo +
    (-((algebraMap F[X] (RatFunc F)) (superV W) * RatFunc.C W.a₃) +
      RatFunc.X * RatFunc.X ^ (Nat.card F * 2) -
      RatFunc.X * RatFunc.C W.a₄ +
      RatFunc.X ^ 2 * RatFunc.X ^ Nat.card F -
      RatFunc.X ^ Nat.card F * RatFunc.C W.a₄ - RatFunc.C W.a₆) * htwo

private lemma superPoint_neg_one_eq_some [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    ∃ y hxy, superPoint W (-1) =
      .some
        ((superTwist W).toAffine.addX (superPZeroX (F := F)) RatFunc.X
          ((superTwist W).toAffine.slope (superPZeroX (F := F)) RatFunc.X
            ((superTwist W).toAffine.negY (superPZeroX (F := F))
              (superPZeroY W)) 0)) y hxy := by
  have hp : (superTwist W).toAffine.Nonsingular
      (superPZeroX (F := F)) (superPZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (superPZero_equation W)
  have hneg : (superTwist W).toAffine.Nonsingular
      (superPZeroX (F := F))
      ((superTwist W).toAffine.negY (superPZeroX (F := F))
        (superPZeroY W)) :=
    ((superTwist W).toAffine.nonsingular_neg _ _).mpr hp
  have hnegP :
      -superPZero W = .some (superPZeroX (F := F))
        ((superTwist W).toAffine.negY (superPZeroX (F := F))
          (superPZeroY W)) hneg := by
    rw [show superPZero W =
      .some (superPZeroX (F := F)) (superPZeroY W) hp from rfl]
    rw [WeierstrassCurve.Affine.Point.neg_some]
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (superTwist W).toAffine) superPZeroX_ne_QX
    (h₁ := hneg)
    (h₂ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (superQ_equation W))
  rw [← hnegP, ← show superQ W = .some RatFunc.X 0 _ from rfl] at hadd
  have hpoint : superPoint W (-1) = -(-superPZero W + superQ W) := by
    unfold superPoint
    simp only [neg_one_zsmul]
    abel
  rw [hpoint, hadd, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩

private lemma superH_derivative [CharP F 2] (W : WeierstrassCurve F) :
    (superH W).derivative = X ^ 2 + C W.a₄ := by
  unfold superH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [hthree, map_one]
  norm_num

private lemma derivative_frobeniusTail_super [CharP F 2]
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (superH W) (C W.a₃) e).derivative =
      C (W.a₃ ^ (2 ^ e - 2)) * (X ^ 2 + C W.a₄) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [frobeniusTail, derivative_add, derivative_pow, derivative_mul,
    derivative_pow, derivative_C, superH_derivative]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  rw [htwo, map_zero]
  norm_num

private lemma eval_derivative_superMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] (x : F) :
    (superMinusOneNumerator W).derivative.eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have ha : W.a₃ ≠ 0 := super_a₃_ne_zero W
  have haq1 : W.a₃ ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one W.a₃ ha
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hamul : W.a₃ * W.a₃ ^ (Nat.card F - 2) = 1 := by
    calc
      W.a₃ * W.a₃ ^ (Nat.card F - 2) =
          W.a₃ ^ (Nat.card F - 2 + 1) := (pow_succ' _ _).symm
      _ = W.a₃ ^ (Nat.card F - 1) := by congr 1; omega
      _ = 1 := haq1
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  unfold superMinusOneNumerator superV
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [derivative_frobeniusTail_super W _ (charTwoExponent_pos (F := F))]
  rw [← card_eq_two_pow (F := F)]
  simp only [derivative_pow, derivative_X, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, eval_one, hcoeff1, hcoeff2, one_mul, zero_mul,
    hexponent1, hx2q, hqcast, add_zero]
  rw [← mul_assoc, hamul, one_mul]
  simp only [mul_one, zero_add]
  exact CharTwo.add_self_eq_zero (x ^ 2 + W.a₄)

private lemma superMinusOneNumerator_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) : superMinusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := superMinusOneNumerator_natDegree W
  rw [hzero] at hdegree
  have hcard : 0 < Nat.card F := Nat.card_pos
  simp at hdegree

private lemma rootMultiplicity_superNumerator_eq_zero [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] (x : F)
    (hvalue : frobeniusValue ((superH W).eval x) W.a₃
      (charTwoExponent (F := F)) = 0) :
    Polynomial.rootMultiplicity x (superMinusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heval := eval_superMinusOneNumerator W x
  rw [hvalue, mul_zero, zero_add] at heval
  exact (pow_ne_zero 2 (super_a₃_ne_zero W)) (heval.symm.trans hroot)

private lemma superNumerator_sq_dvd_of_value_eq [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (x : F)
    (hvalue : frobeniusValue ((superH W).eval x) W.a₃
      (charTwoExponent (F := F)) = W.a₃) :
    (X - C x) ^ 2 ∣ superMinusOneNumerator W := by
  have hN := superMinusOneNumerator_ne_zero W
  have hroot : (superMinusOneNumerator W).IsRoot x := by
    change (superMinusOneNumerator W).eval x = 0
    rw [eval_superMinusOneNumerator, hvalue]
    simpa only [pow_two] using
      CharTwo.add_self_eq_zero (W.a₃ * W.a₃)
  have hderivativeRoot : (superMinusOneNumerator W).derivative.IsRoot x := by
    exact eval_derivative_superMinusOneNumerator W x
  have hmult : 1 <
      Polynomial.rootMultiplicity x (superMinusOneNumerator W) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mpr
      ⟨hroot, hderivativeRoot⟩
  rw [← Polynomial.le_rootMultiplicity_iff hN]
  omega

private def superMinusOneGCD [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  gcd (superMinusOneNumerator W) (charTwoFrobeniusPolynomial ^ 2)

private lemma count_roots_superMinusOneGCD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (x : F) :
    Multiset.count x (superMinusOneGCD W).roots =
      2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x)) := by
  have hN := superMinusOneNumerator_ne_zero W
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hG : superMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold superMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : superMinusOneGCD W ∣ superMinusOneNumerator W := by
    unfold superMinusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : superMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold superMinusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (charTwoFrobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact eval_charTwoFrobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  have ha : W.a₃ ≠ 0 := super_a₃_ne_zero W
  rcases frobeniusValue_eq_zero_or_eq
      (c := (superH W).eval x) ha with hvalue | hvalue
  · have hupper : Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤ 0 := by
      calc
        Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤
            Polynomial.rootMultiplicity x (superMinusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN x
        _ = 0 := rootMultiplicity_superNumerator_eq_zero W x hvalue
    have hroot : Polynomial.rootMultiplicity x (superMinusOneGCD W) = 0 :=
      Nat.eq_zero_of_le_zero hupper
    rw [Polynomial.count_roots, hroot,
      charTwoFiber_card_eq_two_of_value_eq_zero ha hvalue]
  · have hcommon : (X - C x) ^ 2 ∣ superMinusOneGCD W := by
      unfold superMinusOneGCD
      exact dvd_gcd (superNumerator_sq_dvd_of_value_eq W x hvalue)
        hlinearLsq
    have hlower : 2 ≤ Polynomial.rootMultiplicity x (superMinusOneGCD W) :=
      (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
    have hrootL : Polynomial.rootMultiplicity x
        ((charTwoFrobeniusPolynomial : F[X]) ^ 2) = 2 := by
      rw [← Polynomial.count_roots]
      exact count_roots_charTwoFrobeniusPolynomial_sq x
    have hupper : Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤ 2 := by
      calc
        Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤
            Polynomial.rootMultiplicity x
              ((charTwoFrobeniusPolynomial : F[X]) ^ 2) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
        _ = 2 := hrootL
    have hroot : Polynomial.rootMultiplicity x (superMinusOneGCD W) = 2 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot,
      charTwoFiber_card_eq_zero_of_value_eq ha hvalue]

private lemma superMinusOneGCD_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superMinusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) := by
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hGdivL : superMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold superMinusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (superMinusOneGCD W).Splits :=
    (charTwoFrobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd
      hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (superMinusOneGCD W).roots) =
        (superMinusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (superMinusOneGCD W).roots) (by simp))
  calc
    (superMinusOneGCD W).natDegree =
        (superMinusOneGCD W).roots.card := hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (superMinusOneGCD W).roots := hsum.symm
    _ = ∑ x : F,
        (2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact count_roots_superMinusOneGCD W x

private lemma superMinusOneGCD_natDegree_add_fiber_sum
    [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superMinusOneGCD W).natDegree +
        ∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x)) =
      2 * Nat.card F := by
  rw [superMinusOneGCD_natDegree W, ← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x)) +
        Nat.card (charTwoFiber W.a₃ ((superH W).eval x)))) =
        ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (charTwoFiber_card_le_two W.a₃ _)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]

private lemma superMinusOneQuotient_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superMinusOneNumerator W / superMinusOneGCD W).natDegree =
      (∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) + 1 := by
  have hN := superMinusOneNumerator_ne_zero W
  have hG : superMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold superMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : superMinusOneGCD W ∣ superMinusOneNumerator W := by
    unfold superMinusOneGCD
    exact gcd_dvd_left _ _
  have hmulN : superMinusOneGCD W *
      (superMinusOneNumerator W / superMinusOneGCD W) =
        superMinusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivN
  have hquotN : superMinusOneNumerator W / superMinusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulN
    exact hN hmulN.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotN
  rw [hmulN, superMinusOneNumerator_natDegree W] at hdegreeProduct
  have hdegreeG := superMinusOneGCD_natDegree_add_fiber_sum W
  omega

private lemma num_natDegree_superMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
      (∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (charTwoFrobeniusPolynomial : F[X]) 2]
  rw [charTwo_natDegree_num_div _ _
    (pow_ne_zero 2 charTwoFrobeniusPolynomial_ne_zero)]
  exact superMinusOneQuotient_natDegree W

private lemma superD_neg_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superD W (-1) = Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hxy, hpoint⟩ := superPoint_neg_one_eq_some W
  unfold superD
  rw [hpoint]
  change
    (RatFunc.num
      ((superTwist W).toAffine.addX (superPZeroX (F := F)) RatFunc.X
        ((superTwist W).toAffine.slope (superPZeroX (F := F)) RatFunc.X
          ((superTwist W).toAffine.negY (superPZeroX (F := F))
            (superPZeroY W)) 0))).natDegree = _
  rw [superX_negPZero_add_Q W]
  rw [num_natDegree_superMinusOneRat W]
  exact (superPointCount_eq_fiber_sum W).symm

private lemma super_product_formula {R : Type*} [CommRing R] [CharP R 2]
    (t f g a b z : R)
    (curve : z ^ 2 + a * g ^ 2 * z + f ^ 3 * g + b * f * g ^ 3 +
      t ^ 3 * g ^ 4 + b * t * g ^ 4 = 0) :
    ((t * f + b * g) * (t * g + f) + a * z + a ^ 2 * g ^ 2) *
        ((t * f + b * g) * (t * g + f) + a * z) =
      (t ^ 2 * f ^ 2 + b ^ 2 * g ^ 2 + a ^ 2 * g * (t * g + f)) *
        (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination a ^ 2 * curve +
    (-t * f ^ 2 * g ^ 2 * a ^ 2 + t * f ^ 2 * a * z +
      t * f ^ 3 * b * g + t * b * g ^ 2 * a * z + t ^ 2 * f * g * a * z -
      t ^ 2 * f * g ^ 3 * a ^ 2 + 2 * t ^ 2 * f ^ 2 * b * g ^ 2 +
      t ^ 3 * f * b * g ^ 3 - t ^ 3 * g ^ 4 * a ^ 2 +
      f * b * g * a * z - f ^ 3 * g * a ^ 2) * htwo

private def superNeighborFirst (W : WeierstrassCurve F) (f g : F[X]) : F[X] :=
  (X * f) ^ 2 + (C (W.a₄ ^ 2) * g ^ 2 +
    C (W.a₃ ^ 2) * g * (X * g + f))

private def superNeighborSecond (W : WeierstrassCurve F) (g : F[X]) : F[X] :=
  C (W.a₃ ^ 2) * g ^ 2

private lemma superNeighborFirst_natDegree
    (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
    (hdegree : g.natDegree < f.natDegree) :
    (superNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  have hfirst : (C (W.a₄ ^ 2) * g ^ 2).natDegree ≤ 2 * g.natDegree := by
    calc
      (C (W.a₄ ^ 2) * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
  have hXg : (X * g).natDegree ≤ f.natDegree := by
    calc
      (X * g).natDegree ≤ X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ f.natDegree := by rw [Polynomial.natDegree_X]; omega
  have hD : (X * g + f).natDegree ≤ f.natDegree :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hXg le_rfl)
  have hsecond :
      (C (W.a₃ ^ 2) * g * (X * g + f)).natDegree ≤
        g.natDegree + f.natDegree := by
    calc
      (C (W.a₃ ^ 2) * g * (X * g + f)).natDegree ≤
          (C (W.a₃ ^ 2) * g).natDegree + (X * g + f).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ g.natDegree + f.natDegree :=
        Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) hD
  have hremainder :
      (C (W.a₄ ^ 2) * g ^ 2 +
        C (W.a₃ ^ 2) * g * (X * g + f)).natDegree <
          2 * f.natDegree + 2 := by
    apply (Polynomial.natDegree_add_le _ _).trans_lt
    rw [max_lt_iff]
    constructor <;> omega
  unfold superNeighborFirst
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hmain
  · rwa [hmain]

private lemma superNeighbor_primitive [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
    PrimitiveTriple (superNeighborFirst W f g) (superNeighborSecond W g)
      (neighborDenominator f g) := by
  have ha := super_a₃_ne_zero W
  apply primitiveTriple_of_no_common_irreducible (pow_ne_zero 2 hden)
  intro p hp _hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpD : p ∣ X * g + f := hprime.dvd_of_dvd_pow hpDen
  have hpG : p ∣ g := by
    have hpProduct : p ∣ C (W.a₃ ^ 2) * g ^ 2 := hpSecond
    rcases hprime.dvd_mul.mp hpProduct with hpC | hpg
    · have hCunit : IsUnit (C (W.a₃ ^ 2)) :=
        Polynomial.isUnit_C.mpr
          (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 ha))
      exact (hprime.not_dvd_one
        (hpC.trans (isUnit_iff_dvd_one.mp hCunit))).elim
    · exact hprime.dvd_of_dvd_pow hpg
  have hpF : p ∣ f := by
    have hdifference := hpD.sub (hpG.mul_left X)
    convert hdifference using 1
    ring
  exact hp.not_isUnit (hfg.isUnit_of_dvd' hpF hpG)

private lemma superNeighborFirst_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (superNeighborFirst W r.num r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C (W.a₄ ^ 2) +
        RatFunc.C (W.a₃ ^ 2) * (RatFunc.X + r)) /
          (RatFunc.X + r) ^ 2 := by
  simp only [superNeighborFirst, neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    ((RatFunc.X * algebraMap F[X] (RatFunc F) r.num) ^ 2 +
        (RatFunc.C W.a₄ ^ 2 * d ^ 2 +
          RatFunc.C W.a₃ ^ 2 * d *
            (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num))) /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show
    (RatFunc.X * (r * d)) ^ 2 + (RatFunc.C W.a₄ ^ 2 * d ^ 2 +
        RatFunc.C W.a₃ ^ 2 * d * (RatFunc.X * d + r * d)) =
      d ^ 2 * (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₄ ^ 2 +
        RatFunc.C W.a₃ ^ 2 * (RatFunc.X + r)) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
      d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

private lemma superNeighborSecond_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (superNeighborSecond W r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      RatFunc.C (W.a₃ ^ 2) / (RatFunc.X + r) ^ 2 := by
  simp only [superNeighborSecond, neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    RatFunc.C W.a₃ ^ 2 * d ^ 2 /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
      d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  rw [show RatFunc.C W.a₃ ^ 2 * d ^ 2 =
      d ^ 2 * RatFunc.C W.a₃ ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

private lemma super_neighbor_plus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + RatFunc.C W.a₃ * s =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
    (hdiff : RatFunc.X + r ≠ 0) :
    (s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X =
      ((RatFunc.X * r + RatFunc.C W.a₄) * (RatFunc.X + r) +
        RatFunc.C W.a₃ * s) / (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
          RatFunc.C W.a₃ * s := by
    calc
      s ^ 2 = (s ^ 2 + RatFunc.C W.a₃ * s) +
          RatFunc.C W.a₃ * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero]
  ring

private lemma super_neighbor_minus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + RatFunc.C W.a₃ * s =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X =
      ((RatFunc.X * r + RatFunc.C W.a₄) * (RatFunc.X + r) +
        RatFunc.C W.a₃ * s + RatFunc.C (W.a₃ ^ 2)) /
          (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
          RatFunc.C W.a₃ * s := by
    calc
      s ^ 2 = (s ^ 2 + RatFunc.C W.a₃ * s) +
          RatFunc.C W.a₃ * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  have hsum2 : (s + RatFunc.C W.a₃) ^ 2 =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
          RatFunc.C W.a₃ * s + RatFunc.C (W.a₃ ^ 2) := by
    calc
      (s + RatFunc.C W.a₃) ^ 2 = s ^ 2 + RatFunc.C (W.a₃ ^ 2) := by
        rw [add_sq, show (2 : RatFunc F) = 0 from CharTwo.two_eq_zero]
        simp only [zero_mul, add_zero, ← map_pow]
      _ = _ := by rw [hs2]
  rw [div_pow, hsum2, hdiffEq]
  field_simp [hdiff]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero]
  ring

private lemma super_neighbor_pair_product [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + RatFunc.C W.a₃ * s =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) *
      (((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C (W.a₄ ^ 2) +
        RatFunc.C (W.a₃ ^ 2) * (RatFunc.X + r)) /
          (RatFunc.X + r) ^ 2 := by
  rw [super_neighbor_plus W heq hdiff, super_neighbor_minus W heq hdiff]
  have hcurve :
      s ^ 2 + RatFunc.C W.a₃ * s + r ^ 3 +
        RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
          RatFunc.C W.a₄ * RatFunc.X = 0 := by
    calc
      _ = (s ^ 2 + RatFunc.C W.a₃ * s) +
          (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
            RatFunc.C W.a₄ * RatFunc.X) := by ring
      _ = (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
            RatFunc.C W.a₄ * RatFunc.X) +
          (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
            RatFunc.C W.a₄ * RatFunc.X) := by rw [heq]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hformula := super_product_formula RatFunc.X r 1
    (RatFunc.C W.a₃) (RatFunc.C W.a₄) s (by simpa using hcurve)
  simp only [map_pow] at ⊢
  simp only [mul_one, one_pow] at hformula
  field_simp [hdiff]
  linear_combination hformula

private lemma super_neighbor_pair_sum [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) +
      (((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) =
      RatFunc.C (W.a₃ ^ 2) / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff']
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero,
    ← map_pow]

private lemma super_coordinates_equation [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF]
    {x y : RatFunc F} (hxy : (superTwist W).toAffine.Nonsingular x y) :
    y ^ 2 + RatFunc.C W.a₃ * y =
      x ^ 3 + RatFunc.C W.a₄ * x +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [superTwist, zero_mul, add_zero] at heq
  linear_combination heq

private lemma super_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (superTwist W).toAffine.Nonsingular x y}
    {hMinus : (superTwist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (superTwist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ RatFunc.X)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (superTwist W).toAffine.Point) + superQ W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (superTwist W).toAffine.Point) - superQ W)
    (hdegree : x.denom.natDegree < x.num.natDegree)
    (hdegreeMinus : xMinus.denom.natDegree < xMinus.num.natDegree)
    (hdegreePlus : xPlus.denom.natDegree < xPlus.num.natDegree) :
    xMinus.num.natDegree + xPlus.num.natDegree =
      2 * x.num.natDegree + 2 := by
  have hQ : (superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superQ_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (superTwist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus =
      (superTwist W).toAffine.addX x RatFunc.X
        ((superTwist W).toAffine.slope x RatFunc.X y 0) := hplusEq.1
  have hneg : (superTwist W).toAffine.Nonsingular x
      ((superTwist W).toAffine.negY x y) :=
    ((superTwist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (superTwist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (superTwist W).toAffine.Point) - superQ W =
    -(-(.some x y hxy : (superTwist W).toAffine.Point) + superQ W) by
      abel] at hminusEq
  rw [show superQ W = .some RatFunc.X 0 hQ from rfl] at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus =
      (superTwist W).toAffine.addX x RatFunc.X
        ((superTwist W).toAffine.slope x RatFunc.X
          ((superTwist W).toAffine.negY x y) 0) := hminusEq.1
  have hrPlus : xPlus = (y / (x - RatFunc.X)) ^ 2 + x + RatFunc.X := by
    rw [hxPlus, (superTwist W).toAffine.slope_of_X_ne hxQ]
    simp only [WeierstrassCurve.Affine.addX, superTwist, zero_mul,
      add_zero, sub_eq_add_neg, CharTwo.neg_eq]
  have hrMinus : xMinus =
      ((y + RatFunc.C W.a₃) / (x - RatFunc.X)) ^ 2 + x + RatFunc.X := by
    rw [hxMinus, (superTwist W).toAffine.slope_of_X_ne hxQ]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      superTwist, zero_mul, add_zero, sub_eq_add_neg,
      CharTwo.neg_eq]
  have heq := super_coordinates_equation W hxy
  have hdiff : RatFunc.X + x ≠ 0 := by
    intro hzero
    apply hxQ
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
  have hpairProd := super_neighbor_pair_product W heq hdiff
  have hpairSum := super_neighbor_pair_sum W (s := y) hdiff
  rw [← hrPlus, ← hrMinus] at hpairProd hpairSum
  have hprod :
      algebraMap F[X] (RatFunc F)
          (superNeighborFirst W x.num x.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator x.num x.denom) =
          xMinus * xPlus := by
    rw [superNeighborFirst_ratio]
    calc
      _ = xPlus * xMinus := hpairProd.symm
      _ = xMinus * xPlus := by ring
  have hsum :
      algebraMap F[X] (RatFunc F) (superNeighborSecond W x.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator x.num x.denom) =
          xMinus + xPlus := by
    rw [superNeighborSecond_ratio]
    calc
      _ = xPlus + xMinus := hpairSum.symm
      _ = xMinus + xPlus := by ring
  have hpoly : X * x.denom + x.num ≠ 0 :=
    neighborPolynomial_ne_zero _ hdiff
  have hprimitive := superNeighbor_primitive W
    (RatFunc.isCoprime_num_denom x) hpoly
  have hout : neighborDenominator x.num x.denom ≠ 0 := pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout
    (ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod hsum
  have hcenter := superNeighborFirst_natDegree W
    (RatFunc.num_ne_zero (ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega

private lemma superPoint_sub_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] (n : ℤ) :
    superPoint W (n - 1) = superPoint W n - superQ W := by
  have hstep := superPoint_add_one W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel

private lemma superD_eq_one_of_point_eq_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : superPoint W n = superQ W) : superD W n = 1 := by
  have hQ : (superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superQ_equation W)
  unfold superD
  rw [hn]
  change (RatFunc.num RatFunc.X).natDegree = 1
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

private lemma superD_eq_one_of_point_eq_neg_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : superPoint W n = -superQ W) : superD W n = 1 := by
  have hQ : (superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superQ_equation W)
  unfold superD
  rw [hn]
  rw [show superQ W = .some RatFunc.X 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num RatFunc.X).natDegree = 1
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

private lemma superQ_y_ne_negY [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (0 : RatFunc F) ≠ (superTwist W).toAffine.negY RatFunc.X 0 := by
  simp only [WeierstrassCurve.Affine.negY, superTwist, zero_mul, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  intro hzero
  apply super_a₃_ne_zero W
  apply RatFunc.C_injective
  simpa using hzero.symm

private def superDoubleNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 + C (W.a₄ ^ 2)

private def superDoubleDenominator (W : WeierstrassCurve F) : F[X] :=
  C (W.a₃ ^ 2)

private lemma superX_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.addX RatFunc.X RatFunc.X
        ((superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0) =
      algebraMap F[X] (RatFunc F) (superDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (superDoubleDenominator W) := by
  rw [(superTwist W).toAffine.slope_of_Y_ne rfl (superQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    superTwist, superDoubleNumerator, superDoubleDenominator, map_add,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  have haC : RatFunc.C W.a₃ ≠ 0 := by
    intro hzero
    apply super_a₃_ne_zero W
    apply RatFunc.C_injective
    simpa using hzero
  field_simp [haC]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma superDoubleNumerator_natDegree (W : WeierstrassCurve F) :
    (superDoubleNumerator W).natDegree = 4 := by
  unfold superDoubleNumerator
  compute_degree
  norm_num

private lemma superDoubleDenominator_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superDoubleDenominator W ≠ 0 := by
  exact Polynomial.C_ne_zero.mpr (pow_ne_zero 2 (super_a₃_ne_zero W))

private lemma superDouble_coprime [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    IsCoprime (superDoubleNumerator W) (superDoubleDenominator W) := by
  have ha2 : W.a₃ ^ 2 ≠ 0 := pow_ne_zero 2 (super_a₃_ne_zero W)
  refine ⟨0, C (W.a₃ ^ 2)⁻¹, ?_⟩
  simp only [zero_mul, zero_add, superDoubleDenominator]
  rw [← C_mul, inv_mul_cancel₀ ha2, C_1]

private lemma super_num_natDegree_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (superDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (superDoubleDenominator W))).natDegree = 4 := by
  rw [num_natDegree_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := superDoubleNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (superDoubleDenominator_ne_zero W) (superDouble_coprime W)]
  exact superDoubleNumerator_natDegree W

private lemma superD_eq_four_of_point_eq_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : superPoint W n = superQ W + superQ W) :
    superD W n = 4 := by
  have hQ : (superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superQ_equation W)
  unfold superD
  rw [hn]
  rw [show superQ W = .some RatFunc.X 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (superQ_y_ne_negY W)]
  change
    (RatFunc.num
      ((superTwist W).toAffine.addX RatFunc.X RatFunc.X
        ((superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0))).natDegree = 4
  rw [superX_doubleQ W, super_num_natDegree_doubleQ W]

private lemma superD_eq_four_of_point_eq_neg_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : superPoint W n = -(superQ W + superQ W)) :
    superD W n = 4 := by
  have hQ : (superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superQ_equation W)
  unfold superD
  rw [hn]
  rw [show superQ W = .some RatFunc.X 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (superQ_y_ne_negY W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      ((superTwist W).toAffine.addX RatFunc.X RatFunc.X
        ((superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0))).natDegree = 4
  rw [superX_doubleQ W, super_num_natDegree_doubleQ W]

private lemma superD_recurrence [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    ∀ n, superD W (n - 1) + superD W (n + 1) = 2 * superD W n + 2 := by
  intro n
  cases hn : superPoint W n with
  | zero =>
      have hplus := superPoint_add_one W n
      have hminus := superPoint_sub_one W n
      rw [hn] at hplus hminus
      have hplusQ : superPoint W (n + 1) = superQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : superPoint W (n - 1) = -superQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := superD_eq_one_of_point_eq_Q W hplusQ
      have hdMinus := superD_eq_one_of_point_eq_neg_Q W hminusQ
      have hd : superD W n = 0 := by simp [superD, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : superPoint W (n - 1) with
      | zero =>
          have hsub := superPoint_sub_one W n
          rw [hn, hminusPoint] at hsub
          have hnQ : superPoint W n = superQ W := by
            have hxyQ :
                (.some x y hxy : (superTwist W).toAffine.Point) = superQ W :=
              sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := superPoint_add_one W n
          rw [hnQ] at hplus
          have hd := superD_eq_one_of_point_eq_Q W hnQ
          have hdPlus := superD_eq_four_of_point_eq_two_Q W hplus
          have hdMinus : superD W (n - 1) = 0 := by
            simp [superD, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : superPoint W (n + 1) with
          | zero =>
              have hadd := superPoint_add_one W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : superPoint W n = -superQ W := by
                have htranslated := congrArg
                  (fun P : (superTwist W).toAffine.Point ↦ P - superQ W)
                  hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (superTwist W).toAffine.Point) =
                      -superQ W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := superPoint_sub_one W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  superPoint W (n - 1) = -(superQ W + superQ W) := by
                calc
                  superPoint W (n - 1) = -superQ W - superQ W := hminus
                  _ = -(superQ W + superQ W) := by abel
              have hd := superD_eq_one_of_point_eq_neg_Q W hnNegQ
              have hdMinus :=
                superD_eq_four_of_point_eq_neg_two_Q W hminusNegTwo
              have hdPlus : superD W (n + 1) = 0 := by
                simp [superD, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := superPoint_add_one W n
              have hminus := superPoint_sub_one W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (superTwist W).toAffine.Point) ≠ superQ W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (superTwist W).toAffine.Point) ≠
                    -superQ W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (superQ_equation W)
              have hxQ : x ≠ RatFunc.X := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show superQ W = .some RatFunc.X 0 hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show superQ W = .some RatFunc.X 0 hQ from rfl]
                  exact heq
              have hdegree := super_num_degree W hxy
              have hdegreeMinus := super_num_degree W hMinus
              have hdegreePlus := super_num_degree W hPlus
              have hgeneric := super_generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [superD, hn, hminusPoint, hplusPoint] using hgeneric

private lemma supersingular_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  exact ⟨{
    d := superD W
    zero := superD_zero W
    negOne := superD_neg_one W
    recurrence := superD_recurrence W
    noAdjacentZeros := superNoAdjacentZeros W }⟩

/-- Manin's degree computation in either characteristic-two normal form. -/
theorem manin_degree_data_of_isCharTwoNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  by_cases hF : Nat.card F = 2
  · exact manin_degree_data_of_card_eq_two hF W
  · by_cases hF' : Nat.card F = 4
    · exact manin_degree_data_of_card_eq_four hF' W
    · cases ‹W.IsCharTwoNF› with
      | of_j_ne_zero => exact ordinary_degree_computation W
      | of_j_eq_zero => exact supersingular_degree_computation W

/-- Hasse's bound for a characteristic-two elliptic curve in either Manin normal form. -/
theorem hasse_bound_of_isCharTwoNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) :=
  (Classical.choice (manin_degree_data_of_isCharTwoNF W)).hasse_bound

/-- Hasse's bound for the ordinary characteristic-two Manin normal form. -/
theorem hasse_bound_of_isCharTwoJNeZeroNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) := by
  let _ : W.IsCharTwoNF := .of_j_ne_zero
  exact hasse_bound_of_isCharTwoNF W

/-- Hasse's bound for the supersingular characteristic-two Manin normal form. -/
theorem hasse_bound_of_isCharTwoJEqZeroNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) := by
  let _ : W.IsCharTwoNF := .of_j_eq_zero
  exact hasse_bound_of_isCharTwoNF W

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/ManinTwistCharTwo.lean ===== -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/HasseBound.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted

/-
# Hasse bound for elliptic curves

Records Hasse's bound on the number of points of an elliptic curve over a finite field.
-/

/--
If `F` is a finite field and `W : WeierstrassCurve F` is elliptic, then with `q = Nat.card F` and
`N = Nat.card (W.toAffine.Point)` we have `(q + 1 - N)^2 ≤ 4 * q` in `ℤ`. Source: H. Hasse, J.
Reine Angew. Math. 1936; modern Silverman, The Arithmetic of Elliptic Curves, 2nd ed.;
Lean states integral squared form of |N-(q+1)| ≤ 2√q including point at infinity.

Proof: Manin's elementary polynomial-degree argument on a twist over `F(t)`, done separately
for the odd-characteristic and characteristic-two normal forms. In characteristic two the point
count uses the fibres of the additive map `y ↦ y² + b y`, followed by the same projective
neighboring-degree recurrence, as in Chahal--Soomro--Top, *Rocky Mountain J. Math.* 44 (2014).

Proves `Wanted` entry `hasse_bound`.
-/
theorem hasse_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    (((Nat.card F : ℤ) + 1 - (Nat.card (W.toAffine.Point) : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) := by
  open MathlibExt.AlgebraicGeometry.EllipticCurve in
  by_cases hchar : ringChar F = 2
  · let _ : CharP F 2 := ringChar.of_eq hchar
    obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
    let _ : (C • W).IsCharTwoNF := hC
    have hbound := ManinTwistCharTwo.hasse_bound_of_isCharTwoNF (C • W)
    simpa only [WeierstrassCurve.VariableChange.natCard_point_eq C W] using hbound
  · let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
    obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
    let _ : (C • W).IsCharNeTwoNF := hC
    have hbound := ManinTwist.hasse_bound_of_isCharNeTwoNF (C • W)
    simpa only [WeierstrassCurve.VariableChange.natCard_point_eq C W] using hbound

end MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/HasseBound.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/Basic.lean and
EllipticCurves/Mathlib/AdicCompletionExtension.lean (EllipticCurves @ c4c72f486112),
three declarations ===== -/
section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end IsDedekindDomain.HeightOneSpectrum

end
/- ===== end EllipticCurves/Mathlib ===== -/

/- ===== begin BSD/IdealNorms.lean (local library) ===== -/
section

/- # Prime norms and absolute convergence of norm weights -/

namespace BSDResearch

open Filter NumberField IsDedekindDomain
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The cardinality in Mathlib's local Euler factors is the absolute ideal norm. -/
theorem local_card_eq_norm (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv

theorem local_card_northcott : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [local_card_eq_norm]
  exact ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩

/-- The Dedekind zeta residue implies convergence of the defining ideal series
at every real exponent greater than one. -/
theorem ideal_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun I : Ideal (𝓞 K) ↦ ((I.absNorm : ℝ) ^ t)⁻¹) := by
  classical
  let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hxt⟩ := (hn.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A t := hxS.of_re_le_re hxt.le
  have hnorm := (summable_norm_iff.mpr htS)
  let F (I : Ideal (𝓞 K)) := ((I.absNorm : ℝ) ^ t)⁻¹
  apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
    (fun I ↦ by dsimp [F]; positivity)
    (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
  have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  constructor
  · intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
    exact (hasSum_fintype _).summable
  · apply hnorm.congr
    intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change ‖LSeries.term A (t : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
    rw [LSeries.norm_term_eq]
    have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ) ^ t)⁻¹ :=
      congrArg (fun a : ℕ ↦ ((a : ℝ) ^ t)⁻¹) i.property
    simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, Real.zero_rpow (by linarith : t ≠ 0)]
    · simp [h, A, div_eq_mul_inv]

theorem prime_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ t)⁻¹) :=
  (ideal_norm_summable (K := K) t ht).comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

end BSDResearch

end
/- ===== end BSD/IdealNorms.lean ===== -/

/- ===== begin BSD/HasseEuler.lean (local library) ===== -/
section

/-
# Hasse's estimate for all local Euler coefficients

For good reduction the reciprocal roots have complex absolute value √q.
The two geometric series give a bound of (n + 1) q^(n/2) for coefficient n.
At bad primes one or both reciprocal roots are zero.
-/

namespace BSDResearch

open WeierstrassCurve
open scoped Classical ComplexConjugate

private noncomputable def geometricSeries (a : ℂ) : PowerSeries ℂ := PowerSeries.mk (a ^ ·)

private theorem geometricSeries_inv (a : ℂ) :
    geometricSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [geometricSeries]
  | succ n => simp [PowerSeries.coeff_succ_mul_X, geometricSeries, pow_succ]

variable {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field V] [Algebra R V] [IsFractionRing R V] [Finite (IsLocalRing.ResidueField R)]

private theorem linear_factorization (a b : ℤ) (α β : ℂ)
    (hs : α + β = (a : ℂ)) (hp : α * β = (b : ℂ)) :
    PowerSeries.map (Int.castRingHom ℂ)
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) =
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, map_add, map_sub, map_mul, map_one,
    map_pow, PowerSeries.map_C, PowerSeries.map_X, Int.coe_castRingHom]
  rw [← hs, ← hp, map_add, map_mul]
  ring

private theorem local_reciprocal_roots (W : WeierstrassCurve V) :
    ∃ α β : ℂ, ‖α‖ ≤ Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ∧
      ‖β‖ ≤ Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ∧
      PowerSeries.map (Int.castRingHom ℂ) (W.localPolynomial R : PowerSeries ℤ) =
        (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.card_pos (α := IsLocalRing.ResidueField R)
  have hsqrt : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  by_cases hg : (W.minimal R).HasGoodReduction R
  · let k := IsLocalRing.ResidueField R
    let _ := Fintype.ofFinite k
    let C := (W.minimal R).reduction R
    let _ : C.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    let a : ℤ := (q : ℤ) + 1 - (Nat.card C.toAffine.Point : ℤ)
    have h : a ^ 2 ≤ 4 * (q : ℤ) :=
      MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound C
    have h' : (a : ℝ)^2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
    let α : ℂ := ⟨a/2, Real.sqrt (q - (a/2 : ℝ)^2)⟩
    have hns : Complex.normSq α = q := by
      simp only [Complex.normSq_apply, α, ← sq]
      rw [Real.sq_sqrt (by nlinarith)]
      ring
    have hnorm : ‖α‖ = Real.sqrt q := by rw [Complex.norm_def, hns]
    have hab : α * conj α = (q : ℂ) := by simp [Complex.mul_conj, hns]
    have hsum : α + conj α = (a : ℂ) := by
      rw [Complex.add_conj]
      simp [α]
      ring
    refine ⟨α, conj α, hnorm.le, by rw [Complex.norm_conj]; exact hnorm.le, ?_⟩
    have hp : W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X +
        Polynomial.C (q : ℤ) * Polynomial.X ^ 2 := if_pos hg
    rw [hp]
    exact linear_factorization a q α (conj α) hsum (by simpa only [Int.cast_natCast] using hab)
  · by_cases hm : (W.minimal R).HasSplitMultiplicativeReduction R
    · refine ⟨1, 0, by simpa using hsqrt, by rw [norm_zero]; exact Real.sqrt_nonneg _, ?_⟩
      simp [localPolynomial, hg, hm]
    · by_cases hm' : (W.minimal R).HasMultiplicativeReduction R
      · refine ⟨-1, 0, by simpa using hsqrt, by rw [norm_zero]; exact Real.sqrt_nonneg _, ?_⟩
        simp [localPolynomial, hg, hm, hm']
      · exact ⟨0, 0, by rw [norm_zero]; exact Real.sqrt_nonneg _, by rw [norm_zero]; exact Real.sqrt_nonneg _, by simp [localPolynomial, hg, hm, hm']⟩

private theorem coeff_product_bound (A B : PowerSeries ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ n, ‖A.coeff n‖ ≤ r^n) (hB : ∀ n, ‖B.coeff n‖ ≤ r^n) (n : ℕ) :
    ‖(A*B).coeff n‖ ≤ (n+1 : ℝ)*r^n := by
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ‖A.coeff ij.1 * B.coeff ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal n, r^n := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) (pow_nonneg hr _)
    _ = _ := by simp

private theorem coeff_linear_bound (a : ℂ) (n : ℕ) :
    ‖(1 - PowerSeries.C a * PowerSeries.X).coeff n‖ ≤ ‖a‖ ^ n := by
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X]
  · simp [PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X]

set_option maxHeartbeats 800000 in
theorem local_coefficient_hasse (W : WeierstrassCurve V) (n : ℕ) :
    |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| ≤
      (n + 1 : ℝ) * Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ^ n := by
  let F := (W.localPowerSeries R).map (Int.castRingHom ℂ)
  let p := PowerSeries.map (Int.castRingHom ℂ) (W.localPolynomial R : PowerSeries ℤ)
  obtain ⟨α, β, hα, hβ, hp⟩ := local_reciprocal_roots (R := R) W
  have hFp : F * p = 1 := by
    unfold F p
    rw [← map_mul]
    have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
      unfold localPolynomial
      split_ifs <;> simp
    rw [localPowerSeries, PowerSeries.invOfUnit_mul _ _ hc, map_one]
  have hGp : (geometricSeries α * geometricSeries β) * p = 1 := by
    unfold p
    rw [hp]
    calc
      _ = (geometricSeries α * (1 - PowerSeries.C α * PowerSeries.X)) *
          (geometricSeries β * (1 - PowerSeries.C β * PowerSeries.X)) := by ring
      _ = _ := by rw [geometricSeries_inv, geometricSeries_inv, one_mul]
  have he : F = geometricSeries α * geometricSeries β := by
    calc
      _ = F * ((geometricSeries α * geometricSeries β) * p) := by rw [hGp, mul_one]
      _ = (geometricSeries α * geometricSeries β) * (F * p) := by ring
      _ = _ := by rw [hFp, mul_one]
  let r := Real.sqrt (Nat.card (IsLocalRing.ResidueField R))
  have hn : |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| = ‖F.coeff n‖ := by
    simp [F, Complex.norm_intCast]
  rw [hn, he]
  apply coeff_product_bound _ _ (Real.sqrt_nonneg _)
  · intro m
    simpa [geometricSeries] using pow_le_pow_left₀ (norm_nonneg _) hα m
  · intro m
    simpa [geometricSeries] using pow_le_pow_left₀ (norm_nonneg _) hβ m

end BSDResearch

end
/- ===== end BSD/HasseEuler.lean ===== -/

/- ===== begin LocalRoots.lean: reciprocal roots of the local Euler polynomials (Astra) ===== -/
section

/- Reciprocal roots of the actual local Euler polynomials. -/

namespace BSDLocal

open WeierstrassCurve IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K]

abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
noncomputable abbrev normQ (v : Place K) := v.asIdeal.absNorm

noncomputable def poly (E : WeierstrassCurve K) (v : Place K) :=
  (E⁄(v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)

theorem normQ_two (v : Place K) : 2 ≤ normQ v := by
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [normQ, ← BSDResearch.local_card_eq_norm]
  exact Finite.one_lt_card

structure Roots (E : WeierstrassCurve K) (v : Place K) where
  a : ℂ
  b : ℂ
  ha : ‖a‖ ≤ Real.sqrt (normQ v)
  hb : ‖b‖ ≤ Real.sqrt (normQ v)
  factor : ∀ z : ℂ, (poly E v).eval₂ (Int.castRingHom ℂ) z = (1-a*z)*(1-b*z)

theorem roots_nonempty (E : WeierstrassCurve K) (v : Place K) : Nonempty (Roots E v) := by
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  obtain ⟨a,b,ha,hb,h⟩ := BSDResearch.local_reciprocal_roots
    (R := v.adicCompletionIntegers K) (E⁄(v.adicCompletion K))
  rw [BSDResearch.local_card_eq_norm] at ha hb
  refine ⟨⟨a,b,ha,hb,fun z => ?_⟩⟩
  have hp : (poly E v).map (Int.castRingHom ℂ) =
      (1-Polynomial.C a*Polynomial.X)*(1-Polynomial.C b*Polynomial.X) := by
    apply Polynomial.coe_inj.mp
    simpa only [Polynomial.polynomial_map_coe, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, poly] using h
  rw [← Polynomial.eval_map, hp]
  simp

noncomputable def roots (E : WeierstrassCurve K) (v : Place K) : Roots E v :=
  Classical.choice (roots_nonempty E v)

end BSDLocal

end
/- ===== end LocalRoots.lean ===== -/

/- ===== begin LocalDelta.lean: the local logarithm and its error term (Astra) ===== -/
section

namespace BSDLocal

open Complex Filter Topology

noncomputable def ell (z : ℂ) : ℂ := ∑' n : ℕ, z^(n+1) / (n+1 : ℂ)

theorem ell_eq {z : ℂ} (hz : ‖z‖ < 1) : ell z = -Complex.log (1-z) :=
  (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq

theorem exp_ell {z : ℂ} (hz : ‖z‖ < 1) : Complex.exp (ell z) = (1-z)⁻¹ := by
  rw [ell_eq hz, Complex.exp_neg, Complex.exp_log]
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact lt_irrefl _ hz

theorem differentiableAt_ell {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ ell z := by
  have he : ell =ᶠ[𝓝 z] fun x => -Complex.log (1-x) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz] with x hx
    exact ell_eq hx
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  apply DifferentiableAt.neg
  apply (differentiableAt_const 1 |>.sub differentiableAt_id).clog
  change 1-z ∈ Complex.slitPlane
  simpa only [sub_eq_add_neg] using
    Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa)

private theorem pow_sub_bound {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n * ‖w-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖w * (w^n-1) + (w-1)‖ := by rw [pow_succ']; congr 1; ring
      _ ≤ ‖w * (w^n-1)‖ + ‖w-1‖ := norm_add_le .. 
      _ ≤ _ := by rw [norm_mul]; push_cast; nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg (w^n-1))]

/-- The linear term cancels. The factor `w-1` persists at every higher order. -/
theorem ell_cancel_bound {x w : ℂ} (hx : ‖x‖ ≤ 3/4) (hw : ‖w‖ ≤ 1) :
    ‖ell (x*w) - w*ell x‖ ≤ 4 * ‖x‖^2 * ‖w‖ * ‖w-1‖ := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hxw : ‖x*w‖ < 1 := by rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg x)]
  let f (n : ℕ) := ((x*w)^(n+1) - w*x^(n+1)) / (n+1 : ℂ)
  have H : HasSum f (ell (x*w) - w*ell x) := by
    rw [ell_eq hxw, ell_eq hx1]
    have h := (Complex.hasSum_taylorSeries_neg_log' hxw).sub
      ((Complex.hasSum_taylorSeries_neg_log' hx1).mul_left w)
    simpa only [f, sub_div, mul_div_assoc] using h
  have H' := (hasSum_nat_add_iff' 1).mpr H
  have tail : HasSum (fun k => f (k+1)) (ell (x*w) - w*ell x) := by simpa [f, mul_comm w x] using H'
  let C := ‖x‖^2 * ‖w‖ * ‖w-1‖
  have hb (k : ℕ) : ‖f (k+1)‖ ≤ C * (3/4 : ℝ)^k := by
    have e : f (k+1) = x^(k+2) * w * (w^(k+1)-1) / ((k:ℂ)+2) := by
      simp only [f, Nat.cast_add, Nat.cast_one, mul_pow]
      rw [show k+1+1=k+2 by omega, pow_succ w (k+1)]
      ring
    rw [e, norm_div, norm_mul, norm_mul, norm_pow,
      show ‖(k:ℂ)+2‖ = (k:ℝ)+2 by norm_cast]
    apply (div_le_iff₀ (by positivity)).mpr
    have hk : ‖x‖^k ≤ (3/4 : ℝ)^k := pow_le_pow_left₀ (norm_nonneg _) hx _
    calc
      _ ≤ ‖x‖^(k+2) * ‖w‖ * (((k:ℝ)+1)*‖w-1‖) := by
        gcongr; simpa using pow_sub_bound hw (k+1)
      _ ≤ ((3/4 : ℝ)^k * ‖x‖^2) * ‖w‖ * (((k:ℝ)+2)*‖w-1‖) := by rw [pow_add]; gcongr <;> linarith
      _ = _ := by dsimp [C]; ring
  have HG := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left C
  calc
    _ = ‖∑' k, f (k+1)‖ := congrArg norm tail.tsum_eq.symm
    _ ≤ ∑' k : ℕ, C * (3/4:ℝ)^k := tsum_of_norm_bounded HG.summable.hasSum hb
    _ = _ := by rw [HG.tsum_eq]; dsimp [C]; ring

noncomputable def weight (q : ℕ) (s : ℂ) := (q:ℂ)^(1-s)
noncomputable def localLog (q : ℕ) (a b s : ℂ) :=
  ell (a/q * weight q s) + ell (b/q * weight q s)
noncomputable def deltaTerm (q : ℕ) (a b s : ℂ) :=
  localLog q a b s - weight q s * localLog q a b 1

end BSDLocal

end
/- ===== end LocalDelta.lean ===== -/

/- ===== begin LocalBounds.lean: uniform local estimates (Astra) ===== -/
section

/- Uniform estimates for the normalized local reciprocal roots. -/
namespace BSDLocal

open Complex

theorem norm_weight {q : ℕ} (hq : 2 ≤ q) (s : ℂ) :
    ‖weight q s‖ = (q:ℝ)^(1-s.re) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  simpa [weight] using Complex.norm_cpow_eq_rpow_re_of_pos hp (1-s)

theorem weight_le_one {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 1 ≤ s.re) : ‖weight q s‖ ≤ 1 := by
  rw [norm_weight hq]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)

theorem scaled_bound {q : ℕ} (hq : 2 ≤ q) {a : ℂ} (ha : ‖a‖ ≤ Real.sqrt q) :
    ‖a/q‖^2 ≤ (q:ℝ)⁻¹ ∧ ‖a/q‖ ≤ 3/4 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have h : ‖a/q‖^2 ≤ (q:ℝ)⁻¹ := by
    rw [norm_div, Complex.norm_natCast, div_pow, div_le_iff₀ (by positivity)]
    calc
      _ ≤ Real.sqrt (q:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) ha _
      _ = _ := by rw [Real.sq_sqrt hp.le]; field_simp
  refine ⟨h, ?_⟩
  have hi : (q:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  nlinarith

theorem norm_argument {q : ℕ} (hq : 2 ≤ q) {a : ℂ} (ha : ‖a‖ ≤ Real.sqrt q) (s : ℂ) :
    ‖a/q * weight q s‖ ≤ (q:ℝ)^(1/2-s.re) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_weight hq]
  calc
    _ ≤ Real.sqrt q / q * (q:ℝ)^(1-s.re) := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow, div_mul_eq_mul_div, ← Real.rpow_add hp,
        show (1/2:ℝ)+(1-s.re) = (1/2-s.re)+1 by ring, Real.rpow_add_one hp.ne']
      field_simp

theorem argument_lt_one {q : ℕ} (hq : 2 ≤ q) {a : ℂ} (ha : ‖a‖ ≤ Real.sqrt q)
    {s : ℂ} (hs : 1/2 < s.re) : ‖a/q * weight q s‖ < 1 :=
  (norm_argument hq ha s).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (show 1 < q by omega)) (by linarith))

theorem differentiableAt_weight {q : ℕ} (hq : 2 ≤ q) (s : ℂ) :
    DifferentiableAt ℂ (weight q) s :=
  (differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow
    (Or.inl (by exact_mod_cast (show q ≠ 0 by omega)))

theorem differentiableAt_deltaTerm {q : ℕ} (hq : 2 ≤ q) {a b : ℂ}
    (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (deltaTerm q a b) s := by
  have hw := differentiableAt_weight hq s
  have hd (r : ℂ) (hr : ‖r‖ ≤ Real.sqrt q) :
      DifferentiableAt ℂ (fun z => ell (r/q * weight q z)) s := by
    change DifferentiableAt ℂ (ell ∘ (fun z => r/q * weight q z)) s
    exact (differentiableAt_ell (argument_lt_one (s := s) hq hr (by linarith))).comp s (hw.const_mul (r/q))
  exact ((hd a ha).add (hd b hb)).sub (hw.mul_const _)

theorem norm_deltaTerm {q : ℕ} (hq : 2 ≤ q) {a b : ℂ}
    (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deltaTerm q a b s‖ ≤ 8 * (q:ℝ)⁻¹ * ‖weight q s‖ * ‖weight q s-1‖ := by
  have hr (r : ℂ) (h : ‖r‖ ≤ Real.sqrt q) :
      ‖ell (r/q * weight q s) - weight q s * ell (r/q)‖ ≤
        4 * (q:ℝ)⁻¹ * ‖weight q s‖ * ‖weight q s-1‖ := by
    obtain ⟨h₁,h₂⟩ := scaled_bound hq h
    exact (ell_cancel_bound h₂ (weight_le_one hq hs)).trans (by gcongr)
  have h1 : weight q 1 = 1 := by simp [weight]
  unfold deltaTerm localLog
  rw [h1, mul_one, mul_one, mul_add, add_sub_add_comm]
  exact (norm_add_le ..).trans (by linarith only [hr a ha, hr b hb])

theorem norm_deltaTerm_halfPlane {q : ℕ} (hq : 2 ≤ q) {a b : ℂ}
    (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q) {s : ℂ} {σ : ℝ}
    (hσ : 1 ≤ σ) (hs : σ ≤ s.re) :
    ‖deltaTerm q a b s‖ ≤ 16 * ((q:ℝ)^σ)⁻¹ := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hu : ‖weight q s - 1‖ ≤ 2 := by
    have := norm_sub_le (weight q s) 1
    rw [norm_one] at this
    linarith [weight_le_one hq (hσ.trans hs)]
  apply (norm_deltaTerm hq ha hb (hσ.trans hs)).trans
  rw [norm_weight hq]
  calc
    _ ≤ 8 * (q:ℝ)⁻¹ * (q:ℝ)^(1-σ) * 2 := by
      have hm : (q:ℝ)^(1-s.re) ≤ (q:ℝ)^(1-σ) := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)
      gcongr
    _ = _ := by rw [Real.rpow_sub hp, Real.rpow_one]; field_simp; norm_num

theorem norm_deltaTerm_ray {q : ℕ} (hq : 2 ≤ q) {a b : ℂ}
    (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q) {t : ℝ} (ht : 0 ≤ t) :
    ‖deltaTerm q a b (1+(t:ℂ))‖ ≤ 8 * ((q:ℝ)^(-1-t) * (1-(q:ℝ)^(-t))) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : weight q (1+(t:ℂ)) = (((q:ℝ)^(-t):ℝ):ℂ) := by simp [weight, Complex.ofReal_cpow hp.le]
  have hw : (q:ℝ)^(-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)
  have h := norm_deltaTerm hq ha hb (s := 1+(t:ℂ)) (by simp; exact ht)
  rw [he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h
  simp only [Complex.ofReal_one] at h
  refine h.trans_eq ?_
  rw [Real.rpow_sub hp, Real.rpow_neg_one, Real.rpow_neg hp.le]
  ring

end BSDLocal

end
/- ===== end LocalBounds.lean ===== -/

/- ===== begin PlaceLogs.lean: place logarithms of the Euler factors (Astra) ===== -/
section

/- The place logarithm agrees with the actual Euler factor and its real central value. -/
namespace BSDLocal
open Complex NumberField
variable {K : Type*} [Field K] [NumberField K]

noncomputable def placeLog (E : WeierstrassCurve K) (v : Place K) :=
  localLog (normQ v) (roots E v).a (roots E v).b

noncomputable def placeDelta (E : WeierstrassCurve K) (v : Place K) :=
  deltaTerm (normQ v) (roots E v).a (roots E v).b

theorem placeDelta_eq (E : WeierstrassCurve K) (v : Place K) (s : ℂ) :
    placeDelta E v s = placeLog E v s - weight (normQ v) s * placeLog E v 1 := rfl

theorem exp_placeLog (E : WeierstrassCurve K) (v : Place K) {s : ℂ} (hs : 1/2 < s.re) :
    Complex.exp (placeLog E v s) *
      (poly E v).eval₂ (Int.castRingHom ℂ) ((normQ v:ℂ)^(-s)) = 1 := by
  let q := normQ v
  let R := roots E v
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (show normQ v ≠ 0 by have := normQ_two v; omega)
  have h (r : ℂ) : r/q * weight q s = r * (q:ℂ)^(-s) := by
    rw [weight, sub_eq_add_neg, Complex.cpow_add _ _ hq, Complex.cpow_one]
    field_simp
  have ha := argument_lt_one (normQ_two v) R.ha hs
  have hb := argument_lt_one (normQ_two v) R.hb hs
  change exp (ell (R.a/q*weight q s) + ell (R.b/q*weight q s)) *
    (poly E v).eval₂ _ ((q:ℂ)^(-s)) = 1
  rw [Complex.exp_add, exp_ell ha, exp_ell hb, R.factor, ← h, ← h]
  have hn {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
    intro hc
    rw [← sub_eq_zero.mp hc, norm_one] at hz
    exact lt_irrefl _ hz
  rw [← mul_inv]
  exact inv_mul_cancel₀ (mul_ne_zero (hn ha) (hn hb))

private theorem ell_pair_real {x y : ℂ} {p : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hp : (p : ℂ) = (1-x)*(1-y)) : ell x + ell y = -(Real.log p : ℂ) := by
  have hr {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1-z).re := by
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm z]
  have hn {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := fun h => by simpa [h] using hr hz
  have ha {z : ℂ} (hz : ‖z‖ < 1) := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hr hz)))
  have hab : -(Real.pi) < (1-x).arg + (1-y).arg ∧ (1-x).arg + (1-y).arg < Real.pi :=
    ⟨by linarith [(ha hx).1, (ha hy).1], by linarith [(ha hx).2, (ha hy).2]⟩
  have hl := Complex.log_mul (hn hx) (hn hy) ⟨hab.1,hab.2.le⟩
  rw [← hp] at hl
  have hpn : 0 ≤ p := by
    by_contra! hn'
    have hi := congrArg Complex.im hl
    simp only [Complex.log_im, Complex.add_im, Complex.arg_ofReal_of_neg hn'] at hi
    linarith [hab.2]
  rw [ell_eq hx, ell_eq hy, Complex.ofReal_log hpn, hl]
  ring

theorem placeLog_one (E : WeierstrassCurve K) (v : Place K) :
    placeLog E v 1 = -(Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) : ℂ) := by
  let R := roots E v
  let q := normQ v
  change localLog q R.a R.b 1 = _
  simp only [localLog, weight, sub_self, Complex.cpow_zero, mul_one]
  apply ell_pair_real ((scaled_bound (normQ_two v) R.ha).2.trans_lt (by norm_num))
    ((scaled_bound (normQ_two v) R.hb).2.trans_lt (by norm_num))
  have h := Polynomial.hom_eval₂ (poly E v) (Int.castRingHom ℝ) Complex.ofRealHom ((q:ℝ)⁻¹)
  rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from Subsingleton.elim ..] at h
  simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_natCast, R.factor,
    div_eq_mul_inv] using h

private theorem norm_ell {z : ℂ} (hz : ‖z‖ ≤ 3/4) : ‖ell z‖ ≤ 4*‖z‖ := by
  rw [ell_eq (by linarith), norm_neg, sub_eq_add_neg]
  have h := Complex.norm_log_one_add_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  have hi : (1-‖z‖)⁻¹ ≤ 4 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right hz (norm_nonneg z)]

theorem summable_placeLog (E : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) :
    Summable (fun v => placeLog E v s) := by
  refine Summable.of_norm_bounded ((BSDResearch.prime_norm_summable (K := K)
    (s.re-1/2) (by linarith)).mul_left 8) (fun v => ?_)
  let R := roots E v
  let q := normQ v
  have hb (r : ℂ) (hr : ‖r‖ ≤ Real.sqrt q) :
      ‖ell (r/q * weight q s)‖ ≤ 4*((q:ℝ)^(s.re-1/2))⁻¹ := by
    have h₁ : ‖r/q * weight q s‖ ≤ 3/4 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (weight_le_one (normQ_two v) (by linarith)) (norm_nonneg _)).trans
        (by simpa using (scaled_bound (normQ_two v) hr).2)
    have h₂ := norm_argument (normQ_two v) hr s
    rw [show (1/2-s.re) = -(s.re-1/2) by ring, Real.rpow_neg (Nat.cast_nonneg _)] at h₂
    exact (norm_ell h₁).trans (by gcongr)
  change ‖ell (R.a/q*weight q s) + ell (R.b/q*weight q s)‖ ≤ 8*((q:ℝ)^(s.re-1/2))⁻¹
  exact (norm_add_le ..).trans (by linarith only [hb _ R.ha, hb _ R.hb])

end BSDLocal

end
/- ===== end PlaceLogs.lean ===== -/

/- ===== begin GlobalDelta.lean: the global error term: holomorphy and the real ray (Astra) ===== -/
section

/- Normal convergence on closed inner half-planes and the real-ray error estimate. -/
namespace BSDLocal

open Complex Filter NumberField Topology
variable {K : Type*} [Field K] [NumberField K]

noncomputable def Delta (E : WeierstrassCurve K) (s : ℂ) : ℂ := ∑' v, placeDelta E v s

theorem norm_placeDelta_le (E : WeierstrassCurve K) (v : Place K) {σ : ℝ}
    (hσ : 1 ≤ σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖placeDelta E v s‖ ≤ 16 * (((normQ v : ℝ)^σ)⁻¹) :=
  norm_deltaTerm_halfPlane (normQ_two v) (roots E v).ha (roots E v).hb hσ hs

theorem summable_placeDelta (E : WeierstrassCurve K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v => placeDelta E v s :=
  Summable.of_norm_bounded ((BSDResearch.prime_norm_summable (K := K) _ hs).mul_left 16)
    (fun v => norm_placeDelta_le E v hs.le le_rfl)

theorem uniform_Delta (E : WeierstrassCurve K) {σ : ℝ} (hσ : 1 < σ) :
    TendstoUniformlyOn (fun S : Finset (Place K) => fun s => ∑ v ∈ S, placeDelta E v s)
      (Delta E) atTop {s : ℂ | σ ≤ s.re} :=
  tendstoUniformlyOn_tsum ((BSDResearch.prime_norm_summable (K := K) _ hσ).mul_left 16)
    (fun v _ hs => norm_placeDelta_le E v hσ.le hs)

theorem differentiableOn_Delta (E : WeierstrassCurve K) :
    DifferentiableOn ℂ (Delta E) {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  let U := {z : ℂ | σ < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (Delta E) U := by
    apply differentiableOn_tsum_of_summable_norm
      ((BSDResearch.prime_norm_summable (K := K) _ hσ).mul_left 16) _ ho
    · exact fun v z hz => norm_placeDelta_le E v hσ.le (le_of_lt hz)
    · exact fun v z hz => (differentiableAt_deltaTerm (normQ_two v)
        (roots E v).ha (roots E v).hb (hσ.le.trans (le_of_lt hz))).differentiableWithinAt
  exact (hd.differentiableAt (ho.mem_nhds hσs)).differentiableWithinAt

theorem norm_Delta_ray (E : WeierstrassCurve K) {t : ℝ} (ht : 0 < t) :
    ‖Delta E (1+(t:ℂ))‖ ≤
      8 * ∑' v : Place K, (normQ v:ℝ)^(-1-t)*(1-(normQ v:ℝ)^(-t)) := by
  have H := BSDResearch.prime_norm_summable (K := K) (1+t) (by linarith)
  have hs : Summable (fun v : Place K => (normQ v:ℝ)^(-1-t)*(1-(normQ v:ℝ)^(-t))) := by
    apply Summable.of_nonneg_of_le _ _ H
    · intro v
      have hq : (1:ℝ) ≤ normQ v := by exact_mod_cast (show 1 ≤ normQ v by have := normQ_two v; omega)
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr
        (Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)))
    · intro v
      change _ ≤ ((normQ v:ℝ)^(1+t))⁻¹
      rw [← Real.rpow_neg (Nat.cast_nonneg _), neg_add']
      have hp : 0 ≤ (normQ v:ℝ)^(-t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (normQ v)) (-1-t)) hp]
  exact tsum_of_norm_bounded (hs.hasSum.mul_left 8) fun v =>
    norm_deltaTerm_ray (normQ_two v) (roots E v).ha (roots E v).hb ht.le

theorem norm_Delta_dyadic (E : WeierstrassCurve K) (n : ℕ) :
    ‖Delta E (1+(1/2:ℂ)^n)‖ ≤
      8 * ∑' v : Place K, (normQ v:ℝ)^(-1-(1/2:ℝ)^n)*(1-(normQ v:ℝ)^(-(1/2:ℝ)^n)) := by
  simpa using norm_Delta_ray E (t := (1/2:ℝ)^n) (by positivity)

/-- The bounded dyadic prime sum gives the small-error hypothesis of analytic transfer. -/
theorem delta_dyadic_limit (E : WeierstrassCurve K) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑' v : Place K,
      (normQ v:ℝ)^(-1-(1/2:ℝ)^n)*(1-(normQ v:ℝ)^(-(1/2:ℝ)^n))) ≤ C) :
    Tendsto (fun n : ℕ => (Delta E (1+(1/2:ℂ)^n)).re / ((n:ℝ)*Real.log 2))
      atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : Tendsto (fun n : ℕ => (n:ℝ)*Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlog
  have hlim : Tendsto (fun n : ℕ => 8*C / ((n:ℝ)*Real.log 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hC] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog.le)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg n) hlog.le)
  exact (Complex.abs_re_le_norm _).trans ((norm_Delta_dyadic E n).trans (by gcongr))

end BSDLocal

end
/- ===== end GlobalDelta.lean ===== -/

/- ===== begin PrimeSquareError.lean: the prime sum bounded by [K:Q] log 4 (Neon) ===== -/
section

/-
# Prime-square error estimate for number-field analytic transfer (G5)

For any number field `K` and any real `t > 0`, we prove that the prime-ideal sum

`∑' v : HeightOneSpectrum (𝓞 K), (q_v : ℝ) ^ (-1 - t) * (1 - (q_v : ℝ) ^ (-t))`

(where `q_v = v.asIdeal.absNorm`) is summable and uniformly bounded by
`(Module.finrank ℚ K : ℝ) * Real.log 4` (independent of `t > 0`).

## Proof outline
1. **Rational prime sum**: For `0 ≤ v ≤ u < 1`, the elementary inequality
   `u - v ≤ (-Real.log (1 - u)) - (-Real.log (1 - v))` gives
   `∑'_p p^(-1-t) (1 - p^(-t)) ≤ Real.log Z(1 + t) - Real.log Z(1 + 2t)`
   via Mathlib's `riemannZeta_eulerProduct_exp_log` and `zeta_eq_tsum_one_div_nat_cpow`.
   Elementary MVT comparison of `Z(1 + t) = ∑' n, (n : ℝ) ^ (-(1 + t))` with `1 / t` gives
   `1 ≤ Z(1 + t)` and `1 / t ≤ Z(1 + t) ≤ 1 + 1 / t`, hence `Z(1 + t) / Z(1 + 2t) ≤ 4`
   for every `t > 0`, yielding the uniform rational bound `Real.log 4`.
2. **Number-field domination**: Partitioning `v : HeightOneSpectrum (𝓞 K)` by the underlying
   rational prime `p = Ideal.absNorm (v.asIdeal.under ℤ)`, we have `q_v = p ^ f_v`
   (`Ideal.pow_inertiaDeg`) with `f_v = v.asIdeal.inertiaDeg ℤ ≥ 1`. Using
   `1 - x ^ f ≤ f * (1 - x)` for `0 ≤ x ≤ 1`, each fiber sum is bounded by
   `(∑_{v | p} f_v) * p^(-1-t) * (1 - p^(-t)) ≤ [K : ℚ] * p^(-1-t) * (1 - p^(-t))`
   by the fundamental identity `Ideal.sum_ramification_inertia_eq_finrank`.
3. **Signed-coefficient comparison & dyadic little-o**: Immediate consequences for real/complex
   signed coefficients bounded by `C` or `C * q_v`, and vanishing after division by
   `n * Real.log 2` along `t = (1 / 2) ^ n`.
-/

namespace BSDTransferPrimes

open Filter Topology NumberField IsDedekindDomain

/- ### Part 1: Elementary real inequalities -/

/-- For `0 ≤ x ≤ 1` and `f : ℕ`, `1 - x ^ f ≤ f * (1 - x)`. -/
theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (f : ℕ) :
    1 - x ^ f ≤ (f : ℝ) * (1 - x) := by
  induction f with
  | zero => simp
  | succ f ih =>
    have hxf : x ^ f ≤ 1 := pow_le_one₀ hx0 hx1
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hstep : x ^ f * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hxf h1x
    have hident : 1 - x ^ (f + 1) = (1 - x ^ f) + x ^ f * (1 - x) := by
      rw [pow_succ]; ring
    push_cast
    linarith

/-- For `0 ≤ v ≤ u < 1`, `u - v ≤ (-Real.log (1 - u)) - (-Real.log (1 - v))`. -/
theorem sub_le_neg_log_sub {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u < 1) :
    u - v ≤ (-Real.log (1 - u)) - (-Real.log (1 - v)) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1v : 0 < 1 - v := by linarith
  have h1v_le : 1 - v ≤ 1 := by linarith
  have hdiv_pos : 0 < (1 - u) / (1 - v) := div_pos h1u h1v
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div h1u.ne' h1v.ne'] at hlog
  have hfrac : (1 - u) / (1 - v) - 1 = -((u - v) / (1 - v)) := by
    field_simp [h1v.ne']
    ring
  rw [hfrac] at hlog
  have huv_nonneg : 0 ≤ u - v := sub_nonneg.mpr hvu
  have hle : u - v ≤ (u - v) / (1 - v) := by
    rw [le_div_iff₀ h1v]
    nlinarith
  linarith

/-- For `0 ≤ u ≤ 1 / 2`, `-Real.log (1 - u) ≤ 2 * u`. -/
theorem neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have h1u : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hstep : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ h1u]
    nlinarith
  linarith

/- ### Part 2: Elementary zeta bounds on `(1, ∞)` via telescoping -/

/-- The real Dirichlet series `∑' n : ℕ, ((n : ℝ) ^ s)⁻¹` (with `n = 0` term equal to `0`). -/
noncomputable def realZeta (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹

private theorem summable_nat_rpow_inv_shift {s : ℝ} (hs : 1 < s) (k : ℕ) :
    Summable (fun n : ℕ => (((n + k : ℕ) : ℝ) ^ s)⁻¹) :=
  (Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective k)

private theorem realZeta_eq_tsum_succ {s : ℝ} (hs : 1 < s) :
    realZeta s = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
  unfold realZeta
  rw [(Real.summable_nat_rpow_inv.mpr hs).tsum_eq_zero_add]
  have hs0 : s ≠ 0 := by linarith
  simp [Real.zero_rpow hs0]

private theorem hasSum_rpow_diff_div {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t)) / t) (1 / t) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t)) / t := by
    intro n
    apply div_nonneg _ ht.le
    rw [sub_nonneg]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ (n + 1))
      (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) ^ (-t) - ((i + 2 : ℕ) : ℝ) ^ (-t)) / t =
        (1 - ((m + 1 : ℕ) : ℝ) ^ (-t)) / t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have : (m + 1 + 1 : ℕ) = m + 2 := by omega
      rw [this]
      ring
  simp_rw [hpart]
  have hlim : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_rpow_neg_atTop ht).comp h1
  have hsub : Tendsto (fun m : ℕ => (1 - ((m + 1 : ℕ) : ℝ) ^ (-t)) / t) atTop (𝓝 ((1 - 0) / t)) :=
    (tendsto_const_nhds.sub hlim).div_const t
  simpa using hsub

private theorem rpow_diff_div_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (((n + 2 : ℕ) : ℝ) ^ (1 + t))⁻¹ ≤
        (((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t)) / t ∧
      (((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t)) / t ≤
        (((n + 1 : ℕ) : ℝ) ^ (1 + t))⁻¹ := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hab : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-t))
      (Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (-t) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      HasDerivAt (fun y : ℝ => y ^ (-t)) (-t * x ^ (-t - 1)) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx.1
    simpa using (hasDerivAt_id x).rpow_const (p := -t) (Or.inl hx0.ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-t))
    (fun y => -t * y ^ (-t - 1)) hab hcont hderiv
  have hden : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  have hc0 : 0 < c := lt_trans ha hc.1
  have hval : (((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t)) / t = c ^ (-t - 1) := by
    have : ((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t) = t * c ^ (-t - 1) := by
      linarith
    rw [this, mul_div_cancel_left₀ _ ht.ne']
  rw [hval]
  have hexp : -t - 1 = -(1 + t) := by ring
  rw [hexp, Real.rpow_neg hc0.le]
  constructor
  · rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hc0.le hc.2.le (by linarith)
  · rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact Real.rpow_le_rpow ha.le hc.1.le (by linarith)

theorem one_le_realZeta {t : ℝ} (ht : 0 < t) : 1 ≤ realZeta (1 + t) := by
  rw [realZeta_eq_tsum_succ (by linarith)]
  calc
    (1 : ℝ) = (((0 + 1 : ℕ) : ℝ) ^ (1 + t))⁻¹ := by simp
    _ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + t))⁻¹ :=
      (summable_nat_rpow_inv_shift (s := 1 + t) (by linarith) 1).le_tsum 0
        (fun n _ => by positivity)

theorem inv_le_realZeta {t : ℝ} (ht : 0 < t) : 1 / t ≤ realZeta (1 + t) := by
  rw [realZeta_eq_tsum_succ (by linarith)]
  have hsum := hasSum_rpow_diff_div ht
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_le_tsum (fun n => (rpow_diff_div_bounds ht n).2)
    (summable_nat_rpow_inv_shift (s := 1 + t) (by linarith) 1)

theorem realZeta_le_one_add_inv {t : ℝ} (ht : 0 < t) : realZeta (1 + t) ≤ 1 + 1 / t := by
  rw [realZeta_eq_tsum_succ (by linarith)]
  have hshift := summable_nat_rpow_inv_shift (s := 1 + t) (by linarith) 1
  rw [hshift.tsum_eq_zero_add]
  have h0 : (((0 + 1 : ℕ) : ℝ) ^ (1 + t))⁻¹ = 1 := by simp
  rw [h0]
  have hsum := hasSum_rpow_diff_div ht
  have htail : ∑' n : ℕ, (((n + 1 + 1 : ℕ) : ℝ) ^ (1 + t))⁻¹ ≤ 1 / t := by
    rw [← hsum.tsum_eq]
    have hconv : (fun n : ℕ => (((n + 1 + 1 : ℕ) : ℝ) ^ (1 + t))⁻¹) =
        (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ (1 + t))⁻¹) := by
      ext n; congr 2
    rw [hconv]
    exact (summable_nat_rpow_inv_shift (s := 1 + t) (by linarith) 2).tsum_le_tsum
      (fun n => (rpow_diff_div_bounds ht n).1) hsum.summable
  linarith

theorem realZeta_div_le_four {t : ℝ} (ht : 0 < t) :
    realZeta (1 + t) / realZeta (1 + 2 * t) ≤ 4 := by
  have hpos2 : 0 < realZeta (1 + 2 * t) := lt_of_lt_of_le zero_lt_one (one_le_realZeta (by linarith))
  rw [div_le_iff₀ hpos2]
  have h1 : realZeta (1 + t) ≤ 1 + 1 / t := realZeta_le_one_add_inv ht
  have h2a : 1 ≤ realZeta (1 + 2 * t) := one_le_realZeta (by linarith)
  have h2b : 1 / (2 * t) ≤ realZeta (1 + 2 * t) := inv_le_realZeta (by linarith)
  have hfrac : 2 * (1 / (2 * t)) = 1 / t := by field_simp [ht.ne']
  linarith

/- ### Part 3: Rational prime-square error estimate via Euler product -/

theorem summable_primes_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => (p : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.Primes.coe_nat_injective
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]

theorem summable_primes_neg_log {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-s))) := by
  refine ((summable_primes_rpow_neg hs).mul_left 2).of_nonneg_of_le ?_ ?_
  · intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hu0 : 0 < (p : ℝ) ^ (-s) := by positivity
    have hu1 : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hlog : Real.log (1 - (p : ℝ) ^ (-s)) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    linarith
  · intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hu0 : 0 ≤ (p : ℝ) ^ (-s) := by positivity
    have hu_half : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
      have h1 : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      have h2 : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
        rw [Real.rpow_neg_one]
        norm_num
      exact (h1.trans h2).trans_eq h3
    exact neg_log_one_sub_le_two_mul hu0 hu_half

/-- Real logarithm of the Riemann zeta function equals the prime sum of `-log (1 - p^(-s))`. -/
theorem tsum_primes_neg_log_eq_log_realZeta {s : ℝ} (hs : 1 < s) :
    ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s)) = Real.log (realZeta s) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have heuler := riemannZeta_eulerProduct_exp_log hsC
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
        ((-Real.log (1 - (p : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hu1 : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hcpow : ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log (by linarith : 0 ≤ 1 - (p : ℝ) ^ (-s)), Complex.ofReal_neg]
  have htsum : ∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
      ((∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    simp_rw [hterm]
    exact (Complex.ofReal_tsum (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-s)))).symm
  have hzeta : riemannZeta (s : ℂ) = ((realZeta s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hsC]
    have hnt : ∀ n : ℕ, 1 / ((n : ℂ) ^ (s : ℂ)) = ((((n : ℝ) ^ s)⁻¹ : ℝ) : ℂ) := by
      intro n
      rw [one_div, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_inv]
    simp_rw [hnt]
    exact (Complex.ofReal_tsum (fun n : ℕ => ((n : ℝ) ^ s)⁻¹)).symm
  rw [htsum, hzeta, ← Complex.ofReal_exp] at heuler
  have hreal : Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) = realZeta s :=
    Complex.ofReal_injective heuler
  rw [← hreal, Real.log_exp]

theorem rational_prime_sq_error_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun p : Nat.Primes => (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) := by
  refine (summable_primes_rpow_neg (s := 1 + t) (by linarith)).of_nonneg_of_le ?_ ?_
  · intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
    have hle : (p : ℝ) ^ (-t) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  · intro p
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
    have hexp : -(1 + t) = -1 - t := by ring
    rw [hexp]
    have hle : 1 - (p : ℝ) ^ (-t) ≤ 1 := by
      have : 0 ≤ (p : ℝ) ^ (-t) := by positivity
      linarith
    simpa using mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hp0.le (-1 - t))

/-- Uniform bound for the rational prime-square error sum: for every `t > 0`,
`∑' p : Nat.Primes, p^(-1-t) * (1 - p^(-t)) ≤ Real.log 4`. -/
theorem rational_prime_sq_error_le {t : ℝ} (ht : 0 < t) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t)) ≤ Real.log 4 := by
  have hs1 := summable_primes_neg_log (s := 1 + t) (by linarith)
  have hs2 := summable_primes_neg_log (s := 1 + 2 * t) (by linarith)
  have hpt : ∀ p : Nat.Primes,
      (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t)) ≤
        (-Real.log (1 - (p : ℝ) ^ (-(1 + t)))) - (-Real.log (1 - (p : ℝ) ^ (-(1 + 2 * t)))) := by
    intro p
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
    have hsplit : (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t)) =
        (p : ℝ) ^ (-(1 + t)) - (p : ℝ) ^ (-(1 + 2 * t)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hp0]
      congr 2 <;> ring
    rw [hsplit]
    exact sub_le_neg_log_sub (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith))
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  calc
    ∑' p : Nat.Primes, (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))
      ≤ ∑' p : Nat.Primes,
          ((-Real.log (1 - (p : ℝ) ^ (-(1 + t)))) -
            (-Real.log (1 - (p : ℝ) ^ (-(1 + 2 * t))))) :=
        (rational_prime_sq_error_summable ht).tsum_le_tsum hpt (hs1.sub hs2)
    _ = (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-(1 + t)))) -
          (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-(1 + 2 * t)))) :=
        hs1.tsum_sub hs2
    _ = Real.log (realZeta (1 + t)) - Real.log (realZeta (1 + 2 * t)) := by
        rw [tsum_primes_neg_log_eq_log_realZeta (by linarith),
          tsum_primes_neg_log_eq_log_realZeta (by linarith)]
    _ = Real.log (realZeta (1 + t) / realZeta (1 + 2 * t)) := by
        have hpos1 : 0 < realZeta (1 + t) := lt_of_lt_of_le zero_lt_one (one_le_realZeta ht)
        have hpos2 : 0 < realZeta (1 + 2 * t) :=
          lt_of_lt_of_le zero_lt_one (one_le_realZeta (by linarith))
        rw [Real.log_div hpos1.ne' hpos2.ne']
    _ ≤ Real.log 4 := by
        have hpos1 : 0 < realZeta (1 + t) := lt_of_lt_of_le zero_lt_one (one_le_realZeta ht)
        have hpos2 : 0 < realZeta (1 + 2 * t) :=
          lt_of_lt_of_le zero_lt_one (one_le_realZeta (by linarith))
        exact Real.log_le_log (div_pos hpos1 hpos2) (realZeta_div_le_four ht)

/- ### Part 4: Lifting from rational primes to prime ideals of `𝓞 K` -/

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The rational prime lying below a nonzero prime ideal `v` of `𝓞 K`. -/
noncomputable def underPrime (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  letI : NeZero v.asIdeal := ⟨v.ne_bot⟩
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime v.asIdeal⟩

omit [NumberField K] in
private lemma liesOver_underPrime (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (Ideal.span {((underPrime v : ℕ) : ℤ)}) :=
  Int.liesOver_span_absNorm v.asIdeal

private lemma absNorm_eq_underPrime_pow_inertiaDeg (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.absNorm = (underPrime v : ℕ) ^ (v.asIdeal.inertiaDeg ℤ) := by
  have := liesOver_underPrime v
  exact (Ideal.pow_inertiaDeg (underPrime v : ℕ) v.asIdeal).symm

/-- Equivalence between height-one primes above `p` and `(Ideal.span {(p : ℤ)}).primesOver (𝓞 K)`. -/
noncomputable def fiberEquivPrimesOver (p : Nat.Primes) :
    {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} ≃
      (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K) where
  toFun v :=
    ⟨v.1.asIdeal, v.1.isPrime, by
      have h := liesOver_underPrime v.1
      rwa [v.2] at h⟩
  invFun q :=
    ⟨⟨q.1, q.2.1, by
      intro hbot
      have hover : Ideal.span {((p : ℕ) : ℤ)} = q.1.under ℤ := q.2.2.over
      rw [hbot] at hover
      have hp0 : ((p : ℕ) : ℤ) ∈ Ideal.span {((p : ℕ) : ℤ)} := Ideal.subset_span rfl
      rw [hover, Ideal.under_def, Ideal.mem_comap, Ideal.mem_bot] at hp0
      have hz : ((p : ℕ) : ℤ) = 0 := by
        have hzero : (algebraMap ℤ (𝓞 K)) ((p : ℕ) : ℤ) = (algebraMap ℤ (𝓞 K)) 0 := by
          simpa using hp0
        exact FaithfulSMul.algebraMap_injective ℤ (𝓞 K) hzero
      exact p.2.ne_zero (Int.natCast_eq_zero.mp hz)⟩, by
      apply Subtype.ext
      change Ideal.absNorm (q.1.under ℤ) = (p : ℕ)
      rw [← q.2.2.over]
      simp [Ideal.absNorm_span_singleton]⟩
  left_inv v := by
    apply Subtype.ext
    exact HeightOneSpectrum.ext rfl
  right_inv q := by
    apply Subtype.ext
    rfl

private theorem fiber_finite (p : Nat.Primes) :
    Finite {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : Finite ((Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)).to_subtype
  exact Finite.of_equiv _ (fiberEquivPrimesOver p).symm

private theorem sum_inertiaDeg_fiber_le (p : Nat.Primes) :
    ∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
        (v.1.asIdeal.inertiaDeg ℤ : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime :=
    (Int.ideal_span_isMaximal_of_prime (p : ℕ)).isPrime
  let _ : Fintype ((Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)).fintype
  let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
    @Fintype.ofFinite _ (fiber_finite p)
  rw [tsum_fintype]
  have heq : ∑ v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
      (v.1.asIdeal.inertiaDeg ℤ : ℝ) =
      ((∑ q : (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K),
        q.1.inertiaDeg ℤ : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Fintype.sum_equiv (fiberEquivPrimesOver p) _ _ (fun _ => rfl)
  rw [heq]
  norm_cast
  have hfund :
      ∑ q : (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K),
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)
  rw [← NumberField.RingOfIntegers.rank K, ← hfund]
  refine Finset.sum_le_sum fun q _ => ?_
  have : q.1.IsPrime := q.2.1
  have hpos : 0 < q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos q.1 ℤ
  exact Nat.le_mul_of_pos_left _ hpos

theorem prime_sq_error_term_nonneg (v : HeightOneSpectrum (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) := by
  have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hle : (v.asIdeal.absNorm : ℝ) ^ (-t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by linarith)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)

private theorem prime_sq_error_term_le_inertiaDeg_mul (v : HeightOneSpectrum (𝓞 K))
    {t : ℝ} (ht : 0 < t) :
    (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) ≤
      (v.asIdeal.inertiaDeg ℤ : ℝ) *
        (((underPrime v : ℕ) : ℝ) ^ (-1 - t) * (1 - ((underPrime v : ℕ) : ℝ) ^ (-t))) := by
  set p := underPrime v
  set f := v.asIdeal.inertiaDeg ℤ
  have : v.asIdeal.IsPrime := v.isPrime
  have hf : 1 ≤ f := Ideal.inertiaDeg_pos v.asIdeal ℤ
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.one_lt.le
  have hq : (v.asIdeal.absNorm : ℝ) = (p : ℝ) ^ f := by
    exact_mod_cast absNorm_eq_underPrime_pow_inertiaDeg v
  rw [hq]
  have h1 : ((p : ℝ) ^ f) ^ (-1 - t) ≤ (p : ℝ) ^ (-1 - t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    have hfR : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    nlinarith
  have h2 : 1 - ((p : ℝ) ^ f) ^ (-t) ≤ (f : ℝ) * (1 - (p : ℝ) ^ (-t)) := by
    have hpow : ((p : ℝ) ^ f) ^ (-t) = ((p : ℝ) ^ (-t)) ^ f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hp0.le, mul_comm]
    rw [hpow]
    exact one_sub_pow_le_mul (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)) f
  have h2nonneg : 0 ≤ 1 - ((p : ℝ) ^ f) ^ (-t) := by
    have hpf1 : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ hp1
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hpf1 (by linarith))
  have hmul := mul_le_mul h1 h2 h2nonneg (by positivity)
  linarith [show (p : ℝ) ^ (-1 - t) * ((f : ℝ) * (1 - (p : ℝ) ^ (-t))) =
      (f : ℝ) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) by ring]

private theorem fiber_tsum_le (p : Nat.Primes) {t : ℝ} (ht : 0 < t) :
    ∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
        (v.1.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.1.asIdeal.absNorm : ℝ) ^ (-t)) ≤
      (Module.finrank ℚ K : ℝ) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) := by
  let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
    @Fintype.ofFinite _ (fiber_finite p)
  have hgp : 0 ≤ (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t)) := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)))
  calc
    ∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
        (v.1.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.1.asIdeal.absNorm : ℝ) ^ (-t))
      = ∑ v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
          (v.1.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.1.asIdeal.absNorm : ℝ) ^ (-t)) :=
        tsum_fintype _
    _ ≤ ∑ v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
          (v.1.asIdeal.inertiaDeg ℤ : ℝ) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h := prime_sq_error_term_le_inertiaDeg_mul v.1 ht
        rwa [v.2] at h
    _ = (∑ v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
          (v.1.asIdeal.inertiaDeg ℤ : ℝ)) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) := by
        rw [Finset.sum_mul]
    _ = (∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
          (v.1.asIdeal.inertiaDeg ℤ : ℝ)) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) := by
        rw [tsum_fintype]
    _ ≤ (Module.finrank ℚ K : ℝ) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) :=
        mul_le_mul_of_nonneg_right (sum_inertiaDeg_fiber_le p) hgp

/-- Summability of `q_v ^ (-s)` over `HeightOneSpectrum (𝓞 K)` for `1 < s`, proved directly
by fiberwise domination over rational primes. -/
theorem prime_norm_rpow_neg_summable (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  let F : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (v.asIdeal.absNorm : ℝ) ^ (-s)
  have hF0 : ∀ v, 0 ≤ F v := fun _ => by dsimp [F]; positivity
  let e := Equiv.sigmaFiberEquiv (underPrime (K := K))
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg (fun x => hF0 (e x))).mpr ⟨?_, ?_⟩
  · intro p
    let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
      @Fintype.ofFinite _ (fiber_finite p)
    exact (hasSum_fintype _).summable
  · refine ((summable_primes_rpow_neg hs).mul_left (Module.finrank ℚ K : ℝ)).of_nonneg_of_le
      (fun p => tsum_nonneg fun v => hF0 v.1) ?_
    intro p
    let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
      @Fintype.ofFinite _ (fiber_finite p)
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.one_lt.le
    calc
      ∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p}, F v.1
        = ∑ v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p}, F v.1 := tsum_fintype _
      _ ≤ ∑ v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
            (v.1.asIdeal.inertiaDeg ℤ : ℝ) * (p : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum fun v _ => ?_
          dsimp [F]
          have hq : (v.1.asIdeal.absNorm : ℝ) = (p : ℝ) ^ (v.1.asIdeal.inertiaDeg ℤ) := by
            have := absNorm_eq_underPrime_pow_inertiaDeg v.1
            rw [v.2] at this
            exact_mod_cast this
          have : v.1.asIdeal.IsPrime := v.1.isPrime
          have hf : (1 : ℝ) ≤ (v.1.asIdeal.inertiaDeg ℤ : ℝ) := by
            exact_mod_cast Ideal.inertiaDeg_pos v.1.asIdeal ℤ
          rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          have hle1 : (p : ℝ) ^ ((v.1.asIdeal.inertiaDeg ℤ : ℝ) * -s) ≤ (p : ℝ) ^ (-s) := by
            apply Real.rpow_le_rpow_of_exponent_le hp1
            nlinarith
          have hle2 : (p : ℝ) ^ (-s) ≤ (v.1.asIdeal.inertiaDeg ℤ : ℝ) * (p : ℝ) ^ (-s) :=
            le_mul_of_one_le_left (by positivity) hf
          linarith
      _ = (∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p},
            (v.1.asIdeal.inertiaDeg ℤ : ℝ)) * (p : ℝ) ^ (-s) := by
          rw [← Finset.sum_mul, tsum_fintype]
      _ ≤ (Module.finrank ℚ K : ℝ) * (p : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (sum_inertiaDeg_fiber_le p) (by positivity)

/-- Summability of the prime-square error sum over `HeightOneSpectrum (𝓞 K)` for all `t > 0`. -/
theorem prime_sq_error_summable (K : Type*) [Field K] [NumberField K]
    {t : ℝ} (ht : 0 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by
  let F : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun v => (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))
  have hF0 : ∀ v, 0 ≤ F v := fun v => prime_sq_error_term_nonneg v ht
  let e := Equiv.sigmaFiberEquiv (underPrime (K := K))
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg (fun x => hF0 (e x))).mpr ⟨?_, ?_⟩
  · intro p
    let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
      @Fintype.ofFinite _ (fiber_finite p)
    exact (hasSum_fintype _).summable
  · refine ((rational_prime_sq_error_summable ht).mul_left (Module.finrank ℚ K : ℝ)).of_nonneg_of_le
      ?_ (fun p => fiber_tsum_le p ht)
    intro p
    exact tsum_nonneg fun v => hF0 v.1

/-- Direct domination of the number-field prime-square error sum by `[K : ℚ]` times the
rational prime sum. -/
theorem prime_sq_error_le_finrank_mul_rational (K : Type*) [Field K] [NumberField K]
    {t : ℝ} (ht : 0 < t) :
    ∑' v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) ≤
      (Module.finrank ℚ K : ℝ) *
        ∑' p : Nat.Primes, (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t)) := by
  let F : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun v => (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))
  let e := Equiv.sigmaFiberEquiv (underPrime (K := K))
  have hsum : Summable (F ∘ e) := (e.summable_iff).mpr (prime_sq_error_summable K ht)
  have hfib_sum : ∀ p : Nat.Primes,
      Summable (fun v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} => F v.1) := by
    intro p
    let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
      @Fintype.ofFinite _ (fiber_finite p)
    exact (hasSum_fintype _).summable
  have houter : Summable (fun p : Nat.Primes =>
      ∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p}, F v.1) :=
    ((summable_sigma_of_nonneg (fun x => prime_sq_error_term_nonneg (e x) ht)).mp hsum).2
  calc
    ∑' v : HeightOneSpectrum (𝓞 K), F v
      = ∑' x : (Σ p : Nat.Primes, {v : HeightOneSpectrum (𝓞 K) // underPrime v = p}), F (e x) :=
        (e.tsum_eq F).symm
    _ = ∑' p : Nat.Primes, ∑' v : {v : HeightOneSpectrum (𝓞 K) // underPrime v = p}, F v.1 :=
        hsum.tsum_sigma' hfib_sum
    _ ≤ ∑' p : Nat.Primes,
          (Module.finrank ℚ K : ℝ) * ((p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t))) :=
        houter.tsum_le_tsum (fun p => fiber_tsum_le p ht)
          ((rational_prime_sq_error_summable ht).mul_left _)
    _ = (Module.finrank ℚ K : ℝ) *
          ∑' p : Nat.Primes, (p : ℝ) ^ (-1 - t) * (1 - (p : ℝ) ^ (-t)) :=
        tsum_mul_left

/-- Explicit uniform bound for every number field `K` and every `t > 0`. -/
theorem prime_sq_error_le (K : Type*) [Field K] [NumberField K]
    {t : ℝ} (ht : 0 < t) :
    ∑' v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 4 :=
  (prime_sq_error_le_finrank_mul_rational K ht).trans
    (mul_le_mul_of_nonneg_left (rational_prime_sq_error_le ht) (Nat.cast_nonneg _))

/-- Exact bundled G5 interface requested for `H2` analytic transfer. -/
theorem exists_uniform_bound_prime_sq_error (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun v : HeightOneSpectrum (𝓞 K) =>
        (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) ∧
      ∑' v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) ≤ M :=
  ⟨(Module.finrank ℚ K : ℝ) * Real.log 4,
    fun _ ht _ => ⟨prime_sq_error_summable K ht, prime_sq_error_le K ht⟩⟩

/-- Unbundled existential G5 bound on `(0, 1]`. -/
theorem exists_bound_prime_sq_error (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑' v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) ≤ M :=
  ⟨(Module.finrank ℚ K : ℝ) * Real.log 4, fun _ ht _ => prime_sq_error_le K ht⟩

/- ### Part 5: Signed-coefficient comparison lemmas & dyadic little-o -/

/-- Algebraic rewrite connecting `q^(-2) * q^(-t) - q^(-2*(1+t))` to `q^(-2-t) * (1 - q^(-t))`. -/
theorem rpow_neg_two_diff_eq {q : ℝ} (hq : 0 < q) (t : ℝ) :
    q ^ (-2 : ℝ) * q ^ (-t) - q ^ (-2 * (1 + t)) = q ^ (-2 - t) * (1 - q ^ (-t)) := by
  rw [← Real.rpow_add hq, mul_sub, mul_one, ← Real.rpow_add hq]
  congr 2
  ring

/-- Real signed-coefficient comparison with uniformly bounded coefficients `|b v| ≤ C`:
for every `t > 0`, `b v * q_v^(-1-t) * (1 - q_v^(-t))` is summable and bounded in absolute
value by `C * [K : ℚ] * Real.log 4`. -/
theorem signed_prime_sq_error_of_abs_le (K : Type*) [Field K] [NumberField K]
    (b : HeightOneSpectrum (𝓞 K) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), |b v| ≤ C)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) =>
        b v * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))) ∧
      |∑' v : HeightOneSpectrum (𝓞 K),
        b v * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))| ≤
        C * ((Module.finrank ℚ K : ℝ) * Real.log 4) := by
  have hpt : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖b v * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))‖ ≤
        C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by
    intro v
    have hnn := prime_sq_error_term_nonneg v ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hb v) hnn
  have hdom : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))) :=
    (prime_sq_error_summable K ht).mul_left C
  have hsum := Summable.of_norm_bounded hdom hpt
  refine ⟨hsum, ?_⟩
  calc
    |∑' v : HeightOneSpectrum (𝓞 K),
        b v * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))|
      = ‖∑' v : HeightOneSpectrum (𝓞 K),
          b v * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          ‖b v * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) :=
        hsum.norm.tsum_le_tsum hpt hdom
    _ = C * ∑' v : HeightOneSpectrum (𝓞 K),
          (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) :=
        tsum_mul_left
    _ ≤ C * ((Module.finrank ℚ K : ℝ) * Real.log 4) :=
        mul_le_mul_of_nonneg_left (prime_sq_error_le K ht) hC

/-- Real signed-coefficient comparison for quadratic local-log coefficients `|c v| ≤ C * q_v`:
`c v * (q_v^(-2-t) * (1 - q_v^(-t)))` is summable and its sum is bounded in absolute value
by `C * [K : ℚ] * Real.log 4` uniformly for all `t > 0`. -/
theorem signed_prime_sq_error_real (K : Type*) [Field K] [NumberField K]
    (c : HeightOneSpectrum (𝓞 K) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ v : HeightOneSpectrum (𝓞 K), |c v| ≤ C * (v.asIdeal.absNorm : ℝ))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) =>
        c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))) ∧
      |∑' v : HeightOneSpectrum (𝓞 K),
        c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))| ≤
        C * ((Module.finrank ℚ K : ℝ) * Real.log 4) := by
  have hpt : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))‖ ≤
        C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by
    intro v
    have hq0 : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hfac_nn : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) :=
      mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by linarith)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac_nn]
    calc
      |c v| * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))
        ≤ (C * (v.asIdeal.absNorm : ℝ)) *
            ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) :=
          mul_le_mul_of_nonneg_right (hc v) hfac_nn
      _ = C * (((v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t)) *
            (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by ring
      _ = C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by
          have hpow : (v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t) =
              (v.asIdeal.absNorm : ℝ) ^ (-1 - t) := by
            calc
              (v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t)
                = (v.asIdeal.absNorm : ℝ) ^ (1 : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t) := by
                  rw [Real.rpow_one]
              _ = (v.asIdeal.absNorm : ℝ) ^ ((1 : ℝ) + (-2 - t)) := (Real.rpow_add hq0 _ _).symm
              _ = (v.asIdeal.absNorm : ℝ) ^ (-1 - t) := by congr 1; ring
          rw [hpow]
  have hdom : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))) :=
    (prime_sq_error_summable K ht).mul_left C
  have hsum : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))) :=
    Summable.of_norm_bounded hdom hpt
  refine ⟨hsum, ?_⟩
  calc
    |∑' v : HeightOneSpectrum (𝓞 K),
        c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))|
      = ‖∑' v : HeightOneSpectrum (𝓞 K),
          c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          ‖c v * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) :=
        hsum.norm.tsum_le_tsum hpt hdom
    _ = C * ∑' v : HeightOneSpectrum (𝓞 K),
          (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) :=
        tsum_mul_left
    _ ≤ C * ((Module.finrank ℚ K : ℝ) * Real.log 4) :=
        mul_le_mul_of_nonneg_left (prime_sq_error_le K ht) hC

/-- Complex signed-coefficient comparison on the real ray `s = 1 + t` (`t > 0`):
if `‖c v‖ ≤ C * q_v`, then `c v * ((q_v^(-2-t) * (1 - q_v^(-t)) : ℝ) : ℂ)` is summable and
its norm is uniformly bounded by `C * [K : ℚ] * Real.log 4`. -/
theorem signed_prime_sq_error_complex (K : Type*) [Field K] [NumberField K]
    (c : HeightOneSpectrum (𝓞 K) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ v : HeightOneSpectrum (𝓞 K), ‖c v‖ ≤ C * (v.asIdeal.absNorm : ℝ))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) =>
        c v * ((((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) : ℝ) : ℂ))) ∧
      ‖∑' v : HeightOneSpectrum (𝓞 K),
        c v * ((((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) : ℝ) : ℂ))‖ ≤
        C * ((Module.finrank ℚ K : ℝ) * Real.log 4) := by
  have hpt : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖c v * ((((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) : ℝ) : ℂ))‖ ≤
        C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by
    intro v
    have hq0 : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hfac_nn : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) :=
      mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by linarith)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn]
    calc
      ‖c v‖ * ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))
        ≤ (C * (v.asIdeal.absNorm : ℝ)) *
            ((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) :=
          mul_le_mul_of_nonneg_right (hc v) hfac_nn
      _ = C * (((v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t)) *
            (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by ring
      _ = C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) := by
          have hpow : (v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t) =
              (v.asIdeal.absNorm : ℝ) ^ (-1 - t) := by
            calc
              (v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t)
                = (v.asIdeal.absNorm : ℝ) ^ (1 : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-2 - t) := by
                  rw [Real.rpow_one]
              _ = (v.asIdeal.absNorm : ℝ) ^ ((1 : ℝ) + (-2 - t)) := (Real.rpow_add hq0 _ _).symm
              _ = (v.asIdeal.absNorm : ℝ) ^ (-1 - t) := by congr 1; ring
          rw [hpow]
  have hdom : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)))) :=
    (prime_sq_error_summable K ht).mul_left C
  have hsum : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      c v * ((((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) : ℝ) : ℂ))) :=
    Summable.of_norm_bounded hdom hpt
  refine ⟨hsum, ?_⟩
  calc
    ‖∑' v : HeightOneSpectrum (𝓞 K),
        c v * ((((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) : ℝ) : ℂ))‖
      ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          ‖c v * ((((v.asIdeal.absNorm : ℝ) ^ (-2 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) : ℝ) : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          C * ((v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t))) :=
        hsum.norm.tsum_le_tsum hpt hdom
    _ = C * ∑' v : HeightOneSpectrum (𝓞 K),
          (v.asIdeal.absNorm : ℝ) ^ (-1 - t) * (1 - (v.asIdeal.absNorm : ℝ) ^ (-t)) :=
        tsum_mul_left
    _ ≤ C * ((Module.finrank ℚ K : ℝ) * Real.log 4) :=
        mul_le_mul_of_nonneg_left (prime_sq_error_le K ht) hC

/-- Dyadic little-o corollary: dividing the prime-square error sum at `t = (1 / 2) ^ n`
by `n * Real.log 2` tends to `0`. -/
theorem prime_sq_error_dyadic_tendsto_zero (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ =>
      (∑' v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-1 - (1 / 2 : ℝ) ^ n) *
          (1 - (v.asIdeal.absNorm : ℝ) ^ (-((1 / 2 : ℝ) ^ n)))) /
      ((n : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  have hhi : Tendsto (fun n : ℕ =>
      ((Module.finrank ℚ K : ℝ) * Real.log 4) / ((n : ℝ) * Real.log 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' ?_ ?_ hhi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht : 0 < (1 / 2 : ℝ) ^ n := by positivity
    exact div_nonneg (tsum_nonneg fun v => prime_sq_error_term_nonneg v ht) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht : 0 < (1 / 2 : ℝ) ^ n := by positivity
    exact div_le_div_of_nonneg_right (prime_sq_error_le K ht) (by positivity)

/-- Dyadic little-o corollary for any real sequence `f` bounded in absolute value by
`C` times the prime-square error sum along `t = (1 / 2) ^ n`. -/
theorem dyadic_tendsto_zero_of_bound_prime_sq_error (K : Type*) [Field K] [NumberField K]
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ n : ℕ in atTop,
      |f n| ≤ C * ∑' v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-1 - (1 / 2 : ℝ) ^ n) *
          (1 - (v.asIdeal.absNorm : ℝ) ^ (-((1 / 2 : ℝ) ^ n)))) :
    Tendsto (fun n : ℕ => f n / ((n : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  have hhi : Tendsto (fun n : ℕ =>
      (C * ((Module.finrank ℚ K : ℝ) * Real.log 4)) / ((n : ℝ) * Real.log 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hhi
  filter_upwards [hf, eventually_gt_atTop 0] with n hfn hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (n : ℝ) * Real.log 2 := by positivity
  have ht : 0 < (1 / 2 : ℝ) ^ n := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right
    (hfn.trans (mul_le_mul_of_nonneg_left (prime_sq_error_le K ht) hC)) hden_pos.le

end NumberField

end BSDTransferPrimes

end
/- ===== end PrimeSquareError.lean ===== -/

/- ===== begin CombinedDelta.lean: the error term is o(n) at the dyadic points (joint wrapper) ===== -/
section

/- The number-field prime sum bounds the Euler-factor error along dyadic displacements. -/

open Filter Topology

namespace BSDLocal

theorem delta_dyadic_limit_of_prime_bound {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) :
    Tendsto (fun n : ℕ => (Delta E (1 + (1 / 2 : ℂ) ^ n)).re / ((n : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
  apply delta_dyadic_limit E (C := (Module.finrank ℚ K : ℝ) * Real.log 4)
  exact Filter.Eventually.of_forall fun n =>
    BSDTransferPrimes.prime_sq_error_le K (t := (1 / 2 : ℝ) ^ n) (by positivity)

end BSDLocal

end
/- ===== end CombinedDelta.lean ===== -/

/- ===== begin AnalyticTransfer.lean: abstract analytic transfer (Fable) ===== -/
section

/-
# Analytic transfer from the exponent of central Euler products (abstract form)

If the partial sums `D N` of a real sequence `b` satisfy `D N / log log N → c`, the
Abel-summed Dirichlet series of `b` is holomorphic on `Re w > 0` and has size
`c log (1/t)` at `w = t → 0+`. A meromorphic `L` that equals
`exp (-(L-series of b at s - 1) + Δ s)` on `Re s > 3/2`, with `Δ` holomorphic on
`Re s > 1` and of smaller order at the dyadic points, then has logarithmic size exponent
`-c` at `1 + 2^(-n)`. No hypothesis on zeros, no functional equation.

Written for the analytic hypothesis of
`WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1` (PR 121680, @perturbedmuffin).
The classical source for partial Euler products at the centre is Goldfeld (1982) and
K. Conrad, Partial Euler products on the critical line (2005).
-/

/-
# Abel kernel for Dirichlet series with slowly growing partial sums
-/

namespace FableBridge

open Filter Topology Complex

/-- The Abel kernel `(n+1)^(-w) - (n+2)^(-w)`. -/
noncomputable def ker (w : ℂ) (n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)

/-- The real kernel. -/
noncomputable def rker (t : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) ^ (-t) - ((n + 2 : ℕ) : ℝ) ^ (-t)

theorem ker_ofReal (t : ℝ) (n : ℕ) : ker (t : ℂ) n = ((rker t n : ℝ) : ℂ) := by
  unfold ker rker
  rw [Complex.ofReal_sub, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp

theorem rker_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ rker t n := by
  unfold rker
  rw [sub_nonneg]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  exact_mod_cast Nat.le_succ (n + 1)

/-- Mean value bound for the kernel. -/
theorem norm_ker_le {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖ker w n‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
  have hderiv : ∀ x ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-w)) (-w * (x : ℂ) ^ (-w - 1))
        (Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-w)) (-w * (x : ℂ) ^ (-w - 1)) (x : ℂ) := by
      have := (hasDerivAt_id (x : ℂ)).cpow_const (c := -w)
        (Complex.ofReal_mem_slitPlane.mpr hx0)
      simpa using this
    exact (h1.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      ‖-w * (x : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have : (-w - 1).re = -w.re - 1 := by simp
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)
  have h := (convex_Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ (n + 1)))
    (Set.right_mem_Icc.mpr (by exact_mod_cast Nat.le_succ (n + 1)))
  have e : ‖(((n + 2 : ℕ) : ℝ) : ℂ) ^ (-w) - (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-w)‖ = ‖ker w n‖ := by
    unfold ker
    rw [← norm_neg]
    congr 1
    push_cast
    ring
  rw [e] at h
  have e2 : ‖(((n + 2 : ℕ) : ℝ)) - ((n + 1 : ℕ) : ℝ)‖ = 1 := by
    push_cast
    norm_num
  rw [e2, mul_one] at h
  exact h

/-- Real mean value bound. -/
theorem rker_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    rker t n ≤ t * ((n + 1 : ℕ) : ℝ) ^ (-t - 1) := by
  have h := norm_ker_le (w := (t : ℂ)) (by simpa using ht) n
  rw [ker_ofReal, Complex.norm_real, Real.norm_of_nonneg (rker_nonneg ht.le n),
    Complex.norm_real, Real.norm_of_nonneg ht.le] at h
  simpa using h

/-- Telescoping: the tail of the real kernel from `N` sums to `(N+1)^(-t)`. -/
theorem hasSum_rker_tail {t : ℝ} (ht : 0 < t) (N : ℕ) :
    HasSum (fun n : ℕ => rker t (n + N)) (((N + 1 : ℕ) : ℝ) ^ (-t)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => rker_nonneg ht.le _)]
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, rker t (i + N) =
      ((N + 1 : ℕ) : ℝ) ^ (-t) - ((m + N + 1 : ℕ) : ℝ) ^ (-t) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold rker
      have e1 : m + N + 1 = m + N + 1 := rfl
      have e2 : m + 1 + N + 1 = m + N + 2 := by ring
      rw [e2]
      ring
  simp_rw [hsum]
  have hlim : Tendsto (fun m : ℕ => ((m + N + 1 : ℕ) : ℝ) ^ (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m + N + 1 : ℕ) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact tendsto_atTop_mono (fun m => (by show m ≤ m + N + 1; omega)) tendsto_id
    exact (tendsto_rpow_neg_atTop ht).comp h1
  simpa using tendsto_const_nhds.sub hlim

end FableBridge

namespace FableBridge

open Filter Topology Complex

/-- Abel-summed Dirichlet series with partial sums `D`. -/
noncomputable def abelSum (D : ℕ → ℝ) (w : ℂ) : ℂ := ∑' n : ℕ, (D (n + 1) : ℂ) * ker w n

/-- Logarithmic growth of the partial sums. -/
def LogBounded (D : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |D n| ≤ C * (1 + Real.log (n + 1))

theorem logBounded_of_tendsto {D : ℕ → ℝ} {c : ℝ}
    (hD : Tendsto (fun N : ℕ => D N / Real.log (Real.log N)) atTop (𝓝 c)) : LogBounded D := by
  have h1 : ∀ᶠ N : ℕ in atTop, |D N / Real.log (Real.log N) - c| ≤ 1 := by
    have := (Metric.tendsto_nhds.mp hD) 1 one_pos
    filter_upwards [this] with N hN
    rw [Real.dist_eq] at hN
    exact hN.le
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h1
  set N1 := max N0 3 with hN1
  set C1 := ∑ k ∈ Finset.range N1, |D k| with hC1
  have hC1nn : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|c| + 1 + C1, by positivity, fun n => ?_⟩
  have hlogpos : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  by_cases hn : n < N1
  · have : |D n| ≤ C1 := Finset.single_le_sum (f := fun k => |D k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hn)
    have h2 : C1 ≤ (|c| + 1 + C1) * (1 + Real.log ((n : ℝ) + 1)) := by
      have : 0 ≤ |c| := abs_nonneg c
      nlinarith
    linarith
  · rw [not_lt] at hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlog1 : 1 < Real.log n := by
      have : Real.exp 1 < n := by
        have := Real.exp_one_lt_d9
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) this
    have hll0 : 0 < Real.log (Real.log n) := Real.log_pos hlog1
    have hll : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log n)
      linarith
    have hb := hN0 n hn0
    have hb2 : |D n| ≤ (|c| + 1) * Real.log (Real.log n) := by
      have e : D n = (D n / Real.log (Real.log n)) * Real.log (Real.log n) := by
        field_simp
      have h3 : |D n / Real.log (Real.log n)| ≤ |c| + 1 := by
        have := abs_sub_abs_le_abs_sub (D n / Real.log (Real.log n)) c
        linarith
      rw [e, abs_mul, abs_of_pos hll0]
      exact mul_le_mul_of_nonneg_right h3 hll0.le
    have hmono : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hc0 : 0 ≤ |c| := abs_nonneg c
    calc |D n| ≤ (|c| + 1) * Real.log (Real.log n) := hb2
      _ ≤ (|c| + 1) * (1 + Real.log ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ ≤ (|c| + 1 + C1) * (1 + Real.log ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith

/-- `1 + log (n + 2) ≤ (1 + 2/ε) (n+1)^ε` for `0 < ε ≤ 1`. -/
theorem one_add_log_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    1 + Real.log (((n + 1 : ℕ) : ℝ) + 1) ≤ (1 + 2 / ε) * ((n + 1 : ℕ) : ℝ) ^ ε := by
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hpow1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  have h1 := Real.log_le_rpow_div (x := ((n + 1 : ℕ) : ℝ) + 1) (by linarith) hε
  have h2 : (((n + 1 : ℕ) : ℝ) + 1) ^ ε ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ ε := by
    have hle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
    calc (((n + 1 : ℕ) : ℝ) + 1) ^ ε ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ ε :=
          Real.rpow_le_rpow (by linarith) hle hε.le
      _ = (2 : ℝ) ^ ε * ((n + 1 : ℕ) : ℝ) ^ ε := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
          _ = 2 := Real.rpow_one 2
  have h3 : (((n + 1 : ℕ) : ℝ) + 1) ^ ε / ε ≤ 2 / ε * ((n + 1 : ℕ) : ℝ) ^ ε := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 hε.le
  calc 1 + Real.log (((n + 1 : ℕ) : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ ε + 2 / ε * ((n + 1 : ℕ) : ℝ) ^ ε := by
        linarith
    _ = (1 + 2 / ε) * ((n + 1 : ℕ) : ℝ) ^ ε := by ring

/-- Uniform term bound on the region `δ < Re w`, `‖w‖ < R`. -/
theorem norm_term_le {D : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : ℕ, |D n| ≤ C * (1 + Real.log (n + 1)))
    {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 2) {w : ℂ} (hw : δ < w.re) (hR : ‖w‖ < R) (n : ℕ) :
    ‖(D (n + 1) : ℂ) * ker w n‖ ≤
      C * (1 + 4 / δ) * R * ((n + 1 : ℕ) : ℝ) ^ (-(δ / 2) - 1) := by
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have h1 : ‖(D (n + 1) : ℂ)‖ ≤ C * ((1 + 2 / (δ / 2)) * ((n + 1 : ℕ) : ℝ) ^ (δ / 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (hC (n + 1)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact one_add_log_le (by linarith) (by linarith) n
  have h2 : ‖ker w n‖ ≤ R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) := by
    refine (norm_ker_le (lt_trans hδ hw) n).trans ?_
    have hRpos : 0 ≤ R := le_trans (norm_nonneg _) hR.le
    apply mul_le_mul hR.le _ (by positivity) hRpos
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [norm_mul]
  calc ‖(D (n + 1) : ℂ)‖ * ‖ker w n‖
      ≤ (C * ((1 + 2 / (δ / 2)) * ((n + 1 : ℕ) : ℝ) ^ (δ / 2))) *
          (R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C * (1 + 4 / δ) * R * (((n + 1 : ℕ) : ℝ) ^ (δ / 2) * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) := by
        have : (2 : ℝ) / (δ / 2) = 4 / δ := by field_simp; ring
        rw [this]
        ring
    _ = C * (1 + 4 / δ) * R * ((n + 1 : ℕ) : ℝ) ^ (-(δ / 2) - 1) := by
        rw [← Real.rpow_add hpos]
        congr 2
        ring

theorem summable_bound {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    Summable fun n : ℕ => K * ((n + 1 : ℕ) : ℝ) ^ (-(δ / 2) - 1) := by
  apply Summable.mul_left
  have h : Summable fun n : ℕ => (n : ℝ) ^ (-(δ / 2) - 1) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr h

/-- Summability of the Abel-summed series on `Re w > 0`. -/
theorem summable_abelSum {D : ℕ → ℝ} (hD : LogBounded D) {w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ => (D (n + 1) : ℂ) * ker w n := by
  obtain ⟨C, hC0, hC⟩ := hD
  set δ := min (w.re / 2) 2 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδw : δ < w.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine Summable.of_norm_bounded (summable_bound hδ0 (C * (1 + 4 / δ) * (‖w‖ + 1))) (fun n => ?_)
  exact norm_term_le hC0 hC hδ0 (min_le_right _ _) hδw (by linarith) n

/-- The Abel-summed series is holomorphic on `Re w > 0`. -/
theorem differentiableAt_abelSum {D : ℕ → ℝ} (hD : LogBounded D) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (abelSum D) w := by
  obtain ⟨C, hC0, hC⟩ := hD
  set δ := min (w.re / 2) 2 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδw : δ < w.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set S : Set ℂ := {z | δ < z.re ∧ ‖z‖ < ‖w‖ + 1} with hS
  have hSopen : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hwS : w ∈ S := ⟨hδw, by linarith⟩
  have hdiff : DifferentiableOn ℂ (abelSum D) S := by
    unfold abelSum
    refine differentiableOn_tsum_of_summable_norm
      (summable_bound hδ0 (C * (1 + 4 / δ) * (‖w‖ + 1))) (fun n => ?_) hSopen (fun n z hz => ?_)
    · intro z _
      apply DifferentiableAt.differentiableWithinAt
      unfold ker
      have h1 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h2 : (((n + 2 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      exact (((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
        ((differentiableAt_id.neg).const_cpow (Or.inl h2))).const_mul _
    · exact norm_term_le hC0 hC hδ0 (min_le_right _ _) hz.1 hz.2 n
  exact hdiff.differentiableAt (hSopen.mem_nhds hwS)

end FableBridge

namespace FableBridge

open Filter Topology Complex

/-- Partial sums of a coefficient sequence. -/
def partialSum (b : ℕ → ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), b k

theorem partialSum_succ (b : ℕ → ℝ) (N : ℕ) :
    partialSum b (N + 1) = partialSum b N + b (N + 1) := by
  unfold partialSum
  rw [Finset.sum_range_succ]

/-- Finite summation by parts. -/
theorem abel_finite (b : ℕ → ℝ) (hb0 : b 0 = 0) (w : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-w) =
      ∑ n ∈ Finset.range N, (partialSum b (n + 1) : ℂ) * ker w n +
        (partialSum b N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-w) := by
  induction N with
  | zero => simp [partialSum, hb0]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, partialSum_succ]
    unfold ker
    push_cast
    ring_nf

/-- The boundary term of the summation by parts tends to zero. -/
theorem tendsto_boundary {D : ℕ → ℝ} (hD : LogBounded D) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (D N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-w)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hD
  set ε := min (w.re / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hεw : ε < w.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rw [← tendsto_add_atTop_iff_nat 1]
  apply squeeze_zero_norm (a := fun m : ℕ => C * (1 + 2 / ε) * ((m + 1 : ℕ) : ℝ) ^ (ε - w.re))
  · intro m
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
    have h1 : ‖(D (m + 1) : ℂ)‖ ≤ C * ((1 + 2 / ε) * ((m + 1 : ℕ) : ℝ) ^ ε) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (hC (m + 1)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      exact one_add_log_le hε0 (min_le_right _ _) m
    have h2 : ‖((m + 1 + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ((m + 1 : ℕ) : ℝ) ^ (-w.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _)]
      simp only [Complex.neg_re]
      exact Real.rpow_le_rpow_of_nonpos hpos (by push_cast; linarith) (by linarith)
    rw [norm_mul]
    calc ‖(D (m + 1) : ℂ)‖ * ‖((m + 1 + 1 : ℕ) : ℂ) ^ (-w)‖
        ≤ (C * ((1 + 2 / ε) * ((m + 1 : ℕ) : ℝ) ^ ε)) * ((m + 1 : ℕ) : ℝ) ^ (-w.re) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C * (1 + 2 / ε) * (((m + 1 : ℕ) : ℝ) ^ ε * ((m + 1 : ℕ) : ℝ) ^ (-w.re)) := by ring
      _ = C * (1 + 2 / ε) * ((m + 1 : ℕ) : ℝ) ^ (ε - w.re) := by
          rw [← Real.rpow_add hpos]
          congr 2
  · have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(w.re - ε))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp h1
    have h3 := h2.const_mul (C * (1 + 2 / ε))
    simp only [mul_zero] at h3
    refine h3.congr (fun m => ?_)
    congr 2
    ring

/-- **Summation by parts.** Where the L-series of `b` converges absolutely, it equals the
Abel-summed series of its partial sums, provided those grow at most logarithmically. -/
theorem LSeries_eq_abelSum (b : ℕ → ℝ) (hb0 : b 0 = 0) (hD : LogBounded (partialSum b))
    {w : ℂ} (hw : 0 < w.re) (hs : LSeriesSummable (fun n => (b n : ℂ)) w) :
    LSeries (fun n => (b n : ℂ)) w = abelSum (partialSum b) w := by
  have hL : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-w)) atTop
      (𝓝 (LSeries (fun n => (b n : ℂ)) w)) := by
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 := (tendsto_add_atTop_iff_nat 1).mpr h1
    refine h2.congr (fun N => ?_)
    rw [Finset.sum_range_succ', LSeries.term_zero, add_zero]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]
  have hA : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      (partialSum b (n + 1) : ℂ) * ker w n) atTop (𝓝 (abelSum (partialSum b) w)) :=
    (summable_abelSum hD hw).hasSum.tendsto_sum_nat
  have hB := tendsto_boundary hD hw
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine tendsto_nhds_unique hL (hsum.congr (fun N => ?_))
  exact (abel_finite b hb0 w N).symm

end FableBridge

namespace FableBridge

open Filter Topology

/-- `log log m ≤ log (1/t) + t log m` for `m ≥ 3` and `t > 0`. -/
theorem loglog_le {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    Real.log (Real.log m) ≤ Real.log (1 / t) + t * Real.log m := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log m := Real.log_pos (by linarith)
  have h1 : Real.log (t * Real.log m) ≤ t * Real.log m - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (t * Real.log m) = Real.log t + Real.log (Real.log m) :=
    Real.log_mul ht.ne' hlog.ne'
  have h3 : Real.log (1 / t) = -Real.log t := by
    rw [one_div, Real.log_inv]
  linarith

/-- `0 < log log m` for `m ≥ 3`. -/
theorem loglog_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.log (Real.log m) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.log_pos
  have : Real.exp 1 < m := by
    have := Real.exp_one_lt_d9
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) this

/-- `(n+1)^(t/2) * κ_n(t) ≤ 2 κ_n(t/2)`. -/
theorem rpow_mul_rker_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (t / 2) * rker t n ≤ 2 * rker (t / 2) n := by
  have hp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  set x := ((n + 1 : ℕ) : ℝ) ^ (-(t / 2)) with hx
  set y := ((n + 2 : ℕ) : ℝ) ^ (-(t / 2)) with hy
  have hxpos : 0 < x := Real.rpow_pos_of_pos hp1 _
  have hypos : 0 < y := Real.rpow_pos_of_pos hp2 _
  have hyx : y ≤ x := by
    apply Real.rpow_le_rpow_of_nonpos hp1 _ (by linarith)
    exact_mod_cast Nat.le_succ (n + 1)
  have e1 : ((n + 1 : ℕ) : ℝ) ^ (-t) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hp1.le]
    congr 1
    push_cast
    ring
  have e2 : ((n + 2 : ℕ) : ℝ) ^ (-t) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hp2.le]
    congr 1
    push_cast
    ring
  have e3 : ((n + 1 : ℕ) : ℝ) ^ (t / 2) = x⁻¹ := by
    rw [hx, Real.rpow_neg hp1.le, inv_inv]
  unfold rker
  rw [e1, e2, e3, ← hx, ← hy]
  rw [inv_mul_le_iff₀ hxpos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hyx) hypos.le, mul_nonneg (sub_nonneg.mpr hyx) hxpos.le]

/-- `log (n+1) * κ_n(t) ≤ (4/t) κ_n(t/2)`. -/
theorem log_mul_rker_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.log ((n + 1 : ℕ) : ℝ) * rker t n ≤ 4 / t * rker (t / 2) n := by
  have hp1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := Real.log_le_rpow_div hp1 (by linarith : (0 : ℝ) < t / 2)
  have h2 := rpow_mul_rker_le ht n
  have hk : 0 ≤ rker t n := rker_nonneg ht.le n
  calc Real.log ((n + 1 : ℕ) : ℝ) * rker t n
      ≤ (((n + 1 : ℕ) : ℝ) ^ (t / 2) / (t / 2)) * rker t n := mul_le_mul_of_nonneg_right h1 hk
    _ = (2 / t) * (((n + 1 : ℕ) : ℝ) ^ (t / 2) * rker t n) := by
        field_simp
    _ ≤ (2 / t) * (2 * rker (t / 2) n) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 / t * rker (t / 2) n := by ring

/-- Summability of the real kernel. -/
theorem summable_rker {t : ℝ} (ht : 0 < t) : Summable (rker t) := by
  have := (hasSum_rker_tail ht 0).summable
  simpa using this

theorem tsum_rker_tail {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∑' n : ℕ, rker t (n + N) = ((N + 1 : ℕ) : ℝ) ^ (-t) :=
  (hasSum_rker_tail ht N).tsum_eq

end FableBridge

namespace FableBridge

open Filter Topology

/-- The weight sum `J(t) = ∑ log log (n + N₀ + 1) · κ_{n+N₀}(t)`. -/
noncomputable def jsum (N0 : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0)

theorem jterm_nonneg {N0 : ℕ} (hN0 : 2 ≤ N0) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 ≤ Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0) :=
  mul_nonneg (loglog_pos (by omega)).le (rker_nonneg ht.le _)

theorem jterm_le {N0 : ℕ} (hN0 : 2 ≤ N0) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0) ≤
      Real.log (1 / t) * rker t (n + N0) + 4 * rker (t / 2) (n + N0) := by
  have hk : 0 ≤ rker t (n + N0) := rker_nonneg ht.le _
  have h1 := loglog_le (m := n + N0 + 1) (by omega) ht
  have h2 := log_mul_rker_le ht (n + N0)
  calc Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0)
      ≤ (Real.log (1 / t) + t * Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0) :=
        mul_le_mul_of_nonneg_right h1 hk
    _ = Real.log (1 / t) * rker t (n + N0) +
          t * (Real.log ((n + N0 + 1 : ℕ) : ℝ) * rker t (n + N0)) := by ring
    _ ≤ Real.log (1 / t) * rker t (n + N0) + t * (4 / t * rker (t / 2) (n + N0)) := by
        have := mul_le_mul_of_nonneg_left h2 ht.le
        linarith
    _ = Real.log (1 / t) * rker t (n + N0) + 4 * rker (t / 2) (n + N0) := by
        field_simp

theorem summable_dominant {t : ℝ} (ht : 0 < t) (N0 : ℕ) :
    Summable fun n : ℕ => Real.log (1 / t) * rker t (n + N0) + 4 * rker (t / 2) (n + N0) :=
  ((hasSum_rker_tail ht N0).summable.mul_left _).add
    ((hasSum_rker_tail (by linarith : (0 : ℝ) < t / 2) N0).summable.mul_left _)

theorem summable_jterm {N0 : ℕ} (hN0 : 2 ≤ N0) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0) :=
  Summable.of_nonneg_of_le (jterm_nonneg hN0 ht) (jterm_le hN0 ht) (summable_dominant ht N0)

/-- Upper bound `J(t) ≤ log (1/t) + 4` for `0 < t ≤ 1`. -/
theorem jsum_le {N0 : ℕ} (hN0 : 2 ≤ N0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    jsum N0 t ≤ Real.log (1 / t) + 4 := by
  have hL : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have h1 : jsum N0 t ≤ ∑' n : ℕ,
      (Real.log (1 / t) * rker t (n + N0) + 4 * rker (t / 2) (n + N0)) :=
    (summable_jterm hN0 ht).tsum_le_tsum (jterm_le hN0 ht) (summable_dominant ht N0)
  have ht2 : (0 : ℝ) < t / 2 := by linarith
  have h2 : ∑' n : ℕ, (Real.log (1 / t) * rker t (n + N0) + 4 * rker (t / 2) (n + N0)) =
      Real.log (1 / t) * ((N0 + 1 : ℕ) : ℝ) ^ (-t) + 4 * ((N0 + 1 : ℕ) : ℝ) ^ (-(t / 2)) := by
    rw [Summable.tsum_add ((hasSum_rker_tail ht N0).summable.mul_left _)
      ((hasSum_rker_tail ht2 N0).summable.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_rker_tail ht, tsum_rker_tail ht2]
  have hbase : (1 : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N0)
  have h3 : ((N0 + 1 : ℕ) : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have h4 : ((N0 + 1 : ℕ) : ℝ) ^ (-(t / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have h5 : Real.log (1 / t) * ((N0 + 1 : ℕ) : ℝ) ^ (-t) ≤ Real.log (1 / t) := by
    nlinarith
  linarith

/-- Lower bound for `J(t)`. -/
theorem jsum_ge {N0 : ℕ} (hN0 : 2 ≤ N0) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (htδ : t ≤ δ)
    (k : ℕ) (hk1 : Real.exp (δ / t) ≤ ((k + N0 + 1 : ℕ) : ℝ))
    (hk2 : ((k + N0 + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (δ / t)) :
    Real.log (δ / t) * ((2 : ℝ) ^ (-t) * Real.exp (-δ)) ≤ jsum N0 t := by
  have hsum := summable_jterm hN0 ht
  have hsplit := hsum.sum_add_tsum_nat_add k
  have hhead : 0 ≤ ∑ i ∈ Finset.range k,
      Real.log (Real.log ((i + N0 + 1 : ℕ) : ℝ)) * rker t (i + N0) :=
    Finset.sum_nonneg fun i _ => jterm_nonneg hN0 ht i
  have hM3 : 3 ≤ k + N0 + 1 := by omega
  have hMpos : (0 : ℝ) < ((k + N0 + 1 : ℕ) : ℝ) := by positivity
  have hlogM : δ / t ≤ Real.log ((k + N0 + 1 : ℕ) : ℝ) := by
    rw [← Real.log_exp (δ / t)]
    exact Real.log_le_log (Real.exp_pos _) hk1
  have hdt : 1 ≤ δ / t := by rw [le_div_iff₀ ht]; linarith
  have hll : Real.log (δ / t) ≤ Real.log (Real.log ((k + N0 + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by linarith) hlogM
  have hll0 : 0 ≤ Real.log (δ / t) := Real.log_nonneg hdt
  have htail : Real.log (Real.log ((k + N0 + 1 : ℕ) : ℝ)) * ((k + N0 + 1 : ℕ) : ℝ) ^ (-t) ≤
      ∑' n : ℕ, Real.log (Real.log ((n + k + N0 + 1 : ℕ) : ℝ)) * rker t (n + k + N0) := by
    have hs2 : Summable fun n : ℕ =>
        Real.log (Real.log ((n + k + N0 + 1 : ℕ) : ℝ)) * rker t (n + k + N0) :=
      (summable_nat_add_iff k).mpr hsum
    have hs1 : Summable fun n : ℕ =>
        Real.log (Real.log ((k + N0 + 1 : ℕ) : ℝ)) * rker t (n + (k + N0)) :=
      (hasSum_rker_tail ht (k + N0)).summable.mul_left _
    have hle : ∀ n : ℕ, Real.log (Real.log ((k + N0 + 1 : ℕ) : ℝ)) * rker t (n + (k + N0)) ≤
        Real.log (Real.log ((n + k + N0 + 1 : ℕ) : ℝ)) * rker t (n + k + N0) := by
      intro n
      rw [← add_assoc]
      apply mul_le_mul_of_nonneg_right _ (rker_nonneg ht.le _)
      apply Real.log_le_log (Real.log_pos (by
        have : (3 : ℝ) ≤ ((k + N0 + 1 : ℕ) : ℝ) := by exact_mod_cast hM3
        linarith))
      apply Real.log_le_log hMpos
      exact_mod_cast (by omega : k + N0 + 1 ≤ n + k + N0 + 1)
    have := hs1.tsum_le_tsum hle hs2
    rw [tsum_mul_left, tsum_rker_tail ht] at this
    exact this
  have hpow : (2 : ℝ) ^ (-t) * Real.exp (-δ) ≤ ((k + N0 + 1 : ℕ) : ℝ) ^ (-t) := by
    have h1 : ((k + N0 + 1 : ℕ) : ℝ) ^ (-t) ≥ (2 * Real.exp (δ / t)) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hMpos hk2 (by linarith)
    have h2 : (2 * Real.exp (δ / t)) ^ (-t) = (2 : ℝ) ^ (-t) * Real.exp (-δ) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      field_simp
    linarith
  have hjeq : jsum N0 t = ∑ i ∈ Finset.range k,
      Real.log (Real.log ((i + N0 + 1 : ℕ) : ℝ)) * rker t (i + N0) +
      ∑' n : ℕ, Real.log (Real.log ((n + k + N0 + 1 : ℕ) : ℝ)) * rker t (n + k + N0) := by
    unfold jsum
    rw [← hsplit]
  rw [hjeq]
  have hfinal : Real.log (δ / t) * ((2 : ℝ) ^ (-t) * Real.exp (-δ)) ≤
      Real.log (Real.log ((k + N0 + 1 : ℕ) : ℝ)) * ((k + N0 + 1 : ℕ) : ℝ) ^ (-t) :=
    mul_le_mul hll hpow (by positivity) (le_trans hll0 hll)
  linarith

end FableBridge

namespace FableBridge

open Filter Topology

/-- The real Abel-summed series. -/
noncomputable def rabel (D : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, D (n + 1) * rker t n

theorem summable_rabel {D : ℕ → ℝ} (hD : LogBounded D) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => D (n + 1) * rker t n := by
  have h := summable_abelSum hD (w := (t : ℂ)) (by simpa using ht)
  have e : (fun n : ℕ => (D (n + 1) : ℂ) * ker (t : ℂ) n) =
      fun n => ((D (n + 1) * rker t n : ℝ) : ℂ) := by
    funext n
    rw [ker_ofReal]
    push_cast
    ring
  rw [e] at h
  exact Complex.summable_ofReal.mp h

theorem abelSum_ofReal (D : ℕ → ℝ) (t : ℝ) : abelSum D (t : ℂ) = ((rabel D t : ℝ) : ℂ) := by
  unfold abelSum rabel
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  rw [ker_ofReal]
  push_cast
  ring

theorem tendsto_rker_zero (n : ℕ) : Tendsto (fun t : ℝ => rker t n) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun t : ℝ => rker t n := by
    unfold rker
    have h1 : Continuous fun t : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-t) :=
      (Real.continuous_const_rpow (by positivity)).comp continuous_neg
    have h2 : Continuous fun t : ℝ => ((n + 2 : ℕ) : ℝ) ^ (-t) :=
      (Real.continuous_const_rpow (by positivity)).comp continuous_neg
    exact h1.sub h2
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [rker] using h

/-- Lower bound for the weight sum in the form used below. -/
theorem jsum_ge' {N0 : ℕ} (hN02 : 2 ≤ N0) {δ t : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (ht : 0 < t) (htδ : t ≤ δ) (hexp : ((N0 + 1 : ℕ) : ℝ) ≤ Real.exp (δ / t)) :
    (1 - 2 * δ) * Real.log (1 / t) - |Real.log δ| ≤ jsum N0 t := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (δ / t) := Real.one_le_exp (by positivity)
  have hMle : Real.exp (δ / t) ≤ ((⌈Real.exp (δ / t)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hMlt : ((⌈Real.exp (δ / t)⌉₊ : ℕ) : ℝ) < Real.exp (δ / t) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hMN : N0 + 1 ≤ ⌈Real.exp (δ / t)⌉₊ := by
    have : ((N0 + 1 : ℕ) : ℝ) ≤ ((⌈Real.exp (δ / t)⌉₊ : ℕ) : ℝ) := hexp.trans hMle
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + N0 + 1 = ⌈Real.exp (δ / t)⌉₊ :=
    ⟨⌈Real.exp (δ / t)⌉₊ - (N0 + 1), by omega⟩
  have h1 := jsum_ge hN02 hδ0 ht htδ k (by rw [hk]; exact hMle)
    (by rw [hk]; linarith only [hMlt, hexp1])
  have hlogdt : Real.log (δ / t) = Real.log δ + Real.log (1 / t) := by
    rw [Real.log_div hδ0.ne' ht.ne', one_div, Real.log_inv]
    ring
  have hdt : 1 ≤ δ / t := by rw [le_div_iff₀ ht]; linarith only [htδ]
  have hll0 : 0 ≤ Real.log (δ / t) := Real.log_nonneg hdt
  have h2pow : Real.exp (-δ) ≤ (2 : ℝ) ^ (-t) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith only [this]
    have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : Real.log 2 * t ≤ 1 * t := mul_le_mul_of_nonneg_right hlog2 ht.le
    have h4 : Real.log 2 * -t = -(Real.log 2 * t) := by ring
    rw [h4]
    linarith only [h3, htδ]
  have hfac : 1 - 2 * δ ≤ (2 : ℝ) ^ (-t) * Real.exp (-δ) := by
    have h3 : Real.exp (-δ) * Real.exp (-δ) ≤ (2 : ℝ) ^ (-t) * Real.exp (-δ) :=
      mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
    have h4 : Real.exp (-δ) * Real.exp (-δ) = Real.exp (-(2 * δ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h5 : -(2 * δ) + 1 ≤ Real.exp (-(2 * δ)) := Real.add_one_le_exp _
    linarith only [h3, h4, h5]
  have h12 : 0 ≤ 1 - 2 * δ := by linarith only [hδhalf]
  have h6 : Real.log (δ / t) * (1 - 2 * δ) ≤
      Real.log (δ / t) * ((2 : ℝ) ^ (-t) * Real.exp (-δ)) :=
    mul_le_mul_of_nonneg_left hfac hll0
  have a1 : -|Real.log δ| ≤ Real.log δ := neg_abs_le _
  have a2 : -|Real.log δ| * (1 - 2 * δ) ≤ Real.log δ * (1 - 2 * δ) :=
    mul_le_mul_of_nonneg_right a1 h12
  have a3 : 0 ≤ |Real.log δ| * δ := mul_nonneg (abs_nonneg _) hδ0.le
  have a4 : -|Real.log δ| * (1 - 2 * δ) = -|Real.log δ| + 2 * (|Real.log δ| * δ) := by ring
  have a5 : Real.log (δ / t) * (1 - 2 * δ) =
      Real.log δ * (1 - 2 * δ) + (1 - 2 * δ) * Real.log (1 / t) := by
    rw [hlogdt]
    ring
  linarith only [h1, h6, a2, a3, a4, a5]

/-- Pointwise form of the Abelian estimate. -/
theorem abel_pointwise {D : ℕ → ℝ} (hLB : LogBounded D) {c ε1 δ t : ℝ} {N0 : ℕ}
    (hN02 : 2 ≤ N0) (hε1 : 0 ≤ ε1) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (happrox : ∀ n : ℕ, |D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))| ≤
      ε1 * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)))
    (ht : 0 < t) (htδ : t ≤ δ) (hexp : ((N0 + 1 : ℕ) : ℝ) ≤ Real.exp (δ / t)) :
    |rabel D t - c * Real.log (1 / t)| ≤
      |∑ i ∈ Finset.range N0, D (i + 1) * rker t i| + ε1 * (Real.log (1 / t) + 4) +
        |c| * (2 * δ * Real.log (1 / t) + |Real.log δ| + 4) := by
  have ht1 : t ≤ 1 := by linarith only [htδ, hδhalf]
  have hL0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith only [ht1])
  have hs := summable_rabel hLB ht
  have hJs := summable_jterm hN02 ht
  have hsplit := hs.sum_add_tsum_nat_add N0
  have htailS : Summable fun n : ℕ => D (n + N0 + 1) * rker t (n + N0) :=
    (summable_nat_add_iff N0).mpr hs
  have hrabel : rabel D t = ∑ i ∈ Finset.range N0, D (i + 1) * rker t i +
      ∑' n : ℕ, D (n + N0 + 1) * rker t (n + N0) := by
    unfold rabel
    rw [← hsplit]
  have hdiff : |∑' n : ℕ, D (n + N0 + 1) * rker t (n + N0) - c * jsum N0 t| ≤ ε1 * jsum N0 t := by
    have hcJ : Summable fun n : ℕ =>
        c * (Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0)) := hJs.mul_left c
    have e : ∑' n : ℕ, D (n + N0 + 1) * rker t (n + N0) - c * jsum N0 t =
        ∑' n : ℕ, (D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))) *
          rker t (n + N0) := by
      unfold jsum
      rw [← tsum_mul_left, ← htailS.tsum_sub hcJ]
      congr 1
      funext n
      ring
    rw [e]
    have hbound : ∀ n : ℕ, ‖(D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))) *
        rker t (n + N0)‖ ≤ ε1 * (Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0)) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rker_nonneg ht.le _)]
      calc |D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))| * rker t (n + N0)
          ≤ (ε1 * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))) * rker t (n + N0) :=
            mul_le_mul_of_nonneg_right (happrox n) (rker_nonneg ht.le _)
        _ = ε1 * (Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) * rker t (n + N0)) := by ring
    have hsn : Summable fun n : ℕ =>
        ‖(D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))) * rker t (n + N0)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hJs.mul_left ε1)
    have h1 := norm_tsum_le_tsum_norm hsn
    have h2 := hsn.tsum_le_tsum hbound (hJs.mul_left ε1)
    rw [tsum_mul_left] at h2
    rw [Real.norm_eq_abs] at h1
    unfold jsum
    exact h1.trans h2
  have hJle := jsum_le hN02 ht ht1
  have hJge := jsum_ge' hN02 hδ0 hδhalf ht htδ hexp
  have hJabs : |jsum N0 t - Real.log (1 / t)| ≤
      2 * δ * Real.log (1 / t) + |Real.log δ| + 4 := by
    have hA : 0 ≤ |Real.log δ| := abs_nonneg _
    have hP : 0 ≤ 2 * δ * Real.log (1 / t) := by positivity
    rw [abs_le]
    constructor
    · linarith only [hJge, hA]
    · linarith only [hJle, hA, hP]
  have e : rabel D t - c * Real.log (1 / t) = (∑ i ∈ Finset.range N0, D (i + 1) * rker t i) +
      (∑' n : ℕ, D (n + N0 + 1) * rker t (n + N0) - c * jsum N0 t) +
      c * (jsum N0 t - Real.log (1 / t)) := by
    rw [hrabel]
    ring
  rw [e]
  have ha := abs_add_three (∑ i ∈ Finset.range N0, D (i + 1) * rker t i)
    (∑' n : ℕ, D (n + N0 + 1) * rker t (n + N0) - c * jsum N0 t)
    (c * (jsum N0 t - Real.log (1 / t)))
  have hb : |c * (jsum N0 t - Real.log (1 / t))| ≤
      |c| * (2 * δ * Real.log (1 / t) + |Real.log δ| + 4) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hJabs (abs_nonneg c)
  have h2 : ε1 * jsum N0 t ≤ ε1 * (Real.log (1 / t) + 4) := mul_le_mul_of_nonneg_left hJle hε1
  linarith only [ha, hb, hdiff, h2]

/-- **Abelian theorem.** If the partial sums satisfy `D N / log log N → c`, then the
Abel-summed Dirichlet series satisfies `∑ / log (1/t) → c` as `t → 0+`. -/
theorem abel_asymptotic {D : ℕ → ℝ} {c : ℝ}
    (hD : Tendsto (fun N : ℕ => D N / Real.log (Real.log N)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => rabel D t / Real.log (1 / t)) (𝓝[>] 0) (𝓝 c) := by
  have hLB := logBounded_of_tendsto hD
  rw [Metric.tendsto_nhds]
  intro η hη
  have hc0 : 0 ≤ |c| := abs_nonneg c
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 2) (η / (8 * (|c| + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := by rw [hδdef]; exact min_le_left _ _
  have hcδ : 2 * |c| * δ ≤ η / 4 := by
    have h1 : δ ≤ η / (8 * (|c| + 1)) := by rw [hδdef]; exact min_le_right _ _
    have h2 : 2 * |c| * δ ≤ 2 * |c| * (η / (8 * (|c| + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * |c| * (η / (8 * (|c| + 1))) ≤ η / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hc0, hη]
    exact h2.trans h3
  obtain ⟨N0', hN0'⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hD) (η / 4) (by positivity))
  obtain ⟨N0, hN0def⟩ : ∃ N0 : ℕ, N0 = max N0' 2 := ⟨_, rfl⟩
  have hN02 : 2 ≤ N0 := by rw [hN0def]; exact le_max_right _ _
  have hN0N : N0' ≤ N0 := by rw [hN0def]; exact le_max_left _ _
  have happrox : ∀ n : ℕ, |D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ))| ≤
      η / 4 * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) := by
    intro n
    have hll := loglog_pos (m := n + N0 + 1) (by omega)
    have h1 := hN0' (n + N0 + 1) (by omega)
    rw [Real.dist_eq] at h1
    have e : D (n + N0 + 1) - c * Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) =
        (D (n + N0 + 1) / Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) - c) *
          Real.log (Real.log ((n + N0 + 1 : ℕ) : ℝ)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hll]
    exact mul_le_mul_of_nonneg_right h1.le hll.le
  have hH : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range N0, D (i + 1) * rker t i) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range N0)
      (fun i _ => (tendsto_rker_zero i).const_mul (D (i + 1)))
    simpa using this
  obtain ⟨B0, hB0def⟩ : ∃ B0 : ℝ, B0 = 1 + 4 * (η / 4) + |c| * (|Real.log δ| + 4) := ⟨_, rfl⟩
  have hB0pos : 0 < B0 := by rw [hB0def]; positivity
  have ev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ δ := nhdsWithin_le_nhds (Iic_mem_nhds hδ0)
  have ev3 : ∀ᶠ t : ℝ in 𝓝[>] 0, |∑ i ∈ Finset.range N0, D (i + 1) * rker t i| ≤ 1 := by
    have := (Metric.tendsto_nhds.mp hH) 1 one_pos
    filter_upwards [this] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact ht.le
  have hinv : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have ev4 : ∀ᶠ t : ℝ in 𝓝[>] 0, ((N0 + 1 : ℕ) : ℝ) ≤ Real.exp (δ / t) := by
    have h1 : Tendsto (fun t : ℝ => δ / t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using hinv.const_mul_atTop hδ0
    exact (Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop _
  have ev5 : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * B0 / η ≤ Real.log (1 / t) := by
    have h1 : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
      refine (Real.tendsto_log_atTop.comp hinv).congr fun t => ?_
      show Real.log (t⁻¹) = Real.log (1 / t)
      rw [one_div]
    exact h1.eventually_ge_atTop _
  filter_upwards [ev1, ev2, ev3, ev4, ev5] with t ht htδ hHt hexp hLbig
  have hLpos : 0 < Real.log (1 / t) := by
    have : 0 < 4 * B0 / η := by positivity
    linarith only [this, hLbig]
  have hpt := abel_pointwise hLB hN02 (by positivity : (0 : ℝ) ≤ η / 4) hδ0 hδhalf happrox
    ht htδ hexp (c := c)
  have h3 : B0 ≤ η / 4 * Real.log (1 / t) := by
    have := (div_le_iff₀ hη).mp hLbig
    linarith only [this]
  have h4 : |c| * (2 * δ * Real.log (1 / t)) ≤ η / 4 * Real.log (1 / t) := by
    have : |c| * (2 * δ * Real.log (1 / t)) = 2 * |c| * δ * Real.log (1 / t) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hcδ hLpos.le
  have h5 : |∑ i ∈ Finset.range N0, D (i + 1) * rker t i| + η / 4 * (Real.log (1 / t) + 4) +
      |c| * (2 * δ * Real.log (1 / t) + |Real.log δ| + 4) ≤
      η / 4 * Real.log (1 / t) + |c| * (2 * δ * Real.log (1 / t)) + B0 := by
    rw [hB0def]
    have : |c| * (2 * δ * Real.log (1 / t) + |Real.log δ| + 4) =
        |c| * (2 * δ * Real.log (1 / t)) + |c| * (|Real.log δ| + 4) := by ring
    linarith only [this, hHt]
  have hmain : |rabel D t - c * Real.log (1 / t)| ≤ 3 * η / 4 * Real.log (1 / t) := by
    linarith only [hpt, h3, h4, h5]
  rw [Real.dist_eq]
  have e2 : rabel D t / Real.log (1 / t) - c =
      (rabel D t - c * Real.log (1 / t)) / Real.log (1 / t) := by
    field_simp
  rw [e2, abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos]
  have : 3 * η / 4 * Real.log (1 / t) < η * Real.log (1 / t) := by
    nlinarith only [hη, hLpos]
  linarith only [hmain, this]

end FableBridge

namespace FableBridge

open Filter Topology Complex

theorem dyadic_right : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => ?_⟩
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · show (0 : ℝ) < (1 / 2 : ℝ) ^ n
    positivity

theorem dyadic_punctured :
    Tendsto (fun n : ℕ => (1 : ℂ) + (1 / 2 : ℂ) ^ n) atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => ?_⟩
  · have h : Tendsto (fun n : ℕ => (1 / 2 : ℂ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    simpa using h.const_add (1 : ℂ)
  · show (1 : ℂ) + (1 / 2 : ℂ) ^ n ≠ 1
    intro h
    have : (1 / 2 : ℂ) ^ n = 0 := by linear_combination h
    exact absurd this (pow_ne_zero n (by norm_num))

theorem dyadic_ofReal (n : ℕ) : (1 / 2 : ℂ) ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
  push_cast
  ring

/-- **Analytic transfer, abstract form.** -/
theorem transfer {b : ℕ → ℝ} (hb0 : b 0 = 0) {c : ℝ}
    (hD : Tendsto (fun N : ℕ => partialSum b N / Real.log (Real.log N)) atTop (𝓝 c))
    (hbs : ∀ w : ℂ, 1 / 2 < w.re → LSeriesSummable (fun n => (b n : ℂ)) w)
    {Δ : ℂ → ℂ} (hΔd : DifferentiableOn ℂ Δ {s : ℂ | 1 < s.re})
    (hΔo : Tendsto (fun n : ℕ => (Δ (1 + (1 / 2 : ℂ) ^ n)).re / ((n : ℝ) * Real.log 2))
      atTop (𝓝 0))
    {L : ℂ → ℂ} (hLm : ∀ z : ℂ, MeromorphicAt L z)
    (hL : ∀ s : ℂ, 3 / 2 < s.re →
      L s = Complex.exp (-(LSeries (fun n => (b n : ℂ)) (s - 1)) + Δ s)) :
    (∃ᶠ n : ℕ in atTop, L (1 + (1 / 2 : ℂ) ^ n) ≠ 0) ∧
      Tendsto (fun n : ℕ => Real.log ‖L (1 + (1 / 2 : ℂ) ^ n)‖ / ((n : ℝ) * Real.log 2))
        atTop (𝓝 (-c)) := by
  have hLB := logBounded_of_tendsto hD
  set U : Set ℂ := {s : ℂ | 1 < s.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconv : Convex ℝ U := convex_halfSpace_re_gt 1
  have h2U : (2 : ℂ) ∈ U := by simp [hU]
  have hUconn : IsConnected U := ⟨⟨2, h2U⟩, hUconv.isPreconnected⟩
  set G : ℂ → ℂ := fun s => Complex.exp (-(abelSum (partialSum b) (s - 1)) + Δ s) with hG
  have hGd : DifferentiableOn ℂ G U := by
    intro s hs
    have hs' : (0 : ℝ) < (s - 1).re := by
      have : (1 : ℝ) < s.re := hs
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ => abelSum (partialSum b) (z - 1)) s :=
      (differentiableAt_abelSum hLB hs').comp s (differentiableAt_id.sub_const 1)
    have h2 : DifferentiableAt ℂ Δ s := (hΔd s hs).differentiableAt (hUopen.mem_nhds hs)
    exact ((h1.neg.add h2).cexp).differentiableWithinAt
  have hGL : ∀ s : ℂ, 3 / 2 < s.re → L s = G s := by
    intro s hs
    have hs1 : (1 / 2 : ℝ) < (s - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    rw [hL s hs, hG]
    simp only
    rw [LSeries_eq_abelSum b hb0 hLB (by linarith) (hbs _ hs1)]
  -- identity principle on the half-plane
  have hmero : MeromorphicOn (L - G) U := fun z hz =>
    (hLm z).sub ((hGd.analyticAt (hUopen.mem_nhds hz)).meromorphicAt)
  have htop2 : meromorphicOrderAt (L - G) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hmem : {s : ℂ | (3 / 2 : ℝ) < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact nhdsWithin_le_nhds (Filter.mem_of_superset hmem fun s hs => by
      show (L - G) s = 0
      rw [Pi.sub_apply, hGL s hs, sub_self])
  have htop : ∀ z ∈ U, meromorphicOrderAt (L - G) z = ⊤ := by
    intro z hz
    by_contra hne
    have := (hmero.exists_meromorphicOrderAt_ne_top_iff_forall hUconn).mp ⟨⟨z, hz⟩, hne⟩ ⟨2, h2U⟩
    exact this htop2
  have heq : ∀ z ∈ U, L =ᶠ[𝓝[≠] z] G := by
    intro z hz
    have := meromorphicOrderAt_eq_top_iff.mp (htop z hz)
    filter_upwards [this] with s hs
    exact sub_eq_zero.mp hs
  -- pointwise equality near the centre
  have hval : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ U → L z = G z := by
    filter_upwards [(hLm 1).eventually_analyticAt] with z hz hzU
    have hGc : ContinuousAt G z := (hGd.differentiableAt (hUopen.mem_nhds hzU)).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq
      (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hGc.tendsto.mono_left nhdsWithin_le_nhds) (heq z hzU)
  have hdy : ∀ᶠ n : ℕ in atTop, L (1 + (1 / 2 : ℂ) ^ n) = G (1 + (1 / 2 : ℂ) ^ n) := by
    filter_upwards [dyadic_punctured.eventually hval] with n hn
    apply hn
    show (1 : ℝ) < ((1 : ℂ) + (1 / 2 : ℂ) ^ n).re
    rw [dyadic_ofReal]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith
  constructor
  · apply Filter.Eventually.frequently
    filter_upwards [hdy] with n hn
    rw [hn, hG]
    exact Complex.exp_ne_zero _
  · -- the logarithmic size
    have hlog : ∀ᶠ n : ℕ in atTop, Real.log ‖L (1 + (1 / 2 : ℂ) ^ n)‖ / ((n : ℝ) * Real.log 2) =
        -(rabel (partialSum b) ((1 / 2 : ℝ) ^ n) / Real.log (1 / (1 / 2 : ℝ) ^ n)) +
          (Δ (1 + (1 / 2 : ℂ) ^ n)).re / ((n : ℝ) * Real.log 2) := by
      filter_upwards [hdy, eventually_gt_atTop 0] with n hn hn0
      rw [hn, hG]
      simp only
      rw [Complex.norm_exp, Real.log_exp]
      have e1 : (1 : ℂ) + (1 / 2 : ℂ) ^ n - 1 = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
        rw [dyadic_ofReal]
        ring
      rw [e1, abelSum_ofReal]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      have e2 : Real.log (1 / (1 / 2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by
        rw [one_div, ← inv_pow, Real.log_pow]
        norm_num
      rw [e2]
      ring
    have hA := (abel_asymptotic hD).comp dyadic_right
    have hsum := hA.neg.add hΔo
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hlog] with n hn
    rw [hn]
    rfl

end FableBridge

end
/- ===== end AnalyticTransfer.lean ===== -/

/- ===== begin EulerBound.lean: uniform weighted bounds for finite Euler products (Fable, after @carterleffen) ===== -/
section

/-
# Uniform weighted bounds for finite Euler products

The weight and bounded-sums lemmas in this file are adapted from the merged proof
`proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean` by @carterleffen
(section `BSD/AbsoluteConvergence.lean`), where they are private. They are restated here
so that the bound can be used at an intermediate exponent.
-/

namespace FableBridge

open Finset Filter ArithmeticFunction

/-- The weight `|f n| / n ^ t`. -/
noncomputable def weight (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ :=
  |(f n : ℝ)| / (n : ℝ) ^ t

theorem weight_nonneg (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ weight t f n := by
  unfold weight
  positivity

/-- All finite weighted sums are bounded by `B`. -/
def BoundedSums (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∑ n ∈ S, weight t f n ≤ B

theorem boundedSums_one (t : ℝ) : BoundedSums t 1 1 := by
  intro S
  have he (n : ℕ) : weight t 1 n = if n = 1 then 1 else 0 := by
    by_cases h : n = 1 <;> simp [weight, h]
  simp_rw [he]
  simp
  split <;> norm_num

theorem boundedSums_mul {t B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : BoundedSums t f B) (hg : BoundedSums t g D) : BoundedSums t (f * g) (B * D) := by
  classical
  intro S
  let H (p : ℕ × ℕ) := weight t f p.1 * weight t g p.2
  have h0 (p) : 0 ≤ H p := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hterm (n : ℕ) : weight t (f * g) n ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    unfold weight
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ t :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Int.cast_mul,
          abs_mul]
        unfold H weight
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ h0 p
    _ = (∑ i ∈ pairs.image Prod.fst, weight t f i) * ∑ j ∈ pairs.image Prod.snd, weight t g j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ weight_nonneg ..)
      (by simpa using hf ∅)

theorem boundedSums_local (G : PowerSeries ℤ) (t : ℝ) (q : ℕ) (hq₂ : 1 < q)
    (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ (2 * Real.sqrt q) ^ m)
    (hr : 2 * Real.sqrt q / (q : ℝ) ^ t < 1) :
    BoundedSums t (ofPowerSeries q G) (1 - 2 * Real.sqrt q / (q : ℝ) ^ t)⁻¹ := by
  classical
  let w := weight t (ofPowerSeries q G)
  let r := 2 * Real.sqrt q / (q : ℝ) ^ t
  have hgeom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hr
  have hcoeff (m : ℕ) : w (q ^ m) ≤ r ^ m := by
    simp only [w, weight, ofPowerSeries_apply_pow hq₂, Nat.cast_pow, r, div_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ) t,
      Real.rpow_mul_natCast (by positivity)]
    exact div_le_div_of_nonneg_right (hG m) (by positivity)
  have hoff (n : ℕ) (hn : n ∉ Set.range (q ^ ·)) : w n = 0 := by
    simp [w, weight, ofPowerSeries_apply hq₂, Function.extend_apply' _ _ _ hn]
  have hinj := Nat.pow_right_injective hq₂
  have hsub : Function.support w ⊆ Set.range (q ^ ·) := fun n hn ↦ by
    by_contra he
    exact hn (hoff n he)
  have hcomp : Summable (w ∘ (q ^ ·)) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ weight_nonneg ..) hcoeff
  have hw := (hinj.summable_iff hoff).mp hcomp
  intro S
  calc
    _ ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ weight_nonneg ..)
    _ = ∑' m : ℕ, w (q ^ m) := (hinj.tsum_eq hsub).symm
    _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
    _ = _ := hgeom.tsum_eq

theorem summable_of_boundedSums (f : ArithmeticFunction ℤ) (s : ℂ) (B : ℝ)
    (hf : BoundedSums s.re f B) : LSeriesSummable (fun n => ((f n : ℤ) : ℂ)) s := by
  have hw := summable_of_sum_le (weight_nonneg s.re f) hf
  change Summable (LSeries.term _ s)
  apply summable_norm_iff.mp
  apply hw.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [weight, h]
  · simp [weight, h, Complex.norm_intCast]

/-- Uniform bound for all finite sub-products. -/
theorem boundedSums_finprod {ι : Type*} (F : ι → ArithmeticFunction ℤ) (t : ℝ) (b : ι → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hsu : Summable b) (hbound : ∀ v, BoundedSums t (F v) (1 + b v))
    (T : Finset ι) : BoundedSums t (∏ v ∈ T, F v) (Real.exp (∑' v, b v)) := by
  classical
  have hprod (T : Finset ι) : BoundedSums t (∏ v ∈ T, F v) (∏ v ∈ T, (1 + b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using boundedSums_one t
    | insert v T hv h => simpa [prod_insert hv] using boundedSums_mul (hbound v) h
  intro S
  calc ∑ n ∈ S, weight t (∏ v ∈ T, F v) n ≤ ∏ v ∈ T, (1 + b v) := hprod T S
    _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb
    _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hsu.sum_le_tsum T (fun v _ ↦ hb v))

/-- The same bound for a pointwise-stable limit of the finite sub-products. -/
theorem boundedSums_stable {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (f : ArithmeticFunction ℤ) (t : ℝ) (b : ι → ℝ)
    (hs : ∀ n, ∀ᶠ T : Finset ι in atTop, (∏ v ∈ T, F v) n = f n)
    (hb : ∀ v, 0 ≤ b v) (hsu : Summable b) (hbound : ∀ v, BoundedSums t (F v) (1 + b v)) :
    BoundedSums t f (Real.exp (∑' v, b v)) := by
  classical
  intro S
  obtain ⟨T, hT⟩ := ((S.eventually_all).mpr fun n _ ↦ hs n).exists
  calc
    _ = ∑ n ∈ S, weight t (∏ v ∈ T, F v) n :=
      sum_congr rfl fun n hn ↦ by simp only [weight, hT n hn]
    _ ≤ _ := boundedSums_finprod F t b hb hsu hbound T S

/-- The local bound for a single Euler factor obeying a Hasse-type coefficient estimate. -/
theorem boundedSums_factor {t : ℝ} (ht : 3 / 2 < t) (q : ℕ) (hq₂ : 1 < q) (G : PowerSeries ℤ)
    (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ (2 * Real.sqrt q) ^ m) :
    BoundedSums t (ofPowerSeries q G)
      (1 + 2 / (1 - 2 / (2 : ℝ) ^ (t - 1 / 2)) * ((q : ℝ) ^ (t - 1 / 2))⁻¹) := by
  set η := 2 / (2 : ℝ) ^ (t - 1 / 2) with hη_def
  set u := ((q : ℝ) ^ (t - 1 / 2))⁻¹ with hu_def
  have ht1 : 1 < t - 1 / 2 := by linarith
  have hη : η < 1 := by
    apply (div_lt_one (by positivity)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht1
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (hq₂ : 2 ≤ q)
  have hp : 0 < (q : ℝ) := by linarith
  have hr : 2 * Real.sqrt q / (q : ℝ) ^ t = 2 * u := by
    rw [hu_def, Real.rpow_sub hp, ← Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hle : 2 * u ≤ η := by
    rw [hu_def, hη_def, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact Real.rpow_le_rpow (by norm_num) hq (by linarith)
  have hl := boundedSums_local G t q hq₂ hG (hr ▸ hle.trans_lt hη)
  intro S
  apply (hl S).trans
  rw [hr]
  have hv : 0 < 1 - 2 * u := by linarith
  have he : (1 - 2 * u)⁻¹ = 1 + (2 * u) / (1 - 2 * u) := by field_simp; ring
  rw [he]
  have hu : 0 ≤ u := by rw [hu_def]; positivity
  have hd := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
    (sub_pos.mpr hη) (by linarith : 1 - η ≤ 1 - 2 * u)
  linarith only [hd, show 2 * u / (1 - η) = 2 / (1 - η) * u by ring]

end FableBridge

end
/- ===== end EulerBound.lean ===== -/

/- ===== begin EulerLimit.lean: the L-series is the limit of the finite products (Fable) ===== -/
section

/-
# The L-series of an Euler product is the limit of its finite sub-products
-/

namespace FableBridge

open Finset Filter ArithmeticFunction Topology

theorem weight_tail_le {f : ArithmeticFunction ℤ} {τ σ : ℝ} (h : τ ≤ σ) {M n : ℕ}
    (hM : 0 < M) (hn : M < n) :
    weight σ f n ≤ weight τ f n * (M : ℝ) ^ (τ - σ) := by
  unfold weight
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_trans hM hn)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (n : ℝ) ^ σ = (n : ℝ) ^ τ * (n : ℝ) ^ (σ - τ) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have e2 : |(f n : ℝ)| / (n : ℝ) ^ σ = |(f n : ℝ)| / (n : ℝ) ^ τ * (n : ℝ) ^ (τ - σ) := by
    rw [e, ← div_div, div_eq_mul_inv (|(f n : ℝ)| / (n : ℝ) ^ τ), ← Real.rpow_neg hn0.le]
    congr 2
    ring
  rw [e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hM0 (by exact_mod_cast hn.le) (by linarith)

theorem weight_mono {f : ArithmeticFunction ℤ} {τ σ : ℝ} (h : τ ≤ σ) (n : ℕ) :
    weight σ f n ≤ weight τ f n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight]
  · unfold weight
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn1 h)

theorem boundedSums_mono {f : ArithmeticFunction ℤ} {τ σ B : ℝ} (hB : BoundedSums τ f B)
    (h : τ ≤ σ) : BoundedSums σ f B :=
  fun S => (sum_le_sum fun n _ => weight_mono h n).trans (hB S)

theorem norm_term_eq_weight (f : ArithmeticFunction ℤ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => ((f n : ℤ) : ℂ)) s n‖ = weight s.re f n := by
  rw [LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [weight, h]
  · simp [weight, h, Complex.norm_intCast]

/-- Tail bound from a uniform estimate at a smaller exponent. -/
theorem norm_LSeries_sub_partial_le {f : ArithmeticFunction ℤ} {τ B : ℝ}
    (hB : BoundedSums τ f B) {s : ℂ} (hs : τ ≤ s.re) {M : ℕ} (hM : 0 < M) :
    ‖LSeries (fun n => ((f n : ℤ) : ℂ)) s -
        ∑ n ∈ range (M + 1), LSeries.term (fun n => ((f n : ℤ) : ℂ)) s n‖ ≤
      B * (M : ℝ) ^ (τ - s.re) := by
  have hsum : Summable (LSeries.term (fun n => ((f n : ℤ) : ℂ)) s) :=
    summable_of_boundedSums f s B (boundedSums_mono hB hs)
  have hsplit := hsum.sum_add_tsum_nat_add (M + 1)
  have e : LSeries (fun n => ((f n : ℤ) : ℂ)) s -
      ∑ n ∈ range (M + 1), LSeries.term (fun n => ((f n : ℤ) : ℂ)) s n =
      ∑' n : ℕ, LSeries.term (fun n => ((f n : ℤ) : ℂ)) s (n + (M + 1)) :=
    sub_eq_of_eq_add' hsplit.symm
  rw [e]
  have hnorm : Summable fun n : ℕ =>
      ‖LSeries.term (fun n => ((f n : ℤ) : ℂ)) s (n + (M + 1))‖ :=
    (summable_nat_add_iff
      (f := fun n : ℕ => ‖LSeries.term (fun n => ((f n : ℤ) : ℂ)) s n‖) (M + 1)).mpr hsum.norm
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  apply Real.tsum_le_of_sum_le (fun n => norm_nonneg _)
  intro S
  have hMpow : (0 : ℝ) ≤ (M : ℝ) ^ (τ - s.re) := by positivity
  have h1 : ∑ n ∈ S, ‖LSeries.term (fun n => ((f n : ℤ) : ℂ)) s (n + (M + 1))‖ =
      ∑ n ∈ S, weight s.re f (n + (M + 1)) :=
    sum_congr rfl fun n _ => norm_term_eq_weight f s _
  have h2 : ∑ n ∈ S, weight s.re f (n + (M + 1)) ≤
      ∑ n ∈ S, weight τ f (n + (M + 1)) * (M : ℝ) ^ (τ - s.re) :=
    sum_le_sum fun n _ => weight_tail_le hs hM (by omega)
  have h3 : ∑ n ∈ S, weight τ f (n + (M + 1)) * (M : ℝ) ^ (τ - s.re) =
      (∑ n ∈ S, weight τ f (n + (M + 1))) * (M : ℝ) ^ (τ - s.re) := (sum_mul ..).symm
  have h4 : ∑ n ∈ S, weight τ f (n + (M + 1)) =
      ∑ m ∈ S.image (fun n => n + (M + 1)), weight τ f m :=
    (sum_image (fun a _ b _ h => by simpa using h)).symm
  have h5 : (∑ n ∈ S, weight τ f (n + (M + 1))) * (M : ℝ) ^ (τ - s.re) ≤
      B * (M : ℝ) ^ (τ - s.re) := by
    rw [h4]
    exact mul_le_mul_of_nonneg_right (hB _) hMpow
  linarith only [h1, h2, h3, h5]

theorem coe_fun (f : ArithmeticFunction ℤ) :
    (fun n => ((f n : ℤ) : ℂ)) = ⇑(f : ArithmeticFunction ℂ) := by
  funext n
  rw [intCoe_apply]

theorem coe_fun_mul (f g : ArithmeticFunction ℤ) :
    (fun n => (((f * g) n : ℤ) : ℂ)) =
      ⇑((f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ)) := by
  rw [coe_fun, intCoe_mul]

theorem coe_fun_one : (fun n => (((1 : ArithmeticFunction ℤ) n : ℤ) : ℂ)) = LSeries.delta := by
  funext n
  by_cases h : n = 1 <;> simp [one_apply, LSeries.delta, h]

/-- The L-series of a finite Dirichlet product is the product of the L-series. -/
theorem LSeries_finprod {ι : Type*} (F : ι → ArithmeticFunction ℤ) {s : ℂ}
    (hF : ∀ v, LSeriesSummable (fun n => ((F v n : ℤ) : ℂ)) s) (T : Finset ι) :
    LSeriesSummable (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s ∧
      LSeries (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s =
        ∏ v ∈ T, LSeries (fun n => ((F v n : ℤ) : ℂ)) s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    rw [coe_fun_one]
    refine ⟨?_, ?_⟩
    · have : LSeries.term LSeries.delta s = fun n => if n = 1 then 1 else 0 := by
        funext n
        exact LSeries.term_delta s n
      change Summable (LSeries.term LSeries.delta s)
      rw [this]
      exact summable_of_ne_finset_zero (s := {1}) (fun n hn => by simp at hn; simp [hn])
    · rw [LSeries_delta]
      rfl
  | insert v T hv ih =>
    rw [prod_insert hv, prod_insert hv, coe_fun_mul]
    have h1 : LSeriesSummable ⇑(F v : ArithmeticFunction ℂ) s := by
      rw [← coe_fun]
      exact hF v
    have h2 : LSeriesSummable ⇑((∏ v ∈ T, F v : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) s := by
      rw [← coe_fun]
      exact ih.1
    refine ⟨LSeriesSummable_mul h1 h2, ?_⟩
    rw [LSeries_mul' h1 h2, ← coe_fun, ← coe_fun, ih.2]

/-- **Euler product, analytic form.** The finite products of the local L-series converge to
the L-series of the Euler product on `Re s > 3/2`, under a Hasse-type coefficient bound. -/
theorem tendsto_prod_LSeries {ι : Type*} (q : ι → ℕ) [Northcott q] (hq₂ : ∀ v, 1 < q v)
    (G : ι → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ v m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * Real.sqrt (q v)) ^ m)
    {s : ℂ} (hs : 3 / 2 < s.re)
    (hprimes : ∀ t : ℝ, 1 < t → Summable (fun v => ((q v : ℝ) ^ t)⁻¹)) :
    Tendsto (fun T : Finset ι =>
        ∏ v ∈ T, LSeries (fun n => ((ofPowerSeries (q v) (G v) n : ℤ) : ℂ)) s) atTop
      (𝓝 (LSeries (fun n =>
        ((eulerProduct (fun v => ofPowerSeries (q v) (G v)) n : ℤ) : ℂ)) s)) := by
  classical
  set F : ι → ArithmeticFunction ℤ := fun v => ofPowerSeries (q v) (G v) with hF
  obtain ⟨τ, hτ1, hτ2⟩ := exists_between hs
  set C := 2 / (1 - 2 / (2 : ℝ) ^ (τ - 1 / 2)) with hC
  have hτ' : 1 < τ - 1 / 2 := by linarith
  have hη : 2 / (2 : ℝ) ^ (τ - 1 / 2) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hτ'
  have hC0 : 0 ≤ C := div_nonneg (by norm_num) (sub_pos.mpr hη).le
  set b : ι → ℝ := fun v => C * ((q v : ℝ) ^ (τ - 1 / 2))⁻¹ with hb
  have hb0 : ∀ v, 0 ≤ b v := fun v => mul_nonneg hC0 (by positivity)
  have hbsum : Summable b := (hprimes _ hτ').mul_left C
  have hbound : ∀ v, BoundedSums τ (F v) (1 + b v) :=
    fun v => boundedSums_factor hτ1 (q v) (hq₂ v) (G v) (hG v)
  set B := Real.exp (∑' v, b v) with hB
  have hBpos : 0 < B := Real.exp_pos _
  have hfin : ∀ T : Finset ι, BoundedSums τ (∏ v ∈ T, F v) B :=
    boundedSums_finprod F τ b hb0 hbsum hbound
  have hstable := tendsTo_eulerProduct_ofPowerSeries q G h₀
  have heul : BoundedSums τ (eulerProduct F) B :=
    boundedSums_stable F (eulerProduct F) τ b hstable hb0 hbsum hbound
  have hFsum : ∀ v, LSeriesSummable (fun n => ((F v n : ℤ) : ℂ)) s := fun v =>
    summable_of_boundedSums (F v) s (1 + b v) (boundedSums_mono (hbound v) hτ2.le)
  have hprodeq : ∀ T : Finset ι, ∏ v ∈ T, LSeries (fun n => ((F v n : ℤ) : ℂ)) s =
      LSeries (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s := fun T =>
    ((LSeries_finprod F hFsum T).2).symm
  suffices key : Tendsto (fun T : Finset ι =>
      LSeries (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s) atTop
      (𝓝 (LSeries (fun n => ((eulerProduct F n : ℤ) : ℂ)) s)) from
    key.congr fun T => (hprodeq T).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose M with 2 B M^(τ - σ) < ε
  have hexp : τ - s.re < 0 := by linarith
  have hlim : Tendsto (fun M : ℕ => 2 * B * (M : ℝ) ^ (τ - s.re)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(s.re - τ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (2 * B)
    simp only [mul_zero] at h2
    refine h2.congr fun M => ?_
    congr 2
    ring
  obtain ⟨M, hM0, hMε⟩ : ∃ M : ℕ, 0 < M ∧ 2 * B * (M : ℝ) ^ (τ - s.re) < ε := by
    have h1 := (hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)
    obtain ⟨M, hM, hM0⟩ := h1.exists
    exact ⟨M, hM0, hM⟩
  have hev : ∀ᶠ T : Finset ι in atTop, ∀ n ∈ range (M + 1),
      (∏ v ∈ T, F v) n = eulerProduct F n :=
    (eventually_all_finset _).mpr fun n _ => hstable n
  filter_upwards [hev] with T hT
  have h1 := norm_LSeries_sub_partial_le (hfin T) hτ2.le hM0
  have h2 := norm_LSeries_sub_partial_le heul hτ2.le hM0
  have hpart : ∑ n ∈ range (M + 1), LSeries.term (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s n =
      ∑ n ∈ range (M + 1), LSeries.term (fun n => ((eulerProduct F n : ℤ) : ℂ)) s n := by
    refine sum_congr rfl fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [LSeries.term_zero, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn0.ne', LSeries.term_of_ne_zero hn0.ne', hT n hn]
  rw [dist_eq_norm]
  have htri : ‖LSeries (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s -
      LSeries (fun n => ((eulerProduct F n : ℤ) : ℂ)) s‖ ≤
      ‖LSeries (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s -
        ∑ n ∈ range (M + 1), LSeries.term (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s n‖ +
      ‖LSeries (fun n => ((eulerProduct F n : ℤ) : ℂ)) s -
        ∑ n ∈ range (M + 1), LSeries.term (fun n => ((eulerProduct F n : ℤ) : ℂ)) s n‖ := by
    rw [hpart]
    have := norm_sub_le_norm_sub_add_norm_sub
      (LSeries (fun n => (((∏ v ∈ T, F v) n : ℤ) : ℂ)) s)
      (∑ n ∈ range (M + 1), LSeries.term (fun n => ((eulerProduct F n : ℤ) : ℂ)) s n)
      (LSeries (fun n => ((eulerProduct F n : ℤ) : ℂ)) s)
    rw [norm_sub_rev (∑ n ∈ range (M + 1), LSeries.term (fun n => ((eulerProduct F n : ℤ) : ℂ)) s n)] at this
    exact this
  linarith only [htri, h1, h2, hMε]

end FableBridge

end
/- ===== end EulerLimit.lean ===== -/

/- ===== begin EulerIdentity.lean: the complex Euler product identity on Re s > 3/2 (Fable) ===== -/
section

/-
# G3: the complex Euler product identity on `Re s > 3/2`

For an elliptic curve `E` over a number field, `E.LSeries s` is the exponential of the sum of
the local logarithms `BSDLocal.placeLog E v s` on `Re s > 3/2`.

Each local L-series is the inverse of the local Euler polynomial at `N(v)^(-s)`: this is the
Dirichlet convolution identity `ofPowerSeries q (P⁻¹) * ofPowerSeries q P = 1`. The finite
products converge by `FableBridge.tendsto_prod_LSeries`.
-/

namespace FableBridge

open Finset Filter ArithmeticFunction Topology

/-- The L-series of a product of integer arithmetic functions. -/
theorem LSeries_mul_int (f g : ArithmeticFunction ℤ) {s : ℂ}
    (hf : LSeriesSummable (fun n => ((f n : ℤ) : ℂ)) s)
    (hg : LSeriesSummable (fun n => ((g n : ℤ) : ℂ)) s) :
    LSeries (fun n => (((f * g) n : ℤ) : ℂ)) s =
      LSeries (fun n => ((f n : ℤ) : ℂ)) s * LSeries (fun n => ((g n : ℤ) : ℂ)) s := by
  have h1 : LSeriesSummable ⇑(f : ArithmeticFunction ℂ) s := by
    rw [← coe_fun]
    exact hf
  have h2 : LSeriesSummable ⇑(g : ArithmeticFunction ℂ) s := by
    rw [← coe_fun]
    exact hg
  rw [coe_fun_mul, LSeries_mul' h1 h2, ← coe_fun, ← coe_fun]

/-- The Dirichlet series attached to a polynomial is a finite sum: its value is the polynomial
evaluated at `q ^ (-s)`. -/
theorem LSeries_ofPowerSeries_polynomial {q : ℕ} (hq : 1 < q) (P : Polynomial ℤ) (s : ℂ) :
    LSeriesSummable (fun n => ((ofPowerSeries q (P : PowerSeries ℤ) n : ℤ) : ℂ)) s ∧
      LSeries (fun n => ((ofPowerSeries q (P : PowerSeries ℤ) n : ℤ) : ℂ)) s =
        P.eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ (-s)) := by
  classical
  set f : ℕ → ℂ := fun n => ((ofPowerSeries q (P : PowerSeries ℤ) n : ℤ) : ℂ) with hf
  have hinj := Nat.pow_right_injective hq
  have hzero : ∀ n ∉ (range (P.natDegree + 1)).image (q ^ ·), LSeries.term f s n = 0 := by
    intro n hn
    have hfn : f n = 0 := by
      by_cases h : ∃ m, q ^ m = n
      · obtain ⟨m, rfl⟩ := h
        have hm : P.natDegree < m := by
          by_contra hle
          exact hn (mem_image_of_mem _ (mem_range.mpr (by omega)))
        simp only [hf, ofPowerSeries_apply_pow hq, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt hm, Int.cast_zero]
      · simp only [hf, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h, Pi.zero_apply,
          Int.cast_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact LSeries.term_zero f s
    · rw [LSeries.term_of_ne_zero hn0.ne', hfn, zero_div]
  have hsum : HasSum (LSeries.term f s)
      (∑ n ∈ (range (P.natDegree + 1)).image (q ^ ·), LSeries.term f s n) :=
    hasSum_sum_of_ne_finset_zero hzero
  refine ⟨hsum.summable, ?_⟩
  rw [LSeries, hsum.tsum_eq, sum_image (fun a _ b _ h => hinj h), Polynomial.eval₂_eq_sum_range]
  refine sum_congr rfl fun m _ => ?_
  have hqm : q ^ m ≠ 0 := pow_ne_zero m (by omega)
  rw [LSeries.term_of_ne_zero hqm]
  simp only [hf, ofPowerSeries_apply_pow hq, Polynomial.coeff_coe, eq_intCast]
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg,
    inv_pow, div_eq_mul_inv]

/-- **Local Euler factor.** If `G * P = 1` as power series, the L-series of `ofPowerSeries q G`
is the inverse of `P (q ^ (-s))`. -/
theorem LSeries_ofPowerSeries_mul_eval {q : ℕ} (hq : 1 < q) (P : Polynomial ℤ)
    (G : PowerSeries ℤ) (hGP : G * (P : PowerSeries ℤ) = 1) {s : ℂ}
    (hG : LSeriesSummable (fun n => ((ofPowerSeries q G n : ℤ) : ℂ)) s) :
    LSeries (fun n => ((ofPowerSeries q G n : ℤ) : ℂ)) s *
      P.eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ (-s)) = 1 := by
  obtain ⟨hPs, hPe⟩ := LSeries_ofPowerSeries_polynomial hq P s
  rw [← hPe, ← LSeries_mul_int _ _ hG hPs, ← map_mul (ofPowerSeries q), hGP, map_one, coe_fun_one,
    LSeries_delta]
  rfl

/-- Summability of a single Euler factor obeying the Hasse-type bound. -/
theorem LSeriesSummable_factor (q : ℕ) (hq₂ : 1 < q) (G : PowerSeries ℤ)
    (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ (2 * Real.sqrt q) ^ m) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => ((ofPowerSeries q G n : ℤ) : ℂ)) s :=
  summable_of_boundedSums _ s _ (boundedSums_factor hs q hq₂ G hG)

section Elliptic

open BSDLocal IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The residue cardinality at `v`, as used by Mathlib's local Euler factor. -/
noncomputable abbrev cardQ (v : Place K) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))

/-- The local power series at `v`. -/
noncomputable abbrev locSeries (E : WeierstrassCurve K) (v : Place K) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)

theorem cardQ_eq (v : Place K) : cardQ v = normQ v := BSDResearch.local_card_eq_norm v

theorem cardQ_two (v : Place K) : 1 < cardQ v := by
  rw [cardQ_eq]
  exact normQ_two v

theorem locSeries_hasse (E : WeierstrassCurve K) (v : Place K) (m : ℕ) :
    |(((locSeries E v).coeff m : ℤ) : ℝ)| ≤ (2 * Real.sqrt (cardQ v)) ^ m := by
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [mul_pow]
  exact (BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers K)
    (E.baseChange (v.adicCompletion K)) m).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast m.lt_two_pow_self.succ_le) (by positivity))

theorem locSeries_mul_poly (E : WeierstrassCurve K) (v : Place K) :
    locSeries E v * (poly E v : PowerSeries ℤ) = 1 := by
  have hc : PowerSeries.constantCoeff
      (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) :
        Polynomial ℤ) : PowerSeries ℤ) = 1 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs <;> simp
  exact PowerSeries.invOfUnit_mul _ _ hc

/-- The definition of `E.LSeries`, unfolded to the Euler product of the local factors. -/
theorem LSeries_unfold (E : WeierstrassCurve K) (s : ℂ) :
    E.LSeries s = LSeries (fun n =>
      ((eulerProduct (fun v : Place K => ofPowerSeries (cardQ v) (locSeries E v)) n : ℤ) : ℂ)) s :=
  rfl

/-- **Local identity.** The local L-series at `v` is `exp (placeLog E v s)`. -/
theorem local_LSeries_eq_exp (E : WeierstrassCurve K) (v : Place K) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    LSeries (fun n => ((ofPowerSeries (cardQ v) (locSeries E v) n : ℤ) : ℂ)) s =
      Complex.exp (placeLog E v s) := by
  have h1 := LSeries_ofPowerSeries_mul_eval (cardQ_two v) (poly E v) (locSeries E v)
    (locSeries_mul_poly E v)
    (LSeriesSummable_factor (cardQ v) (cardQ_two v) (locSeries E v) (locSeries_hasse E v) hs)
  have hq : ((cardQ v : ℕ) : ℂ) = ((normQ v : ℕ) : ℂ) := by rw [cardQ_eq]
  rw [hq] at h1
  have h2 := exp_placeLog E v (s := s) (by linarith)
  calc LSeries (fun n => ((ofPowerSeries (cardQ v) (locSeries E v) n : ℤ) : ℂ)) s
      = LSeries (fun n => ((ofPowerSeries (cardQ v) (locSeries E v) n : ℤ) : ℂ)) s *
          (Complex.exp (placeLog E v s) *
            (poly E v).eval₂ (Int.castRingHom ℂ) ((normQ v : ℂ) ^ (-s))) := by
        rw [h2, mul_one]
    _ = LSeries (fun n => ((ofPowerSeries (cardQ v) (locSeries E v) n : ℤ) : ℂ)) s *
          (poly E v).eval₂ (Int.castRingHom ℂ) ((normQ v : ℂ) ^ (-s)) *
            Complex.exp (placeLog E v s) := by ring
    _ = Complex.exp (placeLog E v s) := by rw [h1, one_mul]

/-- The finite products of the local factors converge to `E.LSeries s` on `Re s > 3/2`. -/
theorem tendsto_prod_local_LSeries (E : WeierstrassCurve K) {s : ℂ} (hs : 3 / 2 < s.re) :
    Tendsto (fun T : Finset (Place K) =>
        ∏ v ∈ T, LSeries (fun n => ((ofPowerSeries (cardQ v) (locSeries E v) n : ℤ) : ℂ)) s)
      atTop (𝓝 (E.LSeries s)) := by
  have : Northcott (fun v : Place K => cardQ v) := BSDResearch.local_card_northcott (K := K)
  have hprimes : ∀ t : ℝ, 1 < t → Summable (fun v : Place K => ((cardQ v : ℝ) ^ t)⁻¹) := by
    intro t ht
    simpa only [cardQ, BSDResearch.local_card_eq_norm] using
      BSDResearch.prime_norm_summable (K := K) t ht
  rw [LSeries_unfold]
  exact tendsto_prod_LSeries (fun v : Place K => cardQ v) cardQ_two (fun v => locSeries E v)
    (fun v => by simp [locSeries, WeierstrassCurve.localPowerSeries]) (locSeries_hasse E) hs
    hprimes

/-- **G3: the complex Euler product identity.** On `Re s > 3/2` the L-series of `E` is the
exponential of the sum of the local logarithms. -/
theorem LSeries_eq_exp_tsum_placeLog (E : WeierstrassCurve K) {s : ℂ} (hs : 3 / 2 < s.re) :
    E.LSeries s = Complex.exp (∑' v : Place K, placeLog E v s) := by
  have hprod : ∀ T : Finset (Place K),
      ∏ v ∈ T, LSeries (fun n => ((ofPowerSeries (cardQ v) (locSeries E v) n : ℤ) : ℂ)) s =
        Complex.exp (∑ v ∈ T, placeLog E v s) := fun T => by
    rw [Complex.exp_sum]
    exact prod_congr rfl fun v _ => local_LSeries_eq_exp E v hs
  have hexp : Tendsto (fun T : Finset (Place K) => Complex.exp (∑ v ∈ T, placeLog E v s)) atTop
      (𝓝 (Complex.exp (∑' v : Place K, placeLog E v s))) :=
    (Complex.continuous_exp.tendsto _).comp (summable_placeLog E hs).hasSum
  exact tendsto_nhds_unique ((tendsto_prod_local_LSeries E hs).congr hprod) hexp

end Elliptic

end FableBridge

end
/- ===== end EulerIdentity.lean ===== -/

/- ===== begin CentralCoeff.lean: coefficients of the central Euler logarithm (Opus) ===== -/
section

/-
# Coefficients of the central Euler logarithm

Goals G1 and G2 for `H2` of the proposed reduction
`WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1` (PR 121680, @perturbedmuffin).

Let `E` be a Weierstrass curve over a number field `K`, `P_v` Mathlib's local Euler polynomial at
the finite place `v`, and `q_v = N(v)`. The coefficients

  `coeff E n = ∑_{N(v) = n} log P_v(1/n)`

satisfy `coeff E 0 = 0`. Their partial sums are the numerator of `H2`, and their Dirichlet series
converges absolutely on `Re w > 1/2`, where it equals `∑_v log P_v(1/q_v) q_v^(-w)`.

Every reduction type is handled by one argument. `BSDLocal.roots E v` (Astra, built on
`BSDResearch.local_reciprocal_roots` by @carterleffen) gives `P_v(z) = (1 - a z)(1 - b z)` with
`‖a‖, ‖b‖ ≤ √q_v`, and `q_v ≥ 2` (`BSDLocal.normQ_two`). For `0 ≤ x ≤ 1/q_v` both factors lie
within `1/√q_v ≤ 1/√2` of `1`, so `P_v` has no real zero on `[0, 1/q_v]` and `P_v(0) = 1`, which
gives `P_v(1/q_v) > 0`, and `|log P_v(1/q_v)| ≤ 2/(√q_v - 1) ≤ 7/√q_v`. The Hasse bound behind
the roots is the ATLAS one (Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex), valid for all
residue fields, the small ones of characteristic two and three included.

Also used from the merged proof `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean`:
`BSDResearch.local_coefficient_hasse`, `local_card_eq_norm` and `prime_norm_summable`
(@carterleffen), and `residueFieldEquivAdicCompletionIntegers` (Michael Stoll's EllipticCurves).
-/

namespace BSDCoeff

open BSDLocal NumberField IsDedekindDomain Filter Topology

/- ### Local estimates for a polynomial with two small reciprocal roots -/

section Local

/-- Real values of an integer polynomial, cast to `ℂ`. -/
theorem ofReal_eval₂ (P : Polynomial ℤ) (x : ℝ) :
    ((P.eval₂ (Int.castRingHom ℝ) x : ℝ) : ℂ) = P.eval₂ (Int.castRingHom ℂ) (x : ℂ) := by
  have h := Polynomial.hom_eval₂ P (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
    Subsingleton.elim _ _] at h
  simpa only [Complex.ofRealHom_eq_coe] using h

/-- A reciprocal root of size at most `√q`, scaled by `x ∈ [0, 1/q]`, has size at most `1/√q`. -/
theorem norm_mul_le {q : ℕ} (hq : 2 ≤ q) {a : ℂ} (ha : ‖a‖ ≤ Real.sqrt q) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ (q : ℝ)⁻¹) : ‖a * (x : ℂ)‖ ≤ (Real.sqrt q)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
  calc ‖a‖ * x ≤ Real.sqrt q * (q : ℝ)⁻¹ := mul_le_mul ha hx hx0 hs.le
    _ = (Real.sqrt q)⁻¹ := by
      rw [show (q : ℝ)⁻¹ = (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ by
        rw [← mul_inv, Real.mul_self_sqrt hq0.le], ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- `1/√q < 1`, with room to spare: `(1/√q)² ≤ 1/2`. -/
theorem sqrt_inv_sq_le {q : ℕ} (hq : 2 ≤ q) : (Real.sqrt q)⁻¹ ^ 2 ≤ 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [inv_pow, Real.sq_sqrt (by linarith)]
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hq2

theorem sqrt_inv_lt_one {q : ℕ} (hq : 2 ≤ q) : (Real.sqrt q)⁻¹ < 1 := by
  have h := sqrt_inv_sq_le hq
  have h0 : 0 ≤ (Real.sqrt q)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  nlinarith

/-- `|log ‖1 - z‖| ≤ r / (1 - r)` when `‖z‖ ≤ r < 1`. -/
theorem abs_log_norm_one_sub_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    |Real.log ‖1 - z‖| ≤ r / (1 - r) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have h1r : 0 < 1 - r := by linarith
  have hlow : 1 - r ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  have hup : ‖1 - z‖ ≤ 1 + r := by
    have h := norm_sub_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  have hpos : 0 < ‖1 - z‖ := by linarith
  rw [abs_le]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have hi : ‖1 - z‖⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ h1r hlow
    have e : 1 - (1 - r)⁻¹ = -(r / (1 - r)) := by
      field_simp
      ring
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    have hr' : r ≤ r / (1 - r) := by
      rw [le_div_iff₀ h1r]
      nlinarith
    linarith

variable {P : Polynomial ℤ} {a b : ℂ} {q : ℕ}

/-- No real zero on `[0, 1/q]`. -/
theorem eval₂_ne_zero (hq : 2 ≤ q) (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q)
    (hP : ∀ z : ℂ, P.eval₂ (Int.castRingHom ℂ) z = (1 - a * z) * (1 - b * z))
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (q : ℝ)⁻¹) : P.eval₂ (Int.castRingHom ℝ) x ≠ 0 := by
  have hr := sqrt_inv_lt_one hq
  have hne {c : ℂ} (hc : ‖c‖ ≤ Real.sqrt q) : 1 - c * (x : ℂ) ≠ 0 := by
    intro h
    have h1 : ‖c * (x : ℂ)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [norm_mul_le hq hc hx0 hx]
  intro h0
  have h := ofReal_eval₂ P x
  rw [h0, Complex.ofReal_zero, hP] at h
  exact mul_ne_zero (hne ha) (hne hb) h.symm

/-- **Positivity of the central value** `P(1/q) > 0`. -/
theorem eval₂_inv_pos (hq : 2 ≤ q) (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q)
    (hP : ∀ z : ℂ, P.eval₂ (Int.castRingHom ℂ) z = (1 - a * z) * (1 - b * z)) :
    0 < P.eval₂ (Int.castRingHom ℝ) ((q : ℝ)⁻¹) := by
  set f : ℝ → ℝ := fun x => P.eval₂ (Int.castRingHom ℝ) x with hf_def
  have hf : Continuous f := P.continuous_eval₂ _
  have h0 : f 0 = 1 := by
    have h := ofReal_eval₂ P 0
    rw [Complex.ofReal_zero, hP] at h
    simp only [mul_zero, sub_zero, mul_one] at h
    exact_mod_cast h
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  by_contra hneg'
  have hneg : f (q : ℝ)⁻¹ ≤ 0 := not_lt.mp hneg'
  have hmem : (0 : ℝ) ∈ Set.Icc (f (q : ℝ)⁻¹) (f 0) := ⟨hneg, by rw [h0]; norm_num⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hq0 hf.continuousOn hmem
  exact eval₂_ne_zero hq ha hb hP hx.1 hx.2 hfx

/-- **Central log bound**, sharp form: `|log P(1/q)| ≤ 2 / (√q - 1)`. -/
theorem abs_log_eval₂_inv_le (hq : 2 ≤ q) (ha : ‖a‖ ≤ Real.sqrt q) (hb : ‖b‖ ≤ Real.sqrt q)
    (hP : ∀ z : ℂ, P.eval₂ (Int.castRingHom ℂ) z = (1 - a * z) * (1 - b * z)) :
    |Real.log (P.eval₂ (Int.castRingHom ℝ) ((q : ℝ)⁻¹))| ≤ 2 / (Real.sqrt q - 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hx0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  set r := (Real.sqrt q)⁻¹ with hr_def
  have hr := sqrt_inv_lt_one hq
  have hra := norm_mul_le hq ha hx0 le_rfl
  have hrb := norm_mul_le hq hb hx0 le_rfl
  have hne {c : ℂ} (hc : ‖c * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ r) : ‖1 - c * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero, sub_eq_zero] at h
    rw [← h, norm_one] at hc
    linarith
  have hv : |P.eval₂ (Int.castRingHom ℝ) ((q : ℝ)⁻¹)| =
      ‖1 - a * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖ * ‖1 - b * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_eval₂, hP, norm_mul]
  rw [← Real.log_abs, hv, Real.log_mul (hne hra) (hne hrb)]
  have hs : 1 < Real.sqrt q := by
    exact (inv_lt_one₀ (Real.sqrt_pos.mpr hq0)).mp hr
  calc |Real.log ‖1 - a * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖ + Real.log ‖1 - b * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖|
      ≤ |Real.log ‖1 - a * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖| + |Real.log ‖1 - b * (((q : ℝ)⁻¹ : ℝ) : ℂ)‖| :=
        abs_add_le _ _
    _ ≤ r / (1 - r) + r / (1 - r) :=
        add_le_add (abs_log_norm_one_sub_le hra hr) (abs_log_norm_one_sub_le hrb hr)
    _ = 2 / (Real.sqrt q - 1) := by
      rw [hr_def]
      have h1 : Real.sqrt q - 1 ≠ 0 := by linarith
      have h2 : Real.sqrt q ≠ 0 := by linarith
      field_simp
      ring

/-- `2 / (√q - 1) ≤ 7 / √q` for `q ≥ 2`. -/
theorem two_div_sqrt_sub_one_le (hq : 2 ≤ q) : 2 / (Real.sqrt q - 1) ≤ 7 / Real.sqrt q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ q by linarith)
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hs : (1.4 : ℝ) ≤ Real.sqrt q := by nlinarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Central log bound**, uniform form: `|log P(1/q)| ≤ 7 / √q`. -/
theorem abs_log_eval₂_inv_le_uniform (hq : 2 ≤ q) (ha : ‖a‖ ≤ Real.sqrt q)
    (hb : ‖b‖ ≤ Real.sqrt q)
    (hP : ∀ z : ℂ, P.eval₂ (Int.castRingHom ℂ) z = (1 - a * z) * (1 - b * z)) :
    |Real.log (P.eval₂ (Int.castRingHom ℝ) ((q : ℝ)⁻¹))| ≤ 7 / Real.sqrt q :=
  (abs_log_eval₂_inv_le hq ha hb hP).trans (two_div_sqrt_sub_one_le hq)

end Local

/- ### The actual local Euler polynomials -/

variable {K : Type*} [Field K] [NumberField K]

theorem one_lt_normQ (v : Place K) : 1 < normQ v := normQ_two v

/-- The norm map on places is Northcott. -/
instance northcott_normQ : Northcott (fun v : Place K => normQ v) :=
  ⟨fun n => (Ideal.finite_setOfPred_absNorm_le n).preimage fun _ _ _ _ h => HeightOneSpectrum.ext h⟩

/-- The chosen roots factor the local polynomial as a power series. -/
theorem roots_powerSeries (E : WeierstrassCurve K) (v : Place K) :
    PowerSeries.map (Int.castRingHom ℂ) ((poly E v : Polynomial ℤ) : PowerSeries ℤ) =
      (1 - PowerSeries.C (roots E v).a * PowerSeries.X) *
        (1 - PowerSeries.C (roots E v).b * PowerSeries.X) := by
  have hp : (poly E v).map (Int.castRingHom ℂ) =
      (1 - Polynomial.C (roots E v).a * Polynomial.X) *
        (1 - Polynomial.C (roots E v).b * Polynomial.X) := by
    refine Polynomial.funext fun z => ?_
    rw [Polynomial.eval_map, (roots E v).factor z]
    simp
  rw [← Polynomial.polynomial_map_coe, hp]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_X]

/-- Hasse coefficient bound for the actual local power series, with `q = N(v)`. -/
theorem abs_coeff_localPowerSeries_le (E : WeierstrassCurve K) (v : Place K) (m : ℕ) :
    |((((E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)).coeff m : ℤ) : ℝ)|
      ≤ (2 * Real.sqrt (normQ v)) ^ m := by
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [normQ, ← BSDResearch.local_card_eq_norm v, mul_pow]
  exact (BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers K)
    (E.baseChange (v.adicCompletion K)) m).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast m.lt_two_pow_self.succ_le) (by positivity))

/-- **Positivity** of `P_v(1/q_v)`, every reduction type. -/
theorem centralValue_pos (E : WeierstrassCurve K) (v : Place K) :
    0 < (poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹) :=
  eval₂_inv_pos (normQ_two v) (roots E v).ha (roots E v).hb (roots E v).factor

/-- **Central log bound**, sharp form. -/
theorem abs_centralLog_le (E : WeierstrassCurve K) (v : Place K) :
    |Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹))| ≤
      2 / (Real.sqrt (normQ v) - 1) :=
  abs_log_eval₂_inv_le (normQ_two v) (roots E v).ha (roots E v).hb (roots E v).factor

/-- **Central log bound**, uniform form `|log P_v(1/q_v)| ≤ 7 / √q_v`. -/
theorem abs_centralLog_le_uniform (E : WeierstrassCurve K) (v : Place K) :
    |Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹))| ≤
      7 / Real.sqrt (normQ v) :=
  abs_log_eval₂_inv_le_uniform (normQ_two v) (roots E v).ha (roots E v).hb (roots E v).factor

/- ### The coefficient sequence -/

variable (K) in
/-- Finitely many places have a given norm. -/
theorem finite_norm_eq (n : ℕ) : {v : Place K | normQ v = n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_eq n).preimage fun _ _ _ _ h => HeightOneSpectrum.ext h

/-- `coeff E n = ∑_{N(v) = n} log P_v(1/n)`. -/
noncomputable def coeff (E : WeierstrassCurve K) (n : ℕ) : ℝ :=
  ∑ v ∈ (finite_norm_eq K n).toFinset,
    Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((n : ℝ)⁻¹))

theorem mem_finite_norm_eq {n : ℕ} {v : Place K} :
    v ∈ (finite_norm_eq K n).toFinset ↔ normQ v = n := by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem finite_norm_eq_zero : (finite_norm_eq K 0).toFinset = ∅ := by
  ext v
  rw [mem_finite_norm_eq]
  simp only [Finset.notMem_empty, iff_false]
  have := normQ_two v
  omega

/-- The same coefficients with `1/q_v` in place of `1/n`. -/
theorem coeff_eq (E : WeierstrassCurve K) (n : ℕ) :
    coeff E n = ∑ v ∈ (finite_norm_eq K n).toFinset,
      Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) := by
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [mem_finite_norm_eq.mp hv]

/-- **G1.** `b 0 = 0`. -/
theorem coeff_zero (E : WeierstrassCurve K) : coeff E 0 = 0 := by
  rw [coeff, finite_norm_eq_zero, Finset.sum_empty]

/-- **G1.** The partial sums are the numerator of `H2`. The left side is
`FableBridge.partialSum (coeff E) X` by `rfl`; `hX` is any proof of finiteness, for instance
`finite_primes_to K X` of the reduction. -/
theorem sum_range_coeff (E : WeierstrassCurve.Affine K) (X : ℕ)
    (hX : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal.absNorm ≤ X}.Finite) :
    ∑ k ∈ Finset.range (X + 1), coeff E k =
      ∑ v ∈ hX.toFinset,
        Real.log (((E.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)).eval₂ (Int.castRingHom ℝ) ((v.asIdeal.absNorm : ℝ)⁻¹)) := by
  have hmaps : ∀ v ∈ hX.toFinset, normQ v ∈ Finset.range (X + 1) := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le hv
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_eq]
  refine Finset.sum_congr ?_ fun v _ => rfl
  ext v
  rw [mem_finite_norm_eq, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [Finset.mem_range] at hk
  constructor
  · intro h
    exact ⟨h.trans_le (Nat.le_of_lt_succ hk), h⟩
  · exact fun h => h.2

/-- **G1**, in the form used by `FableBridge.transfer`: the hypothesis of `H2` on the normalized
numerator is the same statement for the partial sums of `coeff E`. -/
theorem tendsto_sum_range_coeff (E : WeierstrassCurve.Affine K)
    (hX : ∀ X : ℕ, {v : HeightOneSpectrum (𝓞 K) | v.asIdeal.absNorm ≤ X}.Finite) {c : ℝ}
    (hA : Tendsto (fun X : ℕ => (∑ v ∈ (hX X).toFinset,
        Real.log (((E.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)).eval₂ (Int.castRingHom ℝ) ((v.asIdeal.absNorm : ℝ)⁻¹)))
          / Real.log (Real.log X)) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ k ∈ Finset.range (X + 1), coeff E k) / Real.log (Real.log X))
      atTop (𝓝 c) := by
  refine hA.congr fun X => ?_
  rw [sum_range_coeff E X (hX X)]

/- ### The Dirichlet series on `Re w > 1/2` -/

/-- **G2.** The place series `∑_v log P_v(1/q_v) q_v^(-w)` converges absolutely on `Re w > 1/2`. -/
theorem summable_centralLog_cpow (E : WeierstrassCurve K) {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable (fun v : Place K =>
      (Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) : ℂ) *
        (normQ v : ℂ) ^ (-w)) := by
  refine Summable.of_norm_bounded ((BSDResearch.prime_norm_summable (K := K) (1 / 2 + w.re)
    (by linarith)).mul_left 7) (fun v => ?_)
  have hq0 : 0 < normQ v := by have := normQ_two v; omega
  have hqpos : (0 : ℝ) < normQ v := by exact_mod_cast hq0
  have hs : 0 < Real.sqrt (normQ v) := Real.sqrt_pos.mpr hqpos
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hq0,
    Complex.neg_re]
  calc |Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹))| *
        (normQ v : ℝ) ^ (-w.re)
      ≤ 7 / Real.sqrt (normQ v) * (normQ v : ℝ) ^ (-w.re) :=
        mul_le_mul_of_nonneg_right (abs_centralLog_le_uniform E v) (by positivity)
    _ = 7 * (((v.asIdeal.absNorm : ℕ) : ℝ) ^ (1 / 2 + w.re))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hqpos, Real.rpow_neg hqpos.le]
      field_simp

/-- The place series grouped by norm is the term sequence of the L-series of `coeff E`. -/
theorem hasSum_term_coeff (E : WeierstrassCurve K) {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (LSeries.term (fun n => (coeff E n : ℂ)) w)
      (∑' v : Place K, (Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) : ℂ) *
        (normQ v : ℂ) ^ (-w)) := by
  set g : Place K → ℂ := fun v =>
    (Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) : ℂ) *
      (normQ v : ℂ) ^ (-w) with hg
  have h1 := (summable_centralLog_cpow E hw).hasSum.tsum_fiberwise (fun v : Place K => normQ v)
  have h2 : (fun n : ℕ => ∑' v : ↥((fun v : Place K => normQ v) ⁻¹' {n}), g v) =
      LSeries.term (fun n => (coeff E n : ℂ)) w := by
    funext n
    have hset : (fun v : Place K => normQ v) ⁻¹' {n} =
        (((finite_norm_eq K n).toFinset : Finset (Place K)) : Set (Place K)) :=
      (Set.Finite.coe_toFinset _).symm
    rw [hset, Finset.tsum_subtype']
    rcases eq_or_ne n 0 with rfl | hn
    · rw [finite_norm_eq_zero, Finset.sum_empty, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, coeff_eq, Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hg]
      simp only
      rw [mem_finite_norm_eq.mp hv, Complex.cpow_neg, div_eq_mul_inv]
  rwa [h2] at h1

/-- **G2.** `LSeriesSummable b w` on `Re w > 1/2`. -/
theorem LSeriesSummable_coeff (E : WeierstrassCurve K) {w : ℂ} (hw : 1 / 2 < w.re) :
    LSeriesSummable (fun n => (coeff E n : ℂ)) w :=
  (hasSum_term_coeff E hw).summable

/-- **G2.** The regrouped equality; the right side is summable by `summable_centralLog_cpow`. -/
theorem LSeries_coeff_eq_tsum (E : WeierstrassCurve K) {w : ℂ} (hw : 1 / 2 < w.re) :
    LSeries (fun n => (coeff E n : ℂ)) w =
      ∑' v : Place K, (Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) : ℂ) *
        (normQ v : ℂ) ^ (-w) :=
  (hasSum_term_coeff E hw).tsum_eq

/-- **G2.** The same as a `HasSum` of the place series. -/
theorem hasSum_LSeries_coeff (E : WeierstrassCurve K) {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun v : Place K =>
      (Real.log ((poly E v).eval₂ (Int.castRingHom ℝ) ((normQ v : ℝ)⁻¹)) : ℂ) *
        (normQ v : ℂ) ^ (-w)) (LSeries (fun n => (coeff E n : ℂ)) w) := by
  rw [LSeries_coeff_eq_tsum E hw]
  exact (summable_centralLog_cpow E hw).hasSum

end BSDCoeff

end
/- ===== end CentralCoeff.lean ===== -/

/- ===== begin assembly of H2 ===== -/
section

namespace FableBridge

open Filter Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The sum of the local logarithms is the central Dirichlet series plus the error term. -/
theorem tsum_placeLog_eq (E : WeierstrassCurve K) {s : ℂ} (hs : 3 / 2 < s.re) :
    ∑' v : BSDLocal.Place K, BSDLocal.placeLog E v s =
      -(LSeries (fun n => (BSDCoeff.coeff E n : ℂ)) (s - 1)) + BSDLocal.Delta E s := by
  have hw : 1 / 2 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h1 := BSDCoeff.hasSum_LSeries_coeff E hw
  have h2 : HasSum (fun v : BSDLocal.Place K => BSDLocal.placeDelta E v s) (BSDLocal.Delta E s) :=
    (BSDLocal.summable_placeDelta E (s := s) (by linarith)).hasSum
  have h3 := h2.sub h1
  have hterm : ∀ v : BSDLocal.Place K,
      BSDLocal.placeDelta E v s -
        (Real.log ((BSDLocal.poly E v).eval₂ (Int.castRingHom ℝ)
          ((BSDLocal.normQ v : ℝ)⁻¹)) : ℂ) * (BSDLocal.normQ v : ℂ) ^ (-(s - 1)) =
      BSDLocal.placeLog E v s := by
    intro v
    rw [BSDLocal.placeDelta_eq, BSDLocal.placeLog_one, BSDLocal.weight,
      show -(s - 1) = 1 - s by ring]
    ring
  have h4 : HasSum (fun v : BSDLocal.Place K => BSDLocal.placeLog E v s)
      (BSDLocal.Delta E s - LSeries (fun n => (BSDCoeff.coeff E n : ℂ)) (s - 1)) :=
    h3.congr_fun fun v => (hterm v).symm
  rw [h4.tsum_eq]
  ring

/-- The factorization of a continuation used by `transfer`. -/
theorem continuation_eq_exp (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) (s : ℂ) (hs : 3 / 2 < s.re) :
    L s = Complex.exp (-(LSeries (fun n => (BSDCoeff.coeff E n : ℂ)) (s - 1)) +
      BSDLocal.Delta E s) := by
  rw [hL s hs, LSeries_eq_exp_tsum_placeLog E hs, tsum_placeLog_eq E hs]

end FableBridge

end
/- ===== end assembly of H2 ===== -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.H2 := by
  intro K _ _ _ E _ L hL A c hA
  exact FableBridge.transfer (BSDCoeff.coeff_zero E)
    (BSDCoeff.tendsto_sum_range_coeff E
      (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.finite_primes_to K) hA)
    (fun w hw => BSDCoeff.LSeriesSummable_coeff E hw)
    (BSDLocal.differentiableOn_Delta E) (BSDLocal.delta_dyadic_limit_of_prime_bound E) hL.1
    (FableBridge.continuation_eq_exp E hL.2)

/-
The following text reproduces the ATLAS license notice and the Apache License, Version 2.0. The Apache license also applies to the incorporated EllipticCurves source.

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
