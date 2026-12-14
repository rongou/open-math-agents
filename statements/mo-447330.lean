import Mathlib

/-!
# Periodic sampling of partition polynomials

Source: https://mathoverflow.net/questions/447330

The live post asks: “What other families of partition polynomials display similar
sampling properties?” It illustrates the question with periodic specialization
and degree extraction in the associahedra series, its raising and lowering
operations, and the dual noncrossing partition / parking function series.
The post also mentions diagonal sequences and other inversion examples.

The associahedra input is `H = 1 + ∑_{j≥1} u_j x^j`. The normalized
noncrossing / parking function input is `H⁻¹`, with the same indeterminates
now interpreted as the coefficients of the reciprocal in OEIS A134264.
For either choice of input `J`, write `A_m` for the unique normalized series
satisfying `A_m · J(x A_m^m) = 1`. At period one, `x A_1` is the compositional
inverse of `x J`. Thus the two degree-`n` benchmark polynomials are the
coefficients of the normalized inverses of `x H` and `x/H`.
By the classical Lagrange coefficient formula they are respectively
`[t^n] H(t)^(-(n+1))/(n+1)` and `[t^n] H(t)^(n+1)/(n+1)`,
the factorial formula in the post and the dual A134264 formula.
The proof uses the equivalent reversion definitions directly. The coefficient
at degree `mn` after periodic specialization is the coefficient of `A_m` at
degree `n`. The two composition equations give the raising and lowering
operations between consecutive periods.

For A134685, with the leading coefficient set to one, the input coefficient of degree
`j` is `u_j/(j+1)!`; the resulting output is in ordinary series
normalization. For A145271 the inverse input is the integral of `1/g` with
zero constant term and `g(0)=1`. Its normalized degree-`n` output is
`((g d/dx)^n g)(0)/(n+1)!`. The factorial and integration factors keep
their original indices during periodic sampling.

An additional family is obtained by taking the coefficients of
`F(∑_{j≥1} q u_j x^j / j)`. The case `F = exp` and `q = 1` gives the complete
homogeneous symmetric functions in their power-sum coordinates. Taking the variables
`u_j` to be indeterminates gives actual multivariate polynomials, with each monomial
in the coefficient of `x^n` having a partition of `n` as its list of weighted parts.

The sample specializes the original polynomial at degree `mn`: it sets all
variables other than `u_m, u_{2m}, …` to zero and renames `u_{mj}` to `u_j`.
For the general family this changes `q` to `q/m`, and scaling the retained
variables by `m` recovers the original series. For the exponential family
there is a reconstruction using only the sampled series and multiplication:
its `m`-th power recovers the original series. The sample at any other period
`k` is the unique `k`-th root of that power with constant coefficient one.
-/

namespace OMA.S_mo_447330

open PowerSeries

/-- The series in the power-sum indeterminates, with zero constant coefficient. -/
noncomputable def powerSumSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : ℚ) (u : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun j => if j = 0 then 0 else algebraMap ℚ R (q / j) * u j

/-- The generating series of the partition polynomials, evaluated at `u`. -/
noncomputable def partitionSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries ℚ) (q : ℚ) (u : ℕ → R) : PowerSeries R :=
  (F.map (algebraMap ℚ R)).subst (powerSumSeries q u)

/-- Keep only the variables indexed by multiples of `m`, then rename them. -/
def periodicVariables {R : Type*} [Zero R] (m : ℕ) (u : ℕ → R) (j : ℕ) : R :=
  if m ∣ j then u (j / m) else 0

/-- Sample the universal partition polynomials after periodic specialization. -/
noncomputable def sample {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries ℚ) (m : ℕ) (q : ℚ) (u : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    MvPolynomial.aeval (periodicVariables m u)
      (coeff (m * n) (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)))

/-- Regard a series with constant coefficient one as a multiplicative unit. -/
noncomputable def normalizedUnit {R : Type*} [CommRing R]
    (F : PowerSeries R) (hF : F.constantCoeff = 1) : (PowerSeries R)ˣ where
  val := F
  inv := F.invOfUnit 1
  val_inv := F.mul_invOfUnit 1 (by simpa using hF)
  inv_val := F.invOfUnit_mul 1 (by simpa using hF)

/-- A normalized input whose positive-degree coefficients are the variables. -/
noncomputable def inversionInput {R : Type*} [CommRing R] (u : ℕ → R) :
    (PowerSeries R)ˣ :=
  normalizedUnit (PowerSeries.mk fun j => if j = 0 then 1 else u j) (by simp)

/-- Substitution into a multiplicative unit. -/
noncomputable def unitSubst {R : Type*} [CommRing R]
    (H : (PowerSeries R)ˣ) (Y : PowerSeries R) (hY : Y.constantCoeff = 0) :
    (PowerSeries R)ˣ :=
  H.map (PowerSeries.substAlgHom (R := R) (.of_constantCoeff_zero' hY)).toRingHom.toMonoidHom

/-- Reversion of a series whose linear coefficient is one. -/
noncomputable def revertSeries {R : Type*} [CommRing R]
    (F : PowerSeries R) (hF : coeff 1 F = 1) : PowerSeries R :=
  F.substInvOfIsUnit (hF.symm ▸ isUnit_one)

/-- The input to reversion for the integer index `m`. -/
noncomputable def inverseArgument {R : Type*} [CommRing R]
    (H : (PowerSeries R)ˣ) (m : ℤ) : PowerSeries R := X * (H ^ m).val

/-- Revert the input for index `m`, whose linear coefficient is one. -/
noncomputable def inverseReversion {R : Type*} [CommRing R]
    (H : (PowerSeries R)ˣ) (hH : H.val.constantCoeff = 1) (m : ℤ) : PowerSeries R :=
  revertSeries (inverseArgument H m) (by
    rw [inverseArgument, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    change ((Units.map constantCoeff.toMonoidHom) (H ^ m)).val = (1 : R)
    rw [map_zpow]
    have h : Units.map constantCoeff.toMonoidHom H = 1 := Units.ext hH
    rw [h, one_zpow, Units.val_one])

/-- The partition series for the signed integer index `m` and normalized input `H`. -/
noncomputable def inversionFamily {R : Type*} [CommRing R]
    (H : (PowerSeries R)ˣ) (hH : H.val.constantCoeff = 1) (m : ℤ) :
    (PowerSeries R)ˣ :=
  unitSubst H⁻¹ (inverseReversion H hH m)
    (by unfold inverseReversion revertSeries; apply constantCoeff_substInvOfIsUnit)

/-- The original and reciprocal inputs used by the two benchmark families. -/
noncomputable def benchmarkInput {R : Type*} [CommRing R]
    (dual : Bool) (u : ℕ → R) : (PowerSeries R)ˣ :=
  if dual then (inversionInput u)⁻¹ else inversionInput u

/-- The associahedra series (false) and normalized noncrossing / parking series
(true), indexed by the integer extension of the sampling period. -/
noncomputable def benchmark {R : Type*} [CommRing R]
    (dual : Bool) (m : ℤ) (u : ℕ → R) : (PowerSeries R)ˣ :=
  inversionFamily (benchmarkInput dual u)
    (by cases dual <;> simp [benchmarkInput, inversionInput, normalizedUnit, constantCoeff_invOfUnit]) m

/-- Set all variables except multiples of `m` to zero, rename the retained
variables, and take the degree-`mn` coefficient as the degree-`n` sample. -/
noncomputable def benchmarkSample {R : Type*} [CommRing R]
    (dual : Bool) (m : ℕ) (u : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (m * n) (benchmark dual 1 (periodicVariables m u)).val

/-- The sample and the raising and lowering operations for both benchmarks.
The period-one equation identifies the benchmarks with the source inversions. -/
def benchmarkLaws : Prop :=
  ∀ {R : Type*} [CommRing R] (dual : Bool) (u : ℕ → R),
    (∀ (m : ℕ), 0 < m → benchmarkSample dual m u = (benchmark dual (m : ℤ) u).val) ∧
    (∀ (m : ℤ),
      let hi : PowerSeries R := X * (benchmark dual (m + 1) u).val
      let lo : PowerSeries R := X * ((benchmark dual m u)⁻¹).val
      lo.subst hi = X ∧ hi.subst lo = X) ∧
    (X * (benchmarkInput dual u).val).subst (X * (benchmark dual 1 u).val) = X

/-- Normalize an exponential input after retaining the original indices. -/
noncomputable def exponentialInput {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (u : ℕ → R) (j : ℕ) : R :=
  algebraMap ℚ R ((Nat.factorial (m * j + 1) : ℚ)⁻¹) * u j

/-- Coefficients of the integral of the reciprocal of `g`, divided by `X`,
with denominator retaining the original index `m * j + 1`. -/
noncomputable def eulerianInput {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (u : ℕ → R) (j : ℕ) : R :=
  algebraMap ℚ R (((m * j + 1 : ℕ) : ℚ)⁻¹) * coeff j (inversionInput u)⁻¹.val

/-- The normalized A134685 and A145271 sampling identities and the defining
iterated derivative of the normalized A145271 output. -/
def rescaledBenchmarkLaws : Prop :=
  ∀ {R : Type*} [CommRing R] [Algebra ℚ R] (u : ℕ → R),
    (∀ (m n : ℕ), 0 < m →
      coeff (m * n) (benchmark false 1 (exponentialInput 1 (periodicVariables m u))).val =
        coeff n (benchmark false (m : ℤ) (exponentialInput m u)).val ∧
      coeff (m * n) (benchmark false 1 (eulerianInput 1 (periodicVariables m u))).val =
        coeff n (benchmark false (m : ℤ) (eulerianInput m u)).val) ∧
    (∀ n : ℕ,
      let g := (inversionInput u).val
      let D := fun f : PowerSeries R => g * derivative R f
      (D^[n] g).constantCoeff =
        (Nat.factorial (n + 1) : R) * coeff n (benchmark false 1 (eulerianInput 1 u)).val)

/-- Substituting periodically in the universal benchmark polynomials is the
same operation as evaluating the benchmark with periodic input. -/
def polynomialSpecializationLaw : Prop :=
  ∀ {R : Type*} [CommRing R] [Algebra ℚ R] (dual : Bool) (u : ℕ → R) (m n : ℕ),
    MvPolynomial.aeval (periodicVariables m u)
        (coeff (m * n) (benchmark dual 1 (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)).val) =
      coeff n (benchmarkSample dual m u)

/-- Periodic sampling for the family and multiplication-only reconstruction for its
exponential specialization. The weighted degree certifies that the universal
coefficients are partition polynomials with part size given by the variable index. -/
theorem main : benchmarkLaws ∧ rescaledBenchmarkLaws ∧ polynomialSpecializationLaw ∧
    (∀ (F : PowerSeries ℚ) (q : ℚ) (n : ℕ),
      MvPolynomial.IsWeightedHomogeneous (fun j : ℕ => j)
        (coeff n (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) n) ∧
    (∀ {R : Type*} [CommRing R] [Algebra ℚ R]
      (u : ℕ → R) (q : ℚ) (m : ℕ), 0 < m →
      (∀ (F : PowerSeries ℚ), F.constantCoeff = 1 →
        sample F m q u = partitionSeries F (q / m) u ∧
        sample F m q (fun j => (m : R) * u j) = partitionSeries F q u) ∧
      (sample (PowerSeries.exp ℚ) m q u) ^ m = partitionSeries (PowerSeries.exp ℚ) q u ∧
      (∀ (k : ℕ), 0 < k → ∀ T : PowerSeries R,
        (T.constantCoeff = 1 ∧ T ^ k = (sample (PowerSeries.exp ℚ) m q u) ^ m) ↔
          T = sample (PowerSeries.exp ℚ) k q u)) :=
  by sorry

end OMA.S_mo_447330
