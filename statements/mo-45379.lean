import Mathlib

namespace OMA.S_mo_45379

open scoped BigOperators

/-- The coefficient of degree k in the twisted product, using τa = a^q τ. -/
def skewMul {K : Type*} [Semiring K] (q : ℕ) (x y : ℕ → K) (k : ℕ) : K :=
  ∑ i ∈ Finset.range (k + 1), x i * y (k - i) ^ (q ^ i)

/-- The coefficient sequence of the j-th power under twisted multiplication. -/
def skewPow {K : Type*} [Semiring K] (q : ℕ) (x : ℕ → K) :
    ℕ → ℕ → K
  | 0 => fun k => if k = 0 then 1 else 0
  | j + 1 => skewMul q x (skewPow q x j)

/-- The coefficient of τ^n in the Lang expression g^(q^n) g⁻¹.
The inverse is computed by the finite geometric sum modulo τ^(n+1). -/
def langTop {K : Type*} [Field K] (q : ℕ) {n : ℕ} (x : Fin n → K) : K :=
  let positiveCoeff : ℕ → K := fun i =>
    if hi : 0 < i ∧ i ≤ n then x ⟨i - 1, by omega⟩ else 0
  let frobeniusCoeff : ℕ → K := fun i =>
    if i = 0 then 1 else positiveCoeff i ^ (q ^ n)
  ∑ j ∈ Finset.range (n + 1),
    skewMul q frobeniusCoeff (skewPow q (fun i => -positiveCoeff i) j) n

/-- The number of points of X over the degree m extension of F_(q^n),
for m positive and q = p^s. -/
noncomputable def pointCount (p : ℕ) [Fact p.Prime] (s n m : ℕ) : ℕ :=
  Nat.card { x : Fin n → GaloisField p (s * n * m) // langTop (p ^ s) x = 0 }

/-- The Hasse–Weil zeta function exp(∑_{m≥1} #X(F_(q^(n*m))) T^m / m). -/
noncomputable def zeta (p : ℕ) [Fact p.Prime] (s n : ℕ) : PowerSeries ℚ :=
  let logZeta : PowerSeries ℚ := PowerSeries.mk fun
    | 0 => 0
    | m + 1 => (pointCount p s n (m + 1) : ℚ) / (m + 1 : ℕ)
  PowerSeries.subst logZeta (PowerSeries.exp ℚ)

/-- The reciprocal of 1 − aT as a formal power series. -/
def geometricFactor (a : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (a : ℚ) ^ m

/--
Jared Weinstein, A family of hypersurfaces with many points.
https://mathoverflow.net/questions/45379

The Hasse–Weil zeta function of the Lang hypersurface over F_(q^n) is the
product of the reciprocal factors for q^(n(n−1)/2) and q^(n(n−1)),
with multiplicities q^(n(n−1)/2)(q^n−q) and q, respectively.

The sentence specifying prime n ≥ 3 sets the range of n. The notation F_q
is implemented by q = p^s with p prime and s positive. The sentence
defining X by p(g^(q^n)g⁻¹) = 0 gives the degree-n coefficient test.
Here x i stores the coefficient of τ^(i+1). The relations τa = a^q τ
and τ^(n+1) = 0 give the twisted convolution and finite inverse.
The requested base F_(q^n) gives point fields of size q^(n*m) in
positive extension degree m. The zeta equality is in formal rational
power series in T, and geometricFactor a is (1 − aT)⁻¹.

Numerical controls for n = 3 compared the two-factor point counts with
counts from the determinant in Weinstein's comment, enumerating the
first two coordinates and counting the last-coordinate Frobenius
fibers. The results were 512, 11264, and 548864 for q = 2 in degrees
1, 2, and 3, 19683 and 2066715 for q = 3 in degrees 1 and 2, and
262144 for q = 4 in degree 1. Sample evaluations also agreed between
the determinant and the twisted geometric sum.

Not stated here: The compactly supported ℓ-adic module decomposition and
its Frobenius eigenvalues form the separate cohomological formulation.
-/
theorem main :
    ∀ (p s n : ℕ) [Fact p.Prime], 0 < s → n.Prime → 3 ≤ n →
    let q := p ^ s
    let a := q ^ (n * (n - 1) / 2)
    let b := q ^ (n * (n - 1))
    zeta p s n = geometricFactor a ^ (a * (q ^ n - q)) * geometricFactor b ^ q := by
  sorry

end OMA.S_mo_45379
