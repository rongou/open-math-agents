import Mathlib.Tactic.Ring

namespace OMA.S_mo_509627

/-- The principal binary quadratic form `N(x, y) = x^2 + 3 * y^2`. -/
def normForm {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 2 + 3 * y ^ 2

/-- Discriminant `-4 a p^3 - 27 a^2 q^2` of a depressed cubic `a t^3 + p t + q`. -/
def cubicDisc {R : Type*} [CommRing R] (a p q : R) : R :=
  -4 * a * p ^ 3 - 27 * a ^ 2 * q ^ 2

/-- Elements `a0 + a1 * t + a2 * t^2` of the cyclic cubic algebra `K[t] / (4 t^3 - 3 N t - N x)`. -/
structure CubicAlg (K : Type*) where
  a0 : K
  a1 : K
  a2 : K

/-- Scalar embedding `K -> K[t] / (4 t^3 - 3 N t - N x)`. -/
def algScalar {K : Type*} [CommRing K] (c : K) : CubicAlg K :=
  ⟨c, 0, 0⟩

/-- Generator `t` of `K[t] / (4 t^3 - 3 N t - N x)`. -/
def algGen {K : Type*} [CommRing K] : CubicAlg K :=
  ⟨0, 1, 0⟩

/-- Addition in `CubicAlg K`. -/
def algAdd {K : Type*} [CommRing K] (u v : CubicAlg K) : CubicAlg K :=
  ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2⟩

/-- Multiplication in `K[t] / (4 t^3 - 3 N t - N x)` with `N = x^2 + 3 y^2`. -/
def algMul {K : Type*} [Field K] (x y : K) (u v : CubicAlg K) : CubicAlg K :=
  let N := normForm x y
  ⟨u.a0 * v.a0 + (u.a1 * v.a2 + u.a2 * v.a1) * (N * x / 4),
   u.a0 * v.a1 + u.a1 * v.a0 + (u.a1 * v.a2 + u.a2 * v.a1) * (3 * N / 4) +
     u.a2 * v.a2 * (N * x / 4),
   u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0 + u.a2 * v.a2 * (3 * N / 4)⟩

/-- Explicit cyclic Galois automorphism `sigma` of `K[t] / (4 t^3 - 3 N t - N x)` sending
`t |-> (2 t^2 - (x + y) t - N) / (2 y)`. -/
def algSigma {K : Type*} [Field K] (x y : K) (u : CubicAlg K) : CubicAlg K :=
  let N := normForm x y
  ⟨u.a0 - u.a1 * N / (2 * y) + u.a2 * N * (3 * y - x) / (4 * y),
   -u.a1 * (x + y) / (2 * y) - u.a2 * N / (4 * y),
   u.a1 / y + u.a2 * (x - y) / (2 * y)⟩

/-- Galois trace `u + sigma(u) + sigma^2(u)` in `CubicAlg K`. -/
def algTrace {K : Type*} [Field K] (x y : K) (u : CubicAlg K) : CubicAlg K :=
  algAdd u (algAdd (algSigma x y u) (algSigma x y (algSigma x y u)))

/-- Galois norm `u * sigma(u) * sigma^2(u)` in `CubicAlg K`. -/
def algNorm {K : Type*} [Field K] (x y : K) (u : CubicAlg K) : CubicAlg K :=
  algMul x y u (algMul x y (algSigma x y u) (algSigma x y (algSigma x y u)))

/-- Hilbert Theorem 90 Lagrange resolvent `c(u, w) = u*w + u*sigma(u)*sigma(w) + N(u)*sigma^2(w)`. -/
def ht90Resolvent {K : Type*} [Field K] (x y : K) (u w : CubicAlg K) : CubicAlg K :=
  let su := algSigma x y u
  let s2u := algSigma x y su
  let usu := algMul x y u su
  algAdd (algMul x y u w)
    (algAdd (algMul x y usu (algSigma x y w))
      (algMul x y (algMul x y usu s2u) (algSigma x y (algSigma x y w))))

/-- Algebraic structure of Galois factoring with units for `N = x^2 + 3 y^2` and
`f(t) = 4 t^3 - 3 N t - N x`, explaining the exact unit-coboundary failure mechanism and the
Brahmagupta-Fibonacci multiplier fallback (`N |-> M N`, e.g. `7 N`):
1. The cubic `f(t) = 4 t^3 - 3 N t - N x` has square discriminant `(36 N y)^2`.
2. `algSigma x y` is a `K`-algebra automorphism of exact order 3 whose action on `t` satisfies
   `4 t^3 - 3 N t - N x = 0`, `Tr(t) = 0`, and `N(t) = N x / 4`.
3. The fixed subalgebra of `algSigma` is exactly the scalar field `K`, and every norm-1 element `u`
   satisfies the Hilbert 90 cocycle equation `c(u, w) = u * sigma(c(u, w))`.
4. Exact failure mechanism: if `u = v * sigma(v)^{-1}` is a unit coboundary, then for EVERY seed
   `w`, `c(u, w) = q * v` for a scalar `q in K` with `N(c(u, w)) = q^3 * N(v)`, so varying the
   HT90 seed cannot escape the failure and changing the cubic field is required.
5. Brahmagupta-Fibonacci multiplier fallback: any `M = a^2 + 3 b^2` (in particular `M = 7`) yields
   two representations of `M N` as `X^2 + 3 Y^2`, at least one with `Y != 0` when `a, b, x, y != 0`,
   producing a new non-degenerate cyclic cubic field whose discriminant is still divisible by `N`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (x y : R),
      cubicDisc 4 (-3 * normForm x y) (-normForm x y * x) = (36 * normForm x y * y) ^ 2) ∧
    (∀ (K : Type) [Field K] (x y : K), (2 : K) ≠ 0 → y ≠ 0 →
      (∀ u v : CubicAlg K, algSigma x y (algMul x y u v) =
        algMul x y (algSigma x y u) (algSigma x y v)) ∧
      (∀ u : CubicAlg K, algSigma x y (algSigma x y (algSigma x y u)) = u) ∧
      (∀ c : K, algSigma x y (algScalar c) = algScalar c) ∧
      algTrace x y algGen = algScalar 0 ∧
      algNorm x y algGen = algScalar (normForm x y * x / 4)) ∧
    (∀ (K : Type) [Field K] (x y : K), (2 : K) ≠ 0 → (3 : K) ≠ 0 → y ≠ 0 →
      (∀ u : CubicAlg K, algSigma x y u = u ↔ ∃ c : K, u = algScalar c) ∧
      (∀ u w : CubicAlg K, algNorm x y u = algScalar 1 →
        ht90Resolvent x y u w = algMul x y u (algSigma x y (ht90Resolvent x y u w)))) ∧
    (∀ (K : Type) [Field K] (x y : K), (2 : K) ≠ 0 → (3 : K) ≠ 0 → y ≠ 0 →
      ∀ (v vInv u w : CubicAlg K),
        algMul x y v vInv = algScalar 1 →
        u = algMul x y v (algSigma x y vInv) →
        ∃ q : K,
          ht90Resolvent x y u w = algMul x y (algScalar q) v ∧
          algNorm x y (ht90Resolvent x y u w) =
            algMul x y (algScalar (q ^ 3)) (algNorm x y v)) ∧
    (∀ (R : Type) [CommRing R] (a b x y : R),
      normForm (a * x - 3 * b * y) (a * y + b * x) = normForm a b * normForm x y ∧
      normForm (a * x + 3 * b * y) (a * y - b * x) = normForm a b * normForm x y ∧
      normForm (2 * x - 3 * y) (x + 2 * y) = 7 * normForm x y ∧
      normForm (2 * x + 3 * y) (2 * y - x) = 7 * normForm x y) ∧
    (∀ (K : Type) [Field K] (a b x y : K),
      (2 : K) ≠ 0 → a ≠ 0 → b ≠ 0 → x ≠ 0 → y ≠ 0 →
      a * y + b * x ≠ 0 ∨ a * y - b * x ≠ 0) := by
  sorry

end OMA.S_mo_509627
