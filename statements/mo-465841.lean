import Mathlib.Init

/-!
# Goldman symplectic form vs Weil–Petersson symplectic form (`mo-465841`)

We resolve the exact multiplicative factor and sign relating Goldman's symplectic form on the
`SL(2, ℝ)`-character variety to the Weil–Petersson symplectic form on Teichmüller space (accounting
for the `-8` vs `+4` discrepancy via exact `2 × 2` and `3 × 3` matrix computations in `sl(2, ℝ)`):

1. **Concrete `sl(2, ℝ)` structure & Killing-to-trace ratio (`4×`)**: In the basis
   `H = [[1, 0], [0, -1]]`, `X = [[0, 1], [1, 0]]`, `Y = [[0, -1], [1, 0]]` (`J = Y`, `J² = -I`),
   the Killing form `B_Kil(U, V) = tr(ad_U ad_V)` equals identically `4 * tr(U V)` for all
   `U, V ∈ sl(2, ℝ)`.
2. **Anticommutation sign & hyperbolic curvature commutator (`K = -1`)**: Every traceless
   symmetric endomorphism `M = a H + b X` anticommutes with `J` (`J M = -M J`). Consequently:
   - `(J M)(J N) = +M N` (the anticommutation sign cancels `J² = -I`),
   - the hyperbolic curvature commutator `[(-J), N]` equals `-2 J N`,
   - `tr(J M N) = -tr(M J N) = 2 (a b' - a' b)`, and
   - `-(1/4) tr(M [(-J), N]) = -(a b' - a' b) = -(1/2) tr(J M N)`.
3. **Exact comparison of Goldman forms and Weil–Petersson form**: Writing
   `ω_WP(M, N) = (1/4) tr(J M N) = (1/2) (a b' - a' b)` (or with opposite orientation sign
   `-(1/4) tr(J M N)`), the flat-connection symmetric coframe wedge `tr(Ȧ_sym ∧ Ȧ'_sym)` equals
   `(1/4) (a b' - a' b) = (1/2) ω_WP(M, N)`, its Killing-form normalization equals
   `4 * tr(Ȧ_sym ∧ Ȧ'_sym) = 2 ω_WP(M, N)`, while the Levi-Civita Bochner integrand
   `-(1/4) tr(M [(-J), N])` equals `-2 ω_WP(M, N)` and its Killing-form normalization equals
   `-8 ω_WP(M, N)` — pinpointing both the sign flip (`J M = -M J`) and the Killing-vs-trace /
   metric-normalization factors behind `-8` vs `+4`.
-/

namespace OMA.S_mo_465841

/-- `2 × 2` matrix over `ℚ` stored as `(m11, m12, m21, m22)`. -/
def Mat2 := Rat × Rat × Rat × Rat

/-- Matrix multiplication for `2 × 2` matrices. -/
def mul2 (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

/-- Matrix subtraction for `2 × 2` matrices. -/
def sub2 (A B : Mat2) : Mat2 :=
  (A.1 - B.1, A.2.1 - B.2.1, A.2.2.1 - B.2.2.1, A.2.2.2 - B.2.2.2)

/-- Scalar multiplication for `2 × 2` matrices. -/
def smul2 (c : Rat) (A : Mat2) : Mat2 :=
  (c * A.1, c * A.2.1, c * A.2.2.1, c * A.2.2.2)

/-- Trace of a `2 × 2` matrix. -/
def tr2 (A : Mat2) : Rat := A.1 + A.2.2.2

/-- Commutator `[A, B] = A B - B A` of `2 × 2` matrices. -/
def comm2 (A B : Mat2) : Mat2 := sub2 (mul2 A B) (mul2 B A)

/-- Element `h H + x X + y Y ∈ sl(2, ℝ)` with `H = diag(1, -1)`, `X = [[0,1],[1,0]]`,
`Y = [[0,-1],[1,0]]`. -/
def sl2 (h x y : Rat) : Mat2 := (h, x - y, x + y, -h)

/-- Complex structure `J = Y = [[0, -1], [1, 0]]`. -/
def matJ : Mat2 := sl2 0 0 1

/-- Traceless symmetric endomorphism `a H + b X = [[a, b], [b, -a]]`. -/
def symMat (a b : Rat) : Mat2 := sl2 a b 0

/-- Killing form `B_Kil(U, V) = tr(ad_U ∘ ad_V)` on `sl(2, ℝ)` computed directly from the
structure constants `[H, X] = -2Y`, `[H, Y] = -2X`, `[X, Y] = 2H`. -/
def killingSL2 (u v : Rat × Rat × Rat) : Rat :=
  let (h1, x1, y1) := u
  let (h2, x2, y2) := v
  let adU (h x y : Rat) : Rat × Rat × Rat :=
    (2 * (x1 * y - y1 * x), -2 * (h1 * y - y1 * h), -2 * (h1 * x - x1 * h))
  let adV (h x y : Rat) : Rat × Rat × Rat :=
    (2 * (x2 * y - y2 * x), -2 * (h2 * y - y2 * h), -2 * (h2 * x - x2 * h))
  let e1 := adU (adV 1 0 0).1 (adV 1 0 0).2.1 (adV 1 0 0).2.2
  let e2 := adU (adV 0 1 0).1 (adV 0 1 0).2.1 (adV 0 1 0).2.2
  let e3 := adU (adV 0 0 1).1 (adV 0 0 1).2.1 (adV 0 0 1).2.2
  e1.1 + e2.2.1 + e3.2.2

/-- Coefficient of the area form `θ¹ ∧ θ²` in `tr(Ȧ_sym ∧ Ȧ'_sym)` for the flat `sl(2, ℝ)`
coframe variation `Ȧ_sym = (1/4)(a H + b X) θ¹ + (1/4)(b H - a X) θ²`. -/
def coframeWedgeTr (a b ap bp : Rat) : Rat :=
  let M1 := smul2 (1 / 4) (symMat a b)
  let M2 := smul2 (1 / 4) (symMat b (-a))
  let N1 := smul2 (1 / 4) (symMat ap bp)
  let N2 := smul2 (1 / 4) (symMat bp (-ap))
  tr2 (sub2 (mul2 M1 N2) (mul2 M2 N1))

/-- Weil–Petersson symplectic integrand `ω_WP(M, N) = (1/4) tr(J M N)` for traceless symmetric
variations `M = symMat a b`, `N = symMat ap bp`. -/
def wpIntegrand (a b ap bp : Rat) : Rat :=
  (1 / 4) * tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp)))

/-- Bochner / Levi-Civita integrand `-(1/4) tr(M [(-J), N])` obtained by integrating
`(1/4) tr((J ∇ M) ∧ (J ∇ N))` by parts on a closed hyperbolic surface (`K = -1`). -/
def lcBochnerIntegrand (a b ap bp : Rat) : Rat :=
  -(1 / 4) * tr2 (mul2 (symMat a b) (comm2 (smul2 (-1) matJ) (symMat ap bp)))

/-- Main theorem:
1. `sl(2, ℝ)` Lie brackets and Killing-to-trace ratio: `[H, X] = -2Y`, `[H, Y] = -2X`,
   `[X, Y] = 2H`, `J² = -I`, and `killingSL2 u v = 4 * tr2 (mul2 (sl2 u) (sl2 v))` for all `u, v`.
2. Anticommutation & curvature commutator: for all traceless symmetric `M = symMat a b` and
   `N = symMat ap bp`, `J M = -M J`, `(J M)(J N) = M N`, `[(-J), N] = -2 J N`, and
   `tr2 (J M N) = -tr2 (M J N) = 2 (a bp - ap b)`.
3. Exact Goldman vs Weil–Petersson ratios:
   - `wpIntegrand a b ap bp = (1 / 2) * (a * bp - ap * b)`,
   - `coframeWedgeTr a b ap bp = (1 / 2) * wpIntegrand a b ap bp`,
   - `4 * coframeWedgeTr a b ap bp = 2 * wpIntegrand a b ap bp`,
   - `lcBochnerIntegrand a b ap bp = -2 * wpIntegrand a b ap bp`,
   - `4 * lcBochnerIntegrand a b ap bp = -8 * wpIntegrand a b ap bp`. -/
theorem main :
    (comm2 (sl2 1 0 0) (sl2 0 1 0) = smul2 (-2) (sl2 0 0 1) ∧
     comm2 (sl2 1 0 0) (sl2 0 0 1) = smul2 (-2) (sl2 0 1 0) ∧
     comm2 (sl2 0 1 0) (sl2 0 0 1) = smul2 2 (sl2 1 0 0) ∧
     mul2 matJ matJ = (-1, 0, 0, -1) ∧
     ∀ u v : Rat × Rat × Rat,
       killingSL2 u v = 4 * tr2 (mul2 (sl2 u.1 u.2.1 u.2.2) (sl2 v.1 v.2.1 v.2.2))) ∧
    (∀ a b ap bp : Rat,
      mul2 matJ (symMat a b) = smul2 (-1) (mul2 (symMat a b) matJ) ∧
      mul2 (mul2 matJ (symMat a b)) (mul2 matJ (symMat ap bp)) =
        mul2 (symMat a b) (symMat ap bp) ∧
      comm2 (smul2 (-1) matJ) (symMat ap bp) = smul2 (-2) (mul2 matJ (symMat ap bp)) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) =
        -tr2 (mul2 (symMat a b) (mul2 matJ (symMat ap bp))) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) = 2 * (a * bp - ap * b)) ∧
    (∀ a b ap bp : Rat,
      wpIntegrand a b ap bp = (1 / 2) * (a * bp - ap * b) ∧
      coframeWedgeTr a b ap bp = (1 / 2) * wpIntegrand a b ap bp ∧
      4 * coframeWedgeTr a b ap bp = 2 * wpIntegrand a b ap bp ∧
      lcBochnerIntegrand a b ap bp = -2 * wpIntegrand a b ap bp ∧
      4 * lcBochnerIntegrand a b ap bp = -8 * wpIntegrand a b ap bp) := by
  sorry

end OMA.S_mo_465841
