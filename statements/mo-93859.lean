import Mathlib.Tactic.Ring

/-!
# Arithmetic Analogue of the Discriminant Curve of a Conic Bundle Threefold (MO 93859)

Over a 2-dimensional regular base with `2` invertible (such as `P^1_{Z[1/2]}` or a smooth
complex surface), Beauville's Proposition 1.2 / Iskovskikh's Lemma 1 shows that a regular
conic bundle `X -> B` has a reduced normal crossings discriminant divisor `Delta` whose
smooth locus parametrizes rank-2 fibers (two intersecting lines) and whose ordinary double
points parametrize rank-1 fibers (double lines).

Over `P^1_Z`, the verbatim analogue fails at the prime `p = 2`: the globally regular conic
bundle `X_0^2 + t X_1^2 + X_2^2 = 0` (glued to `X_0^2 + s (t X_1)^2 + X_2^2 = 0` at `s = 1/t`)
has smooth generic fiber over `Q`, is regular at every point of `P^1_Z` including `p = 2`,
yet every fiber over the entire vertical line `P^1_{F_2}` is a non-reduced double line.
-/

namespace OMA.S_mo_93859

/-- A symmetric `3 x 3` matrix over a commutative ring `R`, representing a plane conic. -/
structure Sym3 (R : Type*) where
  a00 : R
  a01 : R
  a02 : R
  a11 : R
  a12 : R
  a22 : R

/-- Determinant of a symmetric `3 x 3` matrix. -/
def sym3Det {R : Type*} [CommRing R] (M : Sym3 R) : R :=
  M.a00 * M.a11 * M.a22 + 2 * M.a01 * M.a12 * M.a02
    - M.a00 * M.a12 ^ 2 - M.a11 * M.a02 ^ 2 - M.a22 * M.a01 ^ 2

/-- Gradient of the ternary quadratic form `X^T M X`. -/
def gradQuad {R : Type*} [CommRing R] (M : Sym3 R) (x0 x1 x2 : R) : R × R × R :=
  (2 * (M.a00 * x0 + M.a01 * x1 + M.a02 * x2),
   2 * (M.a01 * x0 + M.a11 * x1 + M.a12 * x2),
   2 * (M.a02 * x0 + M.a12 * x1 + M.a22 * x2))

/-- The 2-jet ring `K[u, v] / (u, v)^3` at a point of a 2-dimensional regular base. -/
structure Jet2 (K : Type*) where
  c0 : K
  cu : K
  cv : K
  cuu : K
  cuv : K
  cvv : K

/-- Zero element of `Jet2 K`. -/
def jet2Zero {K : Type*} [CommRing K] : Jet2 K :=
  ⟨0, 0, 0, 0, 0, 0⟩

/-- Addition in `Jet2 K`. -/
def jet2Add {K : Type*} [CommRing K] (f g : Jet2 K) : Jet2 K :=
  ⟨f.c0 + g.c0, f.cu + g.cu, f.cv + g.cv,
   f.cuu + g.cuu, f.cuv + g.cuv, f.cvv + g.cvv⟩

/-- Subtraction in `Jet2 K`. -/
def jet2Sub {K : Type*} [CommRing K] (f g : Jet2 K) : Jet2 K :=
  ⟨f.c0 - g.c0, f.cu - g.cu, f.cv - g.cv,
   f.cuu - g.cuu, f.cuv - g.cuv, f.cvv - g.cvv⟩

/-- Truncated multiplication in `K[u, v] / (u, v)^3`. -/
def jet2Mul {K : Type*} [CommRing K] (f g : Jet2 K) : Jet2 K :=
  ⟨f.c0 * g.c0,
   f.c0 * g.cu + f.cu * g.c0,
   f.c0 * g.cv + f.cv * g.c0,
   f.c0 * g.cuu + f.cu * g.cu + f.cuu * g.c0,
   f.c0 * g.cuv + f.cu * g.cv + f.cv * g.cu + f.cuv * g.c0,
   f.c0 * g.cvv + f.cv * g.cv + f.cvv * g.c0⟩

/-- Scalar multiplication by `2` in `Jet2 K`. -/
def jet2Two {K : Type*} [CommRing K] (f : Jet2 K) : Jet2 K :=
  jet2Add f f

/-- Determinant of a symmetric `3 x 3` matrix with entries in `Jet2 K`. -/
def sym3DetJet2 {K : Type*} [CommRing K] (M : Sym3 (Jet2 K)) : Jet2 K :=
  jet2Sub
    (jet2Sub
      (jet2Sub
        (jet2Add (jet2Mul (jet2Mul M.a00 M.a11) M.a22)
          (jet2Two (jet2Mul (jet2Mul M.a01 M.a12) M.a02)))
        (jet2Mul M.a00 (jet2Mul M.a12 M.a12)))
      (jet2Mul M.a11 (jet2Mul M.a02 M.a02)))
    (jet2Mul M.a22 (jet2Mul M.a01 M.a01))

/-- Diagonal symmetric `3 x 3` matrix over `Jet2 K`. -/
def sym3DiagJet2 {K : Type*} [CommRing K] (a0 a1 a2 : Jet2 K) : Sym3 (Jet2 K) :=
  ⟨a0, jet2Zero, jet2Zero, a1, jet2Zero, a2⟩

/-- Regularity (smoothness) of `{f = 0}` at the origin: `f in m \ m^2`. -/
def jet2IsSmooth {K : Type*} [CommRing K] (f : Jet2 K) : Prop :=
  f.c0 = 0 ∧ (f.cu ≠ 0 ∨ f.cv ≠ 0)

/-- Ordinary double point (normal crossings singularity) of `{f = 0}` at the origin:
`f in m^2` and the quadratic leading form has nonzero discriminant. -/
def jet2IsODP {K : Type*} [CommRing K] (f : Jet2 K) : Prop :=
  f.c0 = 0 ∧ f.cu = 0 ∧ f.cv = 0 ∧ f.cuv ^ 2 - 4 * f.cuu * f.cvv ≠ 0

/-- Evaluation of a binary quadratic form `b x^2 + m x y + d y^2`. -/
def binQuadEval {K : Type*} [CommRing K] (b m d x y : K) : K :=
  b * x ^ 2 + m * x * y + d * y ^ 2

/-- Sylvester resultant of two binary quadratic forms `b1 x^2 + m1 x y + d1 y^2` and
`b2 x^2 + m2 x y + d2 y^2`. -/
def binQuadRes {K : Type*} [CommRing K] (b1 m1 d1 b2 m2 d2 : K) : K :=
  (b1 * d2 - b2 * d1) ^ 2 - (b1 * m2 - b2 * m1) * (m1 * d2 - m2 * d1)

/-- The integral conic bundle equation `X_0^2 + t X_1^2 + X_2^2` over `A^1_Z`. -/
def arithConicEq {R : Type*} [CommRing R] (t x0 x1 x2 : R) : R :=
  x0 ^ 2 + t * x1 ^ 2 + x2 ^ 2

/-- Symmetric matrix of the conic `X_0^2 + t X_1^2 + X_2^2 = 0`. -/
def arithConicMat {R : Type*} [CommRing R] (t : R) : Sym3 R :=
  ⟨1, 0, 0, t, 0, 1⟩

theorem main :
    -- 1. Condition (a) away from char 2: nonzero determinant iff the conic is smooth.
    (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ M : Sym3 K,
      sym3Det M ≠ 0 ↔
        ∀ x0 x1 x2 : K, gradQuad M x0 x1 x2 = (0, 0, 0) → x0 = 0 ∧ x1 = 0 ∧ x2 = 0) ∧
    -- 2. Condition (b) away from char 2: for a rank-2 fiber, regularity of X iff Delta is smooth.
    (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ a0 a1 a2 : Jet2 K,
      a0.c0 ≠ 0 → a1.c0 ≠ 0 → a2.c0 = 0 →
      (jet2IsSmooth a2 ↔ jet2IsSmooth (sym3DetJet2 (sym3DiagJet2 a0 a1 a2)))) ∧
    -- 3. Condition (c) away from char 2 (Beauville Prop. 1.2): for a rank-1 double-line fiber,
    --    Delta vanishes to order >= 2, its quadratic-jet discriminant equals a00.c0^2 * Res(q_u, q_v),
    --    and ODP of Delta is equivalent (when quadratics split) to regularity along the double line.
    (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ M : Sym3 (Jet2 K),
      M.a00.c0 ≠ 0 → M.a01 = jet2Zero → M.a02 = jet2Zero →
      M.a11.c0 = 0 → M.a12.c0 = 0 → M.a22.c0 = 0 →
      let Δ := sym3DetJet2 M
      Δ.c0 = 0 ∧ Δ.cu = 0 ∧ Δ.cv = 0 ∧
      Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
        M.a00.c0 ^ 2 *
          binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv ∧
      (jet2IsODP Δ →
        ∀ x1 x2 : K,
          binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
          binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
          x1 = 0 ∧ x2 = 0) ∧
      ((∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0) →
        (jet2IsODP Δ ↔
          ∀ x1 x2 : K,
            binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
            binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
            x1 = 0 ∧ x2 = 0))) ∧
    -- 4. Globally regular integral conic bundle X -> P^1_Z: gluing, smooth generic fiber,
    --    and regularity at every point including characteristic 2.
    ((∀ {R : Type*} [CommRing R] (t s x0 x1 x2 : R),
        t * s = 1 → arithConicEq t x0 x1 x2 = arithConicEq s x0 (t * x1) x2) ∧
     (∀ t : ℚ, t ≠ 0 → sym3Det (arithConicMat t) ≠ 0) ∧
     (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ x y t : K,
        arithConicEq t x y 1 = 0 → (2 * x ≠ 0 ∨ 2 * t * y ≠ 0 ∨ y ^ 2 ≠ 0)) ∧
     (∀ {K : Type*} [Field K], (2 : K) = 0 → ∀ x y t : K,
        arithConicEq t x y 1 = 0 → (y ^ 2 ≠ 0 ∨ (y = 0 ∧ x = 1))) ∧
     (∀ u y t : ℤ, arithConicEq t (1 + u) y 1 = 2 + 2 * u + u ^ 2 + t * y ^ 2)) ∧
    -- 5. Failure of the verbatim arithmetic analogue at p = 2: every fiber over P^1_{F_2}
    --    (for any t = r^2 in any characteristic-2 field) is a non-reduced double line,
    --    and the quadratic-form discriminant 4 * det vanishes identically.
    (∀ {K : Type*} [Field K], (2 : K) = 0 → ∀ t r : K, r ^ 2 = t →
      (∀ x0 x1 x2 : K, arithConicEq t x0 x1 x2 = (x0 + r * x1 + x2) ^ 2) ∧
      4 * sym3Det (arithConicMat t) = 0) := by
  sorry

end OMA.S_mo_93859
