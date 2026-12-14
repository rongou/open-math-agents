import Mathlib.Init

/-!
# On nowhere zero self-dual 2-forms (4D Hodge star, complexified type splitting, and `∇ω` vs. `dω`)

On an oriented Riemannian 4-manifold `(X, g)` with a nowhere-vanishing self-dual
2-form `ω = |ω| · ω'` (`ω' ∈ Γ(Z)` of constant norm `|ω'|² = 2`), the unit
self-dual 2-form `ω'` defines a compatible almost-complex structure `I`.
The MathOverflow question `mo-275100` asks why `dω = d|ω| ∧ ω' + |ω| dω'`
contains both `(2,1)` and `(1,2)` components if one expects `dω ∈ Λ^{2,1}`.

We formalize the complete pointwise 4-dimensional algebraic resolution over any
commutative ring `R` in which `2` is invertible (in particular `R = ℝ`):

1. **4D Hodge Star & Orthogonal Splitting `Λ² = Λ²_+ ⊕ Λ²_-`**:
   The Hodge star `* : Λ² → Λ²` satisfies `*² = id`, is symmetric for the
   metric inner product on `Λ²`, and splits `Λ²` uniquely and orthogonally
   into self-dual (`*ω = ω`) and anti-self-dual (`*ω = -ω`) 2-forms.

2. **Almost-Complex Structure `I` & Complexified Type Decomposition**:
   The unit self-dual 2-form `ω' = e¹² + e³⁴` defines `I` via `g(Iu, v) = ω'(u, v)`
   with `I² = -id` and `g(Iu, Iv) = g(u, v)`. Over `R[i]`,
   `Λ²_+ ⊗ R[i] = Λ^{2,0} ⊕ Λ^{0,2} ⊕ R[i]·ω'` and `Λ²_- ⊗ R[i] = Λ^{1,1}_0`.

3. **Resolution of the `dω ∈ Λ^{2,1}` Fallacy (Conjugate Symmetry & Lefschetz)**:
   On `Λ³ ⊗ R[i]`, `I` induces `J₃` with `J₃² = -id`, giving `Λ³ ⊗ R[i] = Λ^{2,1} ⊕ Λ^{1,2}`.
   Every *real* 3-form `η ∈ Λ³` satisfies `η^{1,2} = conj(η^{2,1})`, so
   `η ∈ Λ^{2,1} ↔ η = 0`: no nonzero real 3-form lies in `Λ^{2,1}` alone.
   Moreover, the Lefschetz wedge `L_{ω'}(α) = α ∧ ω'` is a bijection `Λ¹ → Λ³`
   with `(α ∧ ω')^{2,1} = α^{1,0} ∧ ω'` and `(α ∧ ω')^{1,2} = α^{0,1} ∧ ω' = conj((α ∧ ω')^{2,1})`.

4. **Resolution of `∇ω'` vs. `∇ω` (Salamon / Gray–Hervella 4D Splitting)**:
   For `T ∈ T*X ⊗ Λ²_+` written as `r ⊗ ω' + p ⊗ w₂ + q ⊗ w₃` (modeling
   `∇ω = d|ω| ⊗ ω' + |ω| ∇ω'`, where `g(∇ω', ω') = 0` forces `∇ω'` into the
   tangential summand `T*X ⊗ Re(Λ^{2,0} ⊕ Λ^{0,2})`), the tangential space
   splits uniquely and orthogonally as `W_Nij ⊕ W_ext` (`q = -I(p)` vs. `q = I(p)`),
   where skew-symmetrization `Alt` vanishes on `W_Nij` (the Nijenhuis tensor)
   and restricts to an isomorphism `W_ext ≃ Λ³_ℝ = Re(Λ^{2,1} ⊕ Λ^{1,2})`.
-/

namespace OMA.S_mo_275100

/-- Commutative ring with an explicit inverse `half` of `2` (e.g. `ℝ`, `ℚ`). -/
structure RingWithHalf where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  half : Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  two_mul_half : mul (add one one) half = one

/-- Complexification `R[i]` represented as pairs `(re, im)`. -/
structure ComplexR (R : RingWithHalf) where
  re : R.Carrier
  im : R.Carrier

/-- Addition in `R[i]`. -/
def cAdd {R : RingWithHalf} (z w : ComplexR R) : ComplexR R :=
  ⟨R.add z.re w.re, R.add z.im w.im⟩

/-- Negation in `R[i]`. -/
def cNeg {R : RingWithHalf} (z : ComplexR R) : ComplexR R :=
  ⟨R.neg z.re, R.neg z.im⟩

/-- Multiplication in `R[i]`. -/
def cMul {R : RingWithHalf} (z w : ComplexR R) : ComplexR R :=
  ⟨R.add (R.mul z.re w.re) (R.neg (R.mul z.im w.im)),
   R.add (R.mul z.re w.im) (R.mul z.im w.re)⟩

/-- Complex conjugation in `R[i]`. -/
def cConj {R : RingWithHalf} (z : ComplexR R) : ComplexR R :=
  ⟨z.re, R.neg z.im⟩

/-- Imaginary unit `i ∈ R[i]`. -/
def cI (R : RingWithHalf) : ComplexR R := ⟨R.zero, R.one⟩

/-- Real embedding `R → R[i]`. -/
def cOfReal {R : RingWithHalf} (x : R.Carrier) : ComplexR R := ⟨x, R.zero⟩

/-- Vectors / 1-forms in `R⁴`. -/
structure Vec4 (R : RingWithHalf) where
  x1 : R.Carrier
  x2 : R.Carrier
  x3 : R.Carrier
  x4 : R.Carrier

/-- Complexified 1-forms in `R[i]⁴`. -/
structure Vec4C (R : RingWithHalf) where
  x1 : ComplexR R
  x2 : ComplexR R
  x3 : ComplexR R
  x4 : ComplexR R

/-- 2-forms `Λ²(R⁴)` in basis `(e¹², e¹³, e¹⁴, e²³, e²⁴, e³⁴)`. -/
structure Form2 (R : RingWithHalf) where
  c12 : R.Carrier
  c13 : R.Carrier
  c14 : R.Carrier
  c23 : R.Carrier
  c24 : R.Carrier
  c34 : R.Carrier

/-- Complexified 2-forms `Λ²(R⁴) ⊗ R[i]`. -/
structure Form2C (R : RingWithHalf) where
  c12 : ComplexR R
  c13 : ComplexR R
  c14 : ComplexR R
  c23 : ComplexR R
  c24 : ComplexR R
  c34 : ComplexR R

/-- 3-forms `Λ³(R⁴)` in basis `(e¹²³, e¹²⁴, e¹³⁴, e²³⁴)`. -/
structure Form3 (R : RingWithHalf) where
  c123 : R.Carrier
  c124 : R.Carrier
  c134 : R.Carrier
  c234 : R.Carrier

/-- Complexified 3-forms `Λ³(R⁴) ⊗ R[i]`. -/
structure Form3C (R : RingWithHalf) where
  c123 : ComplexR R
  c124 : ComplexR R
  c134 : ComplexR R
  c234 : ComplexR R

/-- Standard Euclidean inner product on `R⁴`. -/
def inner4 {R : RingWithHalf} (u v : Vec4 R) : R.Carrier :=
  R.add (R.add (R.mul u.x1 v.x1) (R.mul u.x2 v.x2))
        (R.add (R.mul u.x3 v.x3) (R.mul u.x4 v.x4))

/-- Addition of vectors in `R⁴`. -/
def add4 {R : RingWithHalf} (u v : Vec4 R) : Vec4 R :=
  ⟨R.add u.x1 v.x1, R.add u.x2 v.x2, R.add u.x3 v.x3, R.add u.x4 v.x4⟩

/-- Negation of vectors in `R⁴`. -/
def neg4 {R : RingWithHalf} (u : Vec4 R) : Vec4 R :=
  ⟨R.neg u.x1, R.neg u.x2, R.neg u.x3, R.neg u.x4⟩

/-- Almost-complex structure `I : R⁴ → R⁴` induced by `ω' = e¹² + e³⁴`. -/
def acsI {R : RingWithHalf} (u : Vec4 R) : Vec4 R :=
  ⟨R.neg u.x2, u.x1, R.neg u.x4, u.x3⟩

/-- Addition of 2-forms. -/
def addForm2 {R : RingWithHalf} (α β : Form2 R) : Form2 R :=
  ⟨R.add α.c12 β.c12, R.add α.c13 β.c13, R.add α.c14 β.c14,
   R.add α.c23 β.c23, R.add α.c24 β.c24, R.add α.c34 β.c34⟩

/-- Negation of 2-forms. -/
def negForm2 {R : RingWithHalf} (α : Form2 R) : Form2 R :=
  ⟨R.neg α.c12, R.neg α.c13, R.neg α.c14,
   R.neg α.c23, R.neg α.c24, R.neg α.c34⟩

/-- Inner product on `Λ²(R⁴)`. -/
def inner2 {R : RingWithHalf} (α β : Form2 R) : R.Carrier :=
  R.add (R.add (R.add (R.mul α.c12 β.c12) (R.mul α.c13 β.c13))
               (R.add (R.mul α.c14 β.c14) (R.mul α.c23 β.c23)))
        (R.add (R.mul α.c24 β.c24) (R.mul α.c34 β.c34))

/-- 4D Hodge star `* : Λ²(R⁴) → Λ²(R⁴)`. -/
def hodgeStar {R : RingWithHalf} (α : Form2 R) : Form2 R :=
  ⟨α.c34, R.neg α.c24, α.c23, α.c14, R.neg α.c13, α.c12⟩

/-- Evaluation of a real 2-form on two vectors `u, v ∈ R⁴`. -/
def evalForm2 {R : RingWithHalf} (α : Form2 R) (u v : Vec4 R) : R.Carrier :=
  let det2 (a b c d : R.Carrier) := R.add (R.mul a d) (R.neg (R.mul b c))
  R.add (R.add (R.add (R.mul α.c12 (det2 u.x1 u.x2 v.x1 v.x2))
                      (R.mul α.c13 (det2 u.x1 u.x3 v.x1 v.x3)))
               (R.add (R.mul α.c14 (det2 u.x1 u.x4 v.x1 v.x4))
                      (R.mul α.c23 (det2 u.x2 u.x3 v.x2 v.x3))))
        (R.add (R.mul α.c24 (det2 u.x2 u.x4 v.x2 v.x4))
               (R.mul α.c34 (det2 u.x3 u.x4 v.x3 v.x4)))

/-- Standard orthonormal basis of `Λ²_+(R⁴)`: `ω' = e¹² + e³⁴`, `w₂ = e¹³ - e²⁴`, `w₃ = e¹⁴ + e²³`. -/
def omegaPrime (R : RingWithHalf) : Form2 R :=
  ⟨R.one, R.zero, R.zero, R.zero, R.zero, R.one⟩

/-- Second basis vector `w₂ = e¹³ - e²⁴` of `Λ²_+(R⁴)`. -/
def sdW2 (R : RingWithHalf) : Form2 R :=
  ⟨R.zero, R.one, R.zero, R.zero, R.neg R.one, R.zero⟩

/-- Third basis vector `w₃ = e¹⁴ + e²³` of `Λ²_+(R⁴)`. -/
def sdW3 (R : RingWithHalf) : Form2 R :=
  ⟨R.zero, R.zero, R.one, R.one, R.zero, R.zero⟩

/-- Addition of complexified 2-forms. -/
def addForm2C {R : RingWithHalf} (α β : Form2C R) : Form2C R :=
  ⟨cAdd α.c12 β.c12, cAdd α.c13 β.c13, cAdd α.c14 β.c14,
   cAdd α.c23 β.c23, cAdd α.c24 β.c24, cAdd α.c34 β.c34⟩

/-- Scalar multiplication on `Λ²(R⁴) ⊗ R[i]`. -/
def smulForm2C {R : RingWithHalf} (z : ComplexR R) (α : Form2C R) : Form2C R :=
  ⟨cMul z α.c12, cMul z α.c13, cMul z α.c14,
   cMul z α.c23, cMul z α.c24, cMul z α.c34⟩

/-- Real embedding `Λ²(R⁴) → Λ²(R⁴) ⊗ R[i]`. -/
def ofReal2 {R : RingWithHalf} (α : Form2 R) : Form2C R :=
  ⟨cOfReal α.c12, cOfReal α.c13, cOfReal α.c14,
   cOfReal α.c23, cOfReal α.c24, cOfReal α.c34⟩

/-- Complexified Hodge star `* : Λ² ⊗ R[i] → Λ² ⊗ R[i]`. -/
def hodgeStarC {R : RingWithHalf} (α : Form2C R) : Form2C R :=
  ⟨α.c34, cNeg α.c24, α.c23, α.c14, cNeg α.c13, α.c12⟩

/-- Negation on `Λ² ⊗ R[i]`. -/
def negForm2C {R : RingWithHalf} (α : Form2C R) : Form2C R :=
  ⟨cNeg α.c12, cNeg α.c13, cNeg α.c14, cNeg α.c23, cNeg α.c24, cNeg α.c34⟩

/-- Bilinear pairing on `Λ² ⊗ R[i]`. -/
def inner2C {R : RingWithHalf} (α β : Form2C R) : ComplexR R :=
  cAdd (cAdd (cAdd (cMul α.c12 β.c12) (cMul α.c13 β.c13))
             (cAdd (cMul α.c14 β.c14) (cMul α.c23 β.c23)))
       (cAdd (cMul α.c24 β.c24) (cMul α.c34 β.c34))

/-- Evaluation of a complexified 2-form on real vectors `u, v ∈ R⁴`. -/
def evalForm2C {R : RingWithHalf} (α : Form2C R) (u v : Vec4 R) : ComplexR R :=
  let det2 (a b c d : R.Carrier) := cOfReal (R.add (R.mul a d) (R.neg (R.mul b c)))
  cAdd (cAdd (cAdd (cMul α.c12 (det2 u.x1 u.x2 v.x1 v.x2))
                   (cMul α.c13 (det2 u.x1 u.x3 v.x1 v.x3)))
             (cAdd (cMul α.c14 (det2 u.x1 u.x4 v.x1 v.x4))
                   (cMul α.c23 (det2 u.x2 u.x3 v.x2 v.x3))))
       (cAdd (cMul α.c24 (det2 u.x2 u.x4 v.x2 v.x4))
             (cMul α.c34 (det2 u.x3 u.x4 v.x3 v.x4)))

/-- Complexified `(2,0)`-form condition: `α(Iu, v) = i α(u, v)` and `α(u, Iv) = i α(u, v)`. -/
def IsType20 {R : RingWithHalf} (α : Form2C R) : Prop :=
  ∀ u v : Vec4 R,
    evalForm2C α (acsI u) v = cMul (cI R) (evalForm2C α u v) ∧
    evalForm2C α u (acsI v) = cMul (cI R) (evalForm2C α u v)

/-- Complexified `(0,2)`-form condition: `α(Iu, v) = -i α(u, v)` and `α(u, Iv) = -i α(u, v)`. -/
def IsType02 {R : RingWithHalf} (α : Form2C R) : Prop :=
  ∀ u v : Vec4 R,
    evalForm2C α (acsI u) v = cMul (cNeg (cI R)) (evalForm2C α u v) ∧
    evalForm2C α u (acsI v) = cMul (cNeg (cI R)) (evalForm2C α u v)

/-- Complexified `(1,1)`-form condition: `α(Iu, Iv) = α(u, v)`. -/
def IsType11 {R : RingWithHalf} (α : Form2C R) : Prop :=
  ∀ u v : Vec4 R, evalForm2C α (acsI u) (acsI v) = evalForm2C α u v

/-- Basis generator `w₂ + i w₃` of `Λ^{2,0}`. -/
def gen20 (R : RingWithHalf) : Form2C R :=
  addForm2C (ofReal2 (sdW2 R)) (smulForm2C (cI R) (ofReal2 (sdW3 R)))

/-- Basis generator `w₂ - i w₃` of `Λ^{0,2}`. -/
def gen02 (R : RingWithHalf) : Form2C R :=
  addForm2C (ofReal2 (sdW2 R)) (smulForm2C (cNeg (cI R)) (ofReal2 (sdW3 R)))

/-- Zero 3-form in `Λ³(R⁴)`. -/
def zeroForm3 (R : RingWithHalf) : Form3 R :=
  ⟨R.zero, R.zero, R.zero, R.zero⟩

/-- Addition of real 3-forms. -/
def addForm3 {R : RingWithHalf} (η θ : Form3 R) : Form3 R :=
  ⟨R.add η.c123 θ.c123, R.add η.c124 θ.c124, R.add η.c134 θ.c134, R.add η.c234 θ.c234⟩

/-- Addition of complexified 3-forms. -/
def addForm3C {R : RingWithHalf} (η θ : Form3C R) : Form3C R :=
  ⟨cAdd η.c123 θ.c123, cAdd η.c124 θ.c124, cAdd η.c134 θ.c134, cAdd η.c234 θ.c234⟩

/-- Scalar multiplication on complexified 3-forms. -/
def smulForm3C {R : RingWithHalf} (z : ComplexR R) (η : Form3C R) : Form3C R :=
  ⟨cMul z η.c123, cMul z η.c124, cMul z η.c134, cMul z η.c234⟩

/-- Complex conjugation on `Λ³(R⁴) ⊗ R[i]`. -/
def conjForm3C {R : RingWithHalf} (η : Form3C R) : Form3C R :=
  ⟨cConj η.c123, cConj η.c124, cConj η.c134, cConj η.c234⟩

/-- Real embedding `Λ³(R⁴) → Λ³(R⁴) ⊗ R[i]`. -/
def ofReal3 {R : RingWithHalf} (η : Form3 R) : Form3C R :=
  ⟨cOfReal η.c123, cOfReal η.c124, cOfReal η.c134, cOfReal η.c234⟩

/-- Induced action `J₃ = I*` on `Λ³ ⊗ R[i]` (`J₃² = -id`). -/
def opJ3 {R : RingWithHalf} (η : Form3C R) : Form3C R :=
  ⟨η.c124, cNeg η.c123, η.c234, cNeg η.c134⟩

/-- `(2,1)`-form subspace of `Λ³ ⊗ R[i]`: the `+i`-eigenspace of `J₃`. -/
def IsType21 {R : RingWithHalf} (η : Form3C R) : Prop :=
  opJ3 η = smulForm3C (cI R) η

/-- `(1,2)`-form subspace of `Λ³ ⊗ R[i]`: the `-i`-eigenspace of `J₃`. -/
def IsType12 {R : RingWithHalf} (η : Form3C R) : Prop :=
  opJ3 η = smulForm3C (cNeg (cI R)) η

/-- Exterior product `Λ¹(R⁴) × Λ²(R⁴) → Λ³(R⁴)`. -/
def wedge12 {R : RingWithHalf} (a : Vec4 R) (ω : Form2 R) : Form3 R :=
  ⟨R.add (R.add (R.mul a.x1 ω.c23) (R.neg (R.mul a.x2 ω.c13))) (R.mul a.x3 ω.c12),
   R.add (R.add (R.mul a.x1 ω.c24) (R.neg (R.mul a.x2 ω.c14))) (R.mul a.x4 ω.c12),
   R.add (R.add (R.mul a.x1 ω.c34) (R.neg (R.mul a.x3 ω.c14))) (R.mul a.x4 ω.c13),
   R.add (R.add (R.mul a.x2 ω.c34) (R.neg (R.mul a.x3 ω.c24))) (R.mul a.x4 ω.c23)⟩

/-- Complexified exterior product `Λ¹(R⁴)⊗R[i] × Λ²(R⁴)⊗R[i] → Λ³(R⁴)⊗R[i]`. -/
def wedge12C {R : RingWithHalf} (a : Vec4C R) (ω : Form2C R) : Form3C R :=
  ⟨cAdd (cAdd (cMul a.x1 ω.c23) (cNeg (cMul a.x2 ω.c13))) (cMul a.x3 ω.c12),
   cAdd (cAdd (cMul a.x1 ω.c24) (cNeg (cMul a.x2 ω.c14))) (cMul a.x4 ω.c12),
   cAdd (cAdd (cMul a.x1 ω.c34) (cNeg (cMul a.x3 ω.c14))) (cMul a.x4 ω.c13),
   cAdd (cAdd (cMul a.x2 ω.c34) (cNeg (cMul a.x3 ω.c24))) (cMul a.x4 ω.c23)⟩

/-- `(1,0)`-part `α^{1,0} = (1/2)(α - i I*α)` of a real 1-form `α ∈ Λ¹(R⁴)`. -/
def form1Part10 {R : RingWithHalf} (a : Vec4 R) : Vec4C R :=
  let h := R.half
  ⟨⟨R.mul h a.x1, R.mul h (R.neg a.x2)⟩,
   ⟨R.mul h a.x2, R.mul h a.x1⟩,
   ⟨R.mul h a.x3, R.mul h (R.neg a.x4)⟩,
   ⟨R.mul h a.x4, R.mul h a.x3⟩⟩

/-- `(0,1)`-part `α^{0,1} = (1/2)(α + i I*α)` of a real 1-form `α ∈ Λ¹(R⁴)`. -/
def form1Part01 {R : RingWithHalf} (a : Vec4 R) : Vec4C R :=
  let h := R.half
  ⟨⟨R.mul h a.x1, R.mul h a.x2⟩,
   ⟨R.mul h a.x2, R.mul h (R.neg a.x1)⟩,
   ⟨R.mul h a.x3, R.mul h a.x4⟩,
   ⟨R.mul h a.x4, R.mul h (R.neg a.x3)⟩⟩

/-- Skew-symmetrization `Alt : T*X ⊗ Re(Λ^{2,0} ⊕ Λ^{0,2}) → Λ³(R⁴)` on
tangential tensors `(p, q)` representing `p ⊗ w₂ + q ⊗ w₃`. -/
def altTangential {R : RingWithHalf} (p q : Vec4 R) : Form3 R :=
  addForm3 (wedge12 p (sdW2 R)) (wedge12 q (sdW3 R))

/-- Total skew-symmetrization `Alt : T*X ⊗ Λ²_+ → Λ³(R⁴)` on `(r, p, q)`
representing `r ⊗ ω' + p ⊗ w₂ + q ⊗ w₃` (modeling `dω = d|ω| ∧ ω' + |ω| dω'`). -/
def altSelfDual {R : RingWithHalf} (r p q : Vec4 R) : Form3 R :=
  addForm3 (wedge12 r (omegaPrime R)) (altTangential p q)

/-- Main theorem for `mo-275100`: 4D Hodge star splitting, complexified type
decomposition of `Λ²_+` and `Λ²_-`, conjugate symmetry of real 3-forms
refuting `dω ∈ Λ^{2,1}`, Lefschetz isomorphism `α ↦ α ∧ ω'`, and the orthogonal
Nijenhuis + exterior-derivative splitting of `T*X ⊗ Re(Λ^{2,0} ⊕ Λ^{0,2})`. -/
theorem main : ∀ (R : RingWithHalf),
    ((∀ ω : Form2 R, hodgeStar (hodgeStar ω) = ω) ∧
     (∀ α β : Form2 R, inner2 (hodgeStar α) β = inner2 α (hodgeStar β)) ∧
     (∀ ω : Form2 R, ∃ ωp ωm : Form2 R,
       ω = addForm2 ωp ωm ∧
       hodgeStar ωp = ωp ∧
       hodgeStar ωm = negForm2 ωm ∧
       inner2 ωp ωm = R.zero ∧
       ∀ ωp' ωm' : Form2 R,
         ω = addForm2 ωp' ωm' → hodgeStar ωp' = ωp' → hodgeStar ωm' = negForm2 ωm' →
         ωp' = ωp ∧ ωm' = ωm)) ∧
    ((∀ u : Vec4 R, acsI (acsI u) = neg4 u) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) (acsI v) = inner4 u v) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) v = evalForm2 (omegaPrime R) u v) ∧
     IsType20 (gen20 R) ∧
     IsType02 (gen02 R) ∧
     IsType11 (ofReal2 (omegaPrime R)) ∧
     (∀ α : Form2C R, hodgeStarC α = α ↔
       ∃ z20 z02 z11 : ComplexR R,
         α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                       (smulForm2C z11 (ofReal2 (omegaPrime R)))) ∧
     (∀ α : Form2C R, hodgeStarC α = negForm2C α ↔
       IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero)) ∧
    ((∀ η : Form3 R, ∃ η21 η12 : Form3C R,
       ofReal3 η = addForm3C η21 η12 ∧
       IsType21 η21 ∧
       IsType12 η12 ∧
       η12 = conjForm3C η21 ∧
       ∀ η21' η12' : Form3C R,
         ofReal3 η = addForm3C η21' η12' → IsType21 η21' → IsType12 η12' →
         η21' = η21 ∧ η12' = η12) ∧
     (∀ η : Form3 R, IsType21 (ofReal3 η) ↔ η = zeroForm3 R) ∧
     (∃ invL : Form3 R → Vec4 R,
       (∀ α : Vec4 R, invL (wedge12 α (omegaPrime R)) = α) ∧
       (∀ η : Form3 R, wedge12 (invL η) (omegaPrime R) = η)) ∧
     (∀ α : Vec4 R,
       let w21 := wedge12C (form1Part10 α) (ofReal2 (omegaPrime R))
       let w12 := wedge12C (form1Part01 α) (ofReal2 (omegaPrime R))
       ofReal3 (wedge12 α (omegaPrime R)) = addForm3C w21 w12 ∧
       IsType21 w21 ∧
       IsType12 w12 ∧
       w12 = conjForm3C w21)) ∧
    ((∀ p q : Vec4 R, ∃ pN pE : Vec4 R,
       p = add4 pN pE ∧
       q = add4 (neg4 (acsI pN)) (acsI pE) ∧
       R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero ∧
       altTangential pN (neg4 (acsI pN)) = zeroForm3 R ∧
       altTangential p q = altTangential pE (acsI pE) ∧
       ∀ r : Vec4 R,
         altSelfDual r p q = addForm3 (wedge12 r (omegaPrime R)) (altTangential pE (acsI pE))) ∧
     (∃ invExt : Form3 R → Vec4 R,
       (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
       (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η))) := by
  sorry

end OMA.S_mo_275100
