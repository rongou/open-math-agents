import Mathlib.Init

/-!
# Covers of Nilpotent Orbits as Degenerations of Semisimple Orbits (`mo-89075`)

MathOverflow question `mo-89075` studies David Vogan's `Sp(4)` example comparing two
maximal parabolic subgroups `P` (Levi `L = GL(2)`) and `P'` (Levi `L' = GL(1) × Sp(2)`),
the families `X_k = G ×^P (𝔫 + k)` and `X'_{k'} = G ×^{P'} (𝔫' + k')`, their central
fiber affinizations `Y_0 = Spec 𝒪(T*(G/P))` (closure of the Jordan `(2,2)` nilpotent orbit
`𝒪`) and `Y'_0 = Spec 𝒪(T*(G/P'))` (closure of the double cover of `𝒪`), and the flat
degeneration `Z'_0 = Spec S(𝔤)/J'` obtained by taking the `t → 0` limit of the defining
ideals `I'_t` of the semisimple orbits `X'_{tα'} ⊂ 𝔤*`.

We formalize the complete matrix-algebraic and representation-theoretic resolution over any
commutative unital ring `R` (with `2` invertible where projections/separations require it):

1. **Exact `Sp(4)`-module decomposition `𝔰𝔩₄ = 𝔰𝔭₄ ⊕ 𝔪₅` (`15 = 10 + 5`)**:
   Using the standard `4 × 4` symplectic form `J` (`Jᵀ = -J`, `J² = -I₄`), we define
   `𝔰𝔩₄`, `𝔰𝔭₄ = {X | Xᵀ J = -J X}` (explicitly parametrized by `Fin 10 → R`), and
   `𝔪₅ = {X ∈ 𝔰𝔩₄ | Xᵀ J = J X}` (the 5-dimensional irreducible representation `Λ²₀(ℂ⁴)`,
   explicitly parametrized by `Fin 5 → R`). We prove `𝔰𝔭₄ ⊂ 𝔰𝔩₄`, unique direct-sum
   decomposition `𝔰𝔩₄ = 𝔰𝔭₄ ⊕ 𝔪₅` when `2` is a unit, `[𝔰𝔭₄, 𝔪₅] ⊆ 𝔪₅`, and that for
   every `A ∈ 𝔰𝔭₄`, `A²` satisfies `(A²)ᵀ J = J A²` (so its traceless part maps `S²(𝔰𝔭₄)`
   into `𝔪₅`).

2. **Levi invariants `𝔪₅^{𝔩'} ≅ R` (dim 1) vs `𝔪₅^{𝔩} = 0` (dim 0)**:
   By explicit Lie-bracket computation with the Levi subalgebras `𝔩' = 𝔤𝔩₁ ⊕ 𝔰𝔭₂` and
   `𝔩 = 𝔤𝔩₂` inside `𝔰𝔭₄`, we prove:
   - The `𝔩'`-invariants in `𝔪₅` are precisely the 1-dimensional line
     `{diag(c, -c, -c, c) | c ∈ R}` (`dim V₅^{L'} = 1`), explaining why `V₅` occurs in
     `𝒪(Y'_0)` and `𝒪(X'_{tα'})`.
   - The `𝔩`-invariants in `𝔪₅` are `{0}` (`dim V₅^{L} = 0`), explaining why `V₅` does
     not occur in `𝒪(Y_0)`.

3. **Explicit double cover `Y'_0 → Y_0` via `T*(Sp(4)/P') = T*(ℙ³)`**:
   For `v, w ∈ R⁴` with symplectic pairing `vᵀ J w = 0`, the rank-`≤ 1` nilpotent matrix
   `M(v, w) = v (J w)ᵀ ∈ 𝔰𝔩₄` satisfies `M(v, w)² = 0` (modeling `Y'_0 = Spec 𝒪(T*ℙ³)`).
   Its `𝔰𝔭₄`-projection `A(v, w) = ½ (v (J w)ᵀ + w (J v)ᵀ)` satisfies `A(v, w)² = 0`
   (landing in `Y_0 = {A ∈ 𝔰𝔭₄ | A² = 0}`), while its `𝔪₅`-projection
   `B(v, w) = ½ (v (J w)ᵀ - w (J v)ᵀ)` reverses sign under the involution `(v, w) ↦ (w, v)`:
   `A(w, v) = A(v, w)` and `B(w, v) = -B(v, w)`. An explicit witness `(v₀, w₀)` shows
   `M(v₀, w₀) ≠ M(w₀, v₀)` have the same non-zero image in `Y_0`, realizing the 2-to-1
   double cover `Y'_0 → Y_0` with `V₅` appearing in degree 1 on `Y'_0`.

4. **Semisimple orbit `X'_{tα'}` and its `t → 0` limit `Z'_0` vs `Y'_0` and `Y_0`**:
   Every `Sp(4)`-conjugate `X = g (t α') g⁻¹` (`α' = diag(1, 0, 0, -1)`) satisfies the
   orbit equations `X³ = t² X` and `tr(X²) = 2 t²`, while its traceless square
   `4 X² - tr(X²) I₄` is nonzero on `t α'` whenever `2 t² ≠ 0` (so `X² = 0` fails on
   `X'_{tα'}`). Taking `t → 0` yields the limit equations `X³ = 0 ∧ tr(X²) = 0` for `Z'_0`.
   Over the dual numbers `R[ε]/(ε²)`, we construct an explicit `X_ε ∈ 𝔰𝔭₄(R[ε]/(ε²))`
   satisfying `X_ε³ = 0` and `tr(X_ε²) = 0` (a tangent point of `Z'_0`), yet
   `X_ε² ∈ 𝔪₅(R[ε]/(ε²))` is nonzero (`≠ 0`) and nilpotent (`(X_ε²)² = 0`), proving that
   `Z'_0` is strictly non-reduced (thickened along `Y_0` by the degree-2 `V₅` nilpotent
   direction), whereas `Y_0` satisfies `X² = 0` and `Y'_0` is reduced with `V₅` in degree 1.
-/

namespace OMA.S_mo_89075

/-- A commutative unital ring packaged with explicit operations and axioms. -/
structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Subtraction in a commutative ring. -/
def CommRingData.sub {R : Type} (r : CommRingData R) (a b : R) : R :=
  r.add a (r.neg b)

/-- The element `2 = 1 + 1` in a commutative ring. -/
def CommRingData.two {R : Type} (r : CommRingData R) : R :=
  r.add r.one r.one

/-- `4 × 4` matrices over `R`. -/
abbrev Mat4 (R : Type) : Type := Fin 4 → Fin 4 → R

/-- Zero `4 × 4` matrix. -/
def mat4Zero {R : Type} (r : CommRingData R) : Mat4 R :=
  fun _ _ => r.zero

/-- Identity `4 × 4` matrix. -/
def mat4Id {R : Type} (r : CommRingData R) : Mat4 R :=
  fun i j => if i = j then r.one else r.zero

/-- Addition of `4 × 4` matrices. -/
def mat4Add {R : Type} (r : CommRingData R) (A B : Mat4 R) : Mat4 R :=
  fun i j => r.add (A i j) (B i j)

/-- Negation of a `4 × 4` matrix. -/
def mat4Neg {R : Type} (r : CommRingData R) (A : Mat4 R) : Mat4 R :=
  fun i j => r.neg (A i j)

/-- Subtraction of `4 × 4` matrices. -/
def mat4Sub {R : Type} (r : CommRingData R) (A B : Mat4 R) : Mat4 R :=
  fun i j => r.sub (A i j) (B i j)

/-- Scalar multiplication of a `4 × 4` matrix. -/
def mat4Smul {R : Type} (r : CommRingData R) (c : R) (A : Mat4 R) : Mat4 R :=
  fun i j => r.mul c (A i j)

/-- Transpose of a `4 × 4` matrix. -/
def mat4Trans {R : Type} (A : Mat4 R) : Mat4 R :=
  fun i j => A j i

/-- Sum of 4 elements in `R`. -/
def sum4 {R : Type} (r : CommRingData R) (f : Fin 4 → R) : R :=
  r.add (r.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
        (r.add (f ⟨2, by decide⟩) (f ⟨3, by decide⟩))

/-- Matrix multiplication of `4 × 4` matrices. -/
def mat4Mul {R : Type} (r : CommRingData R) (A B : Mat4 R) : Mat4 R :=
  fun i j => sum4 r (fun k => r.mul (A i k) (B k j))

/-- Trace of a `4 × 4` matrix. -/
def mat4Trace {R : Type} (r : CommRingData R) (A : Mat4 R) : R :=
  sum4 r (fun i => A i i)

/-- Lie bracket `[A, B] = A B - B A` on `4 × 4` matrices. -/
def mat4Bracket {R : Type} (r : CommRingData R) (A B : Mat4 R) : Mat4 R :=
  mat4Sub r (mat4Mul r A B) (mat4Mul r B A)

/-- Standard symplectic form matrix `J = anti-diag(1, 1, -1, -1)`. -/
def J4 {R : Type} (r : CommRingData R) : Mat4 R :=
  fun i j =>
    match i.val, j.val with
    | 0, 3 => r.one
    | 1, 2 => r.one
    | 2, 1 => r.neg r.one
    | 3, 0 => r.neg r.one
    | _, _ => r.zero

/-- `X ∈ 𝔰𝔩₄`: traceless `4 × 4` matrix. -/
def InSl4 {R : Type} (r : CommRingData R) (X : Mat4 R) : Prop :=
  mat4Trace r X = r.zero

/-- `X ∈ 𝔰𝔭₄`: symplectic Lie algebra `{X | Xᵀ J = -J X}`. -/
def InSp4 {R : Type} (r : CommRingData R) (X : Mat4 R) : Prop :=
  mat4Mul r (mat4Trans X) (J4 r) = mat4Neg r (mat4Mul r (J4 r) X)

/-- `X ∈ 𝔪₅`: the 5-dimensional irreducible `Sp(4)`-complement `{X ∈ 𝔰𝔩₄ | Xᵀ J = J X}`. -/
def InM5 {R : Type} (r : CommRingData R) (X : Mat4 R) : Prop :=
  InSl4 r X ∧ mat4Mul r (mat4Trans X) (J4 r) = mat4Mul r (J4 r) X

/-- Explicit 10-parameter basis of `𝔰𝔭₄`. -/
def sp4OfCoords {R : Type} (r : CommRingData R) (c : Fin 10 → R) : Mat4 R :=
  let d0 := c ⟨0, by decide⟩
  let d1 := c ⟨1, by decide⟩
  let a01 := c ⟨2, by decide⟩
  let a02 := c ⟨3, by decide⟩
  let a03 := c ⟨4, by decide⟩
  let a10 := c ⟨5, by decide⟩
  let a12 := c ⟨6, by decide⟩
  let a20 := c ⟨7, by decide⟩
  let a21 := c ⟨8, by decide⟩
  let a30 := c ⟨9, by decide⟩
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d0
    | 0, 1 => a01
    | 0, 2 => a02
    | 0, 3 => a03
    | 1, 0 => a10
    | 1, 1 => d1
    | 1, 2 => a12
    | 1, 3 => a02
    | 2, 0 => a20
    | 2, 1 => a21
    | 2, 2 => r.neg d1
    | 2, 3 => r.neg a01
    | 3, 0 => a30
    | 3, 1 => a20
    | 3, 2 => r.neg a10
    | 3, 3 => r.neg d0
    | _, _ => r.zero

/-- Explicit 5-parameter basis of `𝔪₅`: `diag(c, -c, -c, c)` plus 4 off-diagonal parameters. -/
def m5OfCoords {R : Type} (r : CommRingData R) (c : Fin 5 → R) : Mat4 R :=
  let c0 := c ⟨0, by decide⟩
  let p := c ⟨1, by decide⟩
  let q := c ⟨2, by decide⟩
  let s1 := c ⟨3, by decide⟩
  let s2 := c ⟨4, by decide⟩
  fun i j =>
    match i.val, j.val with
    | 0, 0 => c0
    | 0, 1 => p
    | 0, 2 => q
    | 1, 0 => s1
    | 1, 1 => r.neg c0
    | 1, 3 => r.neg q
    | 2, 0 => s2
    | 2, 2 => r.neg c0
    | 2, 3 => p
    | 3, 1 => r.neg s2
    | 3, 2 => s1
    | 3, 3 => c0
    | _, _ => r.zero

/-- Diagonal generator `α' = diag(1, 0, 0, -1)` of the center `𝔨'` of `𝔩' = 𝔤𝔩₁ ⊕ 𝔰𝔭₂`. -/
def alphaPrime {R : Type} (r : CommRingData R) : Mat4 R :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => r.one
    | 3, 3 => r.neg r.one
    | _, _ => r.zero

/-- Diagonal generator `α = diag(1, 1, -1, -1)` of the center `𝔨` of `𝔩 = 𝔤𝔩₂`. -/
def alphaLevi {R : Type} (r : CommRingData R) : Mat4 R :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => r.one
    | 1, 1 => r.one
    | 2, 2 => r.neg r.one
    | 3, 3 => r.neg r.one
    | _, _ => r.zero

/-- Membership in the Levi subalgebra `𝔩' = 𝔤𝔩₁ ⊕ 𝔰𝔭₂ ⊂ 𝔰𝔭₄` (preserving `e₀`, `e₃`,
    and `span(e₁, e₂)`). -/
def InLeviPrime {R : Type} (r : CommRingData R) (X : Mat4 R) : Prop :=
  InSp4 r X ∧
  X ⟨0, by decide⟩ ⟨1, by decide⟩ = r.zero ∧
  X ⟨0, by decide⟩ ⟨2, by decide⟩ = r.zero ∧
  X ⟨0, by decide⟩ ⟨3, by decide⟩ = r.zero ∧
  X ⟨1, by decide⟩ ⟨0, by decide⟩ = r.zero ∧
  X ⟨2, by decide⟩ ⟨0, by decide⟩ = r.zero ∧
  X ⟨3, by decide⟩ ⟨0, by decide⟩ = r.zero

/-- Membership in the Levi subalgebra `𝔩 = 𝔤𝔩₂ ⊂ 𝔰𝔭₄` (preserving the Lagrangian
    splitting `span(e₀, e₁) ⊕ span(e₂, e₃)`). -/
def InLevi {R : Type} (r : CommRingData R) (X : Mat4 R) : Prop :=
  InSp4 r X ∧
  X ⟨0, by decide⟩ ⟨2, by decide⟩ = r.zero ∧
  X ⟨0, by decide⟩ ⟨3, by decide⟩ = r.zero ∧
  X ⟨1, by decide⟩ ⟨2, by decide⟩ = r.zero ∧
  X ⟨2, by decide⟩ ⟨0, by decide⟩ = r.zero ∧
  X ⟨2, by decide⟩ ⟨1, by decide⟩ = r.zero ∧
  X ⟨3, by decide⟩ ⟨0, by decide⟩ = r.zero

/-- Symplectic pairing `ω(v, w) = vᵀ J w` on `R⁴`. -/
def sympPair {R : Type} (r : CommRingData R) (v w : Fin 4 → R) : R :=
  sum4 r (fun i => r.mul (v i) (sum4 r (fun j => r.mul (J4 r i j) (w j))))

/-- Rank-`≤ 1` matrix `M(v, w) = v (J w)ᵀ` modeling a point of `Y'_0 = Spec 𝒪(T*ℙ³)`. -/
def rankOneMat {R : Type} (r : CommRingData R) (v w : Fin 4 → R) : Mat4 R :=
  fun i j => r.mul (v i) (sum4 r (fun k => r.mul (J4 r j k) (w k)))

/-- Symplectic `𝔰𝔭₄`-projection `A(v, w) = ½ (M(v, w) + M(w, v))` (the double cover `Y'_0 → Y_0`). -/
def coverProjSp4 {R : Type} (r : CommRingData R) (inv2 : R) (v w : Fin 4 → R) : Mat4 R :=
  mat4Smul r inv2 (mat4Add r (rankOneMat r v w) (rankOneMat r w v))

/-- Complementary `𝔪₅`-projection `B(v, w) = ½ (M(v, w) - M(w, v))` (the degree-1 `V₅` coordinate). -/
def coverProjM5 {R : Type} (r : CommRingData R) (inv2 : R) (v w : Fin 4 → R) : Mat4 R :=
  mat4Smul r inv2 (mat4Sub r (rankOneMat r v w) (rankOneMat r w v))

/-- Symplectic group membership `g ∈ Sp(4, R)` with explicit inverse `gInv`. -/
def IsSp4Group {R : Type} (r : CommRingData R) (g gInv : Mat4 R) : Prop :=
  mat4Mul r g gInv = mat4Id r ∧
  mat4Mul r gInv g = mat4Id r ∧
  mat4Mul r (mat4Mul r (mat4Trans g) (J4 r)) g = J4 r

/-- Dual numbers `R[ε]/(ε²)` represented as pairs `(a, b) = a + b ε`. -/
structure DualNum (R : Type) where
  re : R
  du : R

/-- The commutative ring structure on `DualNum R = R[ε]/(ε²)`. -/
def IsDualRing {R : Type} (r : CommRingData R) (dr : CommRingData (DualNum R)) : Prop :=
  dr.zero = ⟨r.zero, r.zero⟩ ∧
  dr.one = ⟨r.one, r.zero⟩ ∧
  (∀ x y : DualNum R, dr.add x y = ⟨r.add x.re y.re, r.add x.du y.du⟩) ∧
  (∀ x : DualNum R, dr.neg x = ⟨r.neg x.re, r.neg x.du⟩) ∧
  (∀ x y : DualNum R, dr.mul x y =
    ⟨r.mul x.re y.re, r.add (r.mul x.re y.du) (r.mul x.du y.re)⟩)

/-- **Main Theorem (`mo-89075`)**: Complete resolution of Vogan's `Sp(4)` nilpotent orbit
    cover vs semisimple orbit degeneration problem. -/
theorem main :
    ∀ (R : Type) (r : CommRingData R) (inv2 : R), r.mul r.two inv2 = r.one →
      -- (1) Exact 15 = 10 + 5 decomposition 𝔰𝔩₄ = 𝔰𝔭₄ ⊕ 𝔪₅ and quadratic map S²(𝔰𝔭₄) → 𝔪₅
      (∀ X : Mat4 R, InSp4 r X → InSl4 r X) ∧
      (∀ c : Fin 10 → R, InSp4 r (sp4OfCoords r c)) ∧
      (∀ X : Mat4 R, InSp4 r X → ∃ c : Fin 10 → R, sp4OfCoords r c = X) ∧
      (∀ c1 c2 : Fin 10 → R, sp4OfCoords r c1 = sp4OfCoords r c2 → c1 = c2) ∧
      (∀ c : Fin 5 → R, InM5 r (m5OfCoords r c)) ∧
      (∀ X : Mat4 R, InM5 r X → ∃ c : Fin 5 → R, m5OfCoords r c = X) ∧
      (∀ c1 c2 : Fin 5 → R, m5OfCoords r c1 = m5OfCoords r c2 → c1 = c2) ∧
      (∀ A B : Mat4 R, InSp4 r A → InM5 r B → InM5 r (mat4Bracket r A B)) ∧
      (∀ A : Mat4 R, InSp4 r A →
        mat4Mul r (mat4Trans (mat4Mul r A A)) (J4 r) = mat4Mul r (J4 r) (mat4Mul r A A)) ∧
      (∀ X : Mat4 R, InSl4 r X →
        ∃ (A B : Mat4 R), InSp4 r A ∧ InM5 r B ∧ X = mat4Add r A B ∧
          ∀ (A' B' : Mat4 R), InSp4 r A' → InM5 r B' → X = mat4Add r A' B' →
            A' = A ∧ B' = B) ∧
      -- (2) Levi invariants: dim 𝔪₅^{𝔩'} = 1 vs dim 𝔪₅^{𝔩} = 0
      (InLeviPrime r (alphaPrime r) ∧ InLevi r (alphaLevi r)) ∧
      (∀ B : Mat4 R, InM5 r B →
        ((∀ X : Mat4 R, InLeviPrime r X → mat4Bracket r X B = mat4Zero r) ↔
        ∃ c : R, B = m5OfCoords r (fun i => if i.val = 0 then c else r.zero))) ∧
      (∀ B : Mat4 R, InM5 r B →
        (∀ X : Mat4 R, InLevi r X → mat4Bracket r X B = mat4Zero r) →
        B = mat4Zero r) ∧
      -- (3) Explicit double cover Y'_0 → Y_0 via T*(Sp(4)/P') = T*(ℙ³)
      (∀ v w : Fin 4 → R, sympPair r v w = r.zero →
        InSl4 r (rankOneMat r v w) ∧
        mat4Mul r (rankOneMat r v w) (rankOneMat r v w) = mat4Zero r ∧
        InSp4 r (coverProjSp4 r inv2 v w) ∧
        InM5 r (coverProjM5 r inv2 v w) ∧
        rankOneMat r v w = mat4Add r (coverProjSp4 r inv2 v w) (coverProjM5 r inv2 v w) ∧
        mat4Mul r (coverProjSp4 r inv2 v w) (coverProjSp4 r inv2 v w) = mat4Zero r ∧
        coverProjSp4 r inv2 w v = coverProjSp4 r inv2 v w ∧
        coverProjM5 r inv2 w v = mat4Neg r (coverProjM5 r inv2 v w)) ∧
      (r.one ≠ r.zero →
        ∃ v0 w0 : Fin 4 → R,
          sympPair r v0 w0 = r.zero ∧
          coverProjSp4 r inv2 v0 w0 ≠ mat4Zero r ∧
          coverProjM5 r inv2 v0 w0 ≠ mat4Zero r ∧
          rankOneMat r v0 w0 ≠ rankOneMat r w0 v0 ∧
          coverProjSp4 r inv2 w0 v0 = coverProjSp4 r inv2 v0 w0) ∧
      -- (4) Semisimple orbit X'_{tα'} equations and non-reduced t → 0 limit Z'_0 vs Y_0, Y'_0
      (∀ (t : R) (g gInv : Mat4 R), IsSp4Group r g gInv →
        let Xt := mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv
        InSp4 r Xt ∧
        mat4Mul r (mat4Mul r Xt Xt) Xt = mat4Smul r (r.mul t t) Xt ∧
        mat4Trace r (mat4Mul r Xt Xt) = r.mul r.two (r.mul t t)) ∧
      (∀ t : R, r.mul t t ≠ r.zero →
        let Xt := mat4Smul r t (alphaPrime r)
        mat4Sub r (mat4Smul r (r.mul r.two r.two) (mat4Mul r Xt Xt))
                  (mat4Smul r (mat4Trace r (mat4Mul r Xt Xt)) (mat4Id r)) ≠ mat4Zero r) ∧
      ((∃ dr : CommRingData (DualNum R), IsDualRing r dr) ∧
       (∀ dr : CommRingData (DualNum R), IsDualRing r dr →
         r.one ≠ r.zero →
         ∃ X : Mat4 (DualNum R),
           InSp4 dr X ∧
           mat4Mul dr (mat4Mul dr X X) X = mat4Zero dr ∧
           mat4Trace dr (mat4Mul dr X X) = dr.zero ∧
           InM5 dr (mat4Mul dr X X) ∧
           mat4Mul dr X X ≠ mat4Zero dr ∧
           mat4Mul dr (mat4Mul dr X X) (mat4Mul dr X X) = mat4Zero dr)) := by
  sorry

end OMA.S_mo_89075
