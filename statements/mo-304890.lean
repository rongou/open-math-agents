import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

/-!
# MathOverflow 304890: Smoothness of the Branch Divisor of a Finite Morphism of Smooth Surfaces

Does a finite morphism `f : X → Y` of smooth projective surfaces over a field `k` of characteristic
`0` necessarily have a smooth branch divisor `B ⊂ Y`?

The answer is **no** in characteristic `0` as well (despite the fact that smooth double covers in
characteristic `0` always have smooth branch divisors, unlike the characteristic-`2` del Pezzo
double cover `w² + xyw = f(x, y, z)`). We formalize:

1. **Global projective counterexample** (`f : ℙ² → ℙ²`, `[x₀ : x₁ : x₂] ↦ [x₀² : x₁² : x₂²]`):
   well-defined homogeneous morphism of smooth projective surfaces, injective and finite
   (`Module.Finite`) on every standard affine chart, with Jacobian determinant `4 u v`,
   branch divisor `V₊(y₀ y₁ y₂)` (`V(XY)` on each chart), which is singular (nodal, Hessian
   determinant `-1`) at the three coordinate points.
2. **Irreducible cuspidal counterexample** (the `S₃`-invariant Vieta quotient `𝔸² → 𝔸²` on
   `x₀ + x₁ + x₂ = 0`): `S₃`-invariant, injective and finite (`Module.Finite`), with Jacobian
   determinant equal to the Vandermonde product `(2u + v)(u + 2v)(u - v)`, whose square is the
   pullback of `- (4p³ + 27q²)`, yielding an **irreducible** yet **cuspidally singular** branch
   curve `4p³ + 27q² = 0` (vanishing gradient and vanishing Hessian determinant at `(0, 0)`).
3. **Characteristic-0 double cover criterion vs. characteristic-2 del Pezzo contrast**:
   in characteristic `0`, `W² - g(X, Y) = 0` is smooth at `(a, b, 0)` iff `g(X, Y) = 0` is smooth
   at `(a, b)`; over `ZMod 2`, `W² + XYW - (X + Y⁴ + 1) = 0` is smooth at `(0, 0, 1)` while its
   branch curve `XY = 0` is singular at `(0, 0)`.
-/

namespace OMA.S_mo_304890

section Definitions

variable {k : Type*} [CommRing k]

/-- A plane curve `V(g) ⊂ 𝔸²_k` is smooth at `p` if `g(p) = 0` and its Jacobian gradient
`(∂g/∂X₀, ∂g/∂X₁)` does not vanish at `p`. -/
def isSmoothCurveAt (g : MvPolynomial (Fin 2) k) (p : Fin 2 → k) : Prop :=
  MvPolynomial.eval p g = 0 ∧
    (MvPolynomial.eval p (MvPolynomial.pderiv 0 g) ≠ 0 ∨
      MvPolynomial.eval p (MvPolynomial.pderiv 1 g) ≠ 0)

/-- A plane curve `V(g) ⊂ 𝔸²_k` is singular at `p` if `g` and both partial derivatives vanish
at `p`. -/
def isSingularCurveAt (g : MvPolynomial (Fin 2) k) (p : Fin 2 → k) : Prop :=
  MvPolynomial.eval p g = 0 ∧
    MvPolynomial.eval p (MvPolynomial.pderiv 0 g) = 0 ∧
    MvPolynomial.eval p (MvPolynomial.pderiv 1 g) = 0

/-- A hypersurface `V(F) ⊂ 𝔸³_k` is smooth at `p` if `F(p) = 0` and its gradient does not vanish
at `p`. -/
def isSmoothSurfaceAt (F : MvPolynomial (Fin 3) k) (p : Fin 3 → k) : Prop :=
  MvPolynomial.eval p F = 0 ∧
    (MvPolynomial.eval p (MvPolynomial.pderiv 0 F) ≠ 0 ∨
      MvPolynomial.eval p (MvPolynomial.pderiv 1 F) ≠ 0 ∨
      MvPolynomial.eval p (MvPolynomial.pderiv 2 F) ≠ 0)

/-- The `2 × 2` Jacobian matrix of a polynomial endomorphism `f : 𝔸²_k → 𝔸²_k`. -/
noncomputable def jacobianMatrix (f : Fin 2 → MvPolynomial (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  fun i j => MvPolynomial.pderiv j (f i)

/-- The `2 × 2` Hessian matrix of a polynomial `g ∈ k[X₀, X₁]`. -/
noncomputable def hessianMatrix (g : MvPolynomial (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  fun i j => MvPolynomial.pderiv i (MvPolynomial.pderiv j g)

/-- Homogeneous coordinates for the degree-`2` morphism `f : ℙ²_k → ℙ²_k`,
`[x₀ : x₁ : x₂] ↦ [x₀² : x₁² : x₂²]`. -/
def sqProjMap (x : Fin 3 → k) : Fin 3 → k :=
  fun i => (x i) ^ 2

/-- Affine chart representation `(u, v) ↦ (u², v²)` of `f : ℙ²_k → ℙ²_k`. -/
noncomputable def sqAffineMap : Fin 2 → MvPolynomial (Fin 2) k :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]

/-- The pullback `k`-algebra homomorphism `k[X, Y] → k[u, v]`, `X ↦ u²`, `Y ↦ v²`. -/
noncomputable def sqCoverHom : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval sqAffineMap

/-- The affine branch curve equation `XY = 0` of the squaring cover on each standard chart. -/
noncomputable def sqBranchPoly : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1

/-- The `S₃`-invariant Vieta morphism `(u, v) ↦ (-(u² + uv + v²), -uv(u + v))` on the trace-zero
plane `x₀ + x₁ + x₂ = 0`. -/
noncomputable def vietaAffineMap : Fin 2 → MvPolynomial (Fin 2) k :=
  ![-(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2),
    -(MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1))]

/-- The pullback `k`-algebra homomorphism `k[p, q] → k[u, v]` for the Vieta morphism. -/
noncomputable def vietaCoverHom : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval vietaAffineMap

/-- The cuspidal cubic branch curve equation `4p³ + 27q² = 0` of the `S₃`-quotient morphism. -/
noncomputable def cuspBranchPoly : MvPolynomial (Fin 2) k :=
  4 * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2

/-- The double cover hypersurface `W² - g(X, Y) = 0` in `𝔸³_k`. -/
noncomputable def doubleCoverPoly (g : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 2 ^ 2 - MvPolynomial.rename Fin.castSucc g

/-- The characteristic-`2` del Pezzo double cover `W² + XYW - (X + Y⁴ + 1) = 0` over `ZMod 2`. -/
noncomputable def delPezzoChar2Poly : MvPolynomial (Fin 3) (ZMod 2) :=
  MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 4 + 1)

end Definitions

/-- Over any field `k` of characteristic `0`, the branch divisor of a finite morphism of smooth
projective surfaces need not be smooth:
1. The global degree-`4` morphism `f : ℙ²_k → ℙ²_k`, `[x₀ : x₁ : x₂] ↦ [x₀² : x₁² : x₂²]` is
   basepoint-free, homogeneous of degree `2`, injective and finite on every standard affine chart,
   with Jacobian determinant `4uv`, exact chartwise branch curve `V(XY)`, and a nodal singularity
   at `(0, 0)` (Hessian determinant `-1`).
2. The `S₃`-invariant Vieta morphism `𝔸²_k → 𝔸²_k` is `S₃`-invariant on `x₀ + x₁ + x₂ = 0`,
   injective and finite, has Jacobian determinant `(2u + v)(u + 2v)(u - v)` whose square is
   `-vietaCoverHom (4p³ + 27q²)`, and its branch curve `4p³ + 27q² = 0` is irreducible yet
   cuspidally singular at `(0, 0)` (vanishing gradient and vanishing Hessian determinant).
3. In contrast, a degree-`2` cover `W² - g(X, Y) = 0` in characteristic `0` is smooth at `(a, b, 0)`
   iff its branch curve `g(X, Y) = 0` is smooth at `(a, b)`, whereas over `ZMod 2` the del Pezzo
   cover `W² + XYW - (X + Y⁴ + 1) = 0` is smooth at `(0, 0, 1)` despite its singular branch curve
   `XY = 0`. -/
theorem main :
    (∀ (k : Type*) [Field k] [CharZero k],
      -- (1) Global projective squaring cover ℙ²_k → ℙ²_k
      ((∀ x : Fin 3 → k, sqProjMap x = 0 → x = 0) ∧
       (∀ (c : k) (x : Fin 3 → k),
          sqProjMap (fun i => c * x i) = fun i => c ^ 2 * sqProjMap x i) ∧
       Function.Injective (sqCoverHom (k := k)) ∧
       @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
         (sqCoverHom (k := k)).toRingHom.toAlgebra.toModule ∧
       (jacobianMatrix (sqAffineMap (k := k))).det =
         4 * MvPolynomial.X 0 * MvPolynomial.X 1 ∧
       (∀ p : Fin 2 → k,
          MvPolynomial.eval p (jacobianMatrix (sqAffineMap (k := k))).det = 0 ↔
            MvPolynomial.eval (fun i => MvPolynomial.eval p (sqAffineMap i))
              (sqBranchPoly (k := k)) = 0) ∧
       isSingularCurveAt (sqBranchPoly (k := k)) (fun _ => 0) ∧
       (hessianMatrix (sqBranchPoly (k := k))).det = -1) ∧
      -- (2) Irreducible cuspidal S₃-quotient / Vieta morphism 𝔸²_k → 𝔸²_k
      ((∀ (x : Fin 3 → k), x 0 + x 1 + x 2 = 0 → ∀ σ : Equiv.Perm (Fin 3),
          (fun i => MvPolynomial.eval ![x (σ 0), x (σ 1)] (vietaAffineMap i)) =
          (fun i => MvPolynomial.eval ![x 0, x 1] (vietaAffineMap i))) ∧
       Function.Injective (vietaCoverHom (k := k)) ∧
       @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
         (vietaCoverHom (k := k)).toRingHom.toAlgebra.toModule ∧
       (jacobianMatrix (vietaAffineMap (k := k))).det =
         (2 * MvPolynomial.X 0 + MvPolynomial.X 1) *
         (MvPolynomial.X 0 + 2 * MvPolynomial.X 1) *
         (MvPolynomial.X 0 - MvPolynomial.X 1) ∧
       ((jacobianMatrix (vietaAffineMap (k := k))).det) ^ 2 =
         -(vietaCoverHom (cuspBranchPoly (k := k))) ∧
       Irreducible (cuspBranchPoly (k := k)) ∧
       isSingularCurveAt (cuspBranchPoly (k := k)) (fun _ => 0) ∧
       MvPolynomial.eval (fun _ => 0) (hessianMatrix (cuspBranchPoly (k := k))).det = 0) ∧
      -- (3a) Characteristic-0 double cover smoothness equivalence
      (∀ (g : MvPolynomial (Fin 2) k) (a b : k),
        isSmoothSurfaceAt (doubleCoverPoly g) ![a, b, 0] ↔ isSmoothCurveAt g ![a, b])) ∧
    -- (3b) Characteristic-2 del Pezzo contrast
    (isSmoothSurfaceAt delPezzoChar2Poly ![0, 0, 1] ∧
      isSingularCurveAt (sqBranchPoly (k := ZMod 2)) (fun _ => 0)) := by
  sorry

end OMA.S_mo_304890
