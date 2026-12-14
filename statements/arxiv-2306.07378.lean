import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Isomonodromic and isospectral deformations of meromorphic connections: the `sl₂(ℂ)` case (arxiv-2306.07378)

We formalize the concrete `sl₂(ℂ)` matrix-connection, Lax-pair, and Darboux symplectic
structures underlying the bridge between geometric gauge, oper gauge, isomonodromic
deformations, and isospectral deformations:

1. **Explicit Geometric-to-Oper Gauge Transformation**: Given a meromorphic `sl₂(ℂ)`
   connection `L(z) = [[a(z), β(z)²], [c(z), -a(z)]]` (`β(z) ≠ 0`) in geometric gauge,
   the explicit `SL₂(ℂ)` gauge matrix `G(z)` with `det G(z) = 1` transforms `L` via
   `L̃ = G L G⁻¹ + G' G⁻¹` into oper (companion) gauge `[[0, 1], [U(z), 0]]` with the
   explicit oper potential
   `U = a² + β² c + a' - 2 a β'/β + 2 (β')²/β² - β''/β`.
2. **Zero-Curvature Covariance & Isospectral Lax Conservation**: For any `SL₂(ℂ)` gauge
   matrix `G` with inverse `G⁻¹`, the zero-curvature tensor transforms covariantly as
   `∂_t L̃ - ∂_z M̃ + [L̃, M̃] = G (∂_t L - ∂_z M + [L, M]) G⁻¹`; and along any
   differentiable `sl₂(ℂ)` Lax flow `L'(t) = [M(t), L(t)]`, the spectral invariant
   `P₂(t) = -det L(t)` has identically zero derivative.
3. **Kirillov–Kostant–Souriau Lie–Poisson Bracket in Darboux Coordinates**: Representing
   `L ∈ sl₂(ℂ)` in geometric Darboux coordinates `(q, p)` (`q ≠ 0`) via
   `a = -q p`, `b = q`, `c = (H - q² p²) / q` reproduces the exact `sl₂(ℂ)` Lie–Poisson
   brackets `{a, b} = b`, `{a, c} = -c`, `{b, c} = 2 a` with Casimir `a² + b c = H`.
4. **Spectral Curve & Canonical Transformation to Isospectral Darboux Coordinates**:
   Every `L ∈ sl₂(ℂ)` obeys `L² = (-det L) I₂`, and the explicit Darboux transformation
   `(q, p) ↦ (Q, P) = (-p / α, p² + α q)` (`α ≠ 0`) has unit Poisson bracket `{Q, P} = 1`,
   identifies the spectral invariant `-det L(q, p)` with `P`, and conjugates Hamilton's
   evolution `q' = 2 p, p' = -α` equivalently to the isospectral flow `Q' = 1, P' = 0`.
-/

namespace OMA.S_arxiv_2306_07378

/-- Concrete `2 × 2` complex matrix represented as a 4-tuple `(m₁₁, m₁₂, m₂₁, m₂₂)`. -/
abbrev Mat2 := ℂ × ℂ × ℂ × ℂ

/-- Identity `2 × 2` matrix. -/
def matOne : Mat2 := (1, 0, 0, 1)

/-- Matrix addition on `Mat2`. -/
def matAdd (A B : Mat2) : Mat2 :=
  (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2)

/-- Matrix subtraction on `Mat2`. -/
def matSub (A B : Mat2) : Mat2 :=
  (A.1 - B.1, A.2.1 - B.2.1, A.2.2.1 - B.2.2.1, A.2.2.2 - B.2.2.2)

/-- Scalar multiplication on `Mat2`. -/
def matSmul (s : ℂ) (A : Mat2) : Mat2 :=
  (s * A.1, s * A.2.1, s * A.2.2.1, s * A.2.2.2)

/-- Matrix multiplication on `Mat2`. -/
def matMul (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

/-- Matrix commutator `[A, B] = A B - B A` on `Mat2`. -/
def matComm (A B : Mat2) : Mat2 :=
  matSub (matMul A B) (matMul B A)

/-- Determinant of a `2 × 2` matrix. -/
def matDet (A : Mat2) : ℂ :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- Adjugate (inverse for `SL₂(ℂ)`) of a `2 × 2` matrix. -/
def matAdj (A : Mat2) : Mat2 :=
  (A.2.2.2, -A.2.1, -A.2.2.1, A.1)

/-- Traceless `sl₂(ℂ)` matrix `[[a, b], [c, -a]]`. -/
def sl2 (a b c : ℂ) : Mat2 :=
  (a, b, c, -a)

/-- Oper (companion) gauge `sl₂(ℂ)` matrix `[[0, 1], [U, 0]]`. -/
def operMat (U : ℂ) : Mat2 :=
  (0, 1, U, 0)

/-- Entrywise derivative of a `Mat2`-valued function of a complex variable. -/
noncomputable def matDeriv (F : ℂ → Mat2) (z : ℂ) : Mat2 :=
  (deriv (fun w => (F w).1) z, deriv (fun w => (F w).2.1) z,
   deriv (fun w => (F w).2.2.1) z, deriv (fun w => (F w).2.2.2) z)

/-- Explicit `SL₂(ℂ)` gauge matrix sending geometric gauge `sl2 a (β²) c` to oper gauge. -/
noncomputable def operGauge (a β : ℂ → ℂ) (z : ℂ) : Mat2 :=
  ((β z)⁻¹, 0, (a z - deriv β z / β z) / β z, β z)

/-- Explicit oper potential `U(z)` produced by `operGauge`. -/
noncomputable def operPotential (a β c : ℂ → ℂ) (z : ℂ) : ℂ :=
  a z ^ 2 + β z ^ 2 * c z + deriv a z - 2 * a z * deriv β z / β z +
    2 * (deriv β z) ^ 2 / (β z) ^ 2 - deriv (deriv β) z / β z

/-- Canonical Poisson bracket `{f, g} = (∂f/∂q)(∂g/∂p) - (∂f/∂p)(∂g/∂q)` at `(q, p)`. -/
noncomputable def poissonBracket (f g : ℂ → ℂ → ℂ) (q p : ℂ) : ℂ :=
  deriv (fun x => f x p) q * deriv (fun y => g q y) p -
    deriv (fun y => f q y) p * deriv (fun x => g x p) q

/-- Main theorem (arxiv-2306.07378): Explicit `sl₂(ℂ)` geometric-to-oper gauge transformation,
zero-curvature covariance, isospectral Lax conservation, and Darboux symplectic bridge. -/
theorem main :
    -- Part 1: Explicit SL₂(ℂ) gauge transformation from geometric gauge to oper gauge
    (∀ (a β c : ℂ → ℂ) (z : ℂ),
      β z ≠ 0 →
      DifferentiableAt ℂ a z →
      DifferentiableAt ℂ β z →
      DifferentiableAt ℂ (deriv β) z →
      matDet (operGauge a β z) = 1 ∧
      matAdd (matMul (matMul (operGauge a β z) (sl2 (a z) (β z ^ 2) (c z)))
          (matAdj (operGauge a β z)))
        (matMul (matDeriv (operGauge a β) z) (matAdj (operGauge a β z))) =
        operMat (operPotential a β c z)) ∧
    -- Part 2: Zero-curvature gauge covariance & isospectral conservation of `-det L`
    (∀ (G Gz Gt Gzt L Lt M Mz : Mat2),
      matDet G = 1 →
      let Ginv := matAdj G
      let Ltilde := matAdd (matMul (matMul G L) Ginv) (matMul Gz Ginv)
      let Mtilde := matAdd (matMul (matMul G M) Ginv) (matMul Gt Ginv)
      let dGinv_t := matSmul (-1) (matMul (matMul Ginv Gt) Ginv)
      let dGinv_z := matSmul (-1) (matMul (matMul Ginv Gz) Ginv)
      let Ltilde_t := matAdd
        (matAdd (matAdd (matMul (matMul Gt L) Ginv) (matMul (matMul G Lt) Ginv))
          (matMul (matMul G L) dGinv_t))
        (matAdd (matMul Gzt Ginv) (matMul Gz dGinv_t))
      let Mtilde_z := matAdd
        (matAdd (matAdd (matMul (matMul Gz M) Ginv) (matMul (matMul G Mz) Ginv))
          (matMul (matMul G M) dGinv_z))
        (matAdd (matMul Gzt Ginv) (matMul Gt dGinv_z))
      matAdd (matSub Ltilde_t Mtilde_z) (matComm Ltilde Mtilde) =
        matMul (matMul G (matAdd (matSub Lt Mz) (matComm L M))) Ginv) ∧
    (∀ (a b c m₁ m₂ m₃ : ℂ → ℂ) (t : ℂ),
      DifferentiableAt ℂ a t →
      DifferentiableAt ℂ b t →
      DifferentiableAt ℂ c t →
      matDeriv (fun s => sl2 (a s) (b s) (c s)) t =
        matComm (sl2 (m₁ t) (m₂ t) (m₃ t)) (sl2 (a t) (b t) (c t)) →
      deriv (fun s => -matDet (sl2 (a s) (b s) (c s))) t = 0) ∧
    -- Part 3: Kirillov–Kostant–Souriau Lie–Poisson bracket on sl₂(ℂ)* in Darboux coordinates
    (∀ (H q p : ℂ),
      q ≠ 0 →
      let af : ℂ → ℂ → ℂ := fun x y => -x * y
      let bf : ℂ → ℂ → ℂ := fun x _ => x
      let cf : ℂ → ℂ → ℂ := fun x y => (H - x ^ 2 * y ^ 2) / x
      poissonBracket af bf q p = bf q p ∧
      poissonBracket af cf q p = -cf q p ∧
      poissonBracket bf cf q p = 2 * af q p ∧
      af q p ^ 2 + bf q p * cf q p = H) ∧
    -- Part 4: Spectral curve Cayley–Hamilton identity & canonical Darboux bridge to isospectral flow
    (∀ (a b c : ℂ),
      matMul (sl2 a b c) (sl2 a b c) = matSmul (-matDet (sl2 a b c)) matOne) ∧
    (∀ (α : ℂ) (q p : ℂ → ℂ) (t : ℂ),
      α ≠ 0 →
      DifferentiableAt ℂ q t →
      DifferentiableAt ℂ p t →
      let Qf : ℂ → ℂ → ℂ := fun _ y => -y / α
      let Pf : ℂ → ℂ → ℂ := fun x y => y ^ 2 + α * x
      poissonBracket Qf Pf (q t) (p t) = 1 ∧
      -matDet (sl2 (p t) 1 (α * q t)) = Pf (q t) (p t) ∧
      ((deriv q t = 2 * p t ∧ deriv p t = -α) ↔
        (deriv (fun s => Qf (q s) (p s)) t = 1 ∧
         deriv (fun s => Pf (q s) (p s)) t = 0))) := by
  sorry

end OMA.S_arxiv_2306_07378
