import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

/-!
# Reality of $\mathfrak{sl}_2(\mathbb{C})$ $\lambda$-connections on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$ (MathOverflow 475797)

This formalization solves the algebraic system, gauge symmetry, antipodal reality condition,
and $\lambda = 0$ residue problem posed in MathOverflow 475797 for a family of simple-pole
$\mathfrak{sl}_2(\mathbb{C})$-connections
$$\nabla^\lambda = d + A_0(\lambda)\frac{dz}{z} + A_1(\lambda)\frac{dz}{z-1}, \qquad
A_0(\lambda) = \begin{pmatrix} \alpha(\lambda) & 0 \\ 0 & -\alpha(\lambda) \end{pmatrix}, \quad
A_1(\lambda) = \begin{pmatrix} \beta(\lambda) & \gamma(\lambda) \\ \delta(\lambda) & -\beta(\lambda) \end{pmatrix}:$$

1. **Exact solution of the spectral determinant system**: Interpreting the OP's equations as
   $-\det(A_0) = \alpha^2$, $-\det(A_1) = \beta^2 + \delta\gamma = B^2$, and
   $-\det(A_0 + A_1) = (\alpha + \beta)^2 + \delta\gamma = C^2$, for $\alpha \neq 0$ the system
   holds iff $\beta = (C^2 - B^2 - \alpha^2)/(2\alpha)$ and
   $\delta\gamma = -(\alpha+B+C)(\alpha+B-C)(\alpha-B+C)(\alpha-B-C)/(4\alpha^2)$.
2. **Diagonal gauge freedom**: Conjugation by $D(u) = \mathrm{diag}(u, u^{-1})$ ($u \in \mathbb{C}^*$)
   fixes $A_0$, $\beta$, and $\delta\gamma$ while scaling $(\gamma, \delta) \mapsto (u^2\gamma, u^{-2}\delta)$.
3. **Antipodal reality ($\sigma(\lambda) = -\bar\lambda^{-1}$)**:
   - A scalar simple-pole Laurent polynomial $f(\lambda) = f_{-1}\lambda^{-1} + f_0 + f_1\lambda$
     satisfies $f(\lambda) = \overline{f(\sigma(\lambda))}$ on $\mathbb{C}^*$ iff
     $f_1 = -\overline{f_{-1}}$ and $\overline{f_0} = f_0$.
   - A traceless $\mathfrak{sl}_2(\mathbb{C})$-valued simple-pole Laurent polynomial
     $A(\lambda) = \lambda^{-1} X + Y + \lambda Z$ satisfies the $\mathrm{SU}(2)$ gauge-reality
     condition $J \overline{A(\sigma(\lambda))} J^{-1} = A(\lambda)$ on $\mathbb{C}^*$ iff
     $Z = X^\dagger$ and $Y = -Y^\dagger$.
4. **Explicit $\lambda = 0$ residue**: For any simple-pole Laurent polynomial solution on
   $\mathbb{C}^*$ with $a_{-1} \neq 0$, the residue matrix at $\lambda = 0$ satisfies
   $\beta_{-1} = (c_{-1}^2 - b_{-1}^2 - a_{-1}^2)/(2 a_{-1})$ and
   $\delta_{-1}\gamma_{-1} = b_{-1}^2 - \beta_{-1}^2$.
-/

namespace OMA.S_mo_475797

noncomputable section

/-- Diagonal traceless matrix `diag(α, -α) ∈ sl(2, ℂ)`. -/
def diagSl2 (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α, 0; 0, -α]

/-- General traceless matrix `[[β, γ], [δ, -β]] ∈ sl(2, ℂ)`. -/
def sl2Matrix (β γ δ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![β, γ; δ, -β]

/-- Diagonal `SL(2, ℂ)` gauge transformation `diag(u, u⁻¹)`. -/
def diagGauge (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u, 0; 0, u⁻¹]

/-- The standard `SU(2)` structure matrix `J = [[0, -1], [1, 0]]`. -/
def JMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

/-- Inverse of `JMat`, namely `J⁻¹ = [[0, 1], [-1, 0]]`. -/
def JMatInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Entrywise complex conjugation of a `2 × 2` complex matrix. -/
def conjMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map (starRingEnd ℂ)

/-- Antipodal involution `σ(λ) = -conj(λ)⁻¹` on `ℂ*`. -/
def antipodal (lam : ℂ) : ℂ :=
  -(starRingEnd ℂ lam)⁻¹

/-- A scalar simple-pole Laurent polynomial `c_{-1} λ⁻¹ + c₀ + c₁ λ`. -/
structure SimpleLaurent where
  /-- Coefficient of `λ⁻¹` (residue at `λ = 0`). -/
  cNeg1 : ℂ
  /-- Constant coefficient. -/
  c0 : ℂ
  /-- Coefficient of `λ`. -/
  c1 : ℂ

/-- Evaluation of a `SimpleLaurent` polynomial at `λ ∈ ℂ*`. -/
def SimpleLaurent.eval (f : SimpleLaurent) (lam : ℂ) : ℂ :=
  f.cNeg1 * lam⁻¹ + f.c0 + f.c1 * lam

/-- A `2 × 2` matrix-valued simple-pole Laurent polynomial `λ⁻¹ X + Y + λ Z`. -/
structure Sl2Laurent where
  /-- Residue matrix at `λ = 0`. -/
  X : Matrix (Fin 2) (Fin 2) ℂ
  /-- Constant matrix term. -/
  Y : Matrix (Fin 2) (Fin 2) ℂ
  /-- Linear `λ` matrix term. -/
  Z : Matrix (Fin 2) (Fin 2) ℂ

/-- Evaluation of an `Sl2Laurent` family at `λ ∈ ℂ*`. -/
def Sl2Laurent.eval (A : Sl2Laurent) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lam⁻¹ • A.X + A.Y + lam • A.Z

/-- Main theorem for MathOverflow 475797:
1. Spectral determinant identities and exact algebraic solution for `β` and `δ * γ` in terms
   of `(α, B, C)` whenever `α ≠ 0`.
2. Diagonal `SL(2, ℂ)` gauge conjugation leaves `A₀`, `β`, and `δ * γ` invariant while
   scaling `(γ, δ) ↦ (u² γ, u⁻² δ)`.
3. Antipodal involution and exact reality characterizations for both scalar simple-pole
   Laurent polynomials and traceless `sl(2, ℂ)` twistor `λ`-connections under `J`-conjugation.
4. Exact residue formulas at `λ = 0` for any simple-pole Laurent polynomial solution with
   nonzero leading residue `a_{-1} ≠ 0`. -/
theorem main :
    (∀ (α β γ δ B C : ℂ),
        (-Matrix.det (diagSl2 α) = α ^ 2 ∧
         -Matrix.det (sl2Matrix β γ δ) = β ^ 2 + δ * γ ∧
         -Matrix.det (diagSl2 α + sl2Matrix β γ δ) = (α + β) ^ 2 + δ * γ) ∧
        (α ≠ 0 →
          ((β ^ 2 + δ * γ = B ^ 2 ∧ (α + β) ^ 2 + δ * γ = C ^ 2) ↔
            (β = (C ^ 2 - B ^ 2 - α ^ 2) / (2 * α) ∧
             δ * γ = -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) /
               (4 * α ^ 2))))) ∧
    (∀ (α β γ δ u : ℂ), u ≠ 0 →
        diagGauge u * diagSl2 α * diagGauge u⁻¹ = diagSl2 α ∧
        diagGauge u * sl2Matrix β γ δ * diagGauge u⁻¹ =
          sl2Matrix β (u ^ 2 * γ) (u⁻¹ ^ 2 * δ) ∧
        (u⁻¹ ^ 2 * δ) * (u ^ 2 * γ) = δ * γ) ∧
    ((∀ lam : ℂ, lam ≠ 0 → antipodal (antipodal lam) = lam) ∧
      (∀ f : SimpleLaurent,
        (∀ lam : ℂ, lam ≠ 0 → f.eval lam = starRingEnd ℂ (f.eval (antipodal lam))) ↔
          (f.c1 = -starRingEnd ℂ f.cNeg1 ∧ starRingEnd ℂ f.c0 = f.c0)) ∧
      (∀ A : Sl2Laurent,
        A.X 0 0 + A.X 1 1 = 0 → A.Y 0 0 + A.Y 1 1 = 0 → A.Z 0 0 + A.Z 1 1 = 0 →
        ((∀ lam : ℂ, lam ≠ 0 →
            JMat * conjMatrix (A.eval (antipodal lam)) * JMatInv = A.eval lam) ↔
          (A.Z = A.X.conjTranspose ∧ A.Y = -A.Y.conjTranspose)))) ∧
    (∀ (α β γ δ B C : SimpleLaurent),
        α.cNeg1 ≠ 0 →
        (∀ lam : ℂ, lam ≠ 0 →
          (β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (B.eval lam) ^ 2 ∧
          (α.eval lam + β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (C.eval lam) ^ 2) →
        β.cNeg1 = (C.cNeg1 ^ 2 - B.cNeg1 ^ 2 - α.cNeg1 ^ 2) / (2 * α.cNeg1) ∧
        δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 - β.cNeg1 ^ 2) := by
  sorry

end

end OMA.S_mo_475797
