import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_435953

/-!
# Weitzenbock Formula Obstruction and Exact Identities for `d_A^+ d_A^*` on Anti-Self-Dual 2-Forms

On an oriented Riemannian 4-manifold with a connection `A`, Lawson proves the Bochner-Weitzenbock
formula for `d_A^- d_A^* Psi` on anti-self-dual 2-forms `Psi in Omega^2_-(g_E)`:
`d_A^- d_A^* Psi = (1/2) nabla_A^* nabla_A Psi + curvature(Psi)`.
This formalization answers the companion question for `d_A^+ d_A^* Psi` by proving:

1. (Exact 4D Hodge-Gauge Identities) For every anti-self-dual 2-form `Psi` (`*_2 Psi = -Psi`),
   `d_A^* d_A Psi = -*_2 (d_A d_A^* Psi)`, so Lawson's operator is half the Hodge Laplacian
   `d_A^- d_A^* Psi = (1/2)(d_A d_A^* + d_A^* d_A) Psi`, whereas the self-dual cross-operator is
   the exact difference `d_A^+ d_A^* Psi = (1/2)(d_A d_A^* - d_A^* d_A) Psi`, and their `L^2`
   energies satisfy `||d_A^+ d_A^* Psi||^2 - ||d_A^- d_A^* Psi||^2 = -<d_A d_A^* Psi, d_A^* d_A Psi>`.
2. (4D Hodge Star Eigenbasis) Verification of the explicit orthonormal self-dual and
   anti-self-dual 2-form bases in `R^4` (scaled by `sqrt(2)`).
3. (Principal Symbol Dichotomy) In `R^4`, `sigma_2(d^- d^*)(xi) = (1/2) |xi|^2 I_3` is purely
   scalar (allowing a Bochner-Weitzenbock formula), while `sigma_2(d^+ d^*)(xi) : Lambda^2_- -> Lambda^2_+`
   satisfies `S^T S = S S^T = (1/4) |xi|^4 I_3` (an elliptic 2nd-order operator whose principal
   symbol is `(1/2)|xi|^2` times an orthogonal `3 x 3` matrix).
4. (No Bochner-Weitzenbock Formula for `d_A^+ d_A^*`) There is no fixed bundle homomorphism
   `L : Lambda^2_- -> Lambda^2_+` such that `sigma_2(d^+ d^*)(xi) = |xi|^2 L` for all `xi in R^4`;
   hence `d_A^+ d_A^*` cannot be expressed as `L(nabla_A^* nabla_A Psi) + lower-order curvature`.
-/

/-- Abstract 4D oriented Riemannian gauge complex on `Omega^1`, `Omega^2`, `Omega^3`. -/
structure FourDimGaugeComplex where
  Omega1 : Type
  Omega2 : Type
  Omega3 : Type
  neg1 : Omega1 → Omega1
  neg1_neg1 : ∀ α, neg1 (neg1 α) = α
  add2 : Omega2 → Omega2 → Omega2
  neg2 : Omega2 → Omega2
  neg2_neg2 : ∀ α, neg2 (neg2 α) = α
  smul2 : ℝ → Omega2 → Omega2
  neg3 : Omega3 → Omega3
  neg3_neg3 : ∀ β, neg3 (neg3 β) = β
  star1 : Omega1 → Omega3
  star2 : Omega2 → Omega2
  star3 : Omega3 → Omega1
  star1_neg : ∀ α, star1 (neg1 α) = neg3 (star1 α)
  star2_neg : ∀ α, star2 (neg2 α) = neg2 (star2 α)
  star3_neg : ∀ β, star3 (neg3 β) = neg1 (star3 β)
  star2_star2 : ∀ α, star2 (star2 α) = α
  star3_star1 : ∀ α, star3 (star1 α) = neg1 α
  star1_star3 : ∀ β, star1 (star3 β) = neg3 β
  d1 : Omega1 → Omega2
  d2 : Omega2 → Omega3
  d1_neg : ∀ α, d1 (neg1 α) = neg2 (d1 α)
  d2_neg : ∀ α, d2 (neg2 α) = neg3 (d2 α)
  inner2 : Omega2 → Omega2 → ℝ
  inner2_comm : ∀ α β, inner2 α β = inner2 β α
  inner2_add_left : ∀ α β γ, inner2 (add2 α β) γ = inner2 α γ + inner2 β γ
  inner2_neg_left : ∀ α β, inner2 (neg2 α) β = -inner2 α β
  inner2_smul_left : ∀ c α β, inner2 (smul2 c α) β = c * inner2 α β
  inner2_star2 : ∀ α β, inner2 (star2 α) (star2 β) = inner2 α β

/-- Covariant codifferential `d_A^* = -*_3 d_A *_2` on 2-forms in dimension 4. -/
def dStar2 (G : FourDimGaugeComplex) (Ψ : G.Omega2) : G.Omega1 :=
  G.neg1 (G.star3 (G.d2 (G.star2 Ψ)))

/-- Covariant codifferential `d_A^* = -*_2 d_A *_3` on 3-forms in dimension 4. -/
def dStar3 (G : FourDimGaugeComplex) (β : G.Omega3) : G.Omega2 :=
  G.neg2 (G.star2 (G.d1 (G.star3 β)))

/-- Self-dual projection `P_+ = (1/2)(1 + *_2)` on 2-forms. -/
noncomputable def projPlus (G : FourDimGaugeComplex) (α : G.Omega2) : G.Omega2 :=
  G.smul2 (1 / 2 : ℝ) (G.add2 α (G.star2 α))

/-- Anti-self-dual projection `P_- = (1/2)(1 - *_2)` on 2-forms. -/
noncomputable def projMinus (G : FourDimGaugeComplex) (α : G.Omega2) : G.Omega2 :=
  G.smul2 (1 / 2 : ℝ) (G.add2 α (G.neg2 (G.star2 α)))

/-- Hodge star matrix on `Lambda^2(R^4)` in the ordered basis
`(e01, e02, e03, e12, e13, e23)`. -/
def hodgeStar2Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 5 => 1
    | 1, 4 => -1
    | 2, 3 => 1
    | 3, 2 => 1
    | 4, 1 => -1
    | 5, 0 => 1
    | _, _ => 0

/-- Orthogonal basis of `Lambda^2_+(R^4)` (columns `e01+e23`, `e02-e13`, `e03+e12`). -/
def sdBasisMat : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 5, 0 => 1
    | 1, 1 => 1 | 4, 1 => -1
    | 2, 2 => 1 | 3, 2 => 1
    | _, _ => 0

/-- Orthogonal basis of `Lambda^2_-(R^4)` (columns `e01-e23`, `e02+e13`, `e03-e12`). -/
def asdBasisMat : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 5, 0 => -1
    | 1, 1 => 1 | 4, 1 => 1
    | 2, 2 => 1 | 3, 2 => -1
    | _, _ => 0

/-- Principal symbol `alpha |-> xi wedge alpha` of `d : Omega^1(R^4) -> Omega^2(R^4)`. -/
def extSymbolMat (ξ : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -ξ 1 | 0, 1 => ξ 0
    | 1, 0 => -ξ 2 | 1, 2 => ξ 0
    | 2, 0 => -ξ 3 | 2, 3 => ξ 0
    | 3, 1 => -ξ 2 | 3, 2 => ξ 1
    | 4, 1 => -ξ 3 | 4, 3 => ξ 1
    | 5, 2 => -ξ 3 | 5, 3 => ξ 2
    | _, _ => 0

/-- Euclidean squared norm `|xi|^2` in `R^4`. -/
def normSq4 (ξ : Fin 4 → ℝ) : ℝ :=
  ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2

/-- Principal symbol of Lawson's operator `d^- d^* : Omega^2_-(R^4) -> Omega^2_-(R^4)`. -/
noncomputable def sigmaMinusMinus (ξ : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (asdBasisMat.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) * asdBasisMat)

/-- Principal symbol of the cross-operator `d^+ d^* : Omega^2_-(R^4) -> Omega^2_+(R^4)`. -/
noncomputable def sigmaPlusMinus (ξ : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (sdBasisMat.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) * asdBasisMat)

theorem main :
    (∀ (G : FourDimGaugeComplex) (Ψ : G.Omega2), G.star2 Ψ = G.neg2 Ψ →
      dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) ∧
      projMinus G (G.d1 (dStar2 G Ψ)) =
        G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ))) ∧
      projPlus G (G.d1 (dStar2 G Ψ)) =
        G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (G.neg2 (dStar3 G (G.d2 Ψ)))) ∧
      G.inner2 (projPlus G (G.d1 (dStar2 G Ψ))) (projPlus G (G.d1 (dStar2 G Ψ))) -
        G.inner2 (projMinus G (G.d1 (dStar2 G Ψ))) (projMinus G (G.d1 (dStar2 G Ψ))) =
        -G.inner2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ))) ∧
    (hodgeStar2Mat * sdBasisMat = sdBasisMat ∧
      hodgeStar2Mat * asdBasisMat = -asdBasisMat ∧
      sdBasisMat.transpose * sdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      asdBasisMat.transpose * asdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      sdBasisMat.transpose * asdBasisMat = 0) ∧
    (∀ ξ : Fin 4 → ℝ,
      sigmaMinusMinus ξ = ((1 / 2 : ℝ) * normSq4 ξ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (sigmaPlusMinus ξ).transpose * sigmaPlusMinus ξ =
        ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      sigmaPlusMinus ξ * (sigmaPlusMinus ξ).transpose =
        ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (¬ ∃ L : Matrix (Fin 3) (Fin 3) ℝ, ∀ ξ : Fin 4 → ℝ,
      sigmaPlusMinus ξ = normSq4 ξ • L) := by
  sorry

end OMA.S_mo_435953
