import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# MathOverflow 296890: Local meaning of the Pfaffian of the curvature

We formalize the pointwise algebraic and geometric structure of the 4D Gauss-Bonnet
Pfaffian, higher Einstein (constant-Pfaffian) curvature operators, and higher Chern
forms over any ordered field `F` (in particular `F = ℝ`):

1. **4D Curvature Pfaffian**: For every skew-symmetric `4 × 4` matrix `Ω` (`Ωᵀ = -Ω`)
   over `F`, `det Ω = (Pf Ω)²`, and for every `Q : Matrix (Fin 4) (Fin 4) F`,
   `Pf (Qᵀ * Ω * Q) = det Q * Pf Ω`.
2. **4D Gauss-Bonnet Integrand, Pointwise Hitchin-Thorpe Inequality, and Non-Rigidity
   of Higher Einstein Metrics**: In the Singer-Thorpe decomposition
   `|R|² = w₊ + w₋ + 2ρ + s²/6`, `|Ric|² = ρ + s²/4`, the Gauss-Bonnet density
   `|R|² - 4|Ric|² + s²` equals `w₊ + w₋ - 2ρ + s²/6`. For Einstein curvature (`ρ = 0`),
   it is nonnegative, vanishes iff flat (`w₊ = w₋ = s = 0`), and dominates the pointwise
   signature `|w₊ - w₋|` with equality iff `s = 0` and half-conformally flat (`w₊ = 0 ∨ w₋ = 0`).
   In contrast, constant-Pfaffian ("higher Einstein") curvature does not force Einstein
   or flatness: there exist non-flat, non-Einstein curvature invariants with vanishing
   Gauss-Bonnet density (modeling `S²(1) × ℝ²`) and, for every `c > 0`, non-Einstein
   invariants with Gauss-Bonnet density equal to `c`.
3. **Pointwise Higher Chern Forms & Bogomolov-Miyaoka-Yau / Newton-Maclaurin Inequality**:
   For `n ≥ 1` and curvature eigenvalues `κ : Fin n → F`, with `c₁ = ∑ i, κ i` and
   `c₂ = (c₁² - ∑ i, (κ i)²) / 2`, we have the exact identity
   `2 * ((n - 1) * c₁² - 2 * n * c₂) = ∑ i, ∑ j, (κ i - κ j)² ≥ 0`, with equality
   iff all eigenvalues coincide (`∀ i j, κ i = κ j`).
4. **Independence from Geodesic Ball Volume**: In dimension 4, the `r⁴` geodesic-ball
   volume curvature combination `V₄ = -3|R|² + 8|Ric|² + 5s²` satisfies
   `V₄ = -3(|R|² - 4|Ric|² + s²) - 4|Ric|² + 8s²`, and for `S²(1) × ℝ²` (`|R|² = 4, |Ric|² = 2, s = 2`)
   the Gauss-Bonnet density is `0` while `V₄ = 24 ≠ 0`.
-/

namespace OMA.S_mo_296890

theorem main :
    ∀ (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F],
      -- Part 1: 4D skew-symmetric Pfaffian identity and orthogonal/GL equivariance
      (∀ (Ω : Matrix (Fin 4) (Fin 4) F), Ω.transpose = -Ω →
        let pf : Matrix (Fin 4) (Fin 4) F → F := fun M =>
          M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2
        Ω.det = (pf Ω) ^ 2 ∧
        ∀ (Q : Matrix (Fin 4) (Fin 4) F), pf (Q.transpose * Ω * Q) = Q.det * pf Ω) ∧
      -- Part 2: 4D Gauss-Bonnet decomposition, pointwise Hitchin-Thorpe, and higher-Einstein non-rigidity
      ((∀ (wPos wNeg rho s : F), 0 ≤ wPos → 0 ≤ wNeg →
          let rSq : F := wPos + wNeg + 2 * rho + s ^ 2 / 6
          let ricSq : F := rho + s ^ 2 / 4
          let gb : F := rSq - 4 * ricSq + s ^ 2
          gb = wPos + wNeg - 2 * rho + s ^ 2 / 6 ∧
          (rho = 0 →
            0 ≤ gb ∧
            (gb = 0 ↔ wPos = 0 ∧ wNeg = 0 ∧ s = 0) ∧
            |wPos - wNeg| ≤ gb ∧
            (|wPos - wNeg| = gb ↔ s = 0 ∧ (wPos = 0 ∨ wNeg = 0)))) ∧
       (∃ (wPos wNeg rho s : F),
          0 ≤ wPos ∧ 0 ≤ wNeg ∧ 0 < rho ∧ s ≠ 0 ∧
          (wPos + wNeg + 2 * rho + s ^ 2 / 6) - 4 * (rho + s ^ 2 / 4) + s ^ 2 = 0) ∧
       (∀ c : F, 0 < c →
          ∃ (wPos wNeg rho s : F),
            0 ≤ wPos ∧ 0 ≤ wNeg ∧ 0 < rho ∧
            (wPos + wNeg + 2 * rho + s ^ 2 / 6) - 4 * (rho + s ^ 2 / 4) + s ^ 2 = c)) ∧
      -- Part 3: Pointwise higher Chern forms & Newton-Maclaurin / Bogomolov-Miyaoka-Yau inequality
      (∀ (n : ℕ) (κ : Fin n → F),
        let c₁ : F := ∑ i : Fin n, κ i
        let c₂ : F := (c₁ ^ 2 - ∑ i : Fin n, (κ i) ^ 2) / 2
        2 * (((n : F) - 1) * c₁ ^ 2 - 2 * (n : F) * c₂) =
          ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 ∧
        2 * (n : F) * c₂ ≤ ((n : F) - 1) * c₁ ^ 2 ∧
        (2 * (n : F) * c₂ = ((n : F) - 1) * c₁ ^ 2 ↔ ∀ i j : Fin n, κ i = κ j)) ∧
      -- Part 4: Pointwise independence of 4D Gauss-Bonnet density and geodesic-ball r⁴ coefficient
      ((∀ (rSq ricSq s : F),
          -3 * rSq + 8 * ricSq + 5 * s ^ 2 =
            -3 * (rSq - 4 * ricSq + s ^ 2) - 4 * ricSq + 8 * s ^ 2) ∧
       (∃ (rSq ricSq s : F),
          rSq - 4 * ricSq + s ^ 2 = 0 ∧ -3 * rSq + 8 * ricSq + 5 * s ^ 2 ≠ 0)) := by
  sorry

end OMA.S_mo_296890
