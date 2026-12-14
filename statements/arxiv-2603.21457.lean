import Mathlib

/-!
# Periodic two-block summation by parts

Dougal Stewart and Kenneth Duru, *Local linear stability of dual-pairing
summation-by-parts methods for nonlinear conservation laws*,
Section 3.2, equation (18).
https://arxiv.org/abs/2603.21457

The same interface and periodic boundary correction is added to both
dual-pairing differentiation matrices. It cancels the two local boundary
forms in the global pairing and preserves the nonpositive dissipation form.
The paired endpoint matrices below combine the two penalties of equation (16).
-/

namespace OMA.S_arxiv_2603_21457

open Matrix

def twoBlocks {ι : Type*} (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks A 0 0 A

def endpoint {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ :=
  Matrix.single i j 1

theorem main : ∀ (N : ℕ) (H Dp Dm : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
    let a : Fin (N + 1) := 0
    let b := Fin.last N
    let E := endpoint b b - endpoint a a
    let L := endpoint b a - endpoint a b
    H.PosDef →
    Dpᵀ * H + H * Dm = E →
    (∀ u, u ⬝ᵥ ((H * (Dp - Dm)) *ᵥ u) ≤ 0) →
    let H₂ := twoBlocks H
    let C := (1 / 2 : ℝ) • (H₂⁻¹ * fromBlocks (-E) L L (-E))
    let P := twoBlocks Dp + C
    let Q := twoBlocks Dm + C
    (∀ u v, (P *ᵥ u) ⬝ᵥ (H₂ *ᵥ v) + u ⬝ᵥ (H₂ *ᵥ (Q *ᵥ v)) = 0) ∧
    ∀ u, let d := u ⬝ᵥ (H₂ *ᵥ ((twoBlocks Dp - twoBlocks Dm) *ᵥ u))
         u ⬝ᵥ (H₂ *ᵥ ((P - Q) *ᵥ u)) = d ∧ d ≤ 0 := by
  sorry

end OMA.S_arxiv_2603_21457
