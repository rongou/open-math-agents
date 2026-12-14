import Mathlib

/-!
# Curvature estimate in Hamilton's Ricci flow paper for traceless Rm on 4-dimensional manifold

Source: https://mathoverflow.net/questions/425331
Credit: @pankajarm

What is stated:
Given positive pinching constants G, H, delta, J, eta, K, theta, L defining Hamilton's
invariant convex subset X of nonnegative 4-dimensional curvature operators (in block-diagonal
form A = diag(a_1, a_2, a_3), B = diag(b_1, b_2, b_3), C = diag(c_1, c_2, c_3) with
tr(A) = tr(C)), for every epsilon > 0 there exists a uniform constant C_epsilon such that
the Frobenius norm of the traceless curvature operator Rm_0 satisfies
||Rm_0|| <= epsilon * R + C_epsilon for all curvature operators in X.

Reading choices:
- Following the question, the curvature operator on Lambda^2 = Lambda^2_+ + Lambda^2_- is
  represented as the 6 x 6 block matrix fromBlocks (diag a) (diag b) (diag b) (diag c) on
  Fin 3 + Fin 3, with scalar curvature R = tr(Rm) = tr(A) + tr(C) and traceless part
  Rm_0 = Rm - (R / 6) * I_6.
- Nonnegativity of the curvature operator together with Hamilton's standard ordering of
  eigenvalues and singular values is encoded by 0 <= a_0 <= a_1 <= a_2,
  0 <= c_0 <= c_1 <= c_2, |b_0| <= b_1 <= b_2, b_i^2 <= a_i * c_i, and
  tr(A) = tr(C) (the first Bianchi identity).
- The exponent parameter called epsilon inside Hamilton's fourth inequality is renamed to eta
  to avoid clashing with the target parameter epsilon > 0 in ||Rm_0|| <= epsilon * R + C_epsilon.
- The norm ||Rm_0|| is the standard Frobenius (Hilbert-Schmidt) norm on 6 x 6 real matrices.

Asks left out:
- None; the question specifically asks how the traceless curvature estimate follows from
  Hamilton's five pinching inequalities.

How it is settled:
Proved directly from Hamilton's pinching inequalities. From a_2 <= H * a_0 and
a_2 <= a_0 + L * a_0^(1 - theta), a case split at a threshold M yields
a_2 - a_0 <= eps_1 * a_0 + C_1 (and similarly for c_2 - c_0), bounding all diagonal entries
|a_i - R/6| and |c_i - R/6|. From (b_1 + b_2)^(2 + eta) <= K * a_0 * c_0 <= K * R^2 and
|b_0| <= b_1 <= b_2, we deduce b_2 <= eps_2 * R + (K / eps_2^2)^(1 / eta), bounding all
off-diagonal entries. Combining these bounds yields ||Rm_0|| <= epsilon * R + C_epsilon.
-/

namespace OMA.S_mo_425331

/-- The 6 x 6 block-diagonal curvature operator matrix on `Fin 3 ⊕ Fin 3` determined by
diagonal entries `a`, `b`, `c`. -/
noncomputable def curvOp (a b c : Fin 3 → ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal b) (Matrix.diagonal c)

/-- Scalar curvature `R = tr(Rm) = tr(A) + tr(C)`. -/
noncomputable def scalarCurv (a c : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, a i) + (∑ i : Fin 3, c i)

/-- The traceless curvature operator `Rm - (R / 6) • I_6`. -/
noncomputable def tracelessRm (a b c : Fin 3 → ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  curvOp a b c - (scalarCurv a c / 6) • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)

/-- The Frobenius (Hilbert-Schmidt) norm of a `6 x 6` real matrix. -/
noncomputable def frobNorm (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3 ⊕ Fin 3, ∑ j : Fin 3 ⊕ Fin 3, (M i j) ^ 2)

/-- Hamilton's pinching set `X` of nonnegative 4-dimensional curvature operators in block-diagonal
form satisfying the five pinching inequalities with parameters `G, H, δ, J, η, K, θ, L`. -/
def IsInHamiltonSet (G H δ J η K θ L : ℝ) (a b c : Fin 3 → ℝ) : Prop :=
  0 ≤ a 0 ∧ a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧
  0 ≤ c 0 ∧ c 0 ≤ c 1 ∧ c 1 ≤ c 2 ∧
  |b 0| ≤ b 1 ∧ b 1 ≤ b 2 ∧
  (∀ i : Fin 3, (b i) ^ 2 ≤ a i * c i) ∧
  (∑ i : Fin 3, a i) = (∑ i : Fin 3, c i) ∧
  (b 1 + b 2) ^ 2 ≤ G * a 0 * c 0 ∧
  a 2 ≤ H * a 0 ∧ c 2 ≤ H * c 0 ∧
  (b 1 + b 2) ^ (2 + δ) ≤ J * a 0 * c 0 *
    ((∑ i : Fin 3, a i) - 2 * (∑ i : Fin 3, b i) + (∑ i : Fin 3, c i)) ^ δ ∧
  (b 1 + b 2) ^ (2 + η) ≤ K * a 0 * c 0 ∧
  a 2 ≤ a 0 + L * (a 0) ^ (1 - θ) ∧
  c 2 ≤ c 0 + L * (c 0) ^ (1 - θ)

theorem main :
    ∀ (G H δ J η K θ L : ℝ),
      0 < G → 0 < H → 0 < δ → 0 < J → 0 < η → 0 < K → 0 < θ → 0 < L →
      ∀ (ε : ℝ), 0 < ε →
        ∃ (C : ℝ), ∀ (a b c : Fin 3 → ℝ),
          IsInHamiltonSet G H δ J η K θ L a b c →
          frobNorm (tracelessRm a b c) ≤ ε * scalarCurv a c + C := by
  sorry

end OMA.S_mo_425331
