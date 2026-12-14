import Mathlib

namespace OMA.S_mo_180443

/-- The k-step-ahead Kalman state predictor starting from the filtered estimate `xhat0`
at time `s`, propagating the linear dynamics `x(t+1) = A x(t) + B u(t) + w(t)` without
measurement updates. -/
def kalmanPredict {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ)
    (s : ℕ)
    (xhat0 : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => xhat0
  | k + 1 => A.mulVec (kalmanPredict A B u s xhat0 k) + B.mulVec (u (s + k))

/-- The k-step-ahead Kalman prediction error covariance starting from the filtered
covariance `P0` at time `s`, with process noise covariance `Q`. -/
def kalmanCov {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ)
    (P0 : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => P0
  | k + 1 => A * kalmanCov A Q P0 k * A.transpose + Q

/-- For the linear system `x(t+1) = A x(t) + B u(t) + w(t)` with observations delayed by
`N` steps (information `y(0..s)` where `s = t - N`), the `N`-step-ahead Kalman predictor,
its prediction error, and its error covariance satisfy the closed-form `N`-step propagation
formulas. -/
theorem main :
    ∀ {d m : ℕ}
      (A : Matrix (Fin d) (Fin d) ℝ)
      (B : Matrix (Fin d) (Fin m) ℝ)
      (Q P0 : Matrix (Fin d) (Fin d) ℝ)
      (u : ℕ → Fin m → ℝ)
      (w x : ℕ → Fin d → ℝ)
      (s N : ℕ)
      (xhat0 : Fin d → ℝ),
      (∀ k, x (k + 1) = A.mulVec (x k) + B.mulVec (u k) + w k) →
      kalmanPredict A B u s xhat0 N =
        (A ^ N).mulVec xhat0 +
          ∑ k : Fin N, (A ^ (N - 1 - k.val)).mulVec (B.mulVec (u (s + k.val))) ∧
      x (s + N) - kalmanPredict A B u s xhat0 N =
        (A ^ N).mulVec (x s - xhat0) +
          ∑ k : Fin N, (A ^ (N - 1 - k.val)).mulVec (w (s + k.val)) ∧
      kalmanCov A Q P0 N =
        A ^ N * P0 * A.transpose ^ N +
          ∑ k : Fin N, A ^ (N - 1 - k.val) * Q * A.transpose ^ (N - 1 - k.val) := by
  sorry

end OMA.S_mo_180443
