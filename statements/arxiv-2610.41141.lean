import Mathlib

/-!
# Perron–Frobenius action on canonical features

Wentao Tang, *Koopman–Lyapunov and Koopman–Riccati Controller Synthesis*,
Proposition 2.14. https://arxiv.org/abs/2610.41141

The Koopman operators act on observables by composition with the flow.
Their adjoints transport each scalar kernel feature to the feature at the
flowed state. The RKHS and flow in the statement stand for any of the drift,
actuation or feedback flows with its corresponding RKHS.
-/

namespace OMA.S_arxiv_2610_41141

open scoped NNReal

theorem main : ∀ {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ]
    (flow : ℝ≥0 → X → X) (koopman : ℝ≥0 → H →L[ℝ] H)
    (acts : ∀ t (g : H) x, koopman t g x = g (flow t x)),
    ∀ t x, (koopman t).adjoint (RKHS.kerFun H x (1 : ℝ)) =
      RKHS.kerFun H (flow t x) (1 : ℝ) := by
  sorry

end OMA.S_arxiv_2610_41141
