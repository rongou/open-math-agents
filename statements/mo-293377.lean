import Mathlib

namespace OMA.S_mo_293377

/-- The cost function `c(x, y) = (x₁ - y₁)(x₂ - y₂)` on `ℝ²`. -/
def cost (x y : ℝ × ℝ) : ℝ :=
  (x.1 - y.1) * (x.2 - y.2)

/-- For a discrete random variable `Y : ℕ → ℝ × ℝ` with probability weights `p : ℕ → ℝ`,
`(T(Y), Y)` is a 1-step martingale iff `𝔼[Y | T(Y) = x] = x` for every `x ∈ ℝ²`. -/
def IsMartingale (p : ℕ → ℝ) (Y : ℕ → ℝ × ℝ) (T : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ x : ℝ × ℝ,
    (∑' n, if T (Y n) = x then p n * (Y n).1 else 0) =
      (∑' n, if T (Y n) = x then p n else 0) * x.1 ∧
    (∑' n, if T (Y n) = x then p n * (Y n).2 else 0) =
      (∑' n, if T (Y n) = x then p n else 0) * x.2

/-- There exists an integrable `ℝ²`-valued random variable `Y` for which the martingale
optimal transport problem `min 𝔼[c(T(Y), Y)]` over 1-step martingales `(T(Y), Y)` has no
minimizer. -/
theorem main :
    ∃ (p : ℕ → ℝ) (Y : ℕ → ℝ × ℝ),
      (∀ n, 0 < p n) ∧
      HasSum p 1 ∧
      Summable (fun n => p n * |(Y n).1|) ∧
      Summable (fun n => p n * |(Y n).2|) ∧
      ¬ ∃ T : ℝ × ℝ → ℝ × ℝ,
        IsMartingale p Y T ∧
        Summable (fun n => p n * cost (T (Y n)) (Y n)) ∧
        ∀ S : ℝ × ℝ → ℝ × ℝ,
          IsMartingale p Y S →
          Summable (fun n => p n * cost (S (Y n)) (Y n)) →
          (∑' n, p n * cost (T (Y n)) (Y n)) ≤ (∑' n, p n * cost (S (Y n)) (Y n)) := by
  sorry

end OMA.S_mo_293377
