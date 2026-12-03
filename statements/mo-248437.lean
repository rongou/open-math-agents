import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-!
# Fitting an affine birth–death chain from terminal observations

Source: https://mathoverflow.net/questions/248437/fitting-a-markov-model-with-linear-transition-probabilities

Take the displayed self-transition probability literally for all states from
zero through N. An outward transition has no column. Row normalization then
forces the two outward probabilities to vanish at the endpoints. The original
problem has N = 50 and horizon t = 50.

The feasible parameters form a box after this reduction. At any positive
horizon, terminal population means from two distinct initial states determine
the original coefficients. The reconstruction uses a nonnegative real root
and a finite geometric sum. It uses exact means and also defines a
method-of-moments formula when empirical means are available.
-/

namespace OMA.S_mo_248437

open Matrix

abbrev State (N : ℕ) := Fin (N + 1)

structure Coefficients where
  a0 : ℝ
  a1 : ℝ
  b0 : ℝ
  b1 : ℝ

def down (q : Coefficients) (i : ℕ) : ℝ := q.a1 * i + q.a0

def up (q : Coefficients) (i : ℕ) : ℝ := q.b1 * i + q.b0

def prev {N : ℕ} (i : State N) : State N :=
  ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def next {N : ℕ} (i : State N) : State N :=
  ⟨min (i.val + 1) N, lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

noncomputable def kernel (N : ℕ) (q : Coefficients) : Matrix (State N) (State N) ℝ :=
  fun i j =>
    (if 0 < i.val ∧ j = prev i then down q i else 0) +
    (if i.val < N ∧ j = next i then up q i else 0) +
    (if j = i then 1 - down q i - up q i else 0)

def stochastic {N : ℕ} (P : Matrix (State N) (State N) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, (∑ j, P i j) = 1

noncomputable def terminalMean {N : ℕ} (q : Coefficients) (t : ℕ) (i : State N) : ℝ :=
  (kernel N q ^ t *ᵥ fun j => (j.val : ℝ)) i

noncomputable def geom (r : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, r ^ j

noncomputable def recoverSlope (t : ℕ) (i j mᵢ mⱼ : ℝ) : ℝ :=
  ((mⱼ - mᵢ) / (j - i)) ^ (1 / (t : ℝ))

noncomputable def recover (N t : ℕ) (i j mᵢ mⱼ : ℝ) : Coefficients :=
  let r := recoverSlope t i j mᵢ mⱼ
  let b := (mᵢ - r ^ t * i) / ((N : ℝ) * geom r t)
  ⟨0, 1 - r - b, b * N, -b⟩

theorem main :
    ∀ (N : ℕ), 2 ≤ N → ∀ q : Coefficients,
      (stochastic (kernel N q) ↔
        q.a0 = 0 ∧ q.b0 = (-q.b1) * N ∧
        0 ≤ q.a1 ∧ q.a1 * N ≤ 1 ∧
        0 ≤ -q.b1 ∧ (-q.b1) * N ≤ 1) ∧
      (stochastic (kernel N q) →
        (∀ (t : ℕ) (i : State N), terminalMean q t i =
          (1 - q.a1 + q.b1) ^ t * i.val + q.b0 * geom (1 - q.a1 + q.b1) t) ∧
        ∀ (t : ℕ), 0 < t → ∀ i j : State N, i ≠ j →
          recover N t i.val j.val (terminalMean q t i) (terminalMean q t j) = q) := by
  sorry

end OMA.S_mo_248437
