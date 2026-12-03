import Mathlib

/-!
# Energy conservation and a speed bound for the open Toda chain with fixed-end forcing

Source: https://arxiv.org/abs/2012.02244, equations (17) and (18) from Step 1 of the proof of the
main theorem (Toda chain with external forcing; the paper has no numbered lemmas)

For `N ≥ 2` particles and a forcing constant `c > 0`, consider the Hamiltonian
`H_c(q, p) = 1/2 * ∑ p_n^2 + ∑_{n<N} exp(q_n - q_{n+1}) + c * (q_1 - q_N)`
and Hamilton's equations (16): `q_n' = p_n`, `p_1' = -exp(q_1 - q_2) - c`,
`p_n' = exp(q_{n-1} - q_n) - exp(q_n - q_{n+1})` for `1 < n < N`, and
`p_N' = exp(q_{N-1} - q_N) + c`. Step 1 records that along a solution `H_c` is constant, with value
`h_0 = H_c(q(0), p(0))` (equation (17)), and that `Δ = q_1 - q_N` satisfies `(Δ')^2 ≤ 4 (h_0 - c Δ)`
(equation (18), written there as `|Δ'| ≤ 2 sqrt(h_0 - c Δ)`).

Modelling notes: indices are 0-based (`Fin N`), the first particle is index `0` and the last is
`N - 1`; the equations of motion are stated for all times `t : ℝ` with `HasDerivAt`. The paper's open
question (the compressing case `c < 0`, where the flow analysis is open) is not stated here; only the
Step 1 identities for `c > 0` are formalized.
-/

namespace OMA.S_arxiv_2012_02244

/-- The last index of `Fin N` (for `N ≠ 0`). -/
def lastIdx (N : ℕ) [NeZero N] : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩

/-- The Hamiltonian `H_c(q, p) = 1/2 ∑ p_n^2 + ∑_{n<N} exp(q_n - q_{n+1}) + c (q_1 - q_N)`. -/
noncomputable def H (N : ℕ) [NeZero N] (c : ℝ) (q p : Fin N → ℝ) : ℝ :=
  (1 / 2) * ∑ i, p i ^ 2 +
    ∑ i : Fin N, (if h : i.val + 1 < N then Real.exp (q i - q ⟨i.val + 1, h⟩) else 0) +
    c * (q 0 - q (lastIdx N))

/-- The right-hand side of Hamilton's equation for `p_i` (equations (16) of the paper):
`-exp(q_i - q_{i+1})` (if `i` is not last) `+ exp(q_{i-1} - q_i)` (if `i` is not first),
`-c` for the first index and `+c` for the last index. -/
noncomputable def force (N : ℕ) [NeZero N] (c : ℝ) (q : Fin N → ℝ) (i : Fin N) : ℝ :=
  (if h : i.val + 1 < N then -Real.exp (q i - q ⟨i.val + 1, h⟩) else 0) +
    (if h : 0 < i.val then Real.exp (q ⟨i.val - 1, by omega⟩ - q i) else 0) +
    (if i.val = 0 then -c else 0) + (if i.val + 1 = N then c else 0)

theorem main : ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ c : ℝ, 0 < c →
    ∀ q p : ℝ → Fin N → ℝ,
    (∀ t i, HasDerivAt (fun s => q s i) (p t i) t) →
    (∀ t i, HasDerivAt (fun s => p s i) (force N c (q t) i) t) →
    (∀ t, H N c (q t) (p t) = H N c (q 0) (p 0)) ∧
    ∀ t, (deriv (fun s => q s 0 - q s (lastIdx N)) t) ^ 2 ≤
      4 * (H N c (q 0) (p 0) - c * (q t 0 - q t (lastIdx N))) := by
  sorry

end OMA.S_arxiv_2012_02244
