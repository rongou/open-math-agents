import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Even-Order Chowla Correlations: Matomäki–Radziwiłł–Tao L¹ Short-Interval Shift-Averaging Reduction

`ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H2` asks that for every odd
`k ≥ 3` and every strictly increasing `g : Fin k → ℕ` with `0 < g i`, the Cesàro average
`(1 / N) * ∑_{n = 1}^N λ(n) * ∏_{i : Fin k} λ(n + g i)` tends to `0` as `N → ∞`.

This reduction passes to the **L¹ short-interval average** formulation (Matomäki–Radziwiłł–Tao):
for any bounded sequence `f : ℕ → ℝ` (`|f n| ≤ 1` for `n ≥ 1`) and any window length `H ≥ 1`,
shift-invariance of partial sums gives the exact discrepancy inequality
`|H * ∑_{n=1}^N f(n) - ∑_{n=1}^N ∑_{h=0}^{H-1} f(n + h)| ≤ 2 * H ^ 2`,
so vanishing of `lim_{H → ∞} limsup_{N → ∞} (1 / (H * N)) * ∑_{n=1}^N |∑_{h < H} f(n + h)|`
implies `(1 / N) * ∑_{n=1}^N f(n) → 0`. (Under Chowla's conjecture, Cauchy–Schwarz shows the
converse holds as well, since expanding `|∑_{h < H} f(n + h)|^2` yields `1 / H` on the diagonal
and even-order Chowla correlations off the diagonal.)

* `H1`: Bridge proving the general L¹ short-interval shift-averaging criterion for any sequence
  `f : ℕ → ℝ` bounded by `1` on `n ≥ 1`.
* `H2`: L¹ short-interval cancellation for all even-order (`k + 1 ≥ 4`, `k` odd) Liouville
  correlations.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H2_R1

/-- Bridge: for any sequence `f : ℕ → ℝ` with `|f n| ≤ 1` for `n ≥ 1`, vanishing of the L¹
short-interval averages `∑_{n=1}^N |∑_{h < H} f(n + h)| ≤ ε * H * N` implies Cesàro convergence
`(1 / N) * ∑_{n=1}^N f(n) → 0`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℝ), (∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N, |∑ h ∈ Finset.range H, f (n + h)|) ≤
        ε * (H : ℝ) * (N : ℝ)) →
    Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
      Filter.atTop (nhds 0)

/-- Matomäki–Radziwiłł–Tao L¹ short-interval cancellation for even-order (`k ≥ 3` odd) Liouville
correlations. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        |∑ h ∈ Finset.range H,
          (ArithmeticFunction.liouville (n + h) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + h + g i) : ℝ)|) ≤
        ε * (H : ℝ) * (N : ℝ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 k hk hodd g hmono hpos
  let f : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)
  have hliouv : ∀ m : ℕ, |(ArithmeticFunction.liouville m : ℝ)| ≤ 1 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ArithmeticFunction.liouville_apply hm]
      simp
  have hf_bdd : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1 := by
    intro n _
    dsimp only [f]
    rw [abs_mul, Finset.abs_prod]
    have hprod : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 :=
      Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hliouv (n + g i))
    calc |(ArithmeticFunction.liouville n : ℝ)| *
          ∏ i : Fin k, |(ArithmeticFunction.liouville (n + g i) : ℝ)|
        ≤ 1 * 1 := mul_le_mul (hliouv n) hprod (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact h1 f hf_bdd (h2 k hk hodd g hmono hpos)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H2_R1
