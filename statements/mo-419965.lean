import Mathlib

/-!
# q-binomial-like series with exponentials defining probability distribution

Source: https://mathoverflow.net/questions/419965
Credit: @APRO16202

For `0 < t < 1` the question defines
`f(d) = (1 / (t;t)_∞) * ∑_{k ≥ 0} (-1)^k t^(k choose 2) / (t;t)_k * exp(-t^(d-k))`
with `(t;t)_n = ∏_{i=1}^n (1 - t^i)`, and states that `f` is a probability density on `ℤ`:
`∑_{d ∈ ℤ} f(d) = 1` and `f(d) > 0`.

The question itself asks whether this series appears in the literature, which is not a
mathematical statement. What is formalized here is the mathematical claim the question makes
about `f`: for every `0 < t < 1`, every `f(d)` is positive and the values sum to `1` over `ℤ`.

Reading choices:
* `t^(d-k)` is an integer power of `t`, since `d ∈ ℤ` and `k ∈ ℕ`.
* `(t;t)_∞` is the infinite product `∏_{i ≥ 1} (1 - t^i)`, which converges for `0 < t < 1`.
* The question treats the series over `k` as convergent. The statement also asserts this
  summability, so that `f(d)` is the value of a convergent series and not the junk value `0`
  that `tsum` gives a non-summable family.
-/

namespace OMA.S_mo_419965

/-- The finite `q`-Pochhammer symbol `(t;t)_n = ∏_{i=1}^n (1 - t^i)`. -/
def qPochhammer (t : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 n, (1 - t ^ i)

/-- The infinite `q`-Pochhammer symbol `(t;t)_∞ = ∏_{i ≥ 1} (1 - t^i)`. -/
noncomputable def qPochhammerInf (t : ℝ) : ℝ := ∏' i : ℕ, (1 - t ^ (i + 1))

/-- The `k`-th summand `(-1)^k t^(k choose 2) / (t;t)_k * exp(-t^(d-k))` of the series. -/
noncomputable def term (t : ℝ) (d : ℤ) (k : ℕ) : ℝ :=
  (-1) ^ k * t ^ (k.choose 2) / qPochhammer t k * Real.exp (-(t ^ (d - (k : ℤ))))

/-- `f(d) = (1 / (t;t)_∞) * ∑_{k ≥ 0} term t d k`. -/
noncomputable def f (t : ℝ) (d : ℤ) : ℝ :=
  1 / qPochhammerInf t * ∑' k : ℕ, term t d k

/-- For `0 < t < 1`, the series defining each `f(d)` converges, every `f(d)` is positive,
and `∑_{d ∈ ℤ} f(d) = 1`: `f` is a probability density on `ℤ`. -/
theorem main : ∀ t : ℝ, 0 < t → t < 1 →
    (∀ d : ℤ, Summable (term t d)) ∧ (∀ d : ℤ, 0 < f t d) ∧ HasSum (f t) 1 := by
  sorry

end OMA.S_mo_419965
