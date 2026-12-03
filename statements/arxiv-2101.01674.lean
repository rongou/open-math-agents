import Mathlib

/-!
# An exponential sum from Seifert fibered spaces and modular tensor categories

Source: https://arxiv.org/abs/2101.01674, Lemma `lemma:mtc` (Shawn X. Cui, Yang Qiu and
Zhenghan Wang, "From Three Dimensional Manifolds to Modular Tensor Categories"): for `r` odd and
`* ∈ {0, 1}`,
`T(p, j, l, *) = ∑_{m ∈ [p]^*} (e^{(j+l)mrπi/p} - e^{(j-l)mrπi/p} - e^{(-j+l)mrπi/p} + e^{(-j-l)mrπi/p})`,
where `[p]^1` (`[p]^0`) is the set of odd (even) integers from `1` to `p - 1`, takes the values
listed in seven cases: for `p` odd, `j ≠ l`, `j + l` odd it is `(-1)^* p` if `j + l = p` and `0`
otherwise; for `p` odd, `j ≠ l`, `j + l` even it is `0`; for `p` odd, `j = l` it is `-p`; for `p`
even, `j ≠ l`, `j + l` odd it is `0`; for `p` even, `j ≠ l`, `j + l` even it is `(-1)^* p` if
`j + l = p` and `0` otherwise; for `p` even and `j = l`, `T(p, j, l, 0)` is `0` if `j + l = p` and
`-p` otherwise, and `T(p, j, l, 1)` is `-2p` if `j + l = p` and `-p` otherwise.

Conventions: `* = s ∈ {0, 1}`, `p ≥ 2`. The printed lemma assumes only that `r` is odd; in the
paper `r` is coprime to `p` and `j, l` are labels in `1, …, p - 1`, and these hypotheses are
stated here (without `gcd(r, p) = 1` the values fail, e.g. for `r = p = 3`; with `j = l = 0` the
sum is `0`, not `-p`). All seven cases are stated.

Not stated: the paper's construction of premodular categories from Seifert fibered spaces and the
conjecture in its abstract (modularity versus being a `ℤ₂` homology sphere).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2101_01674

/-- `T(p, j, l, s)`: the sum over `m ∈ [1, p - 1]` with `m ≡ s (mod 2)`. -/
noncomputable def Tsum (p r j l s : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s),
    (Complex.exp (((j : ℂ) + l) * m * r * Real.pi / p * Complex.I) -
      Complex.exp (((j : ℂ) - l) * m * r * Real.pi / p * Complex.I) -
      Complex.exp ((-(j : ℂ) + l) * m * r * Real.pi / p * Complex.I) +
      Complex.exp ((-(j : ℂ) - l) * m * r * Real.pi / p * Complex.I))

/-- The seven cases of the lemma, for `r` odd and coprime to `p`, `1 ≤ j, l ≤ p - 1`. -/
theorem main : ∀ p r j l s : ℕ, 2 ≤ p → Odd r → Nat.Coprime r p →
    1 ≤ j → j ≤ p - 1 → 1 ≤ l → l ≤ p - 1 → s ≤ 1 →
    (Odd p → j ≠ l → Odd (j + l) → Tsum p r j l s = if j + l = p then (-1 : ℂ) ^ s * p else 0) ∧
    (Odd p → j ≠ l → Even (j + l) → Tsum p r j l s = 0) ∧
    (Odd p → j = l → Tsum p r j l s = -(p : ℂ)) ∧
    (Even p → j ≠ l → Odd (j + l) → Tsum p r j l s = 0) ∧
    (Even p → j ≠ l → Even (j + l) → Tsum p r j l s = if j + l = p then (-1 : ℂ) ^ s * p else 0) ∧
    (Even p → j = l → s = 0 → Tsum p r j l s = if j + l = p then 0 else -(p : ℂ)) ∧
    (Even p → j = l → s = 1 → Tsum p r j l s = if j + l = p then -2 * (p : ℂ) else -(p : ℂ)) := by
  sorry

end OMA.S_arxiv_2101_01674
