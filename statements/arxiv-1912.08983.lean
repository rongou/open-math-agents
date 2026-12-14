import Mathlib

/-!
# A radial weak supersolution that is not a viscosity supersolution: the weak part

Source: https://arxiv.org/abs/1912.08983, the Example in Section 4 (Jarkko Siltakoski,
"Equivalence between radial solutions of different non-homogeneous p-Laplacian type
equations").

Setting of the paper: `q > 1`, `N > 1`, `κ = (p - 1)/(q - 1)` and
`d = (N - 1)(q - 1)/(p - 1) + 1`. For `p > N` and `f ≡ 0` the Example takes
`v(r) = r^(1 - α)/(1 - α)` on `(0, R)` with `α = (N - 1)/(p - 1)` and shows that
`v' = r^(-α)`, that `-α q + d - 1 > -1` (so `v'` lies in the weighted space
`L^q(r^(d-1), (0, R))`), and that
`∫₀ᴿ κ |v'|^(q-2) v' φ' r^(d-1) dr = 0` for every test function `φ`.

Here `r^s` is `Real.rpow`, `v'` is `deriv v`, and the integral is the interval integral.
The identity is stated for every `C¹` function `φ` with `φ 0 = 0` and `φ R = 0`, which
contains the paper's non-negative test functions `φ ∈ C₀^∞(0, R)`.

Credit: @yhay81

Not stated: the second half of the Example, that `u(x) = v(|x|)` is not a viscosity
supersolution of the normalized `p`-Laplacian equation, and the paper's equivalence
theorems.
-/

namespace OMA.S_arxiv_1912_08983

theorem main : ∀ p q N α κ d : ℝ, 1 < q → 1 < N → N < p →
    α = (N - 1) / (p - 1) → κ = (p - 1) / (q - 1) → d = (N - 1) * (q - 1) / (p - 1) + 1 →
    (∀ r : ℝ, 0 < r →
        HasDerivAt (fun s : ℝ => s ^ (1 - α) / (1 - α)) (r ^ (-α)) r) ∧
      -α * q + d - 1 > -1 ∧
      ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 → φ R = 0 →
        ∫ r in (0 : ℝ)..R,
          κ * |deriv (fun s : ℝ => s ^ (1 - α) / (1 - α)) r| ^ (q - 2) *
            deriv (fun s : ℝ => s ^ (1 - α) / (1 - α)) r * deriv φ r * r ^ (d - 1) = 0 := by
  sorry

end OMA.S_arxiv_1912_08983
