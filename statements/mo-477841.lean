import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# What's the asymptotic behaviour of `₁F₁(a, b; a z)` when `a → ∞`?

Source: https://mathoverflow.net/questions/477841
Credit: @yhay81

For the confluent hypergeometric function `₁F₁(a, 1/2; z)`, the answer derives the
leading Mehler-Heine asymptotic behaviour as `a → ∞` with `a * z = -w^2 / 4` fixed
(in the question, `a = i / (4ε)` and `z = i t^2 / ε` so `a * z = -t^2 / (4ε^2)`):
1. The limiting `₀F₁` series satisfies `₀F₁(-; 1/2; -w^2 / 4) = cos w`.
2. As `a → ∞` in `ℂ` (`Filter.cocompact ℂ`), `₁F₁(a, 1/2; -w^2 / (4 a)) → cos w`.
-/

namespace OMA.S_mo_477841

/-- Rising Pochhammer symbol `(a)_n = ∏_{j=0}^{n-1} (a + j)`. -/
def pochhammer (a : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (a + (j : ℂ))

/-- Confluent hypergeometric series `₁F₁(a, b; z)`. -/
noncomputable def hyp1F1 (a b z : ℂ) : ℂ :=
  ∑' n : ℕ, pochhammer a n / (pochhammer b n * (n.factorial : ℂ)) * z ^ n

/-- Hypergeometric limit series `₀F₁(-; b; z)`. -/
noncomputable def hyp0F1 (b z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (pochhammer b n * (n.factorial : ℂ))

/-- Mehler-Heine confluence limit `₁F₁(a, 1/2; -w^2 / (4 a)) → ₀F₁(-; 1/2; -w^2 / 4) = cos w`
as `a → ∞` in `ℂ`. -/
theorem main :
    ∀ w : ℂ,
      hyp0F1 (1 / 2) (-w ^ 2 / 4) = Complex.cos w ∧
      Filter.Tendsto (fun a : ℂ => hyp1F1 a (1 / 2) (-w ^ 2 / (4 * a)))
        (Filter.cocompact ℂ) (nhds (Complex.cos w)) := by
  sorry

end OMA.S_mo_477841
