import FormalConjectures.ErdosProblems.«813»

/-!
# Erdős Problem 813: an integer core with exponents `1/3 + 1/a` and `1/2 - 1/b`

The target asks for reals `c₁, c₂ > 0` with `n^(1/3 + c₁) = O(h(n))` and `h(n) = O(n^(1/2 - c₂))`.
`H2` is the integer core with `c₁ = 1/a`, `c₂ = 1/b`: naturals `a ≥ 1`, `b ≥ 3`, `C`, `D` with
`n^(a+3) ≤ C h(n)^(3a)` and `h(n)^(2b) ≤ D n^(b-2)` for all `n` (natural powers). `H1` is the bridge: taking
`3a`-th and `2b`-th roots with real powers, `n^(1/3+1/a) ≤ C^(1/(3a)) h(n)` and `h(n) ≤ D^(1/(2b)) n^(1/2-1/b)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos813_erdos_813_R2

open Filter Asymptotics

/-- Bridge: the two integer power bounds give the two real `IsBigO` bounds with `c₁ = 1/a`, `c₂ = 1/b`. -/
def H1 : Prop :=
  (∃ a b C D : ℕ, 0 < a ∧ 2 < b ∧ (∀ n : ℕ, n ^ (a + 3) ≤ C * Erdos813.h n ^ (3 * a)) ∧
      ∀ n : ℕ, Erdos813.h n ^ (2 * b) ≤ D * n ^ (b - 2)) →
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop] (fun n ↦ (Erdos813.h n : ℝ)) ∧
        (fun n : ℕ ↦ (Erdos813.h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ))

/-- Integer core: `a ≥ 1`, `b ≥ 3`, `C`, `D` with `n^(a+3) ≤ C h(n)^(3a)` and `h(n)^(2b) ≤ D n^(b-2)`. -/
def H2 : Prop :=
  ∃ a b C D : ℕ, 0 < a ∧ 2 < b ∧ (∀ n : ℕ, n ^ (a + 3) ≤ C * Erdos813.h n ^ (3 * a)) ∧
      ∀ n : ℕ, Erdos813.h n ^ (2 * b) ≤ D * n ^ (b - 2)

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813 := fun h1 h2 => h1 h2

end OMA.R_Erdos813_erdos_813_R2
