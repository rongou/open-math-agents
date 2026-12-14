import FormalConjectures.ErdosProblems.«241»

-- Reduction Erdos241.erdos_241.variants.generalization.R2 of Erdős Problem 241 (Bose-Chowla)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Monotonicity & `Real.rpow`-Free `r`-th Power Reduction of Bose–Chowla (Erdős #241)

Eliminates `Real.rpow` (`N ^ (1 / r)`) and `~[atTop]` from `Erdos241.erdos_241.variants.generalization`:
1. `H1`: **Monotonicity of `Erdos241.f` & Exact `r`-th Power Asymptotic Bridge** —
   (a) `N ≤ M → Erdos241.f N r ≤ Erdos241.f M r` for all `r, N, M : ℕ`.
   (b) For any `r ≥ 2`, `Erdos241.BoseChowlaConjecture r` holds iff for every `ε ∈ (0, 1)`,
       eventually in `N`, `(1 - ε) ^ r * N ≤ (Erdos241.f N r : ℝ) ^ r ≤ (1 + ε) ^ r * N`.
2. `H2`: **`Real.rpow`-Free `r`-th Power Bose–Chowla Core** — for every `r ≥ 2` and `ε ∈ (0, 1)`,
   eventually `(1 - ε) ^ r * N ≤ (Erdos241.f N r : ℝ) ^ r ≤ (1 + ε) ^ r * N`.
-/

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R2

open Filter Finset
open scoped Asymptotics

/-- Monotonicity of `Erdos241.f` plus exact `r`-th power characterization of `BoseChowlaConjecture r`. -/
def H1 : Prop :=
  (∀ r N M : ℕ, N ≤ M → Erdos241.f N r ≤ Erdos241.f M r) ∧
  (∀ r : ℕ, 2 ≤ r →
    (Erdos241.BoseChowlaConjecture r ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ N : ℕ in atTop,
        (1 - ε) ^ r * (N : ℝ) ≤ (Erdos241.f N r : ℝ) ^ r ∧
        (Erdos241.f N r : ℝ) ^ r ≤ (1 + ε) ^ r * (N : ℝ)))

/-- `Real.rpow`-free `r`-th power Bose–Chowla asymptotic core. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ N : ℕ in atTop,
    (1 - ε) ^ r * (N : ℝ) ≤ (Erdos241.f N r : ℝ) ^ r ∧
    (Erdos241.f N r : ℝ) ^ r ≤ (1 + ε) ^ r * (N : ℝ)

theorem main : H1 → H2 → type_of% @Erdos241.erdos_241.variants.generalization := by
  rintro ⟨_, hiff⟩ hcore r hr
  exact (hiff r hr).mpr (hcore r hr)

end OMA.R_Erdos241_erdos_241_variants_generalization_R2
