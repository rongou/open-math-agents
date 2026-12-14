import FormalConjectures.ErdosProblems.«241»

/-!
# Bose-Chowla conjecture: case split into r = 2, lower bound, and upper bound for r >= 3

The target says `f N r ~ N ^ (1 / r)` for every `r >= 2`. It is split into
three steps with disjoint responsibilities:

* `H1`, the sharp lower bound `(1 + o(1)) N ^ (1 / r) <= f N r` for all
  `r >= 2`. This is the known Bose-Chowla construction direction.
* `H2`, the sharp upper bound `f N r <= (1 + o(1)) N ^ (1 / r)` for all
  `r >= 3`. This is the open core: for `r = 3` the best known constant is
  about `1.5155` rather than `1`, and every `r >= 4` is open as well.
* `H3`, the full asymptotic for `r = 2`. This is the known Sidon case.

`main` discharges `r = 2` by `H3` and squeezes `H1` against `H2` otherwise.
-/

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R3

open Filter Asymptotics

/-- Lower bound: for every `r >= 2`, `(1 + o(1)) N ^ (1 / r) <= f N r`. -/
def H1 : Prop := ∀ r : ℕ, 2 ≤ r → ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
  ∀ᶠ N in atTop, (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / r) ≤ (Erdos241.f N r : ℝ)

/-- Upper bound: for every `r >= 3`, `f N r <= (1 + o(1)) N ^ (1 / r)`. -/
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
  ∀ᶠ N in atTop, (Erdos241.f N r : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / r)

/-- The case `r = 2`: Sidon sets satisfy `f N 2 ~ N ^ (1 / 2)`. -/
def H3 : Prop := Erdos241.BoseChowlaConjecture 2

theorem main : H1 → H2 → H3 → type_of% @Erdos241.erdos_241.variants.generalization := by
  intro h1 h2 h3 r hr
  by_cases h : r = 2
  · subst h
    exact h3
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨e₁, he₁, hlow⟩ := h1 r hr
    obtain ⟨e₂, he₂, hupp⟩ := h2 r hr3
    unfold Erdos241.BoseChowlaConjecture IsEquivalent
    refine IsLittleO.of_bound (fun c hc => ?_)
    filter_upwards [he₁.bound hc, he₂.bound hc, hlow, hupp] with N b₁ b₂ l u
    simp only [norm_one, mul_one, Real.norm_eq_abs] at b₁ b₂
    have hv : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / r) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv, Pi.sub_apply,
      abs_sub_le_iff]
    obtain ⟨b₁l, b₁u⟩ := abs_le.mp b₁
    obtain ⟨b₂l, b₂u⟩ := abs_le.mp b₂
    constructor
      <;> nlinarith [mul_le_mul_of_nonneg_right b₂u hv,
        mul_le_mul_of_nonneg_right b₁l hv]

end OMA.R_Erdos241_erdos_241_variants_generalization_R3
