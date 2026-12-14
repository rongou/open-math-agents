import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Lévy jump measure vs. sum of jumps in Itô's formula and the exponential case
Source: https://mathoverflow.net/questions/72683
Credit: @yhay81

The question asks for the exact relationship between the jump measure
`N(ds, dx) = ∑_i δ_{(t_i, Δ_i)}`, the sum-of-jumps term in Itô's formula for
Lévy processes, and the simplification for the exponential function
`f(x) = exp(x)`.

We formalize this for any finite-activity càdlàg pure-jump path
`X_t = X_0 + ∑_{t_i ≤ t} Δ_i` with strictly increasing jump times
`t : Fin n → ℝ` and jump sizes `Δ : Fin n → ℝ`:
1. At every jump time `t_k`, the path jump satisfies `X(t_k) = X_left(t_k) + Δ_k`.
2. For any `f, f' : ℝ → ℝ` and horizon `T : ℝ`, telescoping yields the exact
   Itô-jump decomposition
   `f(X(T)) - f(X_0) = ∑_{t_i ≤ T} f'(X_left(t_i)) * Δ_i + jumpMeasureIntegral`,
   where the jump-measure integral against `N = ∑_i δ_{(t_i, Δ_i)}` on
   `(-∞, T] × ℝ` is `∑_{t_i ≤ T} (f(X_left(t_i) + Δ_i) - f(X_left(t_i)) - Δ_i * f'(X_left(t_i)))`.
3. In the exponential case `f(x) = exp(x)`, this simplifies to the exact
   Doléans-Dade telescoping identity
   `exp(X(T)) - exp(X_0) = ∑_{t_i ≤ T} exp(X_left(t_i)) * (exp(Δ_i) - 1)`
   and its Itô-remainder form
   `exp(X(T)) - exp(X_0) = ∑_{t_i ≤ T} exp(X_left(t_i)) * Δ_i + ∑_{t_i ≤ T} exp(X_left(t_i)) * (exp(Δ_i) - 1 - Δ_i)`.
-/

namespace OMA.S_mo_72683

/-- Right-continuous pure-jump path `X(s) = X_0 + ∑_{t_i ≤ s} Δ_i`. -/
noncomputable def jumpPath {n : ℕ} (X₀ : ℝ) (t Δ : Fin n → ℝ) (s : ℝ) : ℝ :=
  X₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ s), Δ i

/-- Left-limit path `X(s-) = X_0 + ∑_{t_i < s} Δ_i`. -/
noncomputable def jumpPathLeft {n : ℕ} (X₀ : ℝ) (t Δ : Fin n → ℝ) (s : ℝ) : ℝ :=
  X₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => t i < s), Δ i

/-- Integral of a jump functional `Φ(s, x)` against the finite-activity jump
measure `N = ∑_i δ_{(t_i, Δ_i)}` over `(-∞, T] × ℝ`. -/
noncomputable def jumpMeasureInt {n : ℕ} (t Δ : Fin n → ℝ) (T : ℝ)
    (Φ : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ T), Φ (t i) (Δ i)

theorem main :
    ∀ {n : ℕ} (X₀ : ℝ) (t Δ : Fin n → ℝ),
      StrictMono t →
      (∀ k : Fin n, jumpPath X₀ t Δ (t k) = jumpPathLeft X₀ t Δ (t k) + Δ k) ∧
      (∀ (f f' : ℝ → ℝ) (T : ℝ),
        f (jumpPath X₀ t Δ T) - f X₀ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ T),
            f' (jumpPathLeft X₀ t Δ (t i)) * Δ i) +
          jumpMeasureInt t Δ T
            (fun s x => f (jumpPathLeft X₀ t Δ s + x) - f (jumpPathLeft X₀ t Δ s) -
              x * f' (jumpPathLeft X₀ t Δ s))) ∧
      (∀ T : ℝ,
        Real.exp (jumpPath X₀ t Δ T) - Real.exp X₀ =
          jumpMeasureInt t Δ T
            (fun s x => Real.exp (jumpPathLeft X₀ t Δ s) * (Real.exp x - 1)) ∧
        Real.exp (jumpPath X₀ t Δ T) - Real.exp X₀ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ T),
            Real.exp (jumpPathLeft X₀ t Δ (t i)) * Δ i) +
          jumpMeasureInt t Δ T
            (fun s x => Real.exp (jumpPathLeft X₀ t Δ s) * (Real.exp x - 1 - x))) := by
  sorry

end OMA.S_mo_72683
