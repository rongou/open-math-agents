import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The area functional on CMC embeddings and metrics has no critical points

Source: https://mathoverflow.net/questions/398126

Credit: @yhay81

The question asks for the critical points of the area functional `𝒜([f], g)` defined on
the space `ℳ` of pairs `([f], g)` where `[f]` is an equivalence class of CMC embeddings
`f : M^n → (N^{n+1}, g)` (`n ≥ 1`) and `g` ranges over an open set `Γ` of Riemannian
metrics on `N`.

As pointed out in the comment, there are no critical points: since constant conformal
rescaling `g_t = exp(-t) • g` preserves the CMC condition and stays inside the open set
`Γ` for `|t|` sufficiently small, the curve `γ(t) = ([f], exp(-t) • g)` lies in `ℳ` and
scales the `n`-dimensional area as `𝒜(γ(t)) = exp(-(n/2) * t) * 𝒜([f], g)`. Its
derivative at `t = 0` is `-(n/2) * 𝒜([f], g) < 0` whenever `n ≥ 1` and `𝒜([f], g) > 0`,
so `([f], g)` cannot be a critical point of `𝒜`.
-/

namespace OMA.S_mo_398126

theorem main :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (ℳ : Type) (𝒜 : ℳ → ℝ)
      (_hpos : ∀ p : ℳ, 0 < 𝒜 p)
      (rescale : ∀ p : ℳ, ∃ (ε : ℝ) (γ : ℝ → ℳ),
        0 < ε ∧ γ 0 = p ∧
        ∀ t : ℝ, |t| < ε → 𝒜 (γ t) = Real.exp (-(n : ℝ) / 2 * t) * 𝒜 p),
      ∀ p : ℳ, ¬ (∀ (ε : ℝ) (γ : ℝ → ℳ), 0 < ε → γ 0 = p → HasDerivAt (𝒜 ∘ γ) 0 0) := by
  sorry

end OMA.S_mo_398126
