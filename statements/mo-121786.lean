import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Characterizing the Dual of W_0^{s,p}

Source: https://mathoverflow.net/questions/121786
Credit: @yhay81

As described in Adams's characterization (cited in the answer), a Sobolev space `W^{1,p}(Ω)`
or fractional Sobolev space `W^{s,p}(Ω)` embeds isometrically into a product of `L^p` spaces
`J : W →L[ℝ] E × F` (for instance `u ↦ (u, ∇u)` or `u ↦ (u, (x, y) ↦ u(x) - u(y))`).
By the Hahn-Banach theorem, every continuous linear functional `f : W →L[ℝ] ℝ` is represented
by a pair `(ψ₀, ψ₁) ∈ E' × F'` with `f w = ψ₀ (J w).1 + ψ₁ (J w).2` for all `w : W`,
satisfying the exact norm bound `‖ψ₀‖ ≤ ‖f‖`, `‖ψ₁‖ ≤ ‖f‖`, and
`∀ x : E × F, |ψ₀ x.1 + ψ₁ x.2| ≤ ‖f‖ * ‖x‖`.
-/

namespace OMA.S_mo_121786

theorem main :
    ∀ {W E F : Type*}
      [SeminormedAddCommGroup W] [NormedSpace ℝ W]
      [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      [SeminormedAddCommGroup F] [NormedSpace ℝ F]
      (J : W →L[ℝ] E × F),
      (∀ w : W, ‖J w‖ = ‖w‖) →
      ∀ f : W →L[ℝ] ℝ,
        ∃ (ψ₀ : E →L[ℝ] ℝ) (ψ₁ : F →L[ℝ] ℝ),
          (∀ w : W, f w = ψ₀ (J w).1 + ψ₁ (J w).2) ∧
          ‖ψ₀‖ ≤ ‖f‖ ∧
          ‖ψ₁‖ ≤ ‖f‖ ∧
          ∀ x : E × F, |ψ₀ x.1 + ψ₁ x.2| ≤ ‖f‖ * ‖x‖ := by
  sorry

end OMA.S_mo_121786
