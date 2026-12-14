import OMAStatements.S_arxiv_2610_08976

/-!
# Reduction of arxiv-2610.08976 (endpoint weak (1,1) multiplier theorem on the Engel group)

The target asks, for the spectral resolution of the sub-Laplacian on the Engel group, for a
constant C such that every bounded measurable multiplier F with finite local Sobolev norm of
order 2 has a spectral multiplier operator F(L) on L², and F(L) is weak type (1,1) on L¹ ∩ L²
with bound C · ‖F‖_{loc H²} · ‖u‖₁.

The two ingredients are split:

* H1 (functional calculus): every bounded measurable F admits a bounded operator T on L² whose
  quadratic form is ⟨u, T u⟩ = ∫ F dμ_u, where μ_u is the spectral measure of u.
* H2 (the multiplier estimate, the heart of the paper): there is a constant C such that any
  such operator T satisfies the endpoint weak (1,1) bound. Since a complex quadratic form
  determines the operator, H2 is a statement about F(L) itself.

The main theorem takes C from H2 and the operator from H1.
-/

namespace OMA.R_arxiv_2610_08976_R1

open Filter MeasureTheory Set OMA.S_arxiv_2610_08976
open scoped ContDiff ENNReal FourierTransform

/-- Bounded measurable spectral calculus for an Engel spectral resolution. -/
def H1 : Prop :=
  ∀ R : SpectralResolution, IsEngelResolution R →
    ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ B : ℝ, ∀ s, ‖F s‖ ≤ B) →
      ∃ T : L2 →L[ℂ] L2, IsMultiplier R F T

/-- The endpoint (s = 2) weak (1,1) estimate for every operator realising the multiplier. -/
def H2 : Prop :=
  ∀ R : SpectralResolution, IsEngelResolution R →
    ∀ χ : ℝ → ℂ, χ ≠ 0 → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ B : ℝ, ∀ s, ‖F s‖ ≤ B) →
        localSobolevTwo χ F < ⊤ →
        ∀ T : L2 →L[ℂ] L2, IsMultiplier R F T →
          ∀ u : L2, MemLp (u : Engel → ℂ) 1 volume →
            weakL1 (T u) ≤ ENNReal.ofReal C * localSobolevTwo χ F *
              eLpNorm (u : Engel → ℂ) 1 volume

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_08976.main := by
  intro h1 h2 R hR χ hχ0 hχs hχc hχt
  obtain ⟨C, hC, hbound⟩ := h2 R hR χ hχ0 hχs hχc hχt
  refine ⟨C, hC, fun F hF hB hS => ?_⟩
  obtain ⟨T, hT⟩ := h1 R hR F hF hB
  exact ⟨T, hT, hbound F hF hB hS T hT⟩

end OMA.R_arxiv_2610_08976_R1
