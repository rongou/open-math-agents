import Mathlib

/-!
# Equivalent definition of real interpolation space

Source: https://mathoverflow.net/questions/344266
Credit: @bufoproover

Let E₀ and E₁ be Banach spaces over the same real or complex scalar field,
with a continuous injective linear map i : E₁ → E₀. Let θ be a strictly
increasing real sequence indexed by j = 0, 1, …, with θ₀ = 1 and
θⱼ₊₁ / θⱼ bounded above. No divergence assumption is imposed on θ.
Put Δⱼ = θⱼ₊₁ − θⱼ.

For 0 < α < 1, an element u of E₁ belongs to E′α if there are a real
constant M and a sequence vⱼ in E₁ such that the partial sums of
Δⱼ • i(vⱼ), starting at j = 0, converge to i(u) in E₀, and for every j,
‖i(vⱼ)‖₀ ≤ M θⱼ^(−α−1) and ‖vⱼ‖₁ ≤ M θⱼ^(−α).
The E′α norm is the infimum of the admissible constants M.

For u in E₀ and t > 0, use K(t,u) = inf {‖u − i(v)‖₀ + t ‖v‖₁ : v ∈ E₁}.
The interpolation norm is the Lebesgue L∞ norm of t ↦ t⁻¹ K(t,u)
on (0,∞), retaining the exponent −1 as posted. The interpolation space
consists of the elements of E₀ with finite interpolation norm.

Does this space equal the image of E′α in E₀, with equivalent norms?
The affirmative assertion requires positive comparison constants in both
directions, independent of u for each fixed choice of the data.
-/

namespace OMA.S_mo_344266

open Filter MeasureTheory

variable {𝕜 E₀ E₁ : Type*}
  [RCLike 𝕜] [NormedAddCommGroup E₀] [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 E₁]

def admissibleBounds (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ) (α : ℝ)
    (u : E₁) : Set ℝ :=
  {M | ∃ v : ℕ → E₁,
    Tendsto
      (fun n : ℕ => (Finset.range n).sum fun j =>
        (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • i (v j))
      atTop (nhds (i u)) ∧
    ∀ j : ℕ, ‖i (v j)‖ ≤ M * Real.rpow (θ j) (-α - 1) ∧
      ‖v j‖ ≤ M * Real.rpow (θ j) (-α)}

def decompositionSpace (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ) (α : ℝ) : Set E₀ :=
  (fun u : E₁ => i u) '' {u : E₁ | (admissibleBounds i θ α u).Nonempty}

noncomputable def decompositionNorm (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ)
    (α : ℝ) (u : E₁) : ℝ :=
  sInf (admissibleBounds i θ α u)

noncomputable def kFunctional (i : E₁ →L[𝕜] E₀) (t : ℝ) (u : E₀) : ℝ :=
  ⨅ v : E₁, ‖u - i v‖ + t * ‖v‖

noncomputable def interpolationNorm (i : E₁ →L[𝕜] E₀) (u : E₀) : ENNReal :=
  eLpNorm (fun t : ℝ => t⁻¹ * kFunctional i t u) ⊤
    (volume.restrict (Set.Ioi (0 : ℝ)))

def interpolationSpace (i : E₁ →L[𝕜] E₀) : Set E₀ :=
  {u | interpolationNorm i u < ⊤}

theorem main :
    CompleteSpace E₀ → CompleteSpace E₁ →
    ∀ (i : E₁ →L[𝕜] E₀), Function.Injective i →
      ∀ (θ : ℕ → ℝ), StrictMono θ → θ 0 = 1 →
        (∃ B : ℝ, ∀ j : ℕ, θ (j + 1) / θ j ≤ B) →
        ∀ (α : ℝ), 0 < α → α < 1 →
          interpolationSpace i = decompositionSpace i θ α ∧
            ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
              ∀ u : E₁, (admissibleBounds i θ α u).Nonempty →
                c * decompositionNorm i θ α u ≤ (interpolationNorm i (i u)).toReal ∧
                (interpolationNorm i (i u)).toReal ≤ C * decompositionNorm i θ α u := by
  sorry

end OMA.S_mo_344266
