import Mathlib

namespace OMA.S_mo_398524

/-- The ideal sinc filter `ϕ(x) = sin(π x) / (π x)` with `ϕ(0) = 1`. -/
noncomputable def sincFilter (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

/-- Fractional translation `T_s v` of a finitely supported signal `v : ℤ →₀ ℝ`. -/
noncomputable def fracTrans (s : ℝ) (v : ℤ →₀ ℝ) : ℤ → ℝ :=
  fun i => v.sum fun j vj => vj * sincFilter ((i : ℝ) + s - (j : ℝ))

/-- Convolution operator with a finitely supported kernel `h : ℤ →₀ ℝ`. -/
def convOp (h : ℤ →₀ ℝ) (v : ℤ → ℝ) : ℤ → ℝ :=
  fun i => h.sum fun k hk => hk * v (i - k)

/-- A linear operator `A` on real signals `ℤ → ℝ` with finite stencil at each coordinate
maps finitely supported signals to finitely supported signals and commutes with all fractional
translations `T_s` if and only if `A` is a convolution operator with a finitely supported kernel. -/
theorem main :
    ∀ (A : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ)),
      (∀ i : ℤ, ∃ S : Finset ℤ, ∀ v : ℤ → ℝ, (∀ j ∈ S, v j = 0) → A v i = 0) →
      ((∃ h : ℤ →₀ ℝ, ∀ v : ℤ → ℝ, A v = convOp h v) ↔
        ((∀ v : ℤ →₀ ℝ, ∃ w : ℤ →₀ ℝ, (w : ℤ → ℝ) = A v) ∧
         (∀ (s : ℝ) (v w : ℤ →₀ ℝ), (w : ℤ → ℝ) = A v → A (fracTrans s v) = fracTrans s w))) := by
  sorry

end OMA.S_mo_398524
