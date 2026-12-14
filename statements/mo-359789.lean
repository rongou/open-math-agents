import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hopf fibration extended to bundle over C^2

Source: https://mathoverflow.net/questions/359789
Credit: @yhay81

The `SU(2)`-invariant Hopf connection 1-form `ω = dψ + cos(θ) dφ` on `S^3 → S^2` has
curvature 2-form `F = dω = -sin(θ) dθ ∧ dφ` on `S^2`, whose integral over `S^2` is
`∫_0^{2π} ∫_0^π (-sin θ) dθ dφ = -4π ≠ 0`.

We formalize three complementary aspects answering the question:
1. **Nonzero Hopf curvature integral:** `∫_0^{2π} ∫_0^π (-sin θ) dθ dφ = -4π ≠ 0`
   (ruling out exactness of `F` on `S^2` and hence any smooth extension of the Hopf bundle
   with connection across a contractible `ℂ^2` along an embedding `S^2 ↪ ℂ^2`).
2. **Radial / `ℂ^*`-invariant extension to `ℂ^2 \ {0}`:** The explicit Hopf projection
   `h(z₁, z₂) = (2 z₁ conj(z₂) / (|z₁|^2 + |z₂|^2), (|z₁|^2 - |z₂|^2) / (|z₁|^2 + |z₂|^2))`
   maps `ℂ^2 \ {0}` into `S^2 ⊂ ℂ × ℝ` and is invariant under all `λ ∈ ℂ \ {0}`.
3. **Failure of continuous extension to the origin `0 ∈ ℂ^2`:** No continuous map
   `H : ℂ × ℂ → ℂ × ℝ` agrees with `h` on `ℂ^2 \ {0}` (the directional limits along
   `(t, 0)` and `(0, t)` as `t → 0⁺` are `(0, 1)` and `(0, -1)`).
-/

namespace OMA.S_mo_359789

noncomputable def hopfMap (z : ℂ × ℂ) : ℂ × ℝ :=
  let denom : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  ((2 : ℂ) * z.1 * starRingEnd ℂ z.2 / (denom : ℂ), (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) / denom)

theorem main :
    -- (1) Nonzero Hopf curvature integral on S^2
    ((∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, -Real.sin θ) = -(4 * Real.pi) ∧
     (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, -Real.sin θ) ≠ 0) ∧
    -- (2) Explicit Hopf map lands in S^2 and is ℂ*-invariant on ℂ^2 \ {0}
    (∀ z : ℂ × ℂ, z ≠ 0 →
      ‖(hopfMap z).1‖ ^ 2 + (hopfMap z).2 ^ 2 = 1 ∧
      ∀ lam : ℂ, lam ≠ 0 → hopfMap (lam * z.1, lam * z.2) = hopfMap z) ∧
    -- (3) No continuous extension of the Hopf map across the origin 0 ∈ ℂ^2
    (¬ ∃ H : ℂ × ℂ → ℂ × ℝ, Continuous H ∧ ∀ z : ℂ × ℂ, z ≠ 0 → H z = hopfMap z) := by
  sorry

end OMA.S_mo_359789
