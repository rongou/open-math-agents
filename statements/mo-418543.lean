import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Smoothness of distance function induced by Finsler metric

Source: https://mathoverflow.net/questions/418543
Credit: @yhay81

Consider `ℝ^N` endowed with a Minkowski (possibly asymmetric/non-reversible) Finsler norm
`φ : (Fin N → ℝ) → ℝ` (positive on nonzero vectors, positively homogeneous, and coercive)
and a half-space `E = {y : ⟨ν, y⟩ ≤ 0}` with `ν ≠ 0` (the tangent-space model of a smooth
hypersurface boundary `∂E`).

We prove that the reversed-argument signed distance function from the question,
`d_E(x) = inf_{y ∈ E} φ(y - x) - inf_{y ∉ E} φ(x - y)`,
equals the linear functional `x ↦ ⟨ν, x⟩ / φ^*(-ν)` everywhere (where
`φ^*(ξ) = sup_{φ(v) = 1} ⟨ξ, v⟩` is the dual Minkowski norm), and is therefore everywhere
Fréchet differentiable (in particular on `∂E`). By contrast, the unreversed signed distance
`d_unrev(x) = inf_{y ∈ E} φ(y - x) - inf_{y ∉ E} φ(y - x)` fails to be differentiable at
`0 ∈ ∂E` whenever `φ^*(-ν) ≠ φ^*(ν)`.
-/

namespace OMA.S_mo_418543

def dot {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, u i * v i

noncomputable def dualNorm {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (ξ : Fin N → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot ξ v}

noncomputable def signedDist {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (ν x : Fin N → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ y : Fin N → ℝ, dot ν y ≤ 0 ∧ r = φ (y - x)} -
  sInf {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (x - y)}

noncomputable def unreversedSignedDist {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (ν x : Fin N → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ y : Fin N → ℝ, dot ν y ≤ 0 ∧ r = φ (y - x)} -
  sInf {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (y - x)}

theorem main :
    ∀ (N : ℕ) (φ : (Fin N → ℝ) → ℝ) (ν : Fin N → ℝ),
      ν ≠ 0 →
      (∀ v, v ≠ 0 → 0 < φ v) →
      (∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v) →
      (∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ φ v) →
      0 < dualNorm φ (-ν) ∧
      (∀ x : Fin N → ℝ, signedDist φ ν x = dot ν x / dualNorm φ (-ν)) ∧
      (∀ x : Fin N → ℝ, DifferentiableAt ℝ (signedDist φ ν) x) ∧
      (dualNorm φ (-ν) ≠ dualNorm φ ν →
        ¬ DifferentiableAt ℝ (unreversedSignedDist φ ν) 0) := by
  sorry

end OMA.S_mo_418543
