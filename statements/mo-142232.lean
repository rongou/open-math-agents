import Mathlib

/-!
# W^{2,p} regularity for solutions of elliptic equations

Source: https://mathoverflow.net/questions/142232
Credit: @agi2029

The question: for a second order elliptic equation `L u = f` in a bounded domain `Ω` (say a
ball), with `u = g` on a part `Γ` of the boundary, does `f ∈ L^p(Ω)` and
`g ∈ W^{1-1/p,p}(∂Ω)` give `u ∈ W^{2,p}(Ω)`?

Answer: no. The statement below gives a counterexample with `p = 2`, `L = Δ`, `f = 0`,
`Ω` the open unit disk in `ℝ²` and `Γ = ∂Ω` (the whole boundary, the strongest case):
a function `u` that is continuous on the closed disk (so its boundary values are
`g(θ) = u(cos θ, sin θ)`), smooth and harmonic in the open disk, in `H¹(Ω) = W^{1,2}(Ω)`,
with `g ∈ H^{1/2}(∂Ω) = W^{1-1/2,2}(∂Ω)`, yet `∂²u/∂x² ∉ L²(Ω)`, so `u ∉ W^{2,2}(Ω)`.

* `dx`, `dy`, `dxx`, `dyy` are the classical partial derivatives (`u` is smooth in the open
  disk, so they agree there with the weak derivatives).
* `g ∈ H^{1/2}(S¹)` is stated with its standard Gagliardo norm in the angle variable:
  `g ∈ L²` and `∫∫ |g(θ₁) - g(θ₂)|² / |e^{iθ₁} - e^{iθ₂}|² dθ₁ dθ₂ < ∞`, where
  `|e^{iθ₁} - e^{iθ₂}|² = 4 sin²((θ₁ - θ₂)/2)`.
* Every integrability claim is stated with `IntegrableOn`, so no claim holds by a
  non-integrable integral being read as `0`.
-/

namespace OMA.S_mo_142232

/-- The open unit disk `Ω`. -/
def openDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The closed unit disk. -/
def closedDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- `∂u/∂x`. -/
noncomputable def dx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => u (x, p.2)) p.1

/-- `∂u/∂y`. -/
noncomputable def dy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => u (p.1, y)) p.2

/-- `∂²u/∂x²`. -/
noncomputable def dxx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => dx u (x, p.2)) p.1

/-- `∂²u/∂y²`. -/
noncomputable def dyy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => dy u (p.1, y)) p.2

theorem main :
    ∃ u : ℝ × ℝ → ℝ,
      ContinuousOn u closedDisk ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u openDisk ∧
      (∀ p ∈ openDisk, dxx u p + dyy u p = 0) ∧
      MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => (u p) ^ 2 + (dx u p) ^ 2 + (dy u p) ^ 2) openDisk ∧
      MeasureTheory.IntegrableOn (fun θ : ℝ => (u (Real.cos θ, Real.sin θ)) ^ 2)
        (Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      MeasureTheory.IntegrableOn
        (fun q : ℝ × ℝ =>
          (u (Real.cos q.1, Real.sin q.1) - u (Real.cos q.2, Real.sin q.2)) ^ 2 /
            (4 * (Real.sin ((q.1 - q.2) / 2)) ^ 2))
        (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      ¬ MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => (dxx u p) ^ 2) openDisk := by
  sorry

end OMA.S_mo_142232
