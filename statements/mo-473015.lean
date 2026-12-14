import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Disproof of the relative dd^c-lemma on E × U (elliptic curve times open ball)
Source: https://mathoverflow.net/questions/473015

The question asks whether the `dd^c`-lemma holds on `X_U = f⁻¹(U)` (possibly
after shrinking `U`) for a surjective map `f : X → Y` of compact Kähler
varieties. As shown in the comment, the answer is no: on `X = E × U` (where
`E = ℂ / (ℤ + iℤ)` is a compact elliptic curve and `U ⊂ ℂ` is an open ball
with coordinate `w`), the `d`-exact `(1,1)`-form `α = d(w d z̄) = dw ∧ d z̄`
restricts to `0` on every fiber `E × {w}`, so any smooth potential `u` with
`dd^c u = α` on `E × V` (`V ⊂ U` nonempty open) must be harmonic on each
compact fiber `E × {w}` (`u_xx + u_yy = 0`), hence constant on fibers
`u(x, y, s) = u(0, 0, s)`, forcing its mixed derivative `∂_x ∂_s u` to vanish
identically, contradicting `∂_x ∂_s u = 1`.

We formalize the existence of such a `ℤ²`-periodic `C²` potential `u(x, y, s)`
(for a real parameter `s` in a nonempty open interval `(a, b)`) satisfying
`u_xx + u_yy = 0` on fibers and `∂_x (∂_s u)(0, 0, s₀) = 1` at some `s₀ ∈ (a, b)`,
and disprove it in `OMA.disproof` via periodic integration by parts on `[0, 1]²`.

Credit: @yhay81
-/

namespace OMA.S_mo_473015

theorem main :
    ∃ (s₀ : ℝ) (u : ℝ → ℝ → ℝ → ℝ),
      -- 1-periodic in both fiber coordinates (x, y) ∈ ℝ² / ℤ²
      (∀ x y s : ℝ, u (x + 1) y s = u x y s) ∧
      (∀ x y s : ℝ, u x (y + 1) s = u x y s) ∧
      -- C² regularity in the fiber coordinates (x, y) for each base parameter s
      (∀ s : ℝ,
        (∀ y : ℝ, Differentiable ℝ (fun x => u x y s)) ∧
        (∀ y : ℝ, Differentiable ℝ (fun x => deriv (fun t => u t y s) x)) ∧
        (∀ x : ℝ, Differentiable ℝ (fun y => u x y s)) ∧
        (∀ x : ℝ, Differentiable ℝ (fun y => deriv (fun t => u x t s) y)) ∧
        Continuous (fun p : ℝ × ℝ => u p.1 p.2 s) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun t => u t p.2 s) p.1) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun t => u p.1 t s) p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun x => deriv (fun t => u t p.2 s) x) p.1) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun y => deriv (fun t => u p.1 t s) y) p.2)) ∧
      -- Vanishing on fibers: Δ_{x,y} u = u_xx + u_yy = 0 on E × {s}
      (∀ x y s : ℝ,
        deriv (fun t => deriv (fun r => u r y s) t) x +
        deriv (fun t => deriv (fun r => u x r s) t) y = 0) ∧
      -- Nonzero mixed fiber-base derivative (from α = dw ∧ d z̄)
      deriv (fun x => deriv (fun s => u x 0 s) s₀) 0 = 1 := by
  sorry

end OMA.S_mo_473015
