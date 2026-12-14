import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OMA.S_mo_413170

/--
Coordinate-free Fubini–Study Hermitian $(1,1)$-form on a complex inner product space $V$
at a nonzero vector $a \in V$:
$$\omega_{\mathrm{FS}}(a)(\xi, \eta) =
  \frac{\langle \xi, \eta \rangle \|a\|^2 - \langle \xi, a \rangle \langle a, \eta \rangle}{\|a\|^4}.$$
-/
noncomputable def fubiniStudyForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a ξ η : V) : ℂ :=
  (inner ℂ ξ η * ((‖a‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ a * inner ℂ a η) / ((‖a‖ ^ 4 : ℝ) : ℂ)

/--
In MathOverflow question 413170 ("Curvature of the tautological line bundle of a projectivized
vector bundle"), the asker considers a Hermitian holomorphic vector bundle $(E, h) \to X$ and
the tautological line bundle $\mathcal{O}_E(1) \to \mathbb{P}(E^*)$, asking whether the
curvature $(1,1)$-form $\Theta(\mathcal{O}_E(1))_a$ decomposes cleanly into a horizontal
curvature term $\langle R^E a, a \rangle / \|a\|^2$ plus the fiberwise Fubini–Study form
$\omega_{\mathrm{FS}}(a)$ with no mixed horizontal-vertical terms, and asking for a
coordinate-free formula.

We formalize the coordinate-free Fubini–Study form $\omega_{\mathrm{FS}}(a)$ on any complex
inner product space $V$ and establish:
1. Hermitian symmetry, scale invariance $\omega_{\mathrm{FS}}(c a)(c \xi, c \eta) = \omega_{\mathrm{FS}}(a)(\xi, \eta)$
   ($c \in \mathbb{C}^\times$), and vanishing on the radial direction $\mathbb{C} a$ (so it
   descends to the projective fiber $\mathbb{P}(V)$).
2. Positivity: $\omega_{\mathrm{FS}}(a)(\xi, \xi)$ is real and non-negative for all $\xi \in V$,
   and strictly positive whenever $\xi \in a^\perp \setminus \{0\}$.
3. Exact horizontal–vertical curvature splitting of $\partial\bar\partial \log(\|a + (x + i y)\xi\|^2 + (u^2 + v^2)\rho)$
   at the origin (in a Chern normal frame where $h(0) = I$, $dh(0) = 0$, and $\rho = \langle R^E a, a \rangle$):
   - the vertical complex Laplacian $\frac{1}{4}(\partial_{xx} + \partial_{yy})$ equals
     $(\omega_{\mathrm{FS}}(a)(\xi, \xi)).\mathrm{re}$,
   - the horizontal complex Laplacian $\frac{1}{4}(\partial_{uu} + \partial_{vv})$ equals
     $\rho / \|a\|^2$, and
   - the mixed horizontal–vertical derivatives vanish at the origin.

Credit: @yhay81
-/
theorem main :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a : V), a ≠ 0 →
      (∀ ξ η : V, starRingEnd ℂ (fubiniStudyForm a ξ η) = fubiniStudyForm a η ξ) ∧
      (∀ (c : ℂ), c ≠ 0 → ∀ ξ η : V,
        fubiniStudyForm (c • a) (c • ξ) (c • η) = fubiniStudyForm a ξ η) ∧
      (∀ (c : ℂ) (ξ : V),
        fubiniStudyForm a (c • a) ξ = 0 ∧ fubiniStudyForm a ξ (c • a) = 0) ∧
      (∀ ξ : V,
        (fubiniStudyForm a ξ ξ).im = 0 ∧
        0 ≤ (fubiniStudyForm a ξ ξ).re ∧
        (inner ℂ a ξ = 0 → ξ ≠ 0 → 0 < (fubiniStudyForm a ξ ξ).re)) ∧
      (∀ (ξ : V) (ρ : ℝ),
        (1 / 4 : ℝ) *
          (deriv (deriv (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2))) 0 +
           deriv (deriv (fun y : ℝ => Real.log (‖a + ((y : ℂ) * Complex.I) • ξ‖ ^ 2))) 0) =
          (fubiniStudyForm a ξ ξ).re ∧
        (1 / 4 : ℝ) *
          (deriv (deriv (fun u : ℝ => Real.log (‖a‖ ^ 2 + u ^ 2 * ρ))) 0 +
           deriv (deriv (fun v : ℝ => Real.log (‖a‖ ^ 2 + v ^ 2 * ρ))) 0) =
          ρ / ‖a‖ ^ 2 ∧
        deriv (fun u : ℝ => deriv (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2 + u ^ 2 * ρ)) 0) 0 = 0) := by
  sorry

end OMA.S_mo_413170
