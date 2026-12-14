import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# MathOverflow 477957: WKB asymptotic expansion and global transport solution for the cubic NLWE

Formalizes the leading-order WKB expansion and global-in-time non-obstruction of the
transport equation for the weakly nonlinear cubic wave equation
`-∂_{tt} u + Δ u = α(x) |u|² u` (MathOverflow 477957, Barreto–Stefanov):

1. **Exact WKB substitution**: for `h > 0`, unit direction `ω : Fin d → ℝ` (`∑ k, ω_k² = 1`),
   and oscillatory ansatz `u(x, t) = h^{-1/2} exp(i(x·ω - t)/h) a(x, t)`, the `O(h^{-5/2})`
   eikonal term vanishes identically and the wave residual decomposes into the `O(h^{-3/2})`
   transport term `2i(∂_t a + ω·∇ a) - α |a|² a` plus the `O(h^{-1/2})` lower-order term
   `-∂_{tt} a + Δ a`.
2. **Modulus conservation along characteristics**: any differentiable solution `b : ℝ → ℂ` of
   the characteristic transport ODE `2i b'(s) = α(s) |b(s)|² b(s)` (with real `α`) has
   constant modulus `|b(s)|² = |b(0)|²`.
3. **Global existence (non-obstruction)**: for any initial amplitude `b₀ : ℂ` and any
   antiderivative `A` of `α`, the explicit global function
   `b(s) = b₀ exp(-(i/2) |b₀|² (A(s) - A(0)))` solves the characteristic transport ODE for all
   `s ∈ ℝ`.

Credit: @yhay81
-/

namespace OMA.S_mo_477957

/-- Second-order WKB residual identity for `u(x, t) = c * exp(i φ(x, t)) * a(x, t)` where
`c = 1 / √h` (`h > 0`), `φ(x, t) = (∑ k, x k * ω k - t) / h`, and `∑ k, ω k ^ 2 = 1`. -/
noncomputable def wkbOsc (h : ℝ) (c : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) * f s

theorem main :
    (∀ (d : ℕ) (h : ℝ) (ω : Fin d → ℝ) (α : ℝ)
      (a0 at1 att : ℂ) (ax axx : Fin d → ℂ) (φ : ℝ),
      0 < h → (∑ k : Fin d, ω k ^ 2) = 1 →
      let E : ℂ := ((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * (φ : ℂ));
      let utt : ℂ := E * ((-(1 / h ^ 2 : ℝ) : ℂ) * a0 - (2 * Complex.I / (h : ℂ)) * at1 + att);
      let uxx : Fin d → ℂ := fun k => E * ((-(ω k ^ 2 / h ^ 2 : ℝ) : ℂ) * a0 + (2 * Complex.I * (ω k : ℂ) / (h : ℂ)) * ax k + axx k);
      -utt + (∑ k : Fin d, uxx k) - (α : ℂ) * ((‖E * a0‖ ^ 2 : ℝ) : ℂ) * (E * a0) =
        E * (((1 / (h : ℂ)) * (2 * Complex.I * (at1 + ∑ k : Fin d, (ω k : ℂ) * ax k) -
              (α : ℂ) * ((‖a0‖ ^ 2 : ℝ) : ℂ) * a0)) +
            (-att + ∑ k : Fin d, axx k))) ∧
    (∀ (h c : ℝ) (f f' : ℝ → ℂ) (s : ℝ),
      0 < h →
      HasDerivAt f (f' s) s →
      HasDerivAt (wkbOsc h c f)
        (((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) *
          ((Complex.I * (c : ℂ) / (h : ℂ)) * f s + f' s)) s) ∧
    (∀ (b : ℝ → ℂ) (α : ℝ → ℝ),
      (∀ s, HasDerivAt b (-(Complex.I / 2) * (α s : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) * b s) s) →
      ∀ s, ‖b s‖ ^ 2 = ‖b 0‖ ^ 2) ∧
    (∀ (b₀ : ℂ) (α A : ℝ → ℝ),
      (∀ s, HasDerivAt A (α s) s) →
      ∃ b : ℝ → ℂ,
        b 0 = b₀ ∧
        (∀ s, ‖b s‖ ^ 2 = ‖b₀‖ ^ 2) ∧
        (∀ s, HasDerivAt b (-(Complex.I / 2) * (α s : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) * b s) s)) := by
  sorry

end OMA.S_mo_477957
