import Mathlib.Analysis.Complex.Basic

/-!
# Bergman kernel Hermitian symmetry, diagonal positivity, and Cauchy–Schwarz bound

Source: https://mathoverflow.net/questions/62494 (question body).

In discussing the leading coefficient `b₀^{(m)}(z, w̄) = (∑ s_i(z) s_i(w̄))^m` of the Bergman
kernel expansion in terms of an orthonormal basis `(s_i)` of holomorphic sections, we state the
fundamental algebraic properties of the finite-rank kernel
`K(z, w) = ∑ i : Fin N, s i z * star (s i w)` for any family `s : Fin N → X → ℂ`:
(1) Hermitian symmetry `K w z = star (K z w)`;
(2) diagonal nonnegativity `0 ≤ (K z z).re` (and `(K z z).im = 0`);
(3) Cauchy–Schwarz bound `‖K z w‖ ^ 2 ≤ (K z z).re * (K w w).re`; and
(4) for every `m : ℕ`, the `m`-th power bound
`‖(K z w) ^ m‖ ^ 2 ≤ (K z z).re ^ m * (K w w).re ^ m`.

Credit: @yhay81

Not stated here: the off-diagonal asymptotic expansion of the Bergman kernel `P^{(m)}(z, w̄)`
or the explicit off-diagonal formula for `b₁` on hyperbolic Riemann surfaces.
-/

namespace OMA.S_mo_62494

/-- The finite-rank Bergman-type kernel built from a family of functions `s : Fin N → X → ℂ`. -/
def bergmanKernel {X : Type} {N : ℕ} (s : Fin N → X → ℂ) (z w : X) : ℂ :=
  ∑ i : Fin N, s i z * star (s i w)

theorem main :
    ∀ (X : Type) (N : ℕ) (s : Fin N → X → ℂ) (z w : X),
      bergmanKernel s w z = star (bergmanKernel s z w) ∧
      0 ≤ (bergmanKernel s z z).re ∧
      (bergmanKernel s z z).im = 0 ∧
      ‖bergmanKernel s z w‖ ^ 2 ≤
        (bergmanKernel s z z).re * (bergmanKernel s w w).re ∧
      ∀ m : ℕ, ‖bergmanKernel s z w ^ m‖ ^ 2 ≤
        (bergmanKernel s z z).re ^ m * (bergmanKernel s w w).re ^ m := by
  sorry

end OMA.S_mo_62494
