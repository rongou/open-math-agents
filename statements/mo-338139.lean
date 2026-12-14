import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.RingTheory.Derivation.Basic

/-!
# Free DGA differential sign rule on the exterior algebra

Source: https://mathoverflow.net/questions/338139 (question body, Example:
"defined by setting $\Lambda(d)^i = 0$ for $i < 0$, $\Lambda(d)^i = \Lambda^i_A M$ in degree $n$ for
$n \geq 0$, and where the differential is uniquely specified by setting
$d(x \wedge y) = d(x) y + (-1)^{\deg(x) \deg(y)} x d(y)$").

In Mathlib, the exterior algebra $\Lambda^\bullet_A M$ is `ExteriorAlgebra A M`, with degree-`n`
homogeneous submodule `(LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ n`
(see `ExteriorAlgebra.gradedAlgebra`), and a derivation $d_0 : A \to M$ over $R$ is
`Derivation R A M`. The question claims that this defines a cochain complex ($D^2 = 0$, degree
$+1$) extending $d_0$ on degree $0$ and satisfying the stated product rule with sign
$(-1)^{\deg(x)\deg(y)}$ (rather than the standard Koszul sign $(-1)^{\deg(x)}$).

Credit: @yhay81

Not stated here: the categorical adjunction between derivations and DGAs, or the main open-ended
question asking why free DGAs often reproduce other cohomologies.
-/

namespace OMA.S_mo_338139

/-- The question's claim that for every `R`-derivation `d₀ : A → M`, there is a degree-`+1`
additive differential `D` on `ExteriorAlgebra A M` with `D ∘ D = 0`, extending `d₀` on degree `0`,
and satisfying `D (x * y) = D x * y + (-1)^(p * q) • (x * D y)` on homogeneous elements of degrees
`p` and `q`. -/
theorem main :
    ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
      [Module R M] [Module A M] [IsScalarTower R A M] (d₀ : Derivation R A M),
      ∃ D : ExteriorAlgebra A M →+ ExteriorAlgebra A M,
        (∀ a : A, D (algebraMap A (ExteriorAlgebra A M) a) = ExteriorAlgebra.ι A (d₀ a)) ∧
        (∀ (n : ℕ) (x : ExteriorAlgebra A M),
          x ∈ (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ n →
          D x ∈ (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ (n + 1)) ∧
        (∀ x : ExteriorAlgebra A M, D (D x) = 0) ∧
        (∀ (p q : ℕ) (x y : ExteriorAlgebra A M),
          x ∈ (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ p →
          y ∈ (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ q →
          D (x * y) = D x * y + ((-1 : ℤ) ^ (p * q)) • (x * D y)) := by
  sorry

end OMA.S_mo_338139
