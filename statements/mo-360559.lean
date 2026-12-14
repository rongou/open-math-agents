import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Harish-Chandra restriction does not preserve literal cuspidal pairs

Source: https://mathoverflow.net/questions/360559
Credit: @yhay81

The question asks why every simple submodule of the Harish-Chandra restriction
`*R^G_L(M)` of a module `M` in the Harish-Chandra series of `(L₀, Λ₀)` should
lie in the Harish-Chandra series of `(L₀, Λ₀)`.

The answer points out that this is false as literally stated: for `G = SL₂(𝔽_q)`
and `L = L₀ = T` the split maximal torus, if `Λ₀` is a non-quadratic character
(`Λ₀² ≠ 1`), then the parabolic restriction `*R^G_T(R^G_T(Λ₀))` contains the
distinct Weyl-conjugate character `Λ₀⁻¹ ≠ Λ₀` (so compatibility only holds up
to `G^F`-conjugacy).

We formalize the literal preservation statement for `G = SL₂(𝔽₅)` and disprove
it via `OMA.disproof` using a character of order `4` on `𝔽₅ˣ`.
-/

namespace OMA.S_mo_360559

abbrev F5 := ZMod 5
abbrev SL2F5 := Matrix.SpecialLinearGroup (Fin 2) F5

/-- Upper triangular Borel matrix `[[t, x], [0, t⁻¹]]` in `SL₂(𝔽₅)`. -/
def borelElem (t : F5ˣ) (x : F5) : SL2F5 :=
  ⟨!![(t : F5), x; 0, ((t⁻¹ : F5ˣ) : F5)], by
    simp [Matrix.det_fin_two]⟩

/-- Split maximal torus element `[[t, 0], [0, t⁻¹]]` in `SL₂(𝔽₅)`. -/
def torusElem (t : F5ˣ) : SL2F5 :=
  borelElem t 0

/-- Unipotent radical element `[[1, x], [0, 1]]` in `SL₂(𝔽₅)`. -/
def unipElem (x : F5) : SL2F5 :=
  borelElem 1 x

/-- Membership in the parabolically induced representation `R^G_T(Λ)` realized
as left-`B`-equivariant functions `G → ℂ`. -/
def InParabolicInd (Λ : F5ˣ →* ℂˣ) (f : SL2F5 → ℂ) : Prop :=
  ∀ (t : F5ˣ) (x : F5) (g : SL2F5), f (borelElem t x * g) = (Λ t : ℂ) * f g

/-- Membership in the Harish-Chandra restriction `*R^G_T(R^G_T(Λ))`, the space
of right-`U`-invariant vectors in `R^G_T(Λ)`. -/
def InParabolicRes (Λ : F5ˣ →* ℂˣ) (f : SL2F5 → ℂ) : Prop :=
  InParabolicInd Λ f ∧ ∀ (x : F5) (g : SL2F5), f (g * unipElem x) = f g

theorem main :
    ∀ (Λ : F5ˣ →* ℂˣ) (χ : F5ˣ →* ℂˣ) (f : SL2F5 → ℂ),
      InParabolicRes Λ f →
      (∃ g : SL2F5, f g ≠ 0) →
      (∀ (t : F5ˣ) (g : SL2F5), f (g * torusElem t) = (χ t : ℂ) * f g) →
      χ = Λ := by
  sorry

end OMA.S_mo_360559
