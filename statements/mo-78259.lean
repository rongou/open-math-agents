import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Analysis.Complex.Basic

/-!
# Unitization of a non-unital normed ℂ-algebra and extension of characters

Source: https://mathoverflow.net/questions/78259 (question body).

In discussing the unitization `A = L ⊕ ℂ · e` of the non-unital Banach algebra `L = L¹(ℝ)` and
rephrasing injectivity of the Fourier transform as semisimplicity of `A` (trivial intersection of
kernels of unital characters), the question relies on the normed unitization construction and
character correspondence. Here we formalize this for any non-unital normed `ℂ`-algebra `L`
(`NonUnitalNormedRing L`, `NormedSpace ℂ L`, `IsScalarTower ℂ L L`, `SMulCommClass ℂ L L`):
on `L × ℂ` with multiplication `mulU (f, c) (g, d) = (f * g + c • g + d • f, c * d)` and norm
`normU (f, c) = ‖f‖ + ‖c‖`,
1. `normU (0, 1) = 1`, `normU (a + b) ≤ normU a + normU b`, `normU (z • a) = ‖z‖ * normU a`, and
   `normU (mulU a b) ≤ normU a * normU b` (submultiplicativity);
2. every non-unital `ℂ`-algebra homomorphism `φ : L →ₙₐ[ℂ] ℂ` extends uniquely to a unital
   `ℂ`-algebra homomorphism `ψ : L × ℂ → ℂ` with `ψ (f, 0) = φ f`, namely `ψ (f, c) = φ f + c`;
3. an element `(f, c) : L × ℂ` vanishes under all unital extensions `φ̃` (including the zero-map
   extension `(f, c) ↦ c`) if and only if `c = 0` and `φ f = 0` for all `φ : L →ₙₐ[ℂ] ℂ`.

Credit: @yhay81

Not stated here: the specific convolution Banach algebra `L¹(ℝ)`, Gelfand-Mazur correspondence
between maximal ideals and characters, and an independent algebraic proof of semisimplicity of
the unitization of `L¹(ℝ)`.
-/

namespace OMA.S_mo_78259

/-- Multiplication on the unitization `L × ℂ` of a non-unital `ℂ`-algebra `L`. -/
def mulU {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] (a b : L × ℂ) : L × ℂ :=
  (a.1 * b.1 + a.2 • b.1 + b.2 • a.1, a.2 * b.2)

/-- The `ℓ¹`-norm `‖(f, c)‖ = ‖f‖ + ‖c‖` on the unitization `L × ℂ`. -/
noncomputable def normU {L : Type*} [NonUnitalNormedRing L] (a : L × ℂ) : ℝ :=
  ‖a.1‖ + ‖a.2‖

/-- Predicate that `ψ : L × ℂ → ℂ` is a unital `ℂ`-algebra homomorphism with respect to `mulU`. -/
def IsUnitalChar {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] (ψ : L × ℂ → ℂ) : Prop :=
  ψ (0, 1) = 1 ∧
  (∀ a b : L × ℂ, ψ (a + b) = ψ a + ψ b) ∧
  (∀ (z : ℂ) (a : L × ℂ), ψ (z • a) = z * ψ a) ∧
  (∀ a b : L × ℂ, ψ (mulU a b) = ψ a * ψ b)

/-- The unitization `L × ℂ` of any non-unital normed `ℂ`-algebra `L` has a submultiplicative norm
with `normU (0, 1) = 1`, every non-unital character `φ : L →ₙₐ[ℂ] ℂ` extends uniquely to a unital
character `ψ` on `L × ℂ`, and an element lies in the intersection of kernels of all unital
characters iff its scalar part is `0` and all non-unital characters of `L` kill its `L`-part. -/
theorem main :
    ∀ {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L]
      [IsScalarTower ℂ L L] [SMulCommClass ℂ L L],
      normU (0, (1 : ℂ)) (L := L) = 1 ∧
      (∀ a b : L × ℂ, normU (a + b) ≤ normU a + normU b) ∧
      (∀ (z : ℂ) (a : L × ℂ), normU (z • a) = ‖z‖ * normU a) ∧
      (∀ a b : L × ℂ, normU (mulU a b) ≤ normU a * normU b) ∧
      (∀ φ : L →ₙₐ[ℂ] ℂ, ∃! ψ : L × ℂ → ℂ, IsUnitalChar ψ ∧ ∀ f : L, ψ (f, 0) = φ f) ∧
      (∀ a : L × ℂ,
        (∀ ψ : L × ℂ → ℂ, IsUnitalChar ψ → ψ a = 0) ↔
        a.2 = 0 ∧ ∀ φ : L →ₙₐ[ℂ] ℂ, φ a.1 = 0) := by
  sorry

end OMA.S_mo_78259
