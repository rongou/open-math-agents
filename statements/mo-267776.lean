import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Span

/-!
# G-invariant ideals and the Reynolds operator for finite group actions on ℂ-algebras

Source: https://mathoverflow.net/questions/267776 (question body).

The question considers a collection `F` of polynomials in `ℂ[x₁, ..., xₙ]` preserved by a finite
group `G` of linear automorphisms and asks about exploiting these symmetries for Gröbner basis
computations of `⟨F⟩`. Here we formalize the underlying invariant-theoretic properties for any
finite group `G` acting by `ℂ`-algebra automorphisms `ρ : G →* (R ≃ₐ[ℂ] R)` on a commutative
`ℂ`-algebra `R` (such as `ℂ[x₁, ..., xₙ]`):
if `F : Set R` is `G`-invariant (`∀ g, ∀ f ∈ F, ρ g f ∈ F`), then
1. the generated ideal `Ideal.span F` is `G`-invariant;
2. the Reynolds operator `reynolds ρ p = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g p` produces
   `G`-invariant elements, fixes every `G`-invariant element, is idempotent, and maps
   `Ideal.span F` into `Ideal.span F`.

Credit: @yhay81

Not stated here: Gröbner basis algorithms, monomial orderings, homogeneity of `F`, and
computational complexity speedups.
-/

namespace OMA.S_mo_267776

/-- The Reynolds averaging operator for a finite group `G` acting by `ℂ`-algebra automorphisms on `R`. -/
noncomputable def reynolds {G R : Type*} [Group G] [Fintype G] [CommRing R] [Algebra ℂ R]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (p : R) : R :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g p

/-- If `F ⊆ R` is preserved by a finite group action `ρ : G →* (R ≃ₐ[ℂ] R)`, then `Ideal.span F`
is `G`-invariant, and `reynolds ρ` is an idempotent projection onto `G`-invariants that preserves
`Ideal.span F`. -/
theorem main :
    ∀ {G R : Type*} [Group G] [Fintype G] [CommRing R] [Algebra ℂ R]
      (ρ : G →* (R ≃ₐ[ℂ] R)) (F : Set R),
      (∀ (g : G), ∀ f ∈ F, ρ g f ∈ F) →
      (∀ (g : G), ∀ p ∈ Ideal.span F, ρ g p ∈ Ideal.span F) ∧
      (∀ (p : R) (g : G), ρ g (reynolds ρ p) = reynolds ρ p) ∧
      (∀ p : R, (∀ g : G, ρ g p = p) → reynolds ρ p = p) ∧
      (∀ p : R, reynolds ρ (reynolds ρ p) = reynolds ρ p) ∧
      (∀ p ∈ Ideal.span F, reynolds ρ p ∈ Ideal.span F) := by
  sorry

end OMA.S_mo_267776
