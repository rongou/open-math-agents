import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Field.Rat

/-!
# Associative unital structure of the Kontsevich–Soibelman twisted quantum torus algebra

Source: https://mathoverflow.net/questions/434419 (question body).
Credit: @yhay81

The question starts with an integer `m` and the twisted multiplication on polynomials/series
in `x₁, x₂` defined on monomials by
`(x₁^a x₂^b) · (x₁^c x₂^d) = (-1)^{m(ad - bc)} x₁^{a+c} x₂^{b+d}`.

We formalize this multiplication `ksMul m` on `((ℕ × ℕ) →₀ ℚ)` (the `ℚ`-vector space of
polynomials in `x₁, x₂` with basis `Finsupp.single (a, b) 1`), with unit
`ksOne := Finsupp.single (0, 0) 1`, and prove that `ksMul m` satisfies the monomial product
rule, is associative, unital, and `ℚ`-bilinear (distributive over addition and compatible
with scalar multiplication).

Not stated here: completion to formal power series `ℚ[[x₁, x₂]]`, the automorphisms `T_{u,v}`,
or the Kontsevich–Soibelman integrality conjecture for numerical Donaldson–Thomas invariants.
-/

namespace OMA.S_mo_434419

/-- The Kontsevich–Soibelman twisted multiplication on `(ℕ × ℕ) →₀ ℚ` with parameter `m : ℤ`:
`single (a, b) 1 · single (c, d) 1 = (-1)^{m(ad - bc)} • single (a + c, b + d) 1`. -/
noncomputable def ksMul (m : ℤ) (f g : (ℕ × ℕ) →₀ ℚ) : (ℕ × ℕ) →₀ ℚ :=
  f.sum fun u c =>
    g.sum fun v d =>
      Finsupp.single (u.1 + v.1, u.2 + v.2)
        (((-1 : ℚ) ^ (m * ((u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ)))) * c * d)

/-- The unit `1 = x₁^0 x₂^0` in `(ℕ × ℕ) →₀ ℚ`. -/
noncomputable def ksOne : (ℕ × ℕ) →₀ ℚ :=
  Finsupp.single (0, 0) 1

/-- For every `m : ℤ`, `ksMul m` satisfies the twisted monomial product rule and defines an
associative, unital, `ℚ`-bilinear multiplication on `(ℕ × ℕ) →₀ ℚ`. -/
theorem main :
    ∀ (m : ℤ),
      (∀ a b c d : ℕ,
        ksMul m (Finsupp.single (a, b) 1) (Finsupp.single (c, d) 1) =
          ((-1 : ℚ) ^ (m * ((a : ℤ) * (d : ℤ) - (b : ℤ) * (c : ℤ)))) •
            Finsupp.single (a + c, b + d) 1) ∧
      (∀ f : (ℕ × ℕ) →₀ ℚ, ksMul m ksOne f = f ∧ ksMul m f ksOne = f) ∧
      (∀ f g h : (ℕ × ℕ) →₀ ℚ, ksMul m (ksMul m f g) h = ksMul m f (ksMul m g h)) ∧
      (∀ f₁ f₂ g : (ℕ × ℕ) →₀ ℚ, ksMul m (f₁ + f₂) g = ksMul m f₁ g + ksMul m f₂ g) ∧
      (∀ f g₁ g₂ : (ℕ × ℕ) →₀ ℚ, ksMul m f (g₁ + g₂) = ksMul m f g₁ + ksMul m f g₂) ∧
      (∀ (r : ℚ) (f g : (ℕ × ℕ) →₀ ℚ),
        ksMul m (r • f) g = r • ksMul m f g ∧ ksMul m f (r • g) = r • ksMul m f g) := by
  sorry

end OMA.S_mo_434419
