import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Basic Question: K-theory of a sphere bundle

Source: https://mathoverflow.net/questions/270846
Credit: @yhay81

For a compact connected orientable Riemann surface `Σ_g` of genus `g ≥ 2`, the unit tangent
bundle `E = UT(Σ_g)` is a closed oriented 3-manifold and an `S^1`-bundle over `Σ_g` with
Euler class `χ(Σ_g) = 2 - 2g ∈ H^2(Σ_g; ℤ) ≅ ℤ`.

From the Gysin exact sequence of abelian groups
`0 → H^1(Σ_g) → H^1(E) → H^0(Σ_g) --(·(2 - 2g))--> H^2(Σ_g) → H^2(E) → H^1(Σ_g) → 0`
(with `H^0(Σ_g) ≅ H^2(Σ_g) ≅ ℤ`, `H^1(Σ_g) ≅ ℤ^{2g}`, `H^0(E) ≅ H^3(E) ≅ ℤ`),
we prove that:
1. `H^1(E) ≃+ (Fin (2 * g) → ℤ)`.
2. `H^2(E) ≃+ (Fin (2 * g) → ℤ) × ZMod (2 * g - 2)` (splitting the short exact sequence
   over the free abelian group `ℤ^{2g}`).
3. Combining with the 3-manifold Atiyah-Hirzebruch collapse `K^0(E) ≃+ H^0(E) × H^2(E)`
   and `K^1(E) ≃+ H^1(E) × H^3(E)` yields
   `K^0(E) ≃+ (Fin (2 * g + 1) → ℤ) × ZMod (2 * g - 2)` and
   `K^1(E) ≃+ (Fin (2 * g + 1) → ℤ)`.
-/

namespace OMA.S_mo_270846

theorem main :
    ∀ (g : ℕ), 2 ≤ g →
      ∀ {H0 H1 H2 H3 K0 K1 : Type*}
        [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
        [AddCommGroup K0] [AddCommGroup K1]
        (i1 : (Fin (2 * g) → ℤ) →+ H1)
        (d1 : H1 →+ ℤ)
        (i2 : ℤ →+ H2)
        (p2 : H2 →+ (Fin (2 * g) → ℤ)),
        -- Gysin exactness at H^1(Σ_g) → H^1(E) → H^0(Σ_g) --(·(2-2g))--> H^2(Σ_g) → H^2(E) → H^1(Σ_g) → 0
        Function.Injective i1 →
        (∀ x : H1, d1 x = 0 ↔ ∃ y : Fin (2 * g) → ℤ, i1 y = x) →
        (∀ n : ℤ, ((2 : ℤ) - 2 * (g : ℤ)) * n = 0 ↔ ∃ x : H1, d1 x = n) →
        (∀ m : ℤ, i2 m = 0 ↔ ∃ n : ℤ, ((2 : ℤ) - 2 * (g : ℤ)) * n = m) →
        (∀ x : H2, p2 x = 0 ↔ ∃ m : ℤ, i2 m = x) →
        Function.Surjective p2 →
        -- H^0(E) ≅ ℤ, H^3(E) ≅ ℤ, and 3-manifold Atiyah-Hirzebruch collapse
        Nonempty (H0 ≃+ ℤ) →
        Nonempty (H3 ≃+ ℤ) →
        Nonempty (K0 ≃+ H0 × H2) →
        Nonempty (K1 ≃+ H1 × H3) →
        Nonempty (H1 ≃+ (Fin (2 * g) → ℤ)) ∧
        Nonempty (H2 ≃+ (Fin (2 * g) → ℤ) × ZMod (2 * g - 2)) ∧
        Nonempty (K0 ≃+ (Fin (2 * g + 1) → ℤ) × ZMod (2 * g - 2)) ∧
        Nonempty (K1 ≃+ (Fin (2 * g + 1) → ℤ)) := by
  sorry

end OMA.S_mo_270846
