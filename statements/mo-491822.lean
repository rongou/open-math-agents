import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Star.Basic

/-!
# Restriction of a hypertrace to a corner $qMq$

Source: https://mathoverflow.net/questions/491822 (question body:
"Using ... existence of a hypertrace ($\exists \Phi \in B(\mathcal H)^*$ a state extending $\tau$
and $\Phi(aT) = \Phi(Ta)$ for $T \in B(\mathcal H), a \in M$), it is easy to show that if $M$ is
amenable (= injective), then so is the corner $qMq$, by simply restricting the hypertrace to
$B(q\mathcal H)$.")

For a complex `*`-algebra `B` (`[Ring B] [Algebra ℂ B] [StarRing B]`), a subalgebra
`M : Subalgebra ℂ B`, a projection `q ∈ M` (`q * q = q ∧ star q = q`), and a linear functional
`τ : M →ₗ[ℂ] ℂ` with `(τ ⟨q, hq⟩).re > 0` and `(τ ⟨q, hq⟩).im = 0`, suppose `Φ : B →ₗ[ℂ] ℂ` is
a hypertrace for `(M, τ)`: positive (`0 ≤ (Φ (star T * T)).re ∧ (Φ (star T * T)).im = 0`),
extending `τ` on `M`, and `M`-central (`∀ a ∈ M, ∀ T : B, Φ (a * T) = Φ (T * a)`). Then there
exists a normalized positive linear functional `Ψ : B →ₗ[ℂ] ℂ` supported on the corner `q B q`
(`Ψ q = 1`), extending the normalized trace `(τ q)⁻¹ * τ a` on `q M q`, and `q M q`-central on
`q B q`.

Credit: @yhay81

Not stated here: Connes' Reiter/Følner condition for amenability or the main question about
passing the Reiter condition to corners $qMq$.
-/

namespace OMA.S_mo_491822

/-- If a complex `*`-algebra `B` admits a positive `M`-central hypertrace `Φ` extending `τ` on a
subalgebra `M`, and `q ∈ M` is a projection with positive real trace `τ(q) > 0`, then restricting
and normalizing `Φ` to the corner `q B q` produces a positive `q M q`-central state `Ψ` extending
the normalized trace on `q M q`. -/
theorem main :
    ∀ (B : Type) [Ring B] [Algebra ℂ B] [StarRing B]
      (M : Subalgebra ℂ B) (q : B) (hq : q ∈ M),
      q * q = q → star q = q →
      ∀ (τ : M →ₗ[ℂ] ℂ),
        0 < (τ ⟨q, hq⟩).re → (τ ⟨q, hq⟩).im = 0 →
        ∀ (Φ : B →ₗ[ℂ] ℂ),
          (∀ a : M, Φ a = τ a) →
          (∀ a ∈ M, ∀ T : B, Φ (a * T) = Φ (T * a)) →
          (∀ T : B, 0 ≤ (Φ (star T * T)).re ∧ (Φ (star T * T)).im = 0) →
          ∃ Ψ : B →ₗ[ℂ] ℂ,
            Ψ q = 1 ∧
            (∀ a : M, q * (a : B) = a → (a : B) * q = a → Ψ a = (τ ⟨q, hq⟩)⁻¹ * τ a) ∧
            (∀ a ∈ M, q * a = a → a * q = a → ∀ T : B, q * T = T → T * q = T →
              Ψ (a * T) = Ψ (T * a)) ∧
            (∀ T : B, 0 ≤ (Ψ (star T * T)).re ∧ (Ψ (star T * T)).im = 0) := by
  sorry

end OMA.S_mo_491822
