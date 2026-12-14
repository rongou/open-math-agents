import Mathlib

/-!
# Selmer group of a number field and ideal lattices

Source: https://mathoverflow.net/questions/282369
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 282369, 2017). Let `K` be a totally real number field of degree `n` and
discriminant `d`. Its totally positive Selmer group is
`Sel⁺(K) = {α ∈ Kˣ : (α) = 𝔞², α ≫ 0} / Kˣ²`. Sending the class of `α` to the isometry class of
the ideal lattice `(𝔞, b_α)`, where `(α) = 𝔞²` and `b_α(x, y) = tr_{K/ℚ}(x y / α)`, gives a map
`ψ : Sel⁺(K) → 𝒞(d)` into the isometry classes of positive definite integral lattices of rank `n`
and determinant `d`. The asker shows that `ψ` need not be injective when `K` has a nontrivial
automorphism (a cyclic cubic field gives three classes with the same image) and checked injectivity
by computer for all fields of degree `3` to `9` in a database. The question: if `Aut(K)` is
trivial, is `ψ` injective?

`main` states the affirmative answer. A disproof is a totally real field `K` with trivial
automorphism group and two totally positive `α`, `β` with `(α) = 𝔞²`, `(β) = 𝔟²`, whose lattices
`(𝔞, b_α)` and `(𝔟, b_β)` are isometric while `α / β` is not a square in `K`.

Conventions:
* The ideals `𝔞` and `𝔟` are fractional ideals of the ring of integers `𝓞 K`, and `(α) = 𝔞²` is
  `spanSingleton α = 𝔞 ^ 2`. Such an `𝔞` is unique, so quantifying over it loses nothing.
* `α ≫ 0` means `0 < φ α` for every ring homomorphism `φ : K → ℝ` (every real embedding).
* An isometry of lattices is an additive group isomorphism `e : 𝔞 ≃ 𝔟` (that is, a `ℤ`-linear
  bijection) with `b_β(e x, e y) = b_α(x, y)` for all `x, y ∈ 𝔞`. It need not be `K`-linear.
* `Aut(K)` is trivial when the identity is the only field automorphism of `K`; every automorphism
  of a number field fixes `ℚ`, so it suffices to quantify over `K ≃ₐ[ℚ] K`.
* `ψ(α Kˣ²) = ψ(β Kˣ²)` forces `α Kˣ² = β Kˣ²`, that is `α = β γ²` for some `γ ∈ K`.
-/

namespace OMA.S_mo_282369

open NumberField
open scoped nonZeroDivisors

/-- For a totally real number field with trivial automorphism group, the map from the totally
positive Selmer group to isometry classes of ideal lattices `(𝔞, tr(x y / α))` is injective. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K], IsTotallyReal K →
      (∀ σ : K ≃ₐ[ℚ] K, σ = AlgEquiv.refl) →
      ∀ (α β : K) (𝔞 𝔟 : FractionalIdeal (𝓞 K)⁰ K),
        (∀ φ : K →+* ℝ, 0 < φ α) → (∀ φ : K →+* ℝ, 0 < φ β) →
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α = 𝔞 ^ 2 →
        FractionalIdeal.spanSingleton (𝓞 K)⁰ β = 𝔟 ^ 2 →
        (∃ e : (𝔞 : Submodule (𝓞 K) K) ≃+ (𝔟 : Submodule (𝓞 K) K),
          ∀ x y : (𝔞 : Submodule (𝓞 K) K),
            Algebra.trace ℚ K ((e x : K) * (e y : K) / β) =
              Algebra.trace ℚ K ((x : K) * (y : K) / α)) →
        ∃ γ : K, α = β * γ ^ 2 := by
  sorry

end OMA.S_mo_282369
