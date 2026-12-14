import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Primitive of an exact (p, q)-form with Hodge-filtered restriction to the central fiber
Source: https://mathoverflow.net/questions/350517
Credit: @yhay81

For a smooth proper family `π : X → Δ` of compact Kähler manifolds over a
holomorphic disk `Δ` with central fiber `X₀ = π⁻¹(0)`, the question asks
whether every exact smooth `(p, q)`-form `ω` on `X` admits a smooth primitive
`η` on `X` with `d η = ω` and `η|_{X₀} ∈ F^p A^{p+q-1}_{X₀}` (at least `p`
holomorphic `dz` factors along `X₀`).

The answer is affirmative:
1. On the compact Kähler central fiber `X₀`, the `∂∂̄`-lemma writes the exact
   `(p, q)`-form `ω|_{X₀}` as `∂̄(∂ σ)` for a `(p - 1, q - 1)`-form `σ`; then
   `η₀ = ∂ σ` lies in the Hodge filtration `F^p` and satisfies `d η₀ = ω|_{X₀}`
   (since `d = ∂ + ∂̄` and `∂² = 0`).
2. Since `Δ` is contractible, `X` retracts smoothly onto `X₀`, giving a
   cochain map `r^* : Ω^*(X₀) → Ω^*(X)` right-inverse to restriction
   `i^* : Ω^*(X) → Ω^*(X₀)` (`i^* ∘ r^* = id`). Starting from any primitive
   `η₁` on `X` (`d η₁ = ω`), the adjusted primitive
   `η = η₁ - r^*(i^* η₁ - η₀)` satisfies `d η = ω` and `i^* η = η₀ ∈ F^p`.

We formalize this bicomplex + cochain-retraction primitive construction on
arbitrary `ℤ`-graded complexes of abelian groups with a Dolbeault bigrading
`(∂, ∂̄)` and Hodge filtration `F^p` on the central fiber, together with the
characterization of all such primitives.
-/

namespace OMA.S_mo_350517

theorem main :
    ∀ {ΩX Ω0 : ℤ → Type*} [∀ k, AddCommGroup (ΩX k)] [∀ k, AddCommGroup (Ω0 k)]
      (dX : ∀ k : ℤ, ΩX k →+ ΩX (k + 1))
      (del delBar : ∀ k : ℤ, Ω0 k →+ Ω0 (k + 1))
      (Fp : ∀ k : ℤ, AddSubgroup (Ω0 k))
      (iStar : ∀ k : ℤ, ΩX k →+ Ω0 k)
      (rStar : ∀ k : ℤ, Ω0 k →+ ΩX k),
      -- ∂² = 0 on the central fiber X₀
      (∀ (k : ℤ) (α : Ω0 k), del (k + 1) (del k α) = 0) →
      -- Restriction and retraction are cochain maps for d₀ = ∂ + ∂̄
      (∀ (k : ℤ) (α : ΩX k),
        del k (iStar k α) + delBar k (iStar k α) = iStar (k + 1) (dX k α)) →
      (∀ (k : ℤ) (β : Ω0 k),
        dX k (rStar k β) = rStar (k + 1) (del k β + delBar k β)) →
      -- Retraction section identity i^* ∘ r^* = id
      (∀ (k : ℤ) (β : Ω0 k), iStar k (rStar k β) = β) →
      -- Given exact ω = dX η₁ of degree k + 2 and central-fiber ∂∂̄-primitive σ of degree k
      -- with ∂σ ∈ F^p and ∂̄(∂σ) = i^* ω:
      ∀ (k : ℤ) (ω : ΩX (k + 1 + 1)) (η₁ : ΩX (k + 1)) (σ : Ω0 k),
        dX (k + 1) η₁ = ω →
        del k σ ∈ Fp (k + 1) →
        delBar (k + 1) (del k σ) = iStar (k + 1 + 1) ω →
        ∃ η : ΩX (k + 1),
          dX (k + 1) η = ω ∧
          iStar (k + 1) η ∈ Fp (k + 1) ∧
          iStar (k + 1) η = del k σ ∧
          ∀ η' : ΩX (k + 1),
            (dX (k + 1) η' = ω ∧ iStar (k + 1) η' ∈ Fp (k + 1)) ↔
              (dX (k + 1) (η' - η) = 0 ∧ iStar (k + 1) (η' - η) ∈ Fp (k + 1)) := by
  sorry

end OMA.S_mo_350517
