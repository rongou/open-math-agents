import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.Basic

/-! # Finite abelian Hecke algebra action of ℓ¹(G) on ℓ²(G)
Source: https://mathoverflow.net/questions/356622 (question body)

Let `G` be a finite additive abelian group. For `ρ, f : G → ℂ`, define the
translation-invariant operator `heckeOp ρ f x := ∑ s : G, ρ s * f (x + s)`,
convolution `conv ρ₁ ρ₂ u := ∑ s : G, ρ₁ s * ρ₂ (u - s)`, and translation
`trans g f x := f (x - g)`. Then:
1. `heckeOp ρ` commutes with every translation `trans g`.
2. Composition of operators corresponds to convolution:
   `heckeOp ρ₁ (heckeOp ρ₂ f) = heckeOp (conv ρ₁ ρ₂) f`.
3. Young's `ℓ²` bound holds:
   `‖WithLp.toLp 2 (heckeOp ρ f)‖ ≤ (∑ s : G, ‖ρ s‖) * ‖WithLp.toLp 2 f‖`.

Credit: @yhay81

This formalizes the finite abelian case of the identification of `ℓ¹(G)` with
`G`-equivariant endomorphisms of `ℓ²(G)` described in the question body; it does not
address the question's main problem comparing `End_G(ℓ²(G))` with the universal
enveloping algebra of a Lie group.
-/

namespace OMA.S_mo_356622

def heckeOp {G : Type} [AddCommGroup G] [Fintype G] (ρ f : G → ℂ) (x : G) : ℂ :=
  ∑ s : G, ρ s * f (x + s)

def conv {G : Type} [AddCommGroup G] [Fintype G] (ρ₁ ρ₂ : G → ℂ) (u : G) : ℂ :=
  ∑ s : G, ρ₁ s * ρ₂ (u - s)

def trans {G : Type} [AddCommGroup G] (g : G) (f : G → ℂ) (x : G) : ℂ :=
  f (x - g)

theorem main :
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ (g : G) (ρ f : G → ℂ), heckeOp ρ (trans g f) = trans g (heckeOp ρ f)) ∧
      (∀ (ρ₁ ρ₂ f : G → ℂ), heckeOp ρ₁ (heckeOp ρ₂ f) = heckeOp (conv ρ₁ ρ₂) f) ∧
      (∀ (ρ f : G → ℂ),
        ‖WithLp.toLp 2 (heckeOp ρ f)‖ ≤ (∑ s : G, ‖ρ s‖) * ‖WithLp.toLp 2 f‖) := by
  sorry

end OMA.S_mo_356622
