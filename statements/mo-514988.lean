import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Bimodule
import Mathlib.RingTheory.Noetherian.Defs

/-!
# A bimodule formulation of the Nakayama conjecture for noetherian rings

[MathOverflow question 514988](https://mathoverflow.net/questions/514988) by Mare.
Credit @deepqntm.

The post points to Question 7.1(2) of Cruz and Marczinzik's
[A new formula for the classical dominant dimension using bimodules](https://arxiv.org/abs/2508.18398).
It asks whether a two-sided noetherian ring is self-injective exactly when
its regular bimodule is an $n$-th syzygy for every positive $n$.

For a ring with no specified coefficient field, bimodules are modules over
the enveloping ring $R\otimes_{\mathbb{Z}} R^{\mathrm{op}}$. The syzygies use
finitely generated projectives, as in the paper. Self-injectivity is stated
on both sides, which is equivalent to either side for two-sided noetherian rings.
-/

namespace OMA.S_mo_514988

open CategoryTheory
open scoped TensorProduct

universe u

/-- An `n`-th syzygy embeds into a finite projective with an `(n-1)`-st syzygy as cokernel. -/
def IsSyzygy {S : Type u} [Ring S] : ℕ → ModuleCat.{u} S → Prop
  | 0, _ => True
  | n + 1, M =>
    ∃ (P N : ModuleCat.{u} S) (f : M ⟶ P) (g : P ⟶ N) (h : f ≫ g = 0),
      Module.Finite S P ∧ Projective P ∧ (ShortComplex.mk f g h).ShortExact ∧ IsSyzygy n N

/-- Both multiplication actions, combined as an enveloping-ring action. -/
noncomputable def regularBimodule (R : Type u) [Ring R] : ModuleCat.{u} (R ⊗[ℤ] Rᵐᵒᵖ) := by
  letI : Module (R ⊗[ℤ] Rᵐᵒᵖ) R := TensorProduct.Algebra.module
  exact ModuleCat.of (R ⊗[ℤ] Rᵐᵒᵖ) R

/-- The syzygy criterion for self-injectivity of two-sided noetherian rings. -/
theorem main :
    ∀ (R : Type u) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
      (∀ n : ℕ, 0 < n → IsSyzygy n (regularBimodule R)) ↔
        (Injective (ModuleCat.of R R) ∧ Injective (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ)) := by
  sorry

end OMA.S_mo_514988
