import Mathlib.Algebra.Group.Hom.Defs

/-!
# Super-rigidity of an elliptic curve via non-torsion normal bundle extension

Source: https://mathoverflow.net/questions/271035
Credit: @yhay81

The question asks why, for a rigid elliptic curve `E` in a Calabi-Yau threefold
with normal bundle fitting into a short exact sequence
`0 → L → N → L^∨ → 0` (`L ∈ Pic^0 E`), super-rigidity (`H^0(C, μ^* N) = 0` for
every finite cover `μ : C → E`) is equivalent to `L` being non-torsion in
`Pic^0 E`. As explained in the comment (accepted by the author):
1. `L` is non-torsion in an abelian group `A` (modeling `Pic^0 E`) iff for
   every `d > 0` and every homomorphism `φ : A →+ B` whose kernel is
   `d`-torsion (modeling pullback `μ^* : Pic^0 E → Pic^0 C` along a finite
   cover of degree `d`), both `φ L ≠ 0` and `φ (-L) ≠ 0` (witnessed in the
   converse by the isogeny pullback `x ↦ d • x` on `A` itself).
2. In any left-exact sequence `0 → V₁ →[f] V₂ →[g] V₃` of abelian groups
   (modeling `0 → H^0(C, μ^* L) → H^0(C, μ^* N) → H^0(C, μ^* L^∨)`),
   vanishing of `V₁` and `V₃` implies vanishing of `V₂`, and vanishing of `V₂`
   implies vanishing of `V₁`.

We formalize both algebraic equivalences.
-/

namespace OMA.S_mo_271035

theorem main :
    (∀ (A : Type) [AddCommGroup A] (L : A),
      (∀ n : ℕ, 0 < n → n • L ≠ 0) ↔
      (∀ (B : Type) [AddCommGroup B] (d : ℕ), 0 < d →
        ∀ (φ : A →+ B), (∀ x : A, φ x = 0 → d • x = 0) →
          φ L ≠ 0 ∧ φ (-L) ≠ 0)) ∧
    (∀ (V₁ : Type) [AddCommGroup V₁]
      (V₂ : Type) [AddCommGroup V₂]
      (V₃ : Type) [AddCommGroup V₃]
      (f : V₁ →+ V₂) (g : V₂ →+ V₃),
      Function.Injective f →
      (∀ x : V₂, g x = 0 → ∃ y : V₁, f y = x) →
      ((Subsingleton V₁ ∧ Subsingleton V₃ → Subsingleton V₂) ∧
       (Subsingleton V₂ → Subsingleton V₁))) := by
  sorry

end OMA.S_mo_271035
