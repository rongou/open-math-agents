import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Effect of composing a group homomorphism with an inner automorphism

Source: https://mathoverflow.net/questions/301936 (question body, bullet 3:
"What is the effect of composing θ_v by an inner automorphism of W_K?").

For any groups `G, H`, a group homomorphism `θ : G →* H`, and `h : H`, let
`θ' := (MulAut.conj h).toMonoidHom.comp θ` be the composition of `θ` with the
inner automorphism `x ↦ h * x * h⁻¹` of `H`. We prove:
1. `θ'` has the same kernel as `θ` (`θ'.ker = θ.ker`) and is injective iff `θ`
   is injective;
2. `θ'` induces the exact same homomorphism on abelianizations:
   `Abelianization.map θ' = Abelianization.map θ`;
3. for any target group `K` and representation `ρ : H →* K`, the pullbacks
   `ρ.comp θ'` and `ρ.comp θ` are conjugate by `ρ h`:
   `∀ x : G, ρ (θ' x) = ρ h * ρ (θ x) * (ρ h)⁻¹`;
4. for any `g : G`, precomposing `θ` with `MulAut.conj g` equals postcomposing
   `θ` with `MulAut.conj (θ g)`.

Credit: @yhay81

Not stated: injectivity of local-to-global Weil group maps `θ_v : W_{K_v} → W_K`,
generation of `W_K` by local Weil groups, or continuous representations of `W_K`.
-/

namespace OMA.S_mo_301936

/-- Composing a group homomorphism `θ : G →* H` with an inner automorphism
`MulAut.conj h` of `H` preserves the kernel, injectivity, and induced map on
abelianizations, conjugates every pullback `ρ ∘ θ`, and intertwines inner
automorphisms of `G`. -/
theorem main :
    ∀ (G H : Type) [Group G] [Group H] (θ : G →* H) (h : H),
      let θ' : G →* H := (MulAut.conj h).toMonoidHom.comp θ
      θ'.ker = θ.ker ∧
      (Function.Injective θ' ↔ Function.Injective θ) ∧
      Abelianization.map θ' = Abelianization.map θ ∧
      (∀ (K : Type) [Group K] (ρ : H →* K) (x : G),
        ρ (θ' x) = ρ h * ρ (θ x) * (ρ h)⁻¹) ∧
      (∀ g : G,
        θ.comp (MulAut.conj g).toMonoidHom =
          (MulAut.conj (θ g)).toMonoidHom.comp θ) := by
  sorry

end OMA.S_mo_301936
