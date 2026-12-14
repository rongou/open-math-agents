import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Basic

namespace OMA.S_mo_304997

/-!
MO 304997: Transitivity of parabolic induction.

Question: Let P = M N be a parabolic subgroup of G with Levi quotient π : P → M,
let P' = M' N' be a parabolic subgroup of M, and let P* = π⁻¹(P') = P' N be the
preimage parabolic subgroup of G. How is the iterated parabolic induction
  Ind_P^G (Inf_M^P (Ind_{P'}^M σ))
related to the single-step parabolic induction
  Ind_{P*}^G (Inf_{P'}^{P*} σ)?

As stated in the top comment, the two G-representations are canonically
isomorphic (transitivity of parabolic induction):
  Φ : Ind_P^G (Inf_M^P (Ind_{P'}^M σ)) ≃ₗ[k] Ind_{P*}^G (Inf_{P'}^{P*} σ),
  (Φ f)(g) = (f g)(1_M),
commuting with the right-translation G-action on both spaces.

Credit: @yhay81
-/

/-- The induced representation `Ind_H^G(ρ)` as a `k`-submodule of `G → V`:
functions `f : G → V` satisfying `f (h * g) = ρ h (f g)` for all `h ∈ H, g ∈ G`. -/
def IndRep (G : Type) [Group G] (H : Subgroup G)
    (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : H → (V →ₗ[k] V)) : Submodule k (G → V) where
  carrier := { f : G → V | ∀ (h : H) (g : G), f (h.1 * g) = ρ h (f g) }
  add_mem' := fun {f₁ f₂} hf₁ hf₂ h g => by
    simp only [Pi.add_apply, map_add, hf₁ h g, hf₂ h g]
  zero_mem' := fun h g => by
    simp only [Pi.zero_apply, map_zero]
  smul_mem' := fun c {f} hf h g => by
    simp only [Pi.smul_apply, map_smul, hf h g]

/-- The inflated `P`-action on `Ind_{P'}^M(σ)` along a Levi quotient `π : P →* M`,
acting by right translation by `π p`. -/
def infIndAction {G M : Type} [Group G] [Group M]
    (P : Subgroup G) (π : P →* M) (P' : Subgroup M)
    (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
    (σ : P' → (V →ₗ[k] V)) (p : P) :
    IndRep M P' k V σ →ₗ[k] IndRep M P' k V σ where
  toFun := fun u =>
    ⟨fun m => u.1 (m * π p), fun h m => by
      dsimp only
      rw [mul_assoc]
      exact u.2 h (m * π p)⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The single-step induced representation `Ind_{P*}^G (Inf_{P'}^{P*} σ)` where
`P* = π⁻¹(P') ≤ P ≤ G`. -/
def PreimageIndRep (G M : Type) [Group G] [Group M]
    (P : Subgroup G) (π : P →* M) (P' : Subgroup M)
    (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
    (σ : P' → (V →ₗ[k] V)) : Submodule k (G → V) where
  carrier := { F : G → V | ∀ (p : P) (hp : π p ∈ P') (g : G), F (p.1 * g) = σ ⟨π p, hp⟩ (F g) }
  add_mem' := fun {F₁ F₂} hF₁ hF₂ p hp g => by
    simp only [Pi.add_apply, map_add, hF₁ p hp g, hF₂ p hp g]
  zero_mem' := fun p hp g => by
    simp only [Pi.zero_apply, map_zero]
  smul_mem' := fun c {F} hF p hp g => by
    simp only [Pi.smul_apply, map_smul, hF p hp g]

/-- Transitivity of parabolic induction: for any surjective Levi quotient `π : P →* M`,
there is a canonical `G`-equivariant `k`-linear isomorphism
`Ind_P^G (Inf_M^P (Ind_{P'}^M σ)) ≃ₗ[k] Ind_{P*}^G (Inf_{P'}^{P*} σ)`. -/
theorem main :
    ∀ (G M : Type) [Group G] [Group M]
      (P : Subgroup G) (π : P →* M) (P' : Subgroup M)
      (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
      (σ : P' → (V →ₗ[k] V)),
      Function.Surjective π →
      σ 1 = LinearMap.id →
      (∀ (a b : P') (v : V), σ (a * b) v = σ a (σ b v)) →
      ∃ (Φ : IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ) ≃ₗ[k]
          PreimageIndRep G M P π P' k V σ),
        (∀ (f : IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ)) (g : G),
          (Φ f).1 g = (f.1 g).1 1) ∧
        (∀ (f : IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ)) (g g' : G),
          (Φ ⟨fun x => f.1 (x * g'), fun p x => by
            have h := f.2 p (x * g')
            simpa [mul_assoc] using h⟩).1 g = (Φ f).1 (g * g')) := by
  sorry

end OMA.S_mo_304997
