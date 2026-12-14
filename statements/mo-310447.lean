import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Restriction that contains a trivial representation

Source: https://mathoverflow.net/questions/310447 (question body: the identification of
`Hom_G(1, V)` with the space of `G`-fixed vectors `V^G`, used to equate containing a trivial
subrepresentation with having a nonzero `G`-fixed vector).
Credit: @yhay81

For a group `G`, a commutative ring `k`, and a `k`-linear `G`-representation `V`
(`[AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]`), define the
`k`-submodules `equivHom k G V := {f : k →ₗ[k] V | ∀ (g : G) (c : k), g • f c = f c}` and
`fixedSubmodule k G V := {v : V | ∀ g : G, g • v = v}`. We state that evaluation at `1 : k`
induces a `k`-linear isomorphism `equivHom k G V ≃ₗ[k] fixedSubmodule k G V`.

Not stated here: the Howe-Moore ergodicity theorem for unitary representations of noncompact
simple Lie groups and the main question on symmetric pairs `(G, G')`.
-/

namespace OMA.S_mo_310447

/-- The `k`-module of `G`-equivariant linear maps from the trivial representation `k` to `V`. -/
def equivHom (k G V : Type) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V] : Submodule k (k →ₗ[k] V) where
  carrier := {f : k →ₗ[k] V | ∀ (g : G) (c : k), g • f c = f c}
  add_mem' := fun {f₁ f₂} h₁ h₂ g c => by
    simp only [LinearMap.add_apply, smul_add, h₁ g c, h₂ g c]
  zero_mem' := fun g c => by simp
  smul_mem' := fun r {f} hf g c => by
    simp only [LinearMap.smul_apply, smul_comm g r (f c), hf g c]

/-- The `k`-submodule of `G`-fixed vectors in `V`. -/
def fixedSubmodule (k G V : Type) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V] : Submodule k V where
  carrier := {v : V | ∀ g : G, g • v = v}
  add_mem' := fun {u v} hu hv g => by rw [smul_add, hu g, hv g]
  zero_mem' := fun g => smul_zero g
  smul_mem' := fun r {v} hv g => by rw [smul_comm g r v, hv g]

theorem main :
    ∀ (k G V : Type) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
      [DistribMulAction G V] [SMulCommClass G k V],
      ∃ e : equivHom k G V ≃ₗ[k] fixedSubmodule k G V,
        ∀ f : equivHom k G V, (e f : V) = f.1 1 := by
  sorry

end OMA.S_mo_310447
