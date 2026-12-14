import Mathlib.Algebra.Lie.Basic

/-!
# G-equivariance of the Bardsley-Richardson map phi : G -> g

Source: https://mathoverflow.net/questions/176195 (question body).
Credit: @yhay81

The question recalls Bardsley and Richardson's construction of a `G`-equivariant map
`φ : G → 𝔤` from the adjoint representation `Ad : G → GL(𝔤)`: given an `Ad(G)`-invariant
complement `𝔪` of `ad(𝔤)` in `𝔤𝔩(𝔤)` and the projection `p : 𝔤𝔩(𝔤) → ad(𝔤)` along `𝔪`,
the map `φ = ad⁻¹ ∘ p ∘ Ad` is `G`-equivariant (`φ(g h g⁻¹) = Ad(g)(φ(h))`).

Here `L` is a Lie algebra over a field `k` with `adMap k L : L →ₗ[k] (L →ₗ[k] L)` injective,
`Ad : G → (L →ₗ[k] L)` is a group action by Lie algebra automorphisms, `m` is an
`Ad(G)`-invariant complement of `ad(L)` in `End_k(L)` with projection `p` along `m`, and
`φ : G → L` satisfies `adMap k L (φ h) = p (Ad h)`. We state that `φ` is `G`-equivariant.

Not stated here: the restriction of `φ` to a Springer isomorphism between the unipotent
variety and the nilpotent cone, or explicit formulas in exceptional types.
-/

namespace OMA.S_mo_176195

/-- The adjoint linear map `ad : L →ₗ[k] (L →ₗ[k] L)`, `x ↦ (y ↦ ⁅x, y⁆)`. -/
def adMap (k L : Type) [CommRing k] [LieRing L] [LieAlgebra k L] :
    L →ₗ[k] (L →ₗ[k] L) where
  toFun x :=
    { toFun := fun y => ⁅x, y⁆
      map_add' := fun y z => lie_add x y z
      map_smul' := fun c y => lie_smul c x y }
  map_add' x y := by ext z; exact add_lie x y z
  map_smul' c x := by ext z; exact smul_lie c x z

theorem main :
    ∀ (k G L : Type) [Field k] [Group G] [LieRing L] [LieAlgebra k L]
      (Ad : G → (L →ₗ[k] L))
      (m : Submodule k (L →ₗ[k] L))
      (p : (L →ₗ[k] L) →ₗ[k] (L →ₗ[k] L))
      (φ : G → L),
      Ad 1 = LinearMap.id →
      (∀ g h : G, Ad (g * h) = Ad g ∘ₗ Ad h) →
      (∀ g : G, ∀ x y : L, Ad g ⁅x, y⁆ = ⁅Ad g x, Ad g y⁆) →
      Function.Injective (adMap k L) →
      (∀ T : L →ₗ[k] L, ∃ x : L, p T = adMap k L x) →
      (∀ x : L, p (adMap k L x) = adMap k L x) →
      (∀ T : L →ₗ[k] L, T ∈ m → p T = 0) →
      (∀ T : L →ₗ[k] L, T - p T ∈ m) →
      (∀ g : G, ∀ T : L →ₗ[k] L, T ∈ m → Ad g ∘ₗ T ∘ₗ Ad g⁻¹ ∈ m) →
      (∀ h : G, adMap k L (φ h) = p (Ad h)) →
      ∀ g h : G, φ (g * h * g⁻¹) = Ad g (φ h) := by
  sorry

end OMA.S_mo_176195
