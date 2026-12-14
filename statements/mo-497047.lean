import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Automorphism group of a commutative ring as a module over itself

Source: https://mathoverflow.net/questions/497047 (question body).
In introducing the multiplicative group `G_m`, the question notes the identification
`G_m = Aut_{0,+}(G_a) = Aut(g_a)` of the automorphism group of the additive line over a base
ring with its group of units. We formalize this for any commutative ring `R` (`CommRing R`):
the group of `R`-linear automorphisms `R ≃ₗ[R] R` is isomorphic as a group (`≃*`) to the
unit group `Rˣ`, via the canonical map sending `φ` to `φ 1`.
Credit: @yhay81

Not stated here: the stack-theoretic Rosetta stone for chain complexes as equivariant
quasi-coherent sheaves on `X × g_a // G_m`.
-/

namespace OMA.S_mo_497047

theorem main :
    ∀ (R : Type) [CommRing R],
      ∃ e : (R ≃ₗ[R] R) ≃* Rˣ, ∀ φ : R ≃ₗ[R] R, (e φ : R) = φ 1 := by
  sorry

end OMA.S_mo_497047
