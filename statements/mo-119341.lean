import Mathlib.RingTheory.Kaehler.Basic

/-!
# Hochschild 1-cocycles, derivations, and Kähler differentials for a commutative algebra

Source: https://mathoverflow.net/questions/119341 (comments 0 and 2 on the question).
Credit: @yhay81

The comments recall that for a commutative $k$-algebra $R$ and an $R$-module $M$ (viewed as a
symmetric $R$-bimodule, so the zeroth Hochschild differential $d^0(m)(r) = r m - m r$ is zero),
the kernel of the first Hochschild differential
$d^1(f)(r_1, r_2) = f(r_1 r_2) - r_1 f(r_2) - r_2 f(r_1)$ on $\mathrm{Hom}_k(R, M)$ is
isomorphic to $\mathrm{Der}_k(R, M)$, which in turn is isomorphic to
$\mathrm{Hom}_R(\Omega_{R/k}, M)$. Here we define `hochschildD1` as a $k$-linear map
`(R →ₗ[k] M) →ₗ[k] (R →ₗ[k] R →ₗ[k] M)` and state both isomorphisms.

Not stated here: Drinfeld modules, deformations over dual numbers, and higher Hochschild
cohomology $HH^2$.
-/

namespace OMA.S_mo_119341

def hochschildD1 (k R M : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] :
    (R →ₗ[k] M) →ₗ[k] (R →ₗ[k] R →ₗ[k] M) where
  toFun f :=
    { toFun := fun r₁ =>
        { toFun := fun r₂ => f (r₁ * r₂) - r₁ • f r₂ - r₂ • f r₁
          map_add' := fun a b => by
            rw [mul_add, map_add, map_add, smul_add, add_smul]
            abel
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, mul_smul_comm, map_smul, smul_sub, smul_comm r₁ c,
              smul_assoc] }
      map_add' := fun a b => by
        ext r₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, map_add,
          add_smul, smul_add]
        abel
      map_smul' := fun c a => by
        ext r₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_mul_assoc, map_smul, smul_sub, smul_assoc, smul_comm r₂ c] }
  map_add' f g := by
    ext r₁ r₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add]
    abel
  map_smul' c f := by
    ext r₁ r₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_sub, smul_comm _ c]

theorem main :
    ∀ (k R M : Type) [CommRing k] [CommRing R] [Algebra k R]
      [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M],
      Nonempty (LinearMap.ker (hochschildD1 k R M) ≃ₗ[k] Derivation k R M) ∧
      Nonempty (Derivation k R M ≃ₗ[R] (KaehlerDifferential k R →ₗ[R] M)) := by
  sorry

end OMA.S_mo_119341
