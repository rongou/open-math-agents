import Mathlib

namespace OMA.S_mo_128873

/-- The spin factor Jordan algebra multiplication on `V × F` associated to a
symmetric bilinear form `f` on `V`:
`(v, a) ∘ (w, b) = (b • v + a • w, f v w + a * b)`. -/
def spinMul {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) (x y : V × F) : V × F :=
  (y.2 • x.1 + x.2 • y.1, f x.1 y.1 + x.2 * y.2)

/-- The Jordan triple product `{x, y, z} = (x ∘ y) ∘ z + (z ∘ y) ∘ x - (x ∘ z) ∘ y`
on the spin factor Jordan algebra `V × F`. -/
def spinTriple {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) (x y z : V × F) : V × F :=
  spinMul f (spinMul f x y) z + spinMul f (spinMul f z y) x - spinMul f (spinMul f x z) y

/-- For any (not necessarily finite-dimensional) vector space `V` over a field `F` of
characteristic ≠ 2 equipped with a nondegenerate symmetric bilinear form `f`, the
Tits-Kantor-Koecher 3-graded Lie algebra `TKK(J)` of the spin factor Jordan algebra
`J = V × F` is realized as `K(R, *) = { r ∈ R | r* = -r }` for an associative `F`-algebra `R`
with `F`-linear involution `*`: there exist injective `F`-linear maps `φ₊, φ₋ : (V × F) →ₗ[F] R`
landing in `K(R, *)` such that
1. `[φ₊ x, φ₊ y] = 0` and `[φ₋ x, φ₋ y] = 0`,
2. `[[φ₊ x, φ₋ y], φ₊ z] = φ₊ (spinTriple f x y z)`,
3. `[[φ₊ x, φ₋ y], φ₋ z] = -φ₋ (spinTriple f y x z)`,
4. `K(R, *)` is the direct sum of `im φ₋`, `L₀ = span { [φ₊ x, φ₋ y] }`, and `im φ₊`. -/
theorem main : ∀ (F V : Type) [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) (_ : f.IsSymm) (_ : f.Nondegenerate),
    ∃ (R : Type) (_ : NonUnitalRing R) (_ : Module F R)
      (_ : IsScalarTower F R R) (_ : SMulCommClass F R R)
      (inv : R →ₗ[F] R) (φp φm : (V × F) →ₗ[F] R),
      (∀ r : R, inv (inv r) = r) ∧
      (∀ r s : R, inv (r * s) = inv s * inv r) ∧
      Function.Injective φp ∧
      Function.Injective φm ∧
      (∀ x : V × F, inv (φp x) = -φp x) ∧
      (∀ x : V × F, inv (φm x) = -φm x) ∧
      (∀ x y : V × F, φp x * φp y - φp y * φp x = 0) ∧
      (∀ x y : V × F, φm x * φm y - φm y * φm x = 0) ∧
      (∀ x y z : V × F,
        (φp x * φm y - φm y * φp x) * φp z - φp z * (φp x * φm y - φm y * φp x) =
          φp (spinTriple f x y z)) ∧
      (∀ x y z : V × F,
        (φp x * φm y - φm y * φp x) * φm z - φm z * (φp x * φm y - φm y * φp x) =
          -φm (spinTriple f y x z)) ∧
      let L0 : Submodule F R :=
        Submodule.span F { r : R | ∃ x y : V × F, r = φp x * φm y - φm y * φp x }
      (∀ r : R, inv r = -r →
        ∃! t : (V × F) × L0 × (V × F), r = φm t.1 + (t.2.1 : R) + φp t.2.2) := by
  sorry

end OMA.S_mo_128873
