import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Support

/-!
MathOverflow 235577: Is a weakly finite R-module a Serre subcategory of the category of R-modules?

Let `(R, m)` be a local ring. A class `S` of `R`-modules is called a *weakly finite class* if it
satisfies the following four properties:
(1) If `M ∈ S`, then `Hom_R(R/m, M)` is finitely generated as an `R`-module.
(2) If `M ∈ S` is non-zero and `r ∈ m` is an `M`-regular element, then `M / rM ∈ S`,
    `M / rM` is non-zero, and `dim(M / rM) + 1 = dim(M)` (i.e., `dim(M / rM) = dim(M) - 1`).
(3) If `M ∈ S`, then `Ass_R(M)` is finite.
(4) If `M ∈ S`, then `M / Γ_m(M) ∈ S`, where `Γ_m(M) = {x ∈ M | ∃ n, m^n • x = 0}`.

An `R`-module `M` is called *weakly finite* if it belongs to the largest class `S` satisfying
(1)-(4). The question asks whether the class of weakly finite `R`-modules forms a Serre
subcategory of the category of `R`-modules.

The answer is NO: over a discrete valuation ring `(R, m)` (such as `ℚ⟦X⟧`), both `R` and
`Frac(R) / R` are weakly finite, while `Frac(R)` is not weakly finite (since any uniformizer
`ϖ ∈ m` is `Frac(R)`-regular yet `Frac(R) / ϖ Frac(R) = 0`). Thus the short exact sequence
`0 → R → Frac(R) → Frac(R) / R → 0` shows that weakly finite `R`-modules are not closed under
extensions and hence do not form a Serre subcategory.

Source: https://mathoverflow.net/questions/235577/is-an-weakly-finite-r-module-serre-subcategory-of-the-category-of-r-modules
-/

namespace OMA.S_mo_235577

/-- A bundled `R`-module in `Type`. -/
structure RMod (R : Type) [CommRing R] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]

instance {R : Type} [CommRing R] (M : RMod R) : AddCommGroup M.carrier := M.addCommGroup
instance {R : Type} [CommRing R] (M : RMod R) : Module R M.carrier := M.module

/-- The `m`-torsion submodule `Γ_m(M) = {x ∈ M | ∃ n : ℕ, m^n • x = 0}` of an `R`-module `M`
over a local ring `(R, m)`. -/
def mTorsion (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {x : M | ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal R) ^ n, a • x = 0}
  add_mem' := by
    rintro x y ⟨nx, hx⟩ ⟨ny, hy⟩
    refine ⟨nx + ny, fun a ha => ?_⟩
    rw [smul_add, hx a (Ideal.pow_le_pow_right (Nat.le_add_right nx ny) ha),
      hy a (Ideal.pow_le_pow_right (Nat.le_add_left ny nx) ha), add_zero]
  zero_mem' := ⟨0, fun a _ => smul_zero a⟩
  smul_mem' := by
    rintro c x ⟨n, hx⟩
    refine ⟨n, fun a ha => ?_⟩
    rw [smul_comm, hx a ha, smul_zero]

/-- The Krull dimension of an `R`-module `M`, defined as the Krull dimension of its support
`Module.support R M`. -/
noncomputable def krullDimMod (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] : WithBot ℕ∞ :=
  Order.krullDim (Module.support R M)

/-- The four defining closure properties of a weakly finite class `S` of `R`-modules over a
local ring `(R, m)`. -/
def WeaklyFiniteClass (R : Type) [CommRing R] [IsLocalRing R] (S : Set (RMod R)) : Prop :=
  (∀ M ∈ S, Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M.carrier)) ∧
  (∀ M ∈ S, Nontrivial M.carrier →
    ∀ r ∈ IsLocalRing.maximalIdeal R,
      (∀ x : M.carrier, r • x = 0 → x = 0) →
      let rM := LinearMap.range (LinearMap.lsmul R M.carrier r)
      RMod.mk (M.carrier ⧸ rM) ∈ S ∧
      Nontrivial (M.carrier ⧸ rM) ∧
      krullDimMod R (M.carrier ⧸ rM) + 1 = krullDimMod R M.carrier) ∧
  (∀ M ∈ S, (associatedPrimes R M.carrier).Finite) ∧
  (∀ M ∈ S, RMod.mk (M.carrier ⧸ mTorsion R M.carrier) ∈ S)

/-- The largest class of `R`-modules satisfying properties (1)-(4) of `WeaklyFiniteClass`. -/
def WeaklyFinite (R : Type) [CommRing R] [IsLocalRing R] : Set (RMod R) :=
  {M | ∃ S : Set (RMod R), WeaklyFiniteClass R S ∧ M ∈ S}

/-- A class `S` of `R`-modules is a Serre subcategory if for every short exact sequence
`0 → M₁ →[f] M₂ →[g] M₃ → 0`, we have `M₂ ∈ S ↔ M₁ ∈ S ∧ M₃ ∈ S`. -/
def IsSerreSubcategory (R : Type) [CommRing R] (S : Set (RMod R)) : Prop :=
  ∀ (M₁ M₂ M₃ : RMod R) (f : M₁.carrier →ₗ[R] M₂.carrier) (g : M₂.carrier →ₗ[R] M₃.carrier),
    Function.Injective f →
    Function.Surjective g →
    LinearMap.ker g = LinearMap.range f →
    (M₂ ∈ S ↔ M₁ ∈ S ∧ M₃ ∈ S)

/-- Disproof of the question: there exists a Noetherian local domain `(R, m)` for which the
class `WeaklyFinite R` of weakly finite `R`-modules is not a Serre subcategory of `R`-Mod. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R) (_ : IsLocalRing R),
      ¬ IsSerreSubcategory R (WeaklyFinite R) := by
  sorry

end OMA.S_mo_235577
