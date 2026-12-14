import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Generalized wreath products of commutative algebras with Hopf algebras (`mo-460340`)

Given a commutative ring `k`, a unital `k`-algebra `A`, and a `k`-coalgebra `C`, the
`k`-module `WithConv (C →ₗ[k] B)` carries the convolution `k`-algebra structure
`{C, B}` for any unital `k`-algebra `B` (commutative whenever `C` is cocommutative
and `B` is commutative).

We formalize all three parts of the question:
1. Representability of `B ↦ (A →ₐ[k] WithConv (C →ₗ[k] B))` on commutative `k`-algebras
   for any commutative `k`-algebra `A` and cocommutative `k`-coalgebra `C`.
2. Action of a bialgebra `H` on the representing commutative algebra `A^{⊗ C}` induced by
   a left `H`-module coalgebra structure on `C`, together with the associative unital smash
   product `A^{⊗ C} ♯ H`: this holds unconditionally for every cocommutative `k`-bialgebra `H`,
   and cocommutativity of `H` is sharp (there is a counterexample over every nontrivial `k`).
3. Noncommutative and non-cocommutative generalization: for arbitrary (not necessarily
   commutative) `k`-algebras `A, B`, arbitrary (not necessarily cocommutative) `k`-coalgebras `C`,
   and arbitrary (not necessarily cocommutative) `k`-bialgebras `H` acting on `C`, the functor
   `B ↦ (A →ₐ[k] WithConv (C →ₗ[k] B))` is representable by `A^{*C}`, `H` acts canonically on
   `A^{*C}` as a left `H`-module algebra, and the smash product `A^{*C} ♯ H` is an associative
   unital `k`-algebra.
-/

namespace OMA.S_mo_460340

open TensorProduct

universe u

section Definitions

variable {k : Type u} [CommRing k]

/-- Diagonal action `(H ⊗[k] H) →ₗ[k] (M ⊗[k] M) →ₗ[k] (M ⊗[k] M)` induced by a bilinear
action `act : H →ₗ[k] M →ₗ[k] M`. -/
noncomputable def diagAct {H M : Type u} [AddCommGroup H] [Module k H]
    [AddCommGroup M] [Module k M] (act : H →ₗ[k] M →ₗ[k] M) :
    (H ⊗[k] H) →ₗ[k] (M ⊗[k] M) →ₗ[k] (M ⊗[k] M) :=
  TensorProduct.lift
    { toFun := fun h₁ =>
        { toFun := fun h₂ => TensorProduct.map (act h₁) (act h₂)
          map_add' := fun x y => by
            ext m₁ m₂
            simp [TensorProduct.tmul_add]
          map_smul' := fun r x => by
            ext m₁ m₂
            simp [TensorProduct.tmul_smul] }
      map_add' := fun x y => by
        ext h₂ m₁ m₂
        simp [TensorProduct.add_tmul]
      map_smul' := fun r x => by
        ext h₂ m₁ m₂
        simp [TensorProduct.smul_tmul'] }

/-- Post-composition on the convolution algebra `WithConv (C →ₗ[k] R)` by an algebra
homomorphism `Φ : R →ₐ[k] B`. -/
def convPostComp {C R B : Type u} [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring R] [Algebra k R] [Ring B] [Algebra k B] (Φ : R →ₐ[k] B) :
    WithConv (C →ₗ[k] R) →ₐ[k] WithConv (C →ₗ[k] B) where
  toFun f := WithConv.toConv (Φ.toLinearMap.comp f.ofConv)
  map_one' := by
    apply WithConv.toConv_injective
    ext c
    simp [LinearMap.convOne_def]
  map_mul' f g := by
    apply WithConv.ofConv_injective
    exact LinearMap.algHom_comp_convMul_distrib Φ f g
  map_zero' := by
    apply WithConv.toConv_injective
    ext c
    simp
  map_add' f g := by
    apply WithConv.toConv_injective
    ext c
    simp
  commutes' r := by
    apply WithConv.toConv_injective
    ext c
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def]

/-- A left `H`-module coalgebra structure on a `k`-coalgebra `C` for a `k`-bialgebra `H`. -/
structure LeftModuleCoalgebra (k H C : Type u)
    [CommRing k] [Ring H] [Bialgebra k H]
    [AddCommGroup C] [Module k C] [Coalgebra k C] where
  /-- The `k`-bilinear action `H ⊗ C → C`. -/
  act : H →ₗ[k] C →ₗ[k] C
  /-- Unitality of the action. -/
  one_act : ∀ c : C, act 1 c = c
  /-- Associativity of the action. -/
  mul_act : ∀ h₁ h₂ : H, ∀ c : C, act (h₁ * h₂) c = act h₁ (act h₂ c)
  /-- Compatibility with comultiplication: `Δ(h ▷ c) = ∑ (h_(1) ▷ c_(1)) ⊗ (h_(2) ▷ c_(2))`. -/
  comul_act : ∀ h : H, ∀ c : C,
    Coalgebra.comul (R := k) (act h c) =
      diagAct act (Coalgebra.comul (R := k) h) (Coalgebra.comul (R := k) c)
  /-- Compatibility with counit: `ε(h ▷ c) = ε(h) ε(c)`. -/
  counit_act : ∀ h : H, ∀ c : C,
    Coalgebra.counit (R := k) (act h c) =
      Coalgebra.counit (R := k) h * Coalgebra.counit (R := k) c

/-- A left `H`-module algebra (measuring action) structure on a `k`-algebra `R` for a
`k`-bialgebra `H`. -/
structure LeftModuleAlgebra (k H R : Type u)
    [CommRing k] [Ring H] [Bialgebra k H]
    [Ring R] [Algebra k R] where
  /-- The `k`-bilinear action `H ⊗ R → R`. -/
  act : H →ₗ[k] R →ₗ[k] R
  /-- Unitality of the action. -/
  one_act : ∀ x : R, act 1 x = x
  /-- Associativity of the action. -/
  mul_act : ∀ h₁ h₂ : H, ∀ x : R, act (h₁ * h₂) x = act h₁ (act h₂ x)
  /-- Measuring unit law: `h ▷ 1 = ε(h) • 1`. -/
  act_one : ∀ h : H, act h 1 = Coalgebra.counit (R := k) h • (1 : R)
  /-- Measuring product law: `h ▷ (x * y) = ∑ (h_(1) ▷ x) * (h_(2) ▷ y)`. -/
  act_mul : ∀ h : H, ∀ x y : R,
    act h (x * y) =
      LinearMap.mul' k R (diagAct act (Coalgebra.comul (R := k) h) (x ⊗ₜ[k] y))

/-- The smash product multiplication `(x ⊗ h) · (y ⊗ g) = ∑ x (h_(1) ▷ y) ⊗ h_(2) g`
on `R ⊗[k] H` associated to a left `H`-module algebra `M`. -/
noncomputable def smashMul {H R : Type u} [Ring H] [Bialgebra k H]
    [Ring R] [Algebra k R] (M : LeftModuleAlgebra k H R) :
    (R ⊗[k] H) →ₗ[k] (R ⊗[k] H) →ₗ[k] (R ⊗[k] H) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun h =>
            TensorProduct.lift
              { toFun := fun y =>
                  { toFun := fun g =>
                      (TensorProduct.map
                        (LinearMap.mulLeft k x ∘ₗ M.act.flip y)
                        (LinearMap.mulRight k g))
                        (Coalgebra.comul (R := k) h)
                    map_add' := fun g₁ g₂ => by
                      have hlin : LinearMap.mulRight k (g₁ + g₂) =
                          LinearMap.mulRight k g₁ + LinearMap.mulRight k g₂ := by
                        ext z
                        simp [mul_add]
                      rw [hlin, TensorProduct.map_add_right, LinearMap.add_apply]
                    map_smul' := fun r g => by
                      have hlin : LinearMap.mulRight k (r • g) = r • LinearMap.mulRight k g := by
                        ext z
                        simp
                      rw [hlin, TensorProduct.map_smul_right, LinearMap.smul_apply,
                        RingHom.id_apply] }
                map_add' := fun y₁ y₂ => by
                  ext g
                  have hlin : LinearMap.mulLeft k x ∘ₗ M.act.flip (y₁ + y₂) =
                      LinearMap.mulLeft k x ∘ₗ M.act.flip y₁ +
                        LinearMap.mulLeft k x ∘ₗ M.act.flip y₂ := by
                    ext z
                    simp [mul_add]
                  change (TensorProduct.map (LinearMap.mulLeft k x ∘ₗ M.act.flip (y₁ + y₂))
                    (LinearMap.mulRight k g)) (Coalgebra.comul (R := k) h) = _
                  rw [hlin, TensorProduct.map_add_left, LinearMap.add_apply]; rfl
                map_smul' := fun r y => by
                  ext g
                  have hlin : LinearMap.mulLeft k x ∘ₗ M.act.flip (r • y) =
                      r • (LinearMap.mulLeft k x ∘ₗ M.act.flip y) := by
                    ext z
                    simp
                  change (TensorProduct.map (LinearMap.mulLeft k x ∘ₗ M.act.flip (r • y))
                    (LinearMap.mulRight k g)) (Coalgebra.comul (R := k) h) = _
                  rw [hlin, TensorProduct.map_smul_left, LinearMap.smul_apply]; rfl }
          map_add' := fun h₁ h₂ => by
            ext y g
            simp
          map_smul' := fun r h => by
            ext y g
            simp }
      map_add' := fun x₁ x₂ => by
        ext h y g
        have hlin : LinearMap.mulLeft k (x₁ + x₂) ∘ₗ M.act.flip y =
            LinearMap.mulLeft k x₁ ∘ₗ M.act.flip y +
              LinearMap.mulLeft k x₂ ∘ₗ M.act.flip y := by
          ext z
          simp [add_mul]
        simp [hlin, TensorProduct.map_add_left]
      map_smul' := fun r x => by
        ext h y g
        have hlin : LinearMap.mulLeft k (r • x) ∘ₗ M.act.flip y =
            r • (LinearMap.mulLeft k x ∘ₗ M.act.flip y) := by
          ext z
          simp
        simp [hlin, TensorProduct.map_smul_left] }

/-- Predicate expressing that `(R, η)` represents the functor
`B ↦ (A →ₐ[k] WithConv (C →ₗ[k] B))` on commutative `k`-algebras. -/
def RepresentsComm {A C R : Type u} [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C]
    [CommRing R] [Algebra k R] (η : A →ₐ[k] WithConv (C →ₗ[k] R)) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra k B],
    Function.Bijective (fun Φ : R →ₐ[k] B => (convPostComp Φ).comp η)

/-- Predicate expressing that `(R, η)` represents the functor
`B ↦ (A →ₐ[k] WithConv (C →ₗ[k] B))` on all (not necessarily commutative) `k`-algebras. -/
def RepresentsAlg {A C R : Type u} [Ring A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring R] [Algebra k R] (η : A →ₐ[k] WithConv (C →ₗ[k] R)) : Prop :=
  ∀ (B : Type u) [Ring B] [Algebra k B],
    Function.Bijective (fun Φ : R →ₐ[k] B => (convPostComp Φ).comp η)

/-- Predicate asserting that `smashMul M` makes `R ⊗[k] H` an associative unital algebra with
unit `1 ⊗ₜ[k] 1`. -/
def IsAssocUnitalSmash {H R : Type u} [Ring H] [Bialgebra k H]
    [Ring R] [Algebra k R] (M : LeftModuleAlgebra k H R) : Prop :=
  (∀ u v w : R ⊗[k] H, smashMul M (smashMul M u v) w = smashMul M u (smashMul M v w)) ∧
  (∀ u : R ⊗[k] H, smashMul M (1 ⊗ₜ[k] 1) u = u) ∧
  (∀ u : R ⊗[k] H, smashMul M u (1 ⊗ₜ[k] 1) = u)

end Definitions

/--
Complete answer to `mo-460340` (Generalized wreath products of commutative algebras with Hopf
algebras):
1. For any commutative ring `k`, commutative `k`-algebra `A`, and cocommutative `k`-coalgebra `C`,
   the functor `B ↦ (A →ₐ[k] WithConv (C →ₗ[k] B))` on commutative `k`-algebras is representable.
2. For any representing commutative `k`-algebra `(R, η)` and any cocommutative `k`-bialgebra `H`
   acting on `C` as a left `H`-module coalgebra, there is a unique left `H`-module algebra
   structure `M` on `R` compatible with the action on `C`, and its smash product `R ⊗[k] H` is
   associative and unital.
3. Cocommutativity of `H` is necessary in the commutative setting: over every nontrivial
   commutative ring `k`, there exist a `k`-bialgebra `H`, a cocommutative left `H`-module
   coalgebra `C`, and a commutative `k`-algebra `A` such that no compatible left `H`-module
   algebra action exists on any representing commutative algebra `(R, η)`.
4. Without commutativity of `A, B` and without cocommutativity of `C, H`: for every `k`-algebra `A`
   and every `k`-coalgebra `C`, `B ↦ (A →ₐ[k] WithConv (C →ₗ[k] B))` is representable by a unital
   `k`-algebra `(R, η)`, every `k`-bialgebra `H` acting on `C` induces a unique compatible left
   `H`-module algebra structure `M` on `R`, and its smash product `R ⊗[k] H` is associative and
   unital.
-/
theorem main :
    (∀ (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
        [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C],
        ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R)
          (η : A →ₐ[k] WithConv (C →ₗ[k] R)), RepresentsComm η) ∧
    (∀ (k A C R H : Type u) [CommRing k] [CommRing A] [Algebra k A]
        [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C]
        [CommRing R] [Algebra k R] (η : A →ₐ[k] WithConv (C →ₗ[k] R)),
        RepresentsComm η →
        ∀ [Ring H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
          (MC : LeftModuleCoalgebra k H C),
          ∃! M : LeftModuleAlgebra k H R,
            (∀ h a c, M.act h ((η a).ofConv c) = (η a).ofConv (MC.act h c)) ∧
            IsAssocUnitalSmash M) ∧
    (∀ (k : Type u) [CommRing k] [Nontrivial k],
        ∃ (H C A : Type u) (_ : Ring H) (_ : Bialgebra k H)
          (_ : AddCommGroup C) (_ : Module k C) (_ : Coalgebra k C) (_ : Coalgebra.IsCocomm k C)
          (MC : LeftModuleCoalgebra k H C)
          (_ : CommRing A) (_ : Algebra k A),
          ∀ (R : Type u) [CommRing R] [Algebra k R] (η : A →ₐ[k] WithConv (C →ₗ[k] R)),
            RepresentsComm η →
            ¬ ∃ M : LeftModuleAlgebra k H R,
                ∀ h a c, M.act h ((η a).ofConv c) = (η a).ofConv (MC.act h c)) ∧
    (∀ (k A C : Type u) [CommRing k] [Ring A] [Algebra k A]
        [AddCommGroup C] [Module k C] [Coalgebra k C],
        (∃ (R : Type u) (_ : Ring R) (_ : Algebra k R)
          (η : A →ₐ[k] WithConv (C →ₗ[k] R)), RepresentsAlg η) ∧
        (∀ (R H : Type u) [Ring R] [Algebra k R] (η : A →ₐ[k] WithConv (C →ₗ[k] R)),
          RepresentsAlg η →
          ∀ [Ring H] [Bialgebra k H] (MC : LeftModuleCoalgebra k H C),
            ∃! M : LeftModuleAlgebra k H R,
              (∀ h a c, M.act h ((η a).ofConv c) = (η a).ofConv (MC.act h c)) ∧
              IsAssocUnitalSmash M)) := by
  sorry

end OMA.S_mo_460340
