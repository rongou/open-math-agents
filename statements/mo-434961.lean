import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Monoidal Categories of Modules over Isomorphic Algebras with Distinct Bialgebra Structures (`mo-434961`)

In `mo-434961`, the author asks what it means for two Hopf algebras / bialgebras (such as
`U_h(sl₂)` and the trivial deformation `U(sl₂)[[h]]`) to be isomorphic as algebras—hence
having the same category of modules—while having different monoidal categories of modules
because one is cocommutative and the other is non-cocommutative.

We formalize the exact structural explanation using Mathlib's `Bialgebra`, `Coalgebra.comul`,
`TensorProduct`, `TensorProduct.comm`, and `AlgEquiv`:
1. **Underlying algebra isomorphism ⇒ same module category**: Any algebra isomorphism
   `φ : H₁ ≃ₐ[R] H₂` transports `H₂`-modules to `H₁`-modules with the exact same morphisms.
2. **Cocommutativity ⇔ symmetry of the canonical flip on `Mod(H)`**: For any `Bialgebra R H`,
   the comultiplication `Δ` is cocommutative (`comm ∘ Δ = Δ`) if and only if for every pair of
   `H`-modules `M, N`, the canonical flip `TensorProduct.comm R M N : M ⊗[R] N → N ⊗[R] M`
   intertwines the monoidal `H`-action `bialgTensorAction`.
3. **Bialgebra isomorphisms preserve cocommutativity**: Any algebra isomorphism `φ : H₁ ≃ₐ[R] H₂`
   intertwining comultiplications (`(φ ⊗ φ) ∘ Δ₁ = Δ₂ ∘ φ`) preserves cocommutativity.
4. **Concrete witness**: On the exact same `ℚ`-algebra `A = (Fin 3 → ℚ)` (so `Mod(A)` is
   identical), there exist two genuine Mathlib `Bialgebra ℚ A` structures `B₁` and `B₂` such
   that `B₁` is cocommutative (symmetric flip on all `M ⊗ N`) while `B₂` is non-cocommutative
   (flip fails `A`-linearity on `A ⊗ A`, and no bialgebra isomorphism exists between `B₁` and `B₂`).
-/

namespace OMA.S_mo_434961

/-- Cocommutativity of a Mathlib bialgebra: `τ ∘ Δ = Δ`. -/
def IsCocommutative (R H : Type) [CommRing R] [Ring H] [Bialgebra R H] : Prop :=
  ∀ h : H, TensorProduct.comm R H H (Coalgebra.comul (R := R) h) = Coalgebra.comul (R := R) h

/-- Left multiplication by `a : H` as an `R`-linear endomorphism of an `H`-module `M`. -/
def lsmulLin (R H M : Type) [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M] (a : H) : M →ₗ[R] M where
  toFun m := a • m
  map_add' m₁ m₂ := smul_add a m₁ m₂
  map_smul' r m := by
    simp only [RingHom.id_apply]
    calc a • (r • m) = a • ((algebraMap R H r) • m) := by rw [algebraMap_smul]
      _ = (a * algebraMap R H r) • m := (mul_smul a (algebraMap R H r) m).symm
      _ = (algebraMap R H r * a) • m := by rw [Algebra.commutes]
      _ = (algebraMap R H r) • (a • m) := mul_smul (algebraMap R H r) a m
      _ = r • (a • m) := algebraMap_smul H r (a • m)

/-- Action of `H ⊗[R] H` on `M ⊗[R] N` given on pure tensors by `(a ⊗ b) • (m ⊗ n) = (a • m) ⊗ (b • n)`. -/
def tensorPairAction (R H M N : Type) [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N] :
    TensorProduct R H H →ₗ[R] (TensorProduct R M N →ₗ[R] TensorProduct R M N) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => TensorProduct.map (lsmulLin R H M a) (lsmulLin R H N b)
          map_add' := fun b₁ b₂ => by
            ext m n
            simp [lsmulLin, add_smul, TensorProduct.tmul_add]
          map_smul' := fun r b => by
            ext m n
            simp [lsmulLin, smul_assoc, TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ => by
        ext b m n
        simp [lsmulLin, add_smul, TensorProduct.add_tmul]
      map_smul' := fun r a => by
        ext b m n
        simp [lsmulLin, smul_assoc, TensorProduct.smul_tmul'] }

/-- The monoidal `H`-module action on `M ⊗[R] N` induced by the bialgebra comultiplication `Δ`. -/
def bialgTensorAction (R H M N : Type) [CommRing R] [Ring H] [Bialgebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (h : H) : TensorProduct R M N →ₗ[R] TensorProduct R M N :=
  tensorPairAction R H M N (Coalgebra.comul (R := R) h)

/-- An algebra equivalence `φ : H₁ ≃ₐ[R] H₂` is a bialgebra isomorphism when `(φ ⊗ φ) ∘ Δ₁ = Δ₂ ∘ φ`. -/
def IsBialgIso {R H₁ H₂ : Type} [CommRing R] [Ring H₁] [Ring H₂]
    (B₁ : Bialgebra R H₁) (B₂ : Bialgebra R H₂)
    (φ : @AlgEquiv R H₁ H₂ _ _ _ B₁.toAlgebra B₂.toAlgebra) : Prop :=
  letI : Algebra R H₁ := B₁.toAlgebra
  letI : Algebra R H₂ := B₂.toAlgebra
  ∀ h : H₁,
    TensorProduct.map φ.toLinearMap φ.toLinearMap
      (@Coalgebra.comul R H₁ _ _ _ B₁.toCoalgebraStruct h) =
      @Coalgebra.comul R H₂ _ _ _ B₂.toCoalgebraStruct (φ h)

theorem main :
    -- (1) Algebra isomorphisms preserve module homomorphisms (same underlying module category).
    (∀ (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂] [Algebra R H₁] [Algebra R H₂]
      (φ : H₁ ≃ₐ[R] H₂)
      (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module H₂ M] [Module H₂ N]
      (f : M →+ N),
      (∀ (h : H₂) (m : M), f (h • m) = h • f m) ↔
      (∀ (h : H₁) (m : M), f (φ h • m) = φ h • f m)) ∧
    -- (2) Cocommutativity ⇔ the canonical flip M ⊗ N → N ⊗ M intertwines the bialgebra tensor action
    --     for all H-modules M, N.
    (∀ (R H : Type) [CommRing R] [Ring H] [Bialgebra R H],
      IsCocommutative R H ↔
        ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
          [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
          (h : H) (t : TensorProduct R M N),
          TensorProduct.comm R M N (bialgTensorAction R H M N h t) =
            bialgTensorAction R H N M h (TensorProduct.comm R M N t)) ∧
    -- (3) Bialgebra isomorphisms preserve cocommutativity.
    (∀ (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂]
      (B₁ : Bialgebra R H₁) (B₂ : Bialgebra R H₂)
      (φ : @AlgEquiv R H₁ H₂ _ _ _ B₁.toAlgebra B₂.toAlgebra),
      IsBialgIso B₁ B₂ φ →
      (@IsCocommutative R H₁ _ _ B₁ ↔ @IsCocommutative R H₂ _ _ B₂)) ∧
    -- (4) Concrete witness: the same ℚ-algebra (Fin 3 → ℚ) carries two Mathlib Bialgebra structures,
    --     one cocommutative and one non-cocommutative (hence non-isomorphic as bialgebras).
    (∃ (B₁ B₂ : Bialgebra ℚ (Fin 3 → ℚ)),
      @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₁ ∧
      ¬ @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₂ ∧
      ∀ φ : @AlgEquiv ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) _ _ _ B₁.toAlgebra B₂.toAlgebra,
        ¬ IsBialgIso B₁ B₂ φ) := by
  sorry

end OMA.S_mo_434961
