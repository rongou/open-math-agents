import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The Balmer spectrum and the thick tensor ideals of the derived category of a Hopf algebra

Source: https://mathoverflow.net/questions/473687
Credit: @yhay81

The question begins from the fact that for a Hopf algebra `H` over a field `k`, the category of
left `H`-modules forms a rigid monoidal category with tensor product `M ⊗_k N`, monoidal unit `k`,
dual modules `M* = Hom_k(M, k)` via the antipode `S`, and `H`-linear evaluation maps
`ev : M* ⊗_k M → k`. We formalize these foundational rigid monoidal structures over any
commutative ring `k` and Hopf algebra `H`:
(1) for any two left `H`-representations `ρM, ρN`, the comultiplication `Δ` induces a left
`H`-action `tensorAct ρM ρN` on `M ⊗_k N`;
(2) the counit `ε` defines a left `H`-action on the unit object `k`;
(3) the antipode `S` defines a left `H`-action `dualAct` on `M* = (M →ₗ[k] k)` via
`(h · f)(m) = f(S(h) • m)`;
(4) the canonical evaluation map `ev : M* ⊗_k M →ₗ[k] k` is `H`-equivariant.
-/

namespace OMA.S_mo_473687

/-- The left `H`-action on `M ⊗_k N` induced by comultiplication `Δ` from `k`-linear actions
`ρM : H →ₗ[k] (M →ₗ[k] M)` and `ρN : H →ₗ[k] (N →ₗ[k] N)`. -/
noncomputable def tensorAct (k H M N : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρM : H →ₗ[k] (M →ₗ[k] M)) (ρN : H →ₗ[k] (N →ₗ[k] N))
    (h : H) : TensorProduct k M N →ₗ[k] TensorProduct k M N :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun a b => TensorProduct.map (ρM a) (ρN b))
      (fun a₁ a₂ b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.add_tmul])
      (fun c a b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.smul_tmul'])
      (fun a b₁ b₂ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_add])
      (fun c a b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_smul]))
    (Coalgebra.comul (R := k) h)

/-- The `k`-linear representation `H →ₗ[k] (M →ₗ[k] M)` associated to a left `H`-module `M`. -/
def modRep (k H M : Type) [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] :
    H →ₗ[k] (M →ₗ[k] M) where
  toFun h :=
    { toFun := fun m => h • m
      map_add' := fun m₁ m₂ => smul_add h m₁ m₂
      map_smul' := fun c m => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul H c m, ← algebraMap_smul H c (h • m),
          smul_smul, smul_smul, Algebra.commutes] }
  map_add' h₁ h₂ := by
    ext m
    exact add_smul h₁ h₂ m
  map_smul' c h := by
    ext m
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    exact smul_assoc c h m

/-- The dual left `H`-action on `M* = (M →ₗ[k] k)` via the antipode: `(h · f)(m) = f(S(h) • m)`. -/
def dualRep (k H M : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] :
    H →ₗ[k] ((M →ₗ[k] k) →ₗ[k] (M →ₗ[k] k)) where
  toFun h :=
    { toFun := fun f => f.comp (modRep k H M (HopfAlgebra.antipode k h))
      map_add' := fun f₁ f₂ => by ext m; rfl
      map_smul' := fun c f => by ext m; rfl }
  map_add' h₁ h₂ := by
    ext f m
    simp [modRep, add_smul]
  map_smul' c h := by
    ext f m
    simp [modRep]

/-- The canonical evaluation map `ev : M* ⊗_k M →ₗ[k] k` sending `f ⊗ m ↦ f m`. -/
noncomputable def evalMap (k M : Type) [CommRing k] [AddCommGroup M] [Module k M] :
    TensorProduct k (M →ₗ[k] k) M →ₗ[k] k :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun (f : M →ₗ[k] k) (m : M) => f m)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun f m₁ m₂ => map_add f m₁ m₂)
      (fun c f m => map_smul f c m))

theorem main :
    ∀ (k H : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
      (M N : Type) [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
      [AddCommGroup N] [Module k N] [Module H N] [IsScalarTower k H N],
      (tensorAct k H M N (modRep k H M) (modRep k H N) 1 = LinearMap.id ∧
        ∀ h₁ h₂ : H,
          tensorAct k H M N (modRep k H M) (modRep k H N) (h₁ * h₂) =
            (tensorAct k H M N (modRep k H M) (modRep k H N) h₁).comp
              (tensorAct k H M N (modRep k H M) (modRep k H N) h₂)) ∧
      (Coalgebra.counit (R := k) (1 : H) = 1 ∧
        ∀ h₁ h₂ : H,
          Coalgebra.counit (R := k) (h₁ * h₂) =
            Coalgebra.counit (R := k) h₁ * Coalgebra.counit (R := k) h₂) ∧
      (dualRep k H M 1 = LinearMap.id ∧
        ∀ h₁ h₂ : H,
          dualRep k H M (h₁ * h₂) = (dualRep k H M h₁).comp (dualRep k H M h₂)) ∧
      (∀ (h : H) (t : TensorProduct k (M →ₗ[k] k) M),
        evalMap k M (tensorAct k H (M →ₗ[k] k) M (dualRep k H M) (modRep k H M) h t) =
          Coalgebra.counit (R := k) h * evalMap k M t) := by
  sorry

end OMA.S_mo_473687
