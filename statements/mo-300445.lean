import Mathlib

/-!
# Torsion in a tensor product over a group ring

Source: https://mathoverflow.net/questions/300445
Credit: @romechenko

The completed group algebra is the inverse limit of the ordinary group algebras
of the open normal quotients. The tensor product in the question is algebraic.
In the tensor product over the coefficient ring, imposing the balance relation
for each group element imposes it for the whole ordinary group algebra. A class
in the resulting quotient is zero exactly when its representative lies in the
submodule of balancing relations.
-/

open scoped TensorProduct

namespace OMA.S_mo_300445

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]

abbrev Stage (U : OpenNormalSubgroup G) :=
  MonoidAlgebra R (G ⧸ U.toSubgroup)

noncomputable def transition {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    Stage R U →ₐ[R] Stage R V :=
  MonoidAlgebra.mapDomainAlgHom R R
    (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) (fun _ hx => h hx))

noncomputable def Completed (G : Type) [Group G] [TopologicalSpace G] :
    Subalgebra R (∀ U : OpenNormalSubgroup G, Stage R U) where
  carrier := {x | ∀ (U V : OpenNormalSubgroup G) (h : U ≤ V), transition R h (x U) = x V}
  zero_mem' := by
    intro U V h
    exact map_zero (transition R h)
  one_mem' := by
    intro U V h
    exact map_one (transition R h)
  add_mem' := by
    intro a b ha hb U V h
    change transition R h (a U + b U) = a V + b V
    rw [map_add, ha U V h, hb U V h]
  mul_mem' := by
    intro a b ha hb U V h
    change transition R h (a U * b U) = a V * b V
    rw [map_mul, ha U V h, hb U V h]
  algebraMap_mem' := by
    intro r U V h
    exact (transition R h).commutes r

noncomputable def groupElement (g : G) : Completed R G :=
  ⟨fun U => MonoidAlgebra.of R (G ⧸ U.toSubgroup) (QuotientGroup.mk' U.toSubgroup g), by
    intro U V h
    simp [transition] <;> rfl⟩

noncomputable def balancedRelations (Γ : Subgroup G) :
    Submodule R (Completed R G ⊗[R] Completed R G) :=
  Submodule.span R {t | ∃ (a b : Completed R G) (γ : Γ),
    t = ((a * groupElement R (γ : G)) ⊗ₜ[R] b) -
        (a ⊗ₜ[R] (groupElement R (γ : G) * b))}

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
      ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
        ∀ (n : ℕ) (x : Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G),
          0 < n → n • x ∈ balancedRelations (PadicInt p) Γ →
            x ∈ balancedRelations (PadicInt p) Γ := by
  sorry

end OMA.S_mo_300445
