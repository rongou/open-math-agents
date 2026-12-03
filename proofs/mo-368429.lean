import OMAStatements.S_mo_368429
import Mathlib
open CategoryTheory OMA.S_mo_368429
universe u
private lemma transport {k G : Type u} [Field k] [Group G] {X Y : Rep k G} (e : X ≅ Y) (hx : rational k G X) : rational k G Y := by
  intro y
  let v := e.inv.hom y
  let W := Submodule.span k (Set.range fun g : G => X.ρ g v)
  have hw : Module.Finite k W := hx v
  have eq : W.map e.hom.hom.toLinearMap = Submodule.span k (Set.range fun g : G => Y.ρ g y) := by
    rw [show W = _ by rfl, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext g
    change e.hom.hom (X.ρ g v) = _
    rw [e.hom.hom.isIntertwining]
    simp [v]
  rw [← eq]
  exact Module.Finite.map _ _
theorem OMA.solution : type_of% @OMA.S_mo_368429.main := by
  intro k G _ _
  constructor
  · intro h
    let ρ := Representation.ofMulAction k G G
    let R := Rep.of ρ
    let F := (rational k G).ι
    let X := F.objPreimage R
    have hr := transport (F.objObjPreimageIso R) (show rational k G (F.obj X) from X.property)
    have hw := hr (MonoidAlgebra.single (1:G) (1:k))
    let b : Module.Basis G k (MonoidAlgebra k G) := MonoidAlgebra.basis G k
    have hb : (fun g : G => ρ g (MonoidAlgebra.single (1:G) (1:k))) = b := by
      funext g
      simp only [ρ, Representation.ofMulAction_single, smul_eq_mul, mul_one]
      rfl
    have eq : Submodule.span k (Set.range fun g : G => ρ g (MonoidAlgebra.single (1:G) (1:k))) = ⊤ := by rw [hb,b.span_eq]
    change Module.Finite k (Submodule.span k _) at hw
    rw [eq] at hw
    have := Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule k (MonoidAlgebra k G)) ≃ₗ[k] _)
    exact Module.Finite.finite_basis b
  · intro h
    have he : (rational k G).ι.EssSurj := by
      constructor
      intro V
      have hv : rational k G V := fun v => Module.Finite.span_of_finite _ (Set.finite_range _)
      exact ⟨⟨V,hv⟩, ⟨Iso.refl V⟩⟩
    exact ⟨inferInstance, inferInstance, he⟩
