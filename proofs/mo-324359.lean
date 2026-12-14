import OMAStatements.S_mo_324359
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_324359

theorem OMA.solution : type_of% @OMA.S_mo_324359.main := by
  intro V _ _ A B hkerA hkerB hcokerA hcokerB
  let eKer : LinearMap.ker (A.prodMap B) ≃ₗ[ℂ] LinearMap.ker A × LinearMap.ker B :=
    { toFun := fun x =>
        (⟨x.1.1, by
            have h := x.2
            rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
            exact h.1⟩,
         ⟨x.1.2, by
            have h := x.2
            rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
            exact h.2⟩)
      invFun := fun p =>
        ⟨(p.1.1, p.2.1), by
          rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
          exact ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun p => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let qMap : V × V →ₗ[ℂ] (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
    (LinearMap.range A).mkQ.prodMap (LinearMap.range B).mkQ
  have hkerQ : LinearMap.range (A.prodMap B) ≤ LinearMap.ker qMap := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change ((LinearMap.range A).mkQ (A x), (LinearMap.range B).mkQ (B y)) = (0, 0)
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)
  let toCoker : ((V × V) ⧸ LinearMap.range (A.prodMap B)) →ₗ[ℂ]
      (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
    (LinearMap.range (A.prodMap B)).liftQ qMap hkerQ
  have htoCoker_bij : Function.Bijective toCoker := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      change ((LinearMap.range A).mkQ x, (LinearMap.range B).mkQ y) = (0, 0) at hq
      rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq1
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq2
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(u, v), Prod.ext hu hv⟩
    · rintro ⟨qa, qb⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ qa
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qb
      exact ⟨(LinearMap.range (A.prodMap B)).mkQ (x, y), rfl⟩
  let eCoker : ((V × V) ⧸ LinearMap.range (A.prodMap B)) ≃ₗ[ℂ]
      (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
    LinearEquiv.ofBijective toCoker htoCoker_bij
  refine ⟨⟨eKer⟩, ⟨eCoker⟩, ?_⟩
  unfold fredholmIndex
  rw [eKer.finrank_eq, eCoker.finrank_eq, Module.finrank_prod, Module.finrank_prod]
  push_cast
  ring
