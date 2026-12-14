import OMAStatements.S_mo_460340
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

namespace Mo460340Proof

open TensorProduct OMA.S_mo_460340

universe u

/-! ### Helper lemmas for finite tensor representations and `diagAct` -/

section Helpers

variable {k : Type u} [CommRing k]

private lemma exists_fin_tmul_sum {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (t : M ⊗[k] N) :
    ∃ (n : ℕ) (x : Fin n → M) (y : Fin n → N), t = ∑ i, x i ⊗ₜ[k] y i := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul m n =>
    exact ⟨1, fun _ => m, fun _ => n, by simp⟩
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨n₁, x₁, y₁, rfl⟩ := ih₁
    obtain ⟨n₂, x₂, y₂, rfl⟩ := ih₂
    refine ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]

@[simp]
private lemma diagAct_tmul {H M : Type u} [AddCommGroup H] [Module k H]
    [AddCommGroup M] [Module k M] (act : H →ₗ[k] M →ₗ[k] M)
    (h₁ h₂ : H) (m₁ m₂ : M) :
    diagAct act (h₁ ⊗ₜ[k] h₂) (m₁ ⊗ₜ[k] m₂) = act h₁ m₁ ⊗ₜ[k] act h₂ m₂ := by
  simp [diagAct]

@[simp]
private lemma convPostComp_apply {C R B : Type u} [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring R] [Algebra k R] [Ring B] [Algebra k B] (Φ : R →ₐ[k] B)
    (f : WithConv (C →ₗ[k] R)) (c : C) :
    (convPostComp Φ f).ofConv c = Φ (f.ofConv c) := rfl

private lemma ofConv_sum {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → WithConv M) :
    (∑ i ∈ s, f i).ofConv = ∑ i ∈ s, (f i).ofConv := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congr_arg ((f a).ofConv + ·) ih

end Helpers

/-! ### Part 1: Representability (`RepresentsAlg` and `RepresentsComm`) -/

section Representability

variable {k : Type u} [CommRing k]

private inductive RelAlg (k A C : Type u) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] :
    FreeAlgebra k (A × C) → FreeAlgebra k (A × C) → Prop
  | add_left (a₁ a₂ : A) (c : C) :
      RelAlg k A C (FreeAlgebra.ι k (a₁ + a₂, c))
        (FreeAlgebra.ι k (a₁, c) + FreeAlgebra.ι k (a₂, c))
  | smul_left (r : k) (a : A) (c : C) :
      RelAlg k A C (FreeAlgebra.ι k (r • a, c)) (r • FreeAlgebra.ι k (a, c))
  | add_right (a : A) (c₁ c₂ : C) :
      RelAlg k A C (FreeAlgebra.ι k (a, c₁ + c₂))
        (FreeAlgebra.ι k (a, c₁) + FreeAlgebra.ι k (a, c₂))
  | smul_right (r : k) (a : A) (c : C) :
      RelAlg k A C (FreeAlgebra.ι k (a, r • c)) (r • FreeAlgebra.ι k (a, c))
  | one (c : C) :
      RelAlg k A C (FreeAlgebra.ι k (1, c))
        (Coalgebra.counit (R := k) c • (1 : FreeAlgebra k (A × C)))
  | mul (a₁ a₂ : A) (c : C) (n : ℕ) (x y : Fin n → C)
      (h : Coalgebra.comul (R := k) c = ∑ i, x i ⊗ₜ[k] y i) :
      RelAlg k A C (FreeAlgebra.ι k (a₁ * a₂, c))
        (∑ i, FreeAlgebra.ι k (a₁, x i) * FreeAlgebra.ι k (a₂, y i))

private inductive RelComm (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] :
    FreeAlgebra k (A × C) → FreeAlgebra k (A × C) → Prop
  | base {x y : FreeAlgebra k (A × C)} (h : RelAlg k A C x y) : RelComm k A C x y
  | comm (x y : FreeAlgebra k (A × C)) : RelComm k A C (x * y) (y * x)

private noncomputable def etaAlg (k A C : Type u) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] :
    A →ₐ[k] WithConv (C →ₗ[k] RingQuot (RelAlg k A C)) :=
  let q := RingQuot.mkAlgHom k (RelAlg k A C)
  let mkLin : A → C →ₗ[k] RingQuot (RelAlg k A C) := fun a =>
    { toFun := fun c => q (FreeAlgebra.ι k (a, c))
      map_add' := fun c₁ c₂ => by
        rw [RingQuot.mkAlgHom_rel k (RelAlg.add_right a c₁ c₂), map_add]
      map_smul' := fun r c => by
        rw [RingQuot.mkAlgHom_rel k (RelAlg.smul_right r a c), map_smul, RingHom.id_apply] }
  { toFun := fun a => WithConv.toConv (mkLin a)
    map_one' := by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (1, c)) = _
      rw [RingQuot.mkAlgHom_rel k (RelAlg.one c), map_smul, map_one]
      simp [LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
    map_mul' := fun a₁ a₂ => by
      apply WithConv.ofConv_injective
      ext c
      obtain ⟨n, x, y, h⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) c)
      change q (FreeAlgebra.ι k (a₁ * a₂, c)) =
        LinearMap.mul' k _ (TensorProduct.map (mkLin a₁) (mkLin a₂) (Coalgebra.comul (R := k) c))
      rw [RingQuot.mkAlgHom_rel k (RelAlg.mul a₁ a₂ c n x y h), h]
      simp [map_sum, mkLin, q]
    map_zero' := by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (0, c)) = 0
      have h0 : (0 : A) = (0 : k) • (0 : A) := by simp
      rw [h0, RingQuot.mkAlgHom_rel k (RelAlg.smul_left (0 : k) (0 : A) c)]
      simp
    map_add' := fun a₁ a₂ => by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (a₁ + a₂, c)) =
        q (FreeAlgebra.ι k (a₁, c)) + q (FreeAlgebra.ι k (a₂, c))
      rw [RingQuot.mkAlgHom_rel k (RelAlg.add_left a₁ a₂ c), map_add]
    commutes' := fun r => by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (algebraMap k A r, c)) = _
      rw [Algebra.algebraMap_eq_smul_one, RingQuot.mkAlgHom_rel k (RelAlg.smul_left r (1 : A) c),
        map_smul, RingQuot.mkAlgHom_rel k (RelAlg.one c), map_smul, map_one]
      simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def, smul_smul] }

private lemma representsAlg_ringQuot (k A C : Type u) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] :
    RepresentsAlg (etaAlg k A C) := by
  intro B _ _
  constructor
  · intro Φ₁ Φ₂ h
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext ⟨a, c⟩
    exact congr_arg (fun f : A →ₐ[k] WithConv (C →ₗ[k] B) => (f a).ofConv c) h
  · intro ψ
    let f : FreeAlgebra k (A × C) →ₐ[k] B :=
      FreeAlgebra.lift k (fun p : A × C => (ψ p.1).ofConv p.2)
    have hf : ∀ x y, RelAlg k A C x y → f x = f y := by
      intro x y hrel
      cases hrel with
      | add_left a₁ a₂ c => simp [f, map_add]
      | smul_left r a c => simp [f, map_smul]
      | add_right a c₁ c₂ => simp [f, map_add]
      | smul_right r a c => simp [f, map_smul]
      | one c => simp [f, map_one, LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
      | mul a₁ a₂ c n x y h =>
        simp only [f, FreeAlgebra.lift_ι_apply, map_sum, map_mul]
        change LinearMap.mul' k B (TensorProduct.map (ψ a₁).ofConv (ψ a₂).ofConv
          (Coalgebra.comul (R := k) c)) = _
        rw [h]
        simp [map_sum]
    refine ⟨RingQuot.liftAlgHom k ⟨f, hf⟩, ?_⟩
    ext a c
    change RingQuot.liftAlgHom k ⟨f, hf⟩
      (RingQuot.mkAlgHom k (RelAlg k A C) (FreeAlgebra.ι k (a, c))) = (ψ a).ofConv c
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [f]

private noncomputable instance commRingQuot (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] : CommRing (RingQuot (RelComm k A C)) :=
  { (inferInstance : Ring (RingQuot (RelComm k A C))) with
    mul_comm := fun x y => by
      obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (RelComm k A C) x
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (RelComm k A C) y
      rw [← map_mul, ← map_mul]
      exact RingQuot.mkAlgHom_rel k (RelComm.comm x y) }

private noncomputable def etaComm (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] :
    A →ₐ[k] WithConv (C →ₗ[k] RingQuot (RelComm k A C)) :=
  let q := RingQuot.mkAlgHom k (RelComm k A C)
  let mkLin : A → C →ₗ[k] RingQuot (RelComm k A C) := fun a =>
    { toFun := fun c => q (FreeAlgebra.ι k (a, c))
      map_add' := fun c₁ c₂ => by
        rw [RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.add_right a c₁ c₂)), map_add]
      map_smul' := fun r c => by
        rw [RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.smul_right r a c)), map_smul,
          RingHom.id_apply] }
  { toFun := fun a => WithConv.toConv (mkLin a)
    map_one' := by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (1, c)) = _
      rw [RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.one c)), map_smul, map_one]
      simp [LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
    map_mul' := fun a₁ a₂ => by
      apply WithConv.ofConv_injective
      ext c
      obtain ⟨n, x, y, h⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) c)
      change q (FreeAlgebra.ι k (a₁ * a₂, c)) =
        LinearMap.mul' k _ (TensorProduct.map (mkLin a₁) (mkLin a₂) (Coalgebra.comul (R := k) c))
      rw [RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.mul a₁ a₂ c n x y h)), h]
      simp [map_sum, mkLin, q]
    map_zero' := by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (0, c)) = 0
      have h0 : (0 : A) = (0 : k) • (0 : A) := by simp
      rw [h0, RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.smul_left (0 : k) (0 : A) c))]
      simp
    map_add' := fun a₁ a₂ => by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (a₁ + a₂, c)) =
        q (FreeAlgebra.ι k (a₁, c)) + q (FreeAlgebra.ι k (a₂, c))
      rw [RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.add_left a₁ a₂ c)), map_add]
    commutes' := fun r => by
      apply WithConv.ofConv_injective
      ext c
      change q (FreeAlgebra.ι k (algebraMap k A r, c)) = _
      rw [Algebra.algebraMap_eq_smul_one,
        RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.smul_left r (1 : A) c)),
        map_smul, RingQuot.mkAlgHom_rel k (RelComm.base (RelAlg.one c)), map_smul, map_one]
      simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def, smul_smul] }

private lemma representsComm_ringQuot (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C] :
    @RepresentsComm k _ A C (RingQuot (RelComm k A C)) _ _ _ _ _ _
      (commRingQuot k A C) (inferInstance : Algebra k (RingQuot (RelComm k A C)))
      (etaComm k A C) := by
  intro B _ _
  constructor
  · intro Φ₁ Φ₂ h
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext ⟨a, c⟩
    exact congr_arg (fun f : A →ₐ[k] WithConv (C →ₗ[k] B) => (f a).ofConv c) h
  · intro ψ
    let f : FreeAlgebra k (A × C) →ₐ[k] B :=
      FreeAlgebra.lift k (fun p : A × C => (ψ p.1).ofConv p.2)
    have hf : ∀ x y, RelComm k A C x y → f x = f y := by
      intro x y hrel
      cases hrel with
      | comm u v => simp [map_mul, mul_comm]
      | base hbase =>
        cases hbase with
        | add_left a₁ a₂ c => simp [f, map_add]
        | smul_left r a c => simp [f, map_smul]
        | add_right a c₁ c₂ => simp [f, map_add]
        | smul_right r a c => simp [f, map_smul]
        | one c => simp [f, map_one, LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
        | mul a₁ a₂ c n x y h =>
          simp only [f, FreeAlgebra.lift_ι_apply, map_sum, map_mul]
          change LinearMap.mul' k B (TensorProduct.map (ψ a₁).ofConv (ψ a₂).ofConv
            (Coalgebra.comul (R := k) c)) = _
          rw [h]
          simp [map_sum]
    refine ⟨RingQuot.liftAlgHom k ⟨f, hf⟩, ?_⟩
    ext a c
    change RingQuot.liftAlgHom k ⟨f, hf⟩
      (RingQuot.mkAlgHom k (RelComm k A C) (FreeAlgebra.ι k (a, c))) = (ψ a).ofConv c
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [f]

end Representability

/-! ### Part 2: Smash product associativity and unitality -/

section Smash

variable {k : Type u} [CommRing k]

private lemma smashMul_tmul {H R : Type u} [Ring H] [Bialgebra k H]
    [Ring R] [Algebra k R] (M : LeftModuleAlgebra k H R) (x y : R) (h g : H) :
    smashMul M (x ⊗ₜ[k] h) (y ⊗ₜ[k] g) =
      (TensorProduct.map (LinearMap.mulLeft k x ∘ₗ M.act.flip y) (LinearMap.mulRight k g))
        (Coalgebra.comul (R := k) h) := rfl

private lemma isAssocUnitalSmash_of_leftModuleAlgebra {H R : Type u} [Ring H] [Bialgebra k H]
    [Ring R] [Algebra k R] (M : LeftModuleAlgebra k H R) :
    IsAssocUnitalSmash M := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul x h =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | tmul y g =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | tmul z l =>
          obtain ⟨nh, h₁, h₂, hh⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) h)
          obtain ⟨ng, g₁, g₂, hg⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) g)
          have hlhs : smashMul M (smashMul M (x ⊗ₜ[k] h) (y ⊗ₜ[k] g)) (z ⊗ₜ[k] l) =
              ∑ i : Fin nh, ∑ j : Fin ng,
                (TensorProduct.map
                  (LinearMap.mulLeft k (x * M.act (h₁ i) y) ∘ₗ M.act.flip (M.act (g₁ j) z))
                  (LinearMap.mulRight k (g₂ j * l)))
                  (Coalgebra.comul (R := k) (h₂ i)) := by
            rw [smashMul_tmul, hh, map_sum]
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
              LinearMap.flip_apply, LinearMap.mulRight_apply, map_sum, LinearMap.sum_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smashMul_tmul, Bialgebra.comul_mul, hg]
            obtain ⟨n2, a, b, ha⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) (h₂ i))
            rw [ha, Finset.sum_mul_sum]
            simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
              LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.flip_apply,
              LinearMap.mulRight_apply, M.mul_act, mul_assoc]
            rw [Finset.sum_comm]
          have hrhs : smashMul M (x ⊗ₜ[k] h) (smashMul M (y ⊗ₜ[k] g) (z ⊗ₜ[k] l)) =
              ∑ j : Fin ng,
                (TensorProduct.map
                  (LinearMap.mulLeft k x ∘ₗ M.act.flip (y * M.act (g₁ j) z))
                  (LinearMap.mulRight k (g₂ j * l)))
                  (Coalgebra.comul (R := k) h) := by
            rw [smashMul_tmul, hg, map_sum]
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
              LinearMap.flip_apply, LinearMap.mulRight_apply, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smashMul_tmul]
          rw [hlhs, hrhs, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          let z' : R := M.act (g₁ j) z
          let g' : H := g₂ j * l
          let F3 : H →ₗ[k] H →ₗ[k] H →ₗ[k] R ⊗[k] H :=
            { toFun := fun a =>
                { toFun := fun b =>
                    { toFun := fun c => (x * M.act a y * M.act b z') ⊗ₜ[k] (c * g')
                      map_add' := fun c₁ c₂ => by simp [add_mul, TensorProduct.tmul_add]
                      map_smul' := fun r c => by simp [TensorProduct.tmul_smul] }
                  map_add' := fun b₁ b₂ => by ext c; simp [mul_add, TensorProduct.add_tmul]
                  map_smul' := fun r b => by ext c; simp [TensorProduct.smul_tmul'] }
              map_add' := fun a₁ a₂ => by
                ext b c; simp [mul_add, add_mul, TensorProduct.add_tmul]
              map_smul' := fun r a => by
                ext b c; simp [TensorProduct.smul_tmul'] }
          let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] R ⊗[k] H :=
            TensorProduct.lift (TensorProduct.lift F3)
          have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := H)) h
          simp only [LinearMap.comp_apply] at hco
          have hL := congr_arg (fun t => L ((TensorProduct.assoc k H H H).symm t)) hco
          have hL1 : L ((TensorProduct.assoc k H H H).symm
              ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul (R := k) h))) =
              ∑ i : Fin nh,
                (TensorProduct.map
                  (LinearMap.mulLeft k (x * M.act (h₁ i) y) ∘ₗ M.act.flip z')
                  (LinearMap.mulRight k g'))
                  (Coalgebra.comul (R := k) (h₂ i)) := by
            rw [hh, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            obtain ⟨n2, a, b, ha⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) (h₂ i))
            rw [LinearMap.lTensor_tmul, ha, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [L, F3, mul_assoc]
          have hL2 : L ((TensorProduct.assoc k H H H).symm
              ((TensorProduct.assoc k H H H).toLinearMap
                ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h)))) =
              (TensorProduct.map
                (LinearMap.mulLeft k x ∘ₗ M.act.flip (y * z'))
                (LinearMap.mulRight k g'))
                (Coalgebra.comul (R := k) h) := by
            change L ((TensorProduct.assoc k H H H).symm
              ((TensorProduct.assoc k H H H)
                ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h)))) = _
            rw [LinearEquiv.symm_apply_apply, hh, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            obtain ⟨n1, a, b, ha⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) (h₁ i))
            rw [LinearMap.rTensor_tmul, ha, TensorProduct.sum_tmul, map_sum]
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
              LinearMap.flip_apply, LinearMap.mulRight_apply, M.act_mul, ha, map_sum,
              LinearMap.sum_apply, diagAct_tmul, LinearMap.mul'_apply,
              TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [L, F3, mul_assoc]
          rw [← hL1, ← hL, hL2]
  · intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul y g =>
      rw [smashMul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      simp [M.one_act]
  · intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul x h =>
      rw [smashMul_tmul]
      have hlin : LinearMap.mulLeft k x ∘ₗ M.act.flip 1 =
          LinearMap.toSpanSingleton k R x ∘ₗ Coalgebra.counit (R := k) := by
        ext h'
        simp [M.act_one, Algebra.smul_def, Algebra.commutes]
      have hmr : LinearMap.mulRight k (1 : H) = LinearMap.id := by
        ext h'
        simp
      rw [hlin, hmr]
      have hfac : TensorProduct.map
          (LinearMap.toSpanSingleton k R x ∘ₗ Coalgebra.counit (R := k) (A := H)) LinearMap.id =
          (TensorProduct.map (LinearMap.toSpanSingleton k R x) LinearMap.id) ∘ₗ
            (Coalgebra.counit (R := k) (A := H)).rTensor H := by
        ext h₁ h₂
        simp
      rw [hfac, LinearMap.comp_apply]
      have hco := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) h
      simp only [LinearMap.comp_apply] at hco
      rw [hco]
      simp

end Smash

/-! ### Part 3: Induced `LeftModuleAlgebra` from representability -/

section InducedAction

variable {k : Type u} [CommRing k]

/-- Given a left `H`-module coalgebra `C` and an algebra hom `η : A →ₐ[k] WithConv (C →ₗ[k] R)`,
the curried map `A →ₐ[k] WithConv (C →ₗ[k] WithConv (H →ₗ[k] R))` sending
`a ↦ (c ↦ (h ↦ η(a)(h ▷ c)))`. -/
private noncomputable def curriedActionHom {A C R H : Type u} [Ring A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring R] [Algebra k R] [Ring H] [Bialgebra k H]
    (MC : LeftModuleCoalgebra k H C) (η : A →ₐ[k] WithConv (C →ₗ[k] R)) :
    A →ₐ[k] WithConv (C →ₗ[k] WithConv (H →ₗ[k] R)) where
  toFun a := WithConv.toConv
    { toFun := fun c => WithConv.toConv ((η a).ofConv.comp (MC.act.flip c))
      map_add' := fun c₁ c₂ => by
        apply WithConv.ofConv_injective
        ext h
        simp [map_add]
      map_smul' := fun r c => by
        apply WithConv.ofConv_injective
        ext h
        simp [map_smul] }
  map_one' := by
    apply WithConv.ofConv_injective
    ext c h
    change (η 1).ofConv (MC.act h c) = _
    rw [map_one]
    simp [LinearMap.convOne_def, MC.counit_act, mul_comm, Algebra.algebraMap_eq_smul_one, smul_smul]
  map_mul' a₁ a₂ := by
    apply WithConv.ofConv_injective
    ext c h
    change (η (a₁ * a₂)).ofConv (MC.act h c) = _
    rw [map_mul]
    obtain ⟨nh, h₁, h₂, hh⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) h)
    obtain ⟨nc, c₁, c₂, hc⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) c)
    change LinearMap.mul' k R
      (TensorProduct.map (η a₁).ofConv (η a₂).ofConv (Coalgebra.comul (R := k) (MC.act h c))) = _
    rw [MC.comul_act, hh, hc]
    simp only [map_sum, LinearMap.sum_apply, diagAct_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    change ∑ j, ∑ i, (η a₁).ofConv (MC.act (h₁ i) (c₁ j)) * (η a₂).ofConv (MC.act (h₂ i) (c₂ j)) =
      (LinearMap.mul' k (WithConv (H →ₗ[k] R))
        (TensorProduct.map _ _ (Coalgebra.comul (R := k) c))).ofConv h
    rw [hc, map_sum, map_sum, ofConv_sum, LinearMap.sum_apply]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ i, (η a₁).ofConv (MC.act (h₁ i) (c₁ j)) * (η a₂).ofConv (MC.act (h₂ i) (c₂ j)) =
      LinearMap.mul' k R (TensorProduct.map
        ((η a₁).ofConv.comp (MC.act.flip (c₁ j))) ((η a₂).ofConv.comp (MC.act.flip (c₂ j)))
        (Coalgebra.comul (R := k) h))
    rw [hh]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.mul'_apply]
  map_zero' := by
    apply WithConv.ofConv_injective
    ext c h
    change (η 0).ofConv (MC.act h c) = 0
    simp
  map_add' a₁ a₂ := by
    apply WithConv.ofConv_injective
    ext c h
    change (η (a₁ + a₂)).ofConv (MC.act h c) = _
    simp [map_add]
  commutes' r := by
    apply WithConv.ofConv_injective
    ext c h
    change (η (algebraMap k A r)).ofConv (MC.act h c) = _
    rw [AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def, MC.counit_act, smul_smul]
    ring_nf

/-- Evaluation at `1 : H` is a `k`-algebra homomorphism `WithConv (H →ₗ[k] R) →ₐ[k] R`. -/
private noncomputable def evalOneHom {H R : Type u} [Ring H] [Bialgebra k H] [Ring R] [Algebra k R] :
    WithConv (H →ₗ[k] R) →ₐ[k] R where
  toFun f := f.ofConv 1
  map_one' := by
    change (1 : WithConv (H →ₗ[k] R)).ofConv 1 = 1
    simp [LinearMap.convOne_def, Bialgebra.counit_one]
  map_mul' f g := by
    change LinearMap.mul' k R (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := k) (1 : H))) =
      f.ofConv 1 * g.ofConv 1
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def, Bialgebra.counit_one]

/-- Currying along multiplication in `H`: `f ↦ (h₂ ↦ (h₁ ↦ f (h₁ * h₂)))` is a `k`-algebra
homomorphism `WithConv (H →ₗ[k] R) →ₐ[k] WithConv (H →ₗ[k] WithConv (H →ₗ[k] R))`. -/
private noncomputable def mulCurryHom {H R : Type u} [Ring H] [Bialgebra k H] [Ring R] [Algebra k R] :
    WithConv (H →ₗ[k] R) →ₐ[k] WithConv (H →ₗ[k] WithConv (H →ₗ[k] R)) where
  toFun f := WithConv.toConv
    { toFun := fun h₂ => WithConv.toConv (f.ofConv.comp (LinearMap.mulRight k h₂))
      map_add' := fun x y => by
        apply WithConv.ofConv_injective
        ext h₁
        simp [mul_add, map_add]
      map_smul' := fun r x => by
        apply WithConv.ofConv_injective
        ext h₁
        simp [map_smul] }
  map_one' := by
    apply WithConv.ofConv_injective
    ext h₂ h₁
    change (1 : WithConv (H →ₗ[k] R)).ofConv (h₁ * h₂) = _
    simp [LinearMap.convOne_def, Bialgebra.counit_mul, Algebra.algebraMap_eq_smul_one, smul_smul,
      mul_comm]
  map_mul' f g := by
    apply WithConv.ofConv_injective
    ext h₂ h₁
    change LinearMap.mul' k R
      (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := k) (h₁ * h₂))) = _
    rw [Bialgebra.comul_mul]
    obtain ⟨n₁, a₁, b₁, ha₁⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) h₁)
    obtain ⟨n₂, a₂, b₂, ha₂⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) h₂)
    rw [ha₁, ha₂, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
    change ∑ i, ∑ j, f.ofConv (a₁ i * a₂ j) * g.ofConv (b₁ i * b₂ j) =
      (LinearMap.mul' k (WithConv (H →ₗ[k] R))
        (TensorProduct.map _ _ (Coalgebra.comul (R := k) h₂))).ofConv h₁
    rw [ha₂, map_sum, map_sum, ofConv_sum, LinearMap.sum_apply]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ i, f.ofConv (a₁ i * a₂ j) * g.ofConv (b₁ i * b₂ j) =
      LinearMap.mul' k R (TensorProduct.map
        (f.ofConv.comp (LinearMap.mulRight k (a₂ j)))
        (g.ofConv.comp (LinearMap.mulRight k (b₂ j)))
        (Coalgebra.comul (R := k) h₁))
    rw [ha₁]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mul'_apply]
  map_zero' := by
    apply WithConv.ofConv_injective; ext h₂ h₁; rfl
  map_add' f g := by
    apply WithConv.ofConv_injective; ext h₂ h₁; rfl
  commutes' r := by
    apply WithConv.ofConv_injective
    ext h₂ h₁
    change (algebraMap k (WithConv (H →ₗ[k] R)) r).ofConv (h₁ * h₂) = _
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def, Bialgebra.counit_mul, smul_smul]
    ring_nf

/-- Turning a `LeftModuleAlgebra` into its adjoint algebra hom `R →ₐ[k] WithConv (H →ₗ[k] R)`. -/
private noncomputable def leftModuleAlgebraToHom {H R : Type u} [Ring H] [Bialgebra k H] [Ring R] [Algebra k R]
    (M : LeftModuleAlgebra k H R) : R →ₐ[k] WithConv (H →ₗ[k] R) where
  toFun x := WithConv.toConv (M.act.flip x)
  map_one' := by
    apply WithConv.ofConv_injective
    ext h
    simp [M.act_one, LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
  map_mul' x y := by
    apply WithConv.ofConv_injective
    ext h
    change M.act h (x * y) =
      LinearMap.mul' k R (TensorProduct.map (M.act.flip x) (M.act.flip y) (Coalgebra.comul (R := k) h))
    rw [M.act_mul]
    obtain ⟨n, h₁, h₂, hh⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) h)
    rw [hh]
    simp [map_sum]
  map_zero' := by
    apply WithConv.ofConv_injective; ext h; simp
  map_add' x y := by
    apply WithConv.ofConv_injective; ext h; simp
  commutes' r := by
    apply WithConv.ofConv_injective
    ext h
    change M.act h (algebraMap k R r) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, M.act_one]
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def, smul_smul]

/-- Constructing a `LeftModuleAlgebra` from a compatible adjoint algebra hom `ρ`,
given uniqueness of lifts into `R`, `WithConv (H →ₗ[k] R)`, and
`WithConv (H →ₗ[k] WithConv (H →ₗ[k] R))`. -/
private lemma existsUnique_leftModuleAlgebra_of_lifts {A C R H : Type u}
    [Ring A] [Algebra k A] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring R] [Algebra k R] [Ring H] [Bialgebra k H]
    (η : A →ₐ[k] WithConv (C →ₗ[k] R)) (MC : LeftModuleCoalgebra k H C)
    (hinjR : Function.Injective (fun Φ : R →ₐ[k] R => (convPostComp Φ).comp η))
    (hbij1 : Function.Bijective (fun Φ : R →ₐ[k] WithConv (H →ₗ[k] R) => (convPostComp Φ).comp η))
    (hinj2 : Function.Injective
      (fun Φ : R →ₐ[k] WithConv (H →ₗ[k] WithConv (H →ₗ[k] R)) => (convPostComp Φ).comp η)) :
    ∃! M : LeftModuleAlgebra k H R,
      (∀ h a c, M.act h ((η a).ofConv c) = (η a).ofConv (MC.act h c)) ∧
      IsAssocUnitalSmash M := by
  obtain ⟨ρ, hρ⟩ := hbij1.2 (curriedActionHom MC η)
  have hρ_gen : ∀ h a c, (ρ ((η a).ofConv c)).ofConv h = (η a).ofConv (MC.act h c) := by
    intro h a c
    have h1 := congr_arg (fun f : A →ₐ[k] WithConv (C →ₗ[k] WithConv (H →ₗ[k] R)) =>
      ((f a).ofConv c).ofConv h) hρ
    exact h1
  have hone : evalOneHom.comp ρ = AlgHom.id k R := by
    apply hinjR
    ext a c
    change (ρ ((η a).ofConv c)).ofConv 1 = (η a).ofConv c
    rw [hρ_gen, MC.one_act]
  have hmul : mulCurryHom.comp ρ = (convPostComp ρ).comp ρ := by
    apply hinj2
    ext a c h₂ h₁
    change (ρ ((η a).ofConv c)).ofConv (h₁ * h₂) = (ρ ((ρ ((η a).ofConv c)).ofConv h₂)).ofConv h₁
    rw [hρ_gen, hρ_gen, hρ_gen, MC.mul_act]
  let act : H →ₗ[k] R →ₗ[k] R :=
    { toFun := fun h =>
        { toFun := fun x => (ρ x).ofConv h
          map_add' := fun x y => by simp [map_add]
          map_smul' := fun r x => by simp [map_smul] }
      map_add' := fun h₁ h₂ => by ext x; simp [map_add]
      map_smul' := fun r h => by ext x; simp [map_smul] }
  let M : LeftModuleAlgebra k H R :=
    { act := act
      one_act := fun x => congr_arg (fun f : R →ₐ[k] R => f x) hone
      mul_act := fun h₁ h₂ x =>
        congr_arg (fun f : R →ₐ[k] WithConv (H →ₗ[k] WithConv (H →ₗ[k] R)) =>
          ((f x).ofConv h₂).ofConv h₁) hmul
      act_one := fun h => by
        change (ρ 1).ofConv h = _
        rw [map_one]
        simp [LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
      act_mul := fun h x y => by
        change (ρ (x * y)).ofConv h = _
        rw [map_mul]
        obtain ⟨n, h₁, h₂, hh⟩ := exists_fin_tmul_sum (Coalgebra.comul (R := k) h)
        change LinearMap.mul' k R
          (TensorProduct.map (ρ x).ofConv (ρ y).ofConv (Coalgebra.comul (R := k) h)) = _
        rw [hh]
        simp [map_sum, act] }
  refine ⟨M, ⟨hρ_gen, isAssocUnitalSmash_of_leftModuleAlgebra M⟩, fun M' ⟨hM', _⟩ => ?_⟩
  have hρ' : leftModuleAlgebraToHom M' = ρ := by
    apply hbij1.1
    ext a c h
    change M'.act h ((η a).ofConv c) = (ρ ((η a).ofConv c)).ofConv h
    rw [hM', hρ_gen]
  cases M' with
  | mk act' _ _ _ _ =>
    congr 1
    ext h x
    exact congr_arg (fun f : R →ₐ[k] WithConv (H →ₗ[k] R) => (f x).ofConv h) hρ'

end InducedAction

/-! ### Part 4: Sharpness counterexample for non-cocommutative `H` in the commutative case -/

section Counterexample

variable {k : Type u} [CommRing k]

/-- Dual numbers `k[ε]/(ε²)` as a commutative `k`-algebra. -/
private structure DualNum (k : Type u) where
  re : k
  im : k

omit [CommRing k] in
private lemma DualNum.ext {x y : DualNum k} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : Zero (DualNum k) := ⟨⟨0, 0⟩⟩
private instance : One (DualNum k) := ⟨⟨1, 0⟩⟩
private instance : Add (DualNum k) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg (DualNum k) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Mul (DualNum k) := ⟨fun x y => ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩⟩
private instance : SMul k (DualNum k) := ⟨fun r x => ⟨r * x.re, r * x.im⟩⟩

@[simp] private lemma DualNum.zero_re : (0 : DualNum k).re = 0 := rfl
@[simp] private lemma DualNum.zero_im : (0 : DualNum k).im = 0 := rfl
@[simp] private lemma DualNum.one_re : (1 : DualNum k).re = 1 := rfl
@[simp] private lemma DualNum.one_im : (1 : DualNum k).im = 0 := rfl
@[simp] private lemma DualNum.add_re (x y : DualNum k) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma DualNum.add_im (x y : DualNum k) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma DualNum.neg_re (x : DualNum k) : (-x).re = -x.re := rfl
@[simp] private lemma DualNum.neg_im (x : DualNum k) : (-x).im = -x.im := rfl
@[simp] private lemma DualNum.mul_re (x y : DualNum k) : (x * y).re = x.re * y.re := rfl
@[simp] private lemma DualNum.mul_im (x y : DualNum k) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] private lemma DualNum.smul_re (r : k) (x : DualNum k) : (r • x).re = r * x.re := rfl
@[simp] private lemma DualNum.smul_im (r : k) (x : DualNum k) : (r • x).im = r * x.im := rfl

private instance : CommRing (DualNum k) where
  add_assoc x y z := by apply DualNum.ext <;> simp [add_assoc]
  zero_add x := by apply DualNum.ext <;> simp
  add_zero x := by apply DualNum.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply DualNum.ext <;> simp
  add_comm x y := by apply DualNum.ext <;> simp [add_comm]
  mul_assoc x y z := by apply DualNum.ext <;> simp <;> ring
  one_mul x := by apply DualNum.ext <;> simp
  mul_one x := by apply DualNum.ext <;> simp
  left_distrib x y z := by apply DualNum.ext <;> simp <;> ring
  right_distrib x y z := by apply DualNum.ext <;> simp <;> ring
  zero_mul x := by apply DualNum.ext <;> simp
  mul_zero x := by apply DualNum.ext <;> simp
  mul_comm x y := by apply DualNum.ext <;> simp <;> ring

private instance : Algebra k (DualNum k) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply DualNum.ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply DualNum.ext <;> simp }
  commutes' r x := by apply DualNum.ext <;> simp [mul_comm]
  smul_def' r x := by apply DualNum.ext <;> simp

private def dualEps (k : Type u) [CommRing k] : DualNum k := ⟨0, 1⟩

private def dualLift {B : Type u} [CommRing B] [Algebra k B] (v : B) (hv : v * v = 0) :
    DualNum k →ₐ[k] B where
  toFun x := algebraMap k B x.re + x.im • v
  map_one' := by simp
  map_mul' x y := by
    change algebraMap k B (x.re * y.re) + (x.re * y.im + x.im * y.re) • v =
      (algebraMap k B x.re + x.im • v) * (algebraMap k B y.re + y.im • v)
    simp only [map_add, map_mul, mul_add, add_mul, Algebra.smul_def]
    have h1 : algebraMap k B x.im * v * (algebraMap k B y.im * v) = 0 := by
      calc algebraMap k B x.im * v * (algebraMap k B y.im * v)
          = algebraMap k B x.im * algebraMap k B y.im * (v * v) := by ring
        _ = 0 := by rw [hv, mul_zero]
    rw [h1]
    ring
  map_zero' := by simp
  map_add' x y := by
    change algebraMap k B (x.re + y.re) + (x.im + y.im) • v = _
    simp only [map_add, add_smul]
    ring
  commutes' r := by
    change algebraMap k B r + (0 : k) • v = algebraMap k B r
    simp

/-- The 3-dimensional cocommutative coalgebra `C3 k ≅ k³` with `e0` group-like and
`e1, e2` primitive. -/
private structure C3 (k : Type u) where
  c0 : k
  c1 : k
  c2 : k

omit [CommRing k] in
private lemma C3.ext {u v : C3 k} (h0 : u.c0 = v.c0) (h1 : u.c1 = v.c1) (h2 : u.c2 = v.c2) :
    u = v := by
  cases u; cases v; congr

private instance : Zero (C3 k) := ⟨⟨0, 0, 0⟩⟩
private instance : Add (C3 k) := ⟨fun u v => ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩⟩
private instance : Neg (C3 k) := ⟨fun u => ⟨-u.c0, -u.c1, -u.c2⟩⟩
private instance : SMul k (C3 k) := ⟨fun r u => ⟨r * u.c0, r * u.c1, r * u.c2⟩⟩

@[simp] private lemma C3.zero_c0 : (0 : C3 k).c0 = 0 := rfl
@[simp] private lemma C3.zero_c1 : (0 : C3 k).c1 = 0 := rfl
@[simp] private lemma C3.zero_c2 : (0 : C3 k).c2 = 0 := rfl
@[simp] private lemma C3.add_c0 (u v : C3 k) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] private lemma C3.add_c1 (u v : C3 k) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] private lemma C3.add_c2 (u v : C3 k) : (u + v).c2 = u.c2 + v.c2 := rfl
@[simp] private lemma C3.neg_c0 (u : C3 k) : (-u).c0 = -u.c0 := rfl
@[simp] private lemma C3.neg_c1 (u : C3 k) : (-u).c1 = -u.c1 := rfl
@[simp] private lemma C3.neg_c2 (u : C3 k) : (-u).c2 = -u.c2 := rfl
@[simp] private lemma C3.smul_c0 (r : k) (u : C3 k) : (r • u).c0 = r * u.c0 := rfl
@[simp] private lemma C3.smul_c1 (r : k) (u : C3 k) : (r • u).c1 = r * u.c1 := rfl
@[simp] private lemma C3.smul_c2 (r : k) (u : C3 k) : (r • u).c2 = r * u.c2 := rfl

private instance : AddCommGroup (C3 k) where
  add_assoc u v w := by apply C3.ext <;> simp [add_assoc]
  zero_add u := by apply C3.ext <;> simp
  add_zero u := by apply C3.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by apply C3.ext <;> simp
  add_comm u v := by apply C3.ext <;> simp [add_comm]

private instance : Module k (C3 k) where
  one_smul u := by apply C3.ext <;> simp
  mul_smul r s u := by apply C3.ext <;> simp [mul_assoc]
  smul_zero r := by apply C3.ext <;> simp
  smul_add r u v := by apply C3.ext <;> simp [mul_add]
  add_smul r s u := by apply C3.ext <;> simp [add_mul]
  zero_smul u := by apply C3.ext <;> simp

private def e0 (k : Type u) [CommRing k] : C3 k := ⟨1, 0, 0⟩
private def e1 (k : Type u) [CommRing k] : C3 k := ⟨0, 1, 0⟩
private def e2 (k : Type u) [CommRing k] : C3 k := ⟨0, 0, 1⟩

private noncomputable instance coalgebraC3 : Coalgebra k (C3 k) where
  comul :=
    { toFun := fun v =>
        v.c0 • (e0 k ⊗ₜ[k] e0 k) +
        v.c1 • (e0 k ⊗ₜ[k] e1 k + e1 k ⊗ₜ[k] e0 k) +
        v.c2 • (e0 k ⊗ₜ[k] e2 k + e2 k ⊗ₜ[k] e0 k)
      map_add' := fun u v => by
        simp only [C3.add_c0, C3.add_c1, C3.add_c2, add_smul]
        abel
      map_smul' := fun r v => by
        simp only [C3.smul_c0, C3.smul_c1, C3.smul_c2, RingHom.id_apply, smul_add, smul_smul] }
  counit :=
    { toFun := fun v => v.c0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  coassoc := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, e0, e1, e2, zero_smul, one_smul,
      zero_add, add_zero, TensorProduct.tmul_add, TensorProduct.add_tmul, smul_add,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    abel
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro v
    have hv : v = v.c0 • e0 k + v.c1 • e1 k + v.c2 • e2 k := by
      apply C3.ext <;> simp [e0, e1, e2]
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.rTensor_tmul, TensorProduct.mk_apply, e0, e1, e2, TensorProduct.zero_tmul,
      add_zero]
    conv_rhs => rw [hv]
    simp [e0, e1, e2, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro v
    have hv : v = v.c0 • e0 k + v.c1 • e1 k + v.c2 • e2 k := by
      apply C3.ext <;> simp [e0, e1, e2]
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, e0, e1, e2,
      TensorProduct.tmul_zero, zero_add]
    conv_rhs => rw [hv]
    simp [e0, e1, e2, TensorProduct.add_tmul, TensorProduct.smul_tmul']

private instance isCocommC3 : Coalgebra.IsCocomm k (C3 k) where
  comm_comp_comul := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, Coalgebra.comul, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, smul_add]
    abel

/-- Concrete 6-element non-abelian group `D3 ≅ S3` realized as `Fin 3 × Fin 2`
with semidirect product multiplication. -/
private structure D3 where
  rot : Fin 3
  flip : Fin 2
  deriving DecidableEq

private instance : Fintype D3 :=
  Fintype.ofEquiv (Fin 3 × Fin 2)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.rot, g.flip)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private instance : One D3 := ⟨⟨0, 0⟩⟩
private instance : Mul D3 :=
  ⟨fun x y => ⟨if x.flip = 0 then x.rot + y.rot else x.rot - y.rot, x.flip + y.flip⟩⟩
private instance : Inv D3 :=
  ⟨fun x => ⟨if x.flip = 0 then -x.rot else x.rot, x.flip⟩⟩

private lemma D3.one_def : (1 : D3) = ⟨0, 0⟩ := rfl
private lemma D3.mul_def (x y : D3) :
    x * y = ⟨if x.flip = 0 then x.rot + y.rot else x.rot - y.rot, x.flip + y.flip⟩ := rfl
private lemma D3.inv_def (x : D3) :
    x⁻¹ = ⟨if x.flip = 0 then -x.rot else x.rot, x.flip⟩ := rfl

private instance : Group D3 where
  mul_assoc x y z := by
    cases x with | mk a₁ b₁ =>
    cases y with | mk a₂ b₂ =>
    cases z with | mk a₃ b₃ =>
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;>
      simp [D3.mul_def] <;> abel
  one_mul x := by
    cases x with | mk a b =>
    simp [D3.one_def, D3.mul_def]
  mul_one x := by
    cases x with | mk a b =>
    fin_cases b <;> simp [D3.one_def, D3.mul_def]
  inv_mul_cancel x := by
    cases x with | mk a b =>
    fin_cases b <;> simp [D3.one_def, D3.mul_def, D3.inv_def]

/-- The dual group bialgebra `DualGroup k G` of `k`-valued functions on a finite group `G`,
wrapped as a structure to avoid clashing with `Pi.instCoalgebraStruct`. -/
private structure DualGroup (k : Type u) (G : Type) where
  val : G → k

omit [CommRing k] in
private lemma DualGroup.ext {G : Type} {f g : DualGroup k G}
    (h : ∀ x : G, f.val x = g.val x) : f = g := by
  cases f; cases g; congr; exact funext h

private instance (G : Type) : Zero (DualGroup k G) := ⟨⟨fun _ => 0⟩⟩
private instance (G : Type) : One (DualGroup k G) := ⟨⟨fun _ => 1⟩⟩
private instance (G : Type) : Add (DualGroup k G) := ⟨fun f g => ⟨fun x => f.val x + g.val x⟩⟩
private instance (G : Type) : Neg (DualGroup k G) := ⟨fun f => ⟨fun x => -f.val x⟩⟩
private instance (G : Type) : Mul (DualGroup k G) := ⟨fun f g => ⟨fun x => f.val x * g.val x⟩⟩
private instance (G : Type) : SMul k (DualGroup k G) := ⟨fun r f => ⟨fun x => r * f.val x⟩⟩

@[simp] private lemma DualGroup.zero_val {G : Type} (x : G) : (0 : DualGroup k G).val x = 0 := rfl
@[simp] private lemma DualGroup.one_val {G : Type} (x : G) : (1 : DualGroup k G).val x = 1 := rfl
@[simp] private lemma DualGroup.add_val {G : Type} (f g : DualGroup k G) (x : G) :
    (f + g).val x = f.val x + g.val x := rfl
@[simp] private lemma DualGroup.neg_val {G : Type} (f : DualGroup k G) (x : G) :
    (-f).val x = -f.val x := rfl
@[simp] private lemma DualGroup.mul_val {G : Type} (f g : DualGroup k G) (x : G) :
    (f * g).val x = f.val x * g.val x := rfl
@[simp] private lemma DualGroup.smul_val {G : Type} (r : k) (f : DualGroup k G) (x : G) :
    (r • f).val x = r * f.val x := rfl

private instance (G : Type) : Ring (DualGroup k G) where
  add_assoc f g h := by apply DualGroup.ext; intro x; simp [add_assoc]
  zero_add f := by apply DualGroup.ext; intro x; simp
  add_zero f := by apply DualGroup.ext; intro x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by apply DualGroup.ext; intro x; simp
  add_comm f g := by apply DualGroup.ext; intro x; simp [add_comm]
  mul_assoc f g h := by apply DualGroup.ext; intro x; simp [mul_assoc]
  one_mul f := by apply DualGroup.ext; intro x; simp
  mul_one f := by apply DualGroup.ext; intro x; simp
  left_distrib f g h := by apply DualGroup.ext; intro x; simp [mul_add]
  right_distrib f g h := by apply DualGroup.ext; intro x; simp [add_mul]
  zero_mul f := by apply DualGroup.ext; intro x; simp
  mul_zero f := by apply DualGroup.ext; intro x; simp

private instance (G : Type) : Algebra k (DualGroup k G) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r => ⟨fun _ => r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' r f := by apply DualGroup.ext; intro x; exact mul_comm r (f.val x)
  smul_def' r f := rfl

private lemma DualGroup.sum_val {ι G : Type} (s : Finset ι) (F : ι → DualGroup k G) (x : G) :
    (∑ i ∈ s, F i).val x = ∑ i ∈ s, (F i).val x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def δG (k : Type u) {G : Type} [CommRing k] [DecidableEq G] (g : G) : DualGroup k G :=
  ⟨Pi.single g 1⟩

@[simp]
private lemma δG_val (k : Type u) {G : Type} [CommRing k] [DecidableEq G] (g x : G) :
    (δG k g).val x = if x = g then 1 else 0 := by
  simp [δG, Pi.single_apply]

private lemma sum_δG (k : Type u) (G : Type) [CommRing k] [Fintype G] [DecidableEq G] :
    ∑ g : G, δG k g = (1 : DualGroup k G) := by
  apply DualGroup.ext
  intro x
  rw [DualGroup.sum_val]
  simp

private lemma δG_mul_δG (k : Type u) {G : Type} [CommRing k] [DecidableEq G] (g₁ g₂ : G) :
    δG k g₁ * δG k g₂ = if g₁ = g₂ then δG k g₁ else 0 := by
  apply DualGroup.ext
  intro x
  by_cases h : g₁ = g₂
  · subst h
    by_cases hx : x = g₁ <;> simp [hx]
  · simp only [h, ↓reduceIte, DualGroup.mul_val, DualGroup.zero_val, δG_val]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

private noncomputable instance dualGroupBialgebra (k : Type u) (G : Type)
    [CommRing k] [Group G] [Fintype G] [DecidableEq G] : Bialgebra k (DualGroup k G) :=
  { (inferInstance : Algebra k (DualGroup k G)) with
    comul :=
      { toFun := fun f =>
          ∑ u : G, ∑ v : G, f.val (u * v) • (δG k u ⊗ₜ[k] δG k v)
        map_add' := fun f₁ f₂ => by
          simp only [DualGroup.add_val, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          simp only [DualGroup.smul_val, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    counit :=
      { toFun := fun f => f.val 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    coassoc := by
      apply LinearMap.ext
      intro f
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul, δG_val]
      have hL : ∀ (u : G),
          ∑ v : G, ∑ w₁ : G, ∑ w₂ : G,
            (f.val (u * v) * if w₁ * w₂ = v then 1 else 0) •
              (δG k u ⊗ₜ[k] (δG k w₁ ⊗ₜ[k] δG k w₂)) =
          ∑ w₁ : G, ∑ w₂ : G,
            f.val (u * (w₁ * w₂)) • (δG k u ⊗ₜ[k] (δG k w₁ ⊗ₜ[k] δG k w₂)) := by
        intro u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hR : ∀ (w₂ : G),
          ∑ u : G, ∑ w₁ : G, ∑ v : G,
            (f.val (u * w₂) * if w₁ * v = u then 1 else 0) •
              (δG k w₁ ⊗ₜ[k] (δG k v ⊗ₜ[k] δG k w₂)) =
          ∑ w₁ : G, ∑ v : G,
            f.val ((w₁ * v) * w₂) • (δG k w₁ ⊗ₜ[k] (δG k v ⊗ₜ[k] δG k w₂)) := by
        intro w₂
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hL]
      rw [Finset.sum_comm]
      have hR2 : ∑ v : G, ∑ u : G, ∑ w₁ : G, ∑ w₂ : G,
              (f.val (u * v) * if w₁ * w₂ = u then 1 else 0) •
                (δG k w₁ ⊗ₜ[k] (δG k w₂ ⊗ₜ[k] δG k v)) =
          ∑ v : G, ∑ w₁ : G, ∑ w₂ : G,
            f.val ((w₁ * w₂) * v) • (δG k w₁ ⊗ₜ[k] (δG k w₂ ⊗ₜ[k] δG k v)) :=
        Finset.sum_congr rfl fun v _ => hR v
      rw [hR2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_assoc]
    rTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro f
      have hf : f = ∑ v : G, f.val v • δG k v := by
        apply DualGroup.ext; intro x; rw [DualGroup.sum_val]; simp
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        LinearMap.rTensor_tmul, TensorProduct.mk_apply, δG_val, ite_tmul, smul_ite, smul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
      conv_rhs => rw [hf]
      simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    lTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro f
      have hf : f = ∑ u : G, f.val u • δG k u := by
        apply DualGroup.ext; intro x; rw [DualGroup.sum_val]; simp
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, δG_val, tmul_ite,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
      conv_rhs => rw [hf]
      simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    counit_one := rfl
    mul_compr₂_counit := by
      apply LinearMap.ext₂
      intro f g
      rfl
    comul_one := by
      change ∑ u : G, ∑ v : G, (1 : k) • (δG k u ⊗ₜ[k] δG k v) = 1 ⊗ₜ[k] 1
      simp only [one_smul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_δG]
    mul_compr₂_comul := by
      apply LinearMap.ext₂
      intro f g
      change ∑ u : G, ∑ v : G, (f.val (u * v) * g.val (u * v)) • (δG k u ⊗ₜ[k] δG k v) =
        (∑ u₁ : G, ∑ v₁ : G, f.val (u₁ * v₁) • (δG k u₁ ⊗ₜ[k] δG k v₁)) *
          (∑ u₂ : G, ∑ v₂ : G, g.val (u₂ * v₂) • (δG k u₂ ⊗ₜ[k] δG k v₂))
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul, δG_mul_δG, ite_tmul, tmul_ite, smul_ite, smul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul, mul_comm] }

private lemma comul_dualGroup {k : Type u} {G : Type}
    [CommRing k] [Group G] [Fintype G] [DecidableEq G] (f : DualGroup k G) :
    Coalgebra.comul (R := k) f = ∑ u : G, ∑ w : G, f.val (u * w) • (δG k u ⊗ₜ[k] δG k w) := rfl

private abbrev HS3 (k : Type u) := DualGroup k D3

private def permA : D3 := ⟨1, 0⟩
private def permB : D3 := ⟨0, 1⟩

private lemma permA_mul_permB_ne : permA * permB ≠ permB * permA := by decide

private def mcAct (k : Type u) [CommRing k] : HS3 k →ₗ[k] C3 k →ₗ[k] C3 k where
  toFun f :=
    { toFun := fun v => ⟨f.val 1 * v.c0, f.val permA * v.c1, f.val permB * v.c2⟩
      map_add' := fun u v => by apply C3.ext <;> simp [mul_add]
      map_smul' := fun r v => by apply C3.ext <;> simp [mul_left_comm] }
  map_add' f g := by
    apply LinearMap.ext; intro v; apply C3.ext <;> simp [add_mul]
  map_smul' r f := by
    apply LinearMap.ext; intro v; apply C3.ext <;> simp [mul_assoc]

private lemma mcAct_e0 (k : Type u) [CommRing k] (u : D3) :
    mcAct k (δG k u) (e0 k) = if u = 1 then e0 k else 0 := by
  by_cases hu : u = 1 <;> (apply C3.ext <;> simp [mcAct, e0, hu, eq_comm])

private lemma mcAct_e1 (k : Type u) [CommRing k] (u : D3) :
    mcAct k (δG k u) (e1 k) = if u = permA then e1 k else 0 := by
  by_cases hu : u = permA <;> (apply C3.ext <;> simp [mcAct, e1, hu, eq_comm])

private lemma mcAct_e2 (k : Type u) [CommRing k] (u : D3) :
    mcAct k (δG k u) (e2 k) = if u = permB then e2 k else 0 := by
  by_cases hu : u = permB <;> (apply C3.ext <;> simp [mcAct, e2, hu, eq_comm])

private lemma diagAct_mcAct_tmul (k : Type u) [CommRing k] (f : HS3 k)
    (g₁ g₂ : D3) (c₁ c₂ : C3 k)
    (hc₁ : ∀ u : D3, mcAct k (δG k u) c₁ = if u = g₁ then c₁ else 0)
    (hc₂ : ∀ w : D3, mcAct k (δG k w) c₂ = if w = g₂ then c₂ else 0) :
    diagAct (mcAct k) (Coalgebra.comul (R := k) f) (c₁ ⊗ₜ[k] c₂) =
      f.val (g₁ * g₂) • (c₁ ⊗ₜ[k] c₂) := by
  rw [comul_dualGroup]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, diagAct_tmul,
    hc₁, hc₂, ite_tmul, tmul_ite, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private noncomputable def mcCounterexample (k : Type u) [CommRing k] :
    LeftModuleCoalgebra k (HS3 k) (C3 k) where
  act := mcAct k
  one_act v := by apply C3.ext <;> simp [mcAct]
  mul_act f g v := by apply C3.ext <;> simp [mcAct, mul_assoc]
  counit_act f v := rfl
  comul_act f v := by
    change (f.val 1 * v.c0) • (e0 k ⊗ₜ[k] e0 k) +
        (f.val permA * v.c1) • (e0 k ⊗ₜ[k] e1 k + e1 k ⊗ₜ[k] e0 k) +
        (f.val permB * v.c2) • (e0 k ⊗ₜ[k] e2 k + e2 k ⊗ₜ[k] e0 k) =
      diagAct (mcAct k) (Coalgebra.comul (R := k) f)
        (v.c0 • (e0 k ⊗ₜ[k] e0 k) +
         v.c1 • (e0 k ⊗ₜ[k] e1 k + e1 k ⊗ₜ[k] e0 k) +
         v.c2 • (e0 k ⊗ₜ[k] e2 k + e2 k ⊗ₜ[k] e0 k))
    simp only [map_add, map_smul,
      diagAct_mcAct_tmul k f 1 1 _ _ (mcAct_e0 k) (mcAct_e0 k),
      diagAct_mcAct_tmul k f 1 permA _ _ (mcAct_e0 k) (mcAct_e1 k),
      diagAct_mcAct_tmul k f permA 1 _ _ (mcAct_e1 k) (mcAct_e0 k),
      diagAct_mcAct_tmul k f 1 permB _ _ (mcAct_e0 k) (mcAct_e2 k),
      diagAct_mcAct_tmul k f permB 1 _ _ (mcAct_e2 k) (mcAct_e0 k),
      one_mul, mul_one, smul_add, smul_smul, mul_comm]

private lemma counterexample_noncocomm (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (H C A : Type u) (_ : Ring H) (_ : Bialgebra k H)
      (_ : AddCommGroup C) (_ : Module k C) (_ : Coalgebra k C) (_ : Coalgebra.IsCocomm k C)
      (MC : LeftModuleCoalgebra k H C)
      (_ : CommRing A) (_ : Algebra k A),
      ∀ (R : Type u) [CommRing R] [Algebra k R] (η : A →ₐ[k] WithConv (C →ₗ[k] R)),
        RepresentsComm η →
        ¬ ∃ M : LeftModuleAlgebra k H R,
            ∀ h a c, M.act h ((η a).ofConv c) = (η a).ofConv (MC.act h c) := by
  refine ⟨HS3 k, C3 k, DualNum k, inferInstance, inferInstance,
    inferInstance, inferInstance, coalgebraC3, isCocommC3, mcCounterexample k,
    inferInstance, inferInstance, ?_⟩
  intro R _ _ η hrep ⟨M, hM⟩
  let xR : R := (η (dualEps k)).ofConv (e1 k)
  let yR : R := (η (dualEps k)).ofConv (e2 k)
  -- Step 1: Prove `xR * yR ≠ 0` by evaluating at `B = k`
  have hxy_ne : xR * yR ≠ 0 := by
    let v : WithConv (C3 k →ₗ[k] k) := WithConv.toConv
      { toFun := fun w => w.c1 + w.c2
        map_add' := fun u w => by simp; ring
        map_smul' := fun r w => by simp; ring }
    obtain ⟨Φ, hΦ⟩ := (hrep k).2 (dualLift v (by
      apply WithConv.ofConv_injective
      apply LinearMap.ext
      intro w
      change LinearMap.mul' k k (TensorProduct.map v.ofConv v.ofConv
        (Coalgebra.comul (R := k) w)) = 0
      simp [Coalgebra.comul, v, e0, e1, e2]))
    intro h0
    have h1 : Φ (xR * yR) = 0 := by rw [h0, map_zero]
    have hx : Φ xR = 1 := by
      have := congr_arg (fun f : DualNum k →ₐ[k] WithConv (C3 k →ₗ[k] k) =>
        (f (dualEps k)).ofConv (e1 k)) hΦ
      simpa [xR, dualLift, dualEps, v, e1] using this
    have hy : Φ yR = 1 := by
      have := congr_arg (fun f : DualNum k →ₐ[k] WithConv (C3 k →ₗ[k] k) =>
        (f (dualEps k)).ofConv (e2 k)) hΦ
      simpa [yR, dualLift, dualEps, v, e2] using this
    rw [map_mul, hx, hy, mul_one] at h1
    exact one_ne_zero h1
  -- Step 2: Compute `M.act (δ (a * b)) (xR * yR)` vs `M.act (δ (a * b)) (yR * xR)`
  have hact_x : ∀ u : D3, M.act (δG k u) xR = if u = permA then xR else 0 := by
    intro u
    rw [hM]
    change (η (dualEps k)).ofConv (mcAct k (δG k u) (e1 k)) = _
    rw [mcAct_e1]
    split_ifs <;> simp [xR]
  have hact_y : ∀ u : D3, M.act (δG k u) yR = if u = permB then yR else 0 := by
    intro u
    rw [hM]
    change (η (dualEps k)).ofConv (mcAct k (δG k u) (e2 k)) = _
    rw [mcAct_e2]
    split_ifs <;> simp [yR]
  have hL : M.act (δG k (permA * permB)) (xR * yR) = xR * yR := by
    rw [M.act_mul, comul_dualGroup]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, diagAct_tmul,
      LinearMap.mul'_apply, hact_x, hact_y, mul_ite, ite_mul, zero_mul, mul_zero, smul_ite,
      smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, δG_val, one_smul]
  have hR : M.act (δG k (permA * permB)) (yR * xR) = 0 := by
    rw [M.act_mul, comul_dualGroup]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, diagAct_tmul,
      LinearMap.mul'_apply, hact_x, hact_y, mul_ite, ite_mul, zero_mul, mul_zero, smul_ite,
      smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, δG_val]
    rw [if_neg permA_mul_permB_ne.symm, zero_smul]
  rw [mul_comm yR xR] at hR
  exact hxy_ne (hL.symm.trans hR)

end Counterexample

/-! ### Main theorem assembly -/

private lemma main_proof :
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A C _ _ _ _ _ _ _
    exact ⟨RingQuot (RelComm k A C), commRingQuot k A C, inferInstance, etaComm k A C,
      representsComm_ringQuot k A C⟩
  · intro k A C R H _ _ _ _ _ _ _ _ _ η hrep _ _ _ MC
    exact existsUnique_leftModuleAlgebra_of_lifts η MC
      (hrep R).1 (hrep (WithConv (H →ₗ[k] R))) (hrep (WithConv (H →ₗ[k] WithConv (H →ₗ[k] R)))).1
  · intro k _ _
    exact counterexample_noncocomm k
  · intro k A C _ _ _ _ _ _
    refine ⟨⟨RingQuot (RelAlg k A C), inferInstance, inferInstance, etaAlg k A C,
      representsAlg_ringQuot k A C⟩, ?_⟩
    intro R H _ _ η hrep _ _ MC
    exact existsUnique_leftModuleAlgebra_of_lifts η MC
      (hrep R).1 (hrep (WithConv (H →ₗ[k] R))) (hrep (WithConv (H →ₗ[k] WithConv (H →ₗ[k] R)))).1

end Mo460340Proof

theorem OMA.solution : type_of% @OMA.S_mo_460340.main :=
  Mo460340Proof.main_proof
