import OMAStatements.S_mo_158395
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Coalgebra.CoassocSimps

namespace OMA.P_mo_158395

open scoped TensorProduct Coalgebra
open OMA.S_mo_158395

section Helpers

variable {R C D H : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]
  [Ring H] [HopfAlgebra R H]

/-- Left counitality as a linear map composition. -/
private lemma lid_counit_comul (A : Type*) [AddCommGroup A] [Module R A] [Coalgebra R A] :
    (TensorProduct.lid R A).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ
      Coalgebra.comul (R := R) = LinearMap.id := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.rTensor_def,
    Coalgebra.rTensor_counit_comul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]

/-- Right counitality as a linear map composition. -/
private lemma rid_counit_comul (A : Type*) [AddCommGroup A] [Module R A] [Coalgebra R A] :
    (TensorProduct.rid R A).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
      Coalgebra.comul (R := R) = LinearMap.id := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.lTensor_def,
    Coalgebra.lTensor_counit_comul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul]

/-- Left counitality on `Repr`: `∑ ε(a₍₁₎) • a₍₂₎ = a`. -/
private lemma repr_sum_left_counit {A : Type*} [AddCommGroup A] [Module R A] [Coalgebra R A]
    (a : A) :
    ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).left i) • (ℛ R a).right i = a := by
  have hl := congrArg (TensorProduct.lid R A) (Coalgebra.sum_counit_tmul_eq (ℛ R a))
  simp only [map_sum, TensorProduct.lid_tmul, one_smul] at hl
  exact hl

/-- Right counitality on `Repr`: `∑ ε(a₍₂₎) • a₍₁₎ = a`. -/
private lemma repr_sum_right_counit {A : Type*} [AddCommGroup A] [Module R A] [Coalgebra R A]
    (a : A) :
    ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).right i) • (ℛ R a).left i = a := by
  have hr := congrArg (TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq (ℛ R a))
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at hr
  exact hr

/-- Counit of antipode equals counit: `ε(S(h)) = ε(h)`. -/
private lemma counit_antipode (h : H) :
    Coalgebra.counit (R := R) (HopfAlgebra.antipode R h) = Coalgebra.counit (R := R) h := by
  have h1 := congrArg (Coalgebra.counit (R := R))
    (HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R h))
  rw [map_sum, Bialgebra.counit_algebraMap] at h1
  have hsum := repr_sum_right_counit (R := R) h
  have h2 : ∑ i ∈ (ℛ R h).index,
      Coalgebra.counit (R := R) (HopfAlgebra.antipode R ((ℛ R h).left i) * (ℛ R h).right i) =
      Coalgebra.counit (R := R) (HopfAlgebra.antipode R h) := by
    calc
      ∑ i ∈ (ℛ R h).index,
          Coalgebra.counit (R := R) (HopfAlgebra.antipode R ((ℛ R h).left i) * (ℛ R h).right i)
        = ∑ i ∈ (ℛ R h).index,
            Coalgebra.counit (R := R) ((ℛ R h).right i) *
              Coalgebra.counit (R := R) (HopfAlgebra.antipode R ((ℛ R h).left i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Bialgebra.counit_mul, mul_comm]
      _ = Coalgebra.counit (R := R) (HopfAlgebra.antipode R
            (∑ i ∈ (ℛ R h).index, Coalgebra.counit (R := R) ((ℛ R h).right i) • (ℛ R h).left i)) := by
            simp only [map_sum, map_smul, smul_eq_mul]
      _ = Coalgebra.counit (R := R) (HopfAlgebra.antipode R h) := by rw [hsum]
  rw [h2] at h1
  exact h1

/-- Antipode is a coalgebra antihomomorphism: `Δ(S(h)) = ∑ S(h₍₂₎) ⊗ S(h₍₁₎)`. -/
private lemma comul_antipode :
    Coalgebra.comul (R := R) ∘ₗ HopfAlgebra.antipode R (A := H) =
      TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) ∘ₗ
        (TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul (R := R) := by
  let δ : H →ₗ[R] H ⊗[R] H := Coalgebra.comul (R := R)
  let S : H →ₗ[R] H := HopfAlgebra.antipode R (A := H)
  let F : H →ₗ[R] H ⊗[R] H := δ ∘ₗ S
  let G : H →ₗ[R] H ⊗[R] H :=
    TensorProduct.map S S ∘ₗ (TensorProduct.comm R H H).toLinearMap ∘ₗ δ
  have hright : WithConv.toConv δ * WithConv.toConv F = 1 := LinearMap.comul_right_inv
  have hleft : WithConv.toConv G * WithConv.toConv δ = 1 := by
    apply WithConv.ext
    simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv]
    have hmul :
        LinearMap.mul' R (H ⊗[R] H) ∘ₗ TensorProduct.map G δ =
          (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H) ∘ₗ
            (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map S S ∘ₗ (TensorProduct.comm R H H).toLinearMap)
              LinearMap.id) ∘ₗ
            TensorProduct.map δ δ := by
      apply TensorProduct.ext'
      intro a b
      have ha := (ℛ R a).eq
      have hb := (ℛ R b).eq
      change (TensorProduct.map S S (TensorProduct.comm R H H (δ a))) * (δ b) =
        (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H))
          ((TensorProduct.tensorTensorTensorComm R H H H H)
            ((TensorProduct.map S S (TensorProduct.comm R H H (δ a))) ⊗ₜ[R] δ b))
      rw [← ha, ← hb]
      simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul, Finset.sum_mul,
        Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply]
    rw [← LinearMap.comp_assoc, hmul, LinearMap.comp_assoc]
    have hco :
        TensorProduct.map δ δ ∘ₗ δ =
          (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.map δ LinearMap.id) ∘ₗ
            (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
            TensorProduct.map δ LinearMap.id ∘ₗ δ := by
      dsimp only [δ]; simp only [coassoc_simps]
    rw [hco]
    have hmid :
        (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map S S ∘ₗ (TensorProduct.comm R H H).toLinearMap)
            LinearMap.id) ∘ₗ
          (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.map δ LinearMap.id) =
        TensorProduct.map (Algebra.linearMap R H)
            (LinearMap.mul' R H ∘ₗ TensorProduct.map S LinearMap.id) ∘ₗ
          (TensorProduct.comm R (H ⊗[R] H) R).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
          (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap := by
      apply TensorProduct.ext'
      intro a bd
      refine TensorProduct.induction_on bd (by simp) (fun b d => ?_) (fun x y hx hy => by
        simp only [TensorProduct.tmul_add, map_add, hx, hy])
      have hb := (ℛ R b).eq
      have hs := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R b)
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
        LinearMap.mul'_apply]
      change (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H))
        ((TensorProduct.tensorTensorTensorComm R H H H H)
          ((TensorProduct.map (TensorProduct.map S S ∘ₗ (TensorProduct.comm R H H).toLinearMap)
            LinearMap.id) ((TensorProduct.assoc R H H (H ⊗[R] H)).symm
              (a ⊗ₜ[R] (TensorProduct.assoc R H H H) (δ b ⊗ₜ[R] d))))) = _
      dsimp only [δ, S]
      rw [← hb, TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum, map_sum,
        map_sum, map_sum]
      simp only [TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
      rw [← TensorProduct.sum_tmul, hs]; rfl
    have hmid_step :
        (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map S S ∘ₗ (TensorProduct.comm R H H).toLinearMap)
            LinearMap.id) ∘ₗ
          (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.map δ LinearMap.id) ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          TensorProduct.map δ LinearMap.id ∘ₗ δ =
        TensorProduct.map (Algebra.linearMap R H)
            (LinearMap.mul' R H ∘ₗ TensorProduct.map S LinearMap.id) ∘ₗ
          (TensorProduct.comm R (H ⊗[R] H) R).toLinearMap ∘ₗ
          (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
            (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap) ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          TensorProduct.map δ LinearMap.id ∘ₗ δ := by
      have h1 := congrArg (fun f => f ∘ₗ ((TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        TensorProduct.map δ LinearMap.id ∘ₗ δ)) hmid
      simpa only [LinearMap.comp_assoc] using h1
    rw [hmid_step]
    have hkill :
        (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
          (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap) ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          TensorProduct.map δ LinearMap.id ∘ₗ δ =
        (TensorProduct.rid R (H ⊗[R] H)).symm.toLinearMap ∘ₗ δ := by
      calc
        (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
          (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap) ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          TensorProduct.map δ LinearMap.id ∘ₗ δ
          = (TensorProduct.rid R (H ⊗[R] H)).symm.toLinearMap ∘ₗ
              TensorProduct.map ((TensorProduct.rid R H).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ δ)
                LinearMap.id ∘ₗ δ := by
            have hpt :
                (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
                  (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
                  TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap) ∘ₗ
                  (TensorProduct.assoc R H H H).toLinearMap =
                (TensorProduct.rid R (H ⊗[R] H)).symm.toLinearMap ∘ₗ
                  TensorProduct.map ((TensorProduct.rid R H).toLinearMap ∘ₗ
                    TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))) LinearMap.id := by
              apply TensorProduct.ext'
              intro ab c
              refine TensorProduct.induction_on ab (by simp) (fun a b => ?_) (fun x y hx hy => by
                simp only [TensorProduct.add_tmul, map_add, hx, hy])
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
                TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.comm_tmul,
                TensorProduct.assoc_symm_tmul, TensorProduct.rid_tmul, TensorProduct.rid_symm_apply,
                TensorProduct.smul_tmul, TensorProduct.tmul_smul]
              rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
            have hcomp := congrArg (fun f => f ∘ₗ TensorProduct.map δ LinearMap.id ∘ₗ δ) hpt
            simpa only [coassoc_simps] using hcomp
        _ = (TensorProduct.rid R (H ⊗[R] H)).symm.toLinearMap ∘ₗ δ := by
            rw [rid_counit_comul, TensorProduct.map_id, LinearMap.id_comp]
    rw [hkill]
    ext h
    have hh := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R h)
    have hrepr := (ℛ R h).eq
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.comm_tmul, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one]
    dsimp only [δ, S]
    rw [← hrepr]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, hh,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
    rfl
  have heq : WithConv.toConv F = WithConv.toConv G :=
    (left_inv_eq_right_inv hleft hright).symm
  exact congrArg WithConv.ofConv heq

/-- `π` kills the right `H`-action up to counit: `π(d · h) = ε(h) • π(d)`. -/
private lemma pi_act {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hπ : IsQuotientCoalg act π) (d : D) (h : H) :
    π (act (d ⊗ₜ[R] h)) = Coalgebra.counit (R := R) h • π d := by
  have hmem : act (d ⊗ₜ[R] h) - Coalgebra.counit (R := R) h • d ∈ dHPlus act :=
    Submodule.subset_span ⟨d, h, rfl⟩
  rw [← hπ.2] at hmem
  have hz : π.toLinearMap (act (d ⊗ₜ[R] h) - Coalgebra.counit (R := R) h • d) = 0 := hmem
  rw [map_sub, map_smul, sub_eq_zero] at hz
  exact hz

/-- Universal property of `π : D → C`: any linear map `f : D → M` with
`f(d · h) = ε(h) • f(d)` factors through `π`. -/
private lemma factor_through_pi {M : Type*} [AddCommGroup M] [Module R M]
    {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hπ : IsQuotientCoalg act π) (f : D →ₗ[R] M)
    (hf : ∀ (d : D) (h : H), f (act (d ⊗ₜ[R] h)) = Coalgebra.counit (R := R) h • f d) :
    ∃ g : C →ₗ[R] M, g ∘ₗ π.toLinearMap = f := by
  have hle : LinearMap.ker π.toLinearMap ≤ LinearMap.ker f := by
    rw [hπ.2, dHPlus, Submodule.span_le]
    rintro x ⟨d, h, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hf, sub_self]
  let e : (D ⧸ LinearMap.ker π.toLinearMap) ≃ₗ[R] C :=
    LinearMap.quotKerEquivOfSurjective π.toLinearMap hπ.1
  refine ⟨(Submodule.liftQ (LinearMap.ker π.toLinearMap) f hle).comp e.symm.toLinearMap, ?_⟩
  ext d
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have he : e (Submodule.Quotient.mk d) = π.toLinearMap d := rfl
  rw [← he, e.symm_apply_apply]
  rfl

/-- Comultiplication of `act (d ⊗ₜ h)` expanded via `Repr`. -/
private lemma comul_act_repr {act : D ⊗[R] H →ₗ[R] D} (hact : IsRightHModCoalg act)
    (d : D) (h : H) :
    Coalgebra.comul (R := R) (act (d ⊗ₜ[R] h)) =
      ∑ i ∈ (ℛ R d).index, ∑ j ∈ (ℛ R h).index,
        act ((ℛ R d).left i ⊗ₜ[R] (ℛ R h).left j) ⊗ₜ[R]
          act ((ℛ R d).right i ⊗ₜ[R] (ℛ R h).right j) := by
  have hc := LinearMap.congr_fun hact.2.2.1 (d ⊗ₜ[R] h)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hc
  rw [hc, ← (ℛ R d).eq, ← (ℛ R h).eq]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
  rw [Finset.sum_comm]

/-- The convolution inverse of a right `H`-linear cleaving map satisfies
`γbar (d · h) = S(h) * γbar d`. -/
private lemma cleft_inv_right_linear {act : D ⊗[R] H →ₗ[R] D} (hact : IsRightHModCoalg act)
    (γ γbar : D →ₗ[R] H)
    (hγ : ∀ (d : D) (h : H), γ (act (d ⊗ₜ[R] h)) = γ d * h)
    (hl : WithConv.toConv γbar * WithConv.toConv γ = 1)
    (hr : WithConv.toConv γ * WithConv.toConv γbar = 1)
    (d : D) (h : H) :
    γbar (act (d ⊗ₜ[R] h)) = HopfAlgebra.antipode R h * γbar d := by
  let actHom : D ⊗[R] H →ₗc[R] D :=
    { toLinearMap := act
      counit_comp := by
        apply TensorProduct.ext'
        intro x y
        simpa [LinearMap.comp_apply, mul_comm] using hact.2.2.2 x y
      map_comp_comul := hact.2.2.1.symm }
  let A : WithConv (D ⊗[R] H →ₗ[R] H) := WithConv.toConv (γ ∘ₗ actHom.toLinearMap)
  let B₁ : WithConv (D ⊗[R] H →ₗ[R] H) := WithConv.toConv (γbar ∘ₗ actHom.toLinearMap)
  let B₂_lin : D ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap ∘ₗ
      TensorProduct.map γbar (HopfAlgebra.antipode R)
  let B₂ : WithConv (D ⊗[R] H →ₗ[R] H) := WithConv.toConv B₂_lin
  have h1 : B₁ * A = 1 := by
    apply WithConv.ext
    have hdist := LinearMap.convMul_comp_coalgHom_distrib
      (WithConv.toConv γbar) (WithConv.toConv γ) actHom
    change (WithConv.toConv (γbar ∘ₗ actHom.toLinearMap) *
      WithConv.toConv (γ ∘ₗ actHom.toLinearMap)).ofConv = _
    rw [← hdist, hl]
    apply LinearMap.ext; intro x
    have hc := LinearMap.congr_fun actHom.counit_comp x
    simp only [LinearMap.convOne_def, LinearMap.comp_apply, WithConv.ofConv_toConv] at hc ⊢
    rw [hc]
  have h2 : A * B₂ = 1 := by
    apply WithConv.ext
    apply TensorProduct.ext'
    intro x y
    change LinearMap.mul' R H (TensorProduct.map (γ ∘ₗ act) B₂_lin (Coalgebra.comul (x ⊗ₜ[R] y))) =
      Algebra.linearMap R H (Coalgebra.counit (R := R) (x ⊗ₜ[R] y))
    have hcm : Coalgebra.comul (R := R) (x ⊗ₜ[R] y) =
        ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
          ((ℛ R x).left i ⊗ₜ[R] (ℛ R y).left j) ⊗ₜ[R]
            ((ℛ R x).right i ⊗ₜ[R] (ℛ R y).right j) := by
      change TensorProduct.tensorTensorTensorComm R D D H H
        (Coalgebra.comul x ⊗ₜ[R] Coalgebra.comul y) = _
      rw [← (ℛ R x).eq, ← (ℛ R y).eq]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        TensorProduct.tensorTensorTensorComm_tmul]
      rw [Finset.sum_comm]
    rw [hcm]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, hγ, B₂_lin]
    have hcxy : Algebra.linearMap R H (Coalgebra.counit (R := R) (x ⊗ₜ[R] y)) =
        (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y) • (1 : H) := by
      simp [Algebra.algebraMap_eq_smul_one, mul_comm]
    rw [hcxy]
    calc
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
          γ ((ℛ R x).left i) * (ℛ R y).left j *
            (HopfAlgebra.antipode R ((ℛ R y).right j) * γbar ((ℛ R x).right i))
        = ∑ i ∈ (ℛ R x).index,
            γ ((ℛ R x).left i) *
              (∑ j ∈ (ℛ R y).index, (ℛ R y).left j * HopfAlgebra.antipode R ((ℛ R y).right j)) *
              γbar ((ℛ R x).right i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ i ∈ (ℛ R x).index,
            γ ((ℛ R x).left i) * (Coalgebra.counit (R := R) y • (1 : H)) * γbar ((ℛ R x).right i) := by
          simp_rw [HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R y)]
      _ = Coalgebra.counit (R := R) y •
            ∑ i ∈ (ℛ R x).index, γ ((ℛ R x).left i) * γbar ((ℛ R x).right i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      _ = Coalgebra.counit (R := R) y • (Coalgebra.counit (R := R) x • (1 : H)) := by
          have hxr := congrArg (fun f : WithConv (D →ₗ[R] H) => f.ofConv x) hr
          rw [(ℛ R x).convMul_apply] at hxr
          simp only [WithConv.ofConv_toConv, LinearMap.convOne_def, LinearMap.comp_apply,
            Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at hxr
          rw [hxr]
      _ = (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y) • (1 : H) := by
          rw [smul_smul, mul_comm]
  have heq : B₁ = B₂ := left_inv_eq_right_inv h1 h2
  have happ := congrArg (fun f : WithConv (D ⊗[R] H →ₗ[R] H) => f.ofConv (d ⊗ₜ[R] h)) heq
  simpa [B₁, B₂, B₂_lin, actHom] using happ

/-- Any cleft cleaving map can be normalized to preserve counit: `ε_H ∘ γ = ε_D` and `ε_H ∘ γbar = ε_D`. -/
private lemma cleft_normalize {act : D ⊗[R] H →ₗ[R] D} (hact : IsRightHModCoalg act)
    (hcleft : IsCleftCoext act) :
    ∃ γ γbar : D →ₗ[R] H,
      (∀ (d : D) (h : H), γ (act (d ⊗ₜ[R] h)) = γ d * h) ∧
      WithConv.toConv γ * WithConv.toConv γbar = 1 ∧
      WithConv.toConv γbar * WithConv.toConv γ = 1 ∧
      Coalgebra.counit (R := R) ∘ₗ γ = Coalgebra.counit (R := R) ∧
      Coalgebra.counit (R := R) ∘ₗ γbar = Coalgebra.counit (R := R) := by
  rcases hcleft with ⟨γ₀, hγ₀, u, hu⟩
  let γbar₀ : D →ₗ[R] H := (↑u⁻¹ : WithConv (D →ₗ[R] H)).ofConv
  have hlr : WithConv.toConv γ₀ * WithConv.toConv γbar₀ = 1 := by
    rw [← hu]; exact u.mul_inv
  have hrl : WithConv.toConv γbar₀ * WithConv.toConv γ₀ = 1 := by
    rw [← hu]; exact u.inv_mul
  let eAlg : H →ₐ[R] H := (Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)
  let c : WithConv (D →ₗ[R] H) := WithConv.toConv (eAlg.toLinearMap ∘ₗ γ₀)
  let cbar : WithConv (D →ₗ[R] H) := WithConv.toConv (eAlg.toLinearMap ∘ₗ γbar₀)
  have hc_lr : c * cbar = 1 := by
    apply WithConv.ext
    change (WithConv.toConv (eAlg.toLinearMap ∘ₗ (WithConv.toConv γ₀).ofConv) *
      WithConv.toConv (eAlg.toLinearMap ∘ₗ (WithConv.toConv γbar₀).ofConv)).ofConv = _
    rw [← LinearMap.algHom_comp_convMul_distrib eAlg (WithConv.toConv γ₀) (WithConv.toConv γbar₀), hlr]
    ext d; simp [LinearMap.convOne_def, eAlg]
  have hc_rl : cbar * c = 1 := by
    apply WithConv.ext
    change (WithConv.toConv (eAlg.toLinearMap ∘ₗ (WithConv.toConv γbar₀).ofConv) *
      WithConv.toConv (eAlg.toLinearMap ∘ₗ (WithConv.toConv γ₀).ofConv)).ofConv = _
    rw [← LinearMap.algHom_comp_convMul_distrib eAlg (WithConv.toConv γbar₀) (WithConv.toConv γ₀), hrl]
    ext d; simp [LinearMap.convOne_def, eAlg]
  let γ_c : WithConv (D →ₗ[R] H) := cbar * WithConv.toConv γ₀
  let γbar_c : WithConv (D →ₗ[R] H) := WithConv.toConv γbar₀ * c
  refine ⟨γ_c.ofConv, γbar_c.ofConv, ?_, ?_, ?_, ?_, ?_⟩
  · intro d h
    have hinv := cleft_inv_right_linear hact γ₀ γbar₀ hγ₀ hrl hlr
    change (cbar * WithConv.toConv γ₀).ofConv (act (d ⊗ₜ[R] h)) =
      (cbar * WithConv.toConv γ₀).ofConv d * h
    rw [LinearMap.convMul_apply, LinearMap.convMul_apply, comul_act_repr hact d h]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      cbar, eAlg, hinv, hγ₀, Bialgebra.counit_mul, counit_antipode]
    have hsum := repr_sum_left_counit (R := R) h
    calc
      ∑ i ∈ (ℛ R d).index, ∑ j ∈ (ℛ R h).index,
          (Coalgebra.counit (R := R) ((ℛ R h).left j) *
            Coalgebra.counit (R := R) (γbar₀ ((ℛ R d).left i))) • (1 : H) *
            (γ₀ ((ℛ R d).right i) * (ℛ R h).right j)
        = ∑ i ∈ (ℛ R d).index,
            (Coalgebra.counit (R := R) (γbar₀ ((ℛ R d).left i)) • (1 : H) *
              γ₀ ((ℛ R d).right i)) *
            (∑ j ∈ (ℛ R h).index,
              Coalgebra.counit (R := R) ((ℛ R h).left j) • (ℛ R h).right j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
      _ = (∑ i ∈ (ℛ R d).index,
            Coalgebra.counit (R := R) (γbar₀ ((ℛ R d).left i)) • (1 : H) *
              γ₀ ((ℛ R d).right i)) * h := by
          rw [hsum, Finset.sum_mul]
  · change γ_c * γbar_c = 1
    calc
      γ_c * γbar_c = cbar * (WithConv.toConv γ₀ * WithConv.toConv γbar₀) * c := by
        simp only [γ_c, γbar_c, mul_assoc]
      _ = cbar * 1 * c := by rw [hlr]
      _ = 1 := by rw [mul_one, hc_rl]
  · change γbar_c * γ_c = 1
    calc
      γbar_c * γ_c = WithConv.toConv γbar₀ * (c * cbar) * WithConv.toConv γ₀ := by
        simp only [γ_c, γbar_c, mul_assoc]
      _ = WithConv.toConv γbar₀ * 1 * WithConv.toConv γ₀ := by rw [hc_lr]
      _ = 1 := by rw [mul_one, hrl]
  · ext d
    have h1 : WithConv.toConv (eAlg.toLinearMap ∘ₗ γ_c.ofConv) = 1 := by
      apply WithConv.ext
      change eAlg.toLinearMap ∘ₗ (cbar * WithConv.toConv γ₀).ofConv = _
      rw [LinearMap.algHom_comp_convMul_distrib eAlg cbar (WithConv.toConv γ₀)]
      have hcb : WithConv.toConv (eAlg.toLinearMap ∘ₗ cbar.ofConv) = cbar := by
        apply WithConv.ext; ext x; simp [cbar, eAlg]
      rw [hcb]
      exact congrArg WithConv.ofConv hc_rl
    have h2 := congrArg (fun f : WithConv (D →ₗ[R] H) => Coalgebra.counit (R := R) (f.ofConv d)) h1
    simpa [LinearMap.convOne_def, eAlg] using h2
  · ext d
    have h1 : WithConv.toConv (eAlg.toLinearMap ∘ₗ γbar_c.ofConv) = 1 := by
      apply WithConv.ext
      change eAlg.toLinearMap ∘ₗ (WithConv.toConv γbar₀ * c).ofConv = _
      rw [LinearMap.algHom_comp_convMul_distrib eAlg (WithConv.toConv γbar₀) c]
      have hc' : WithConv.toConv (eAlg.toLinearMap ∘ₗ c.ofConv) = c := by
        apply WithConv.ext; ext x; simp [c, eAlg]
      rw [hc']
      exact congrArg WithConv.ofConv hc_rl
    have h2 := congrArg (fun f : WithConv (D →ₗ[R] H) => Coalgebra.counit (R := R) (f.ofConv d)) h1
    simpa [LinearMap.convOne_def, eAlg] using h2

end Helpers



section CleftAndGalois

variable {R C D H : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]
  [Ring H] [HopfAlgebra R H]

private lemma pi_toLinearMap_apply (π : D →ₗc[R] C) (d : D) : π.toLinearMap d = π d := rfl

/-- The canonical map `coGaloisCan act` always lands in the cotensor square `D □_C D`. -/
private lemma coGaloisCan_mem_cotensorSquare {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hact : IsRightHModCoalg act) (hπ : IsQuotientCoalg act π) (x : D ⊗[R] H) :
    coGaloisCan act x ∈ cotensorSquare π := by
  refine TensorProduct.induction_on x (by simp) (fun d h => ?_) (fun a b ha hb => by
    rw [map_add]; exact Submodule.add_mem _ ha hb)
  rw [cotensorSquare, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  let F : ((D ⊗[R] D) ⊗[R] D) ⊗[R] H →ₗ[R] D ⊗[R] (C ⊗[R] D) :=
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id act) ∘ₗ
      (TensorProduct.assoc R D C (D ⊗[R] H)).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap) LinearMap.id ∘ₗ
      (TensorProduct.assoc R (D ⊗[R] D) D H).toLinearMap
  have h1 :
      (TensorProduct.assoc R D C D).toLinearMap
        ((TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
            LinearMap.id) (coGaloisCan act (d ⊗ₜ[R] h))) =
      (F ∘ₗ TensorProduct.map
        ((TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R))
        LinearMap.id) (d ⊗ₜ[R] h) := by
    have hco :
        (TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) =
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R) := by
      have h := congrArg (fun f => (TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ f)
        (Coalgebra.coassoc (R := R) (A := D))
      have hsym : (TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ
          (TensorProduct.assoc R D D D).toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => (TensorProduct.assoc R D D D).symm_apply_apply x
      simp only [LinearMap.lTensor_def, LinearMap.rTensor_def] at h
      calc
        (TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)
          = (TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ
              ((TensorProduct.assoc R D D D).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)) := h.symm
        _ = ((TensorProduct.assoc R D D D).symm.toLinearMap ∘ₗ (TensorProduct.assoc R D D D).toLinearMap) ∘ₗ
              (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)) := by
            simp only [LinearMap.comp_assoc]
        _ = TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R) := by
            rw [hsym, LinearMap.id_comp]
    rw [hco]
    unfold coGaloisCan
    simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [← (ℛ R d).eq]
    simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ R ((ℛ R d).left i)).eq]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
  simp only [LinearMap.comp_apply]
  rw [h1]
  unfold coGaloisCan
  simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [← (ℛ R d).eq]
  simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comul_act_repr hact ((ℛ R d).right i) h, ← (ℛ R ((ℛ R d).right i)).eq]
  simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, pi_toLinearMap_apply, pi_act hπ]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (ℛ R d).left i ⊗ₜ[R] (π ((ℛ R ((ℛ R d).right i)).left j) ⊗ₜ[R]
        act ((ℛ R ((ℛ R d).right i)).right j ⊗ₜ[R] h))
      = (ℛ R d).left i ⊗ₜ[R] (π ((ℛ R ((ℛ R d).right i)).left j) ⊗ₜ[R]
          act ((ℛ R ((ℛ R d).right i)).right j ⊗ₜ[R]
            ∑ k ∈ (ℛ R h).index, Coalgebra.counit (R := R) ((ℛ R h).left k) • (ℛ R h).right k)) := by
        rw [repr_sum_left_counit (R := R) h]
    _ = ∑ k ∈ (ℛ R h).index,
          (ℛ R d).left i ⊗ₜ[R] ((Coalgebra.counit (R := R) ((ℛ R h).left k) •
              π ((ℛ R ((ℛ R d).right i)).left j)) ⊗ₜ[R]
            act ((ℛ R ((ℛ R d).right i)).right j ⊗ₜ[R] (ℛ R h).right k)) := by
        simp only [TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [TensorProduct.tmul_smul, map_smul, ← TensorProduct.smul_tmul]

/-- Helper data extracted from a normalized cleaving map `(γ, γbar)`:
the projection `projD(d) = ∑ d₁ · γbar d₂`, the factored map `σ : C → D`, and `Φ : D ≃ₗ[R] C ⊗ H`. -/
private lemma cleft_data {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hact : IsRightHModCoalg act) (hπ : IsQuotientCoalg act π)
    (γ γbar : D →ₗ[R] H)
    (hγ : ∀ (d : D) (h : H), γ (act (d ⊗ₜ[R] h)) = γ d * h)
    (hlr : WithConv.toConv γ * WithConv.toConv γbar = 1)
    (hrl : WithConv.toConv γbar * WithConv.toConv γ = 1) :
    ∃ (σ : C →ₗ[R] D) (Φ : D ≃ₗ[R] C ⊗[R] H),
      (σ ∘ₗ π.toLinearMap = act ∘ₗ TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)) ∧
      (Φ.toLinearMap = TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)) ∧
      (Φ.symm.toLinearMap = act ∘ₗ TensorProduct.map σ LinearMap.id) ∧
      (∀ (d : D) (h : H), Φ (act (d ⊗ₜ[R] h)) = tensorRightAct (R := R) C H (Φ d ⊗ₜ[R] h)) ∧
      ((TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap =
        TensorProduct.map LinearMap.id Φ.toLinearMap ∘ₗ
          TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)) := by
  have hinv := cleft_inv_right_linear hact γ γbar hγ hrl hlr
  let projD : D →ₗ[R] D := act ∘ₗ TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)
  have hprojD_act : ∀ (d : D) (h : H), projD (act (d ⊗ₜ[R] h)) = Coalgebra.counit (R := R) h • projD d := by
    intro d h
    dsimp only [projD]
    simp only [LinearMap.comp_apply]
    rw [comul_act_repr hact d h, ← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, hinv, hact.2.1]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : ∑ j ∈ (ℛ R h).index,
        act ((ℛ R d).left i ⊗ₜ[R] ((ℛ R h).left j * (HopfAlgebra.antipode R ((ℛ R h).right j) *
          γbar ((ℛ R d).right i)))) =
        act ((ℛ R d).left i ⊗ₜ[R]
          ((∑ j ∈ (ℛ R h).index, (ℛ R h).left j * HopfAlgebra.antipode R ((ℛ R h).right j)) *
            γbar ((ℛ R d).right i))) := by
      simp only [Finset.sum_mul, mul_assoc, TensorProduct.tmul_sum, map_sum]
    rw [hmul, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R h), smul_mul_assoc, one_mul,
      TensorProduct.tmul_smul, map_smul]
  rcases factor_through_pi hπ projD hprojD_act with ⟨σ, hσ⟩
  -- Key identity: ∑ projD(d₁) · γ(d₂) = d
  have hprojD_reconstruct :
      act ∘ₗ TensorProduct.map projD γ ∘ₗ Coalgebra.comul (R := R) = LinearMap.id := by
    have hstep :
        act ∘ₗ TensorProduct.map projD γ ∘ₗ Coalgebra.comul (R := R) =
        act ∘ₗ TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
          Coalgebra.comul (R := R) := by
      have h1 :
          act ∘ₗ TensorProduct.map act LinearMap.id =
            act ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
              (TensorProduct.assoc R D H H).toLinearMap := by
        apply TensorProduct.ext'
        intro dh k
        refine TensorProduct.induction_on dh (by simp) (fun d h => ?_) (fun a b ha hb => by
          simp only [TensorProduct.add_tmul, map_add, ha, hb])
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.mul'_apply, hact.2.1]
      calc
        act ∘ₗ TensorProduct.map projD γ ∘ₗ Coalgebra.comul (R := R)
          = (act ∘ₗ TensorProduct.map act LinearMap.id) ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id γbar) γ ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R) := by
            simp only [projD, coassoc_simps]
        _ = act ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
              (TensorProduct.assoc R D H H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id γbar) γ ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R) := by
            rw [h1]; simp only [LinearMap.comp_assoc]
        _ = act ∘ₗ TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
              Coalgebra.comul (R := R) := by
            simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, coassoc_simps]
    rw [hstep, hrl]
    ext d
    change act ((TensorProduct.map LinearMap.id (Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)))
      (Coalgebra.comul (R := R) d)) = d
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      map_smul, hact.1]
    exact repr_sum_right_counit (R := R) d
  -- Define Φ_lin and Ψ_lin
  let Φ_lin : D →ₗ[R] C ⊗[R] H := TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)
  let Ψ_lin : C ⊗[R] H →ₗ[R] D := act ∘ₗ TensorProduct.map σ LinearMap.id
  have hΦ_act : ∀ (d : D) (h : H),
      Φ_lin (act (d ⊗ₜ[R] h)) = tensorRightAct (R := R) C H (Φ_lin d ⊗ₜ[R] h) := by
    intro d h
    dsimp only [Φ_lin, tensorRightAct]
    simp only [LinearMap.comp_apply]
    rw [comul_act_repr hact d h, ← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, pi_toLinearMap_apply, pi_act hπ, hγ,
      TensorProduct.sum_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ j ∈ (ℛ R h).index,
          (Coalgebra.counit (R := R) ((ℛ R h).left j) • π ((ℛ R d).left i)) ⊗ₜ[R]
            (γ ((ℛ R d).right i) * (ℛ R h).right j)
        = π ((ℛ R d).left i) ⊗ₜ[R]
            (γ ((ℛ R d).right i) *
              ∑ j ∈ (ℛ R h).index, Coalgebra.counit (R := R) ((ℛ R h).left j) • (ℛ R h).right j) := by
          simp only [Finset.mul_sum, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
            TensorProduct.tmul_smul, mul_smul_comm]
      _ = π ((ℛ R d).left i) ⊗ₜ[R] (γ ((ℛ R d).right i) * h) := by
          rw [repr_sum_left_counit (R := R) h]
  have hΨΦ : Ψ_lin ∘ₗ Φ_lin = LinearMap.id := by
    calc
      Ψ_lin ∘ₗ Φ_lin
        = act ∘ₗ TensorProduct.map (σ ∘ₗ π.toLinearMap) γ ∘ₗ Coalgebra.comul (R := R) := by
          simp only [Ψ_lin, Φ_lin, coassoc_simps]
      _ = act ∘ₗ TensorProduct.map projD γ ∘ₗ Coalgebra.comul (R := R) := by rw [hσ]
      _ = LinearMap.id := hprojD_reconstruct
  have hΦprojD : ∀ d : D, Φ_lin (projD d) = π d ⊗ₜ[R] (1 : H) := by
    intro d
    dsimp only [projD]
    simp only [LinearMap.comp_apply]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, hΦ_act]
    have hstep :
        ∑ i ∈ (ℛ R d).index,
          tensorRightAct (R := R) C H (Φ_lin ((ℛ R d).left i) ⊗ₜ[R] γbar ((ℛ R d).right i)) =
        (TensorProduct.map π.toLinearMap (WithConv.toConv γ * WithConv.toConv γbar).ofConv ∘ₗ
          Coalgebra.comul (R := R)) d := by
      have hlin :
          tensorRightAct (R := R) C H ∘ₗ TensorProduct.map Φ_lin γbar ∘ₗ Coalgebra.comul (R := R) =
          TensorProduct.map π.toLinearMap (WithConv.toConv γ * WithConv.toConv γbar).ofConv ∘ₗ
            Coalgebra.comul (R := R) := by
        simp only [tensorRightAct, Φ_lin, LinearMap.convMul_def, WithConv.ofConv_toConv,
          coassoc_simps]
      have hval := LinearMap.congr_fun hlin d
      simp only [LinearMap.comp_apply] at hval
      nth_rw 1 [← (ℛ R d).eq] at hval
      simpa only [LinearMap.comp_apply, map_sum, TensorProduct.map_tmul] using hval
    rw [hstep, hlr]
    change (TensorProduct.map π.toLinearMap (Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)))
      (Coalgebra.comul (R := R) d) = π d ⊗ₜ[R] (1 : H)
    rw [← (ℛ R d).eq]
    calc
      (TensorProduct.map π.toLinearMap (Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)))
          (∑ i ∈ (ℛ R d).index, (ℛ R d).left i ⊗ₜ[R] (ℛ R d).right i)
        = (∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • π ((ℛ R d).left i)) ⊗ₜ[R]
            (1 : H) := by
          simp only [map_sum, TensorProduct.map_tmul, pi_toLinearMap_apply, LinearMap.comp_apply,
            Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
            TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      _ = π (∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • (ℛ R d).left i) ⊗ₜ[R]
            (1 : H) := by
          simp only [map_sum, map_smul]
      _ = π d ⊗ₜ[R] (1 : H) := by rw [repr_sum_right_counit (R := R) d]
  have hΦΨ : Φ_lin ∘ₗ Ψ_lin = LinearMap.id := by
    apply TensorProduct.ext'
    intro c h
    rcases hπ.1 c with ⟨d, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ_lin, TensorProduct.map_tmul]
    have hσd : σ (π d) = projD d := LinearMap.congr_fun hσ d
    rw [hσd, hΦ_act, hΦprojD]
    simp [tensorRightAct]
  let Φ : D ≃ₗ[R] C ⊗[R] H := LinearEquiv.ofLinearMap Φ_lin Ψ_lin hΦΨ hΨΦ
  refine ⟨σ, Φ, hσ, rfl, rfl, hΦ_act, ?_⟩
  change (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
      TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R) =
    TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
      TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)
  have hπc : Coalgebra.comul (R := R) ∘ₗ π.toLinearMap =
      TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ Coalgebra.comul (R := R) :=
    π.map_comp_comul.symm
  calc
    (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
        TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)
      = (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R) ∘ₗ π.toLinearMap) γ ∘ₗ
          Coalgebra.comul (R := R) := by
        simp only [coassoc_simps]
    _ = (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ
            Coalgebra.comul (R := R)) γ ∘ₗ Coalgebra.comul (R := R) := by
        rw [hπc]
    _ = TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap γ ∘ₗ
          Coalgebra.comul (R := R)) ∘ₗ
        TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) := by
        simp only [coassoc_simps]

/-- `(2) ⟹ (3)`: Every cleft `H`-coextension is Hopf-Galois with the normal basis property. -/
private lemma cleft_to_galois_and_normal_basis {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hact : IsRightHModCoalg act) (hπ : IsQuotientCoalg act π)
    (hcleft : IsCleftCoext act) :
    IsHopfGaloisCoext act π ∧ HasNormalBasis act π := by
  rcases cleft_normalize hact hcleft with ⟨γ, γbar, hγ, hlr, hrl, _, _⟩
  rcases cleft_data hact hπ γ γbar hγ hlr hrl with ⟨σ, Φ, hσ, hΦ, hΦs, hΦact, hΦcol⟩
  refine ⟨⟨coGaloisCan_mem_cotensorSquare hact hπ, ?_, ?_⟩, ⟨Φ, hΦact, hΦcol⟩⟩
  · -- Injectivity of `coGaloisCan act` via explicit left inverse `canInv`
    let canInv : D ⊗[R] D →ₗ[R] D ⊗[R] H :=
      TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
        (TensorProduct.assoc R D H H).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)) γ
    have hleft : canInv ∘ₗ coGaloisCan act = LinearMap.id := by
      have hγact : γ ∘ₗ act = LinearMap.mul' R H ∘ₗ TensorProduct.map γ LinearMap.id := by
        apply TensorProduct.ext'; intro d h; exact hγ d h
      have hpt :
          TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
            (TensorProduct.assoc R D H H).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id γbar)
              (LinearMap.mul' R H ∘ₗ TensorProduct.map γ LinearMap.id) ∘ₗ
            (TensorProduct.assoc R (D ⊗[R] D) D H).toLinearMap =
          TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
            (TensorProduct.assoc R D H H).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id (LinearMap.mul' R H ∘ₗ
              TensorProduct.map γbar γ)) LinearMap.id ∘ₗ
            TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id := by
        apply TensorProduct.ext'
        intro ab_c h
        refine TensorProduct.induction_on ab_c (by simp) (fun ab c => ?_) (fun x y hx hy => by
          simp only [TensorProduct.add_tmul, map_add, hx, hy])
        refine TensorProduct.induction_on ab (by simp) (fun a b => ?_) (fun x y hx hy => by
          simp only [TensorProduct.add_tmul, map_add, hx, hy])
        simp [mul_assoc]
      have hcomp := congrArg (fun f => f ∘ₗ
        TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
          Coalgebra.comul (R := R)) LinearMap.id) hpt
      have hmid :
          canInv ∘ₗ coGaloisCan act =
          TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
            (TensorProduct.assoc R D H H).toLinearMap ∘ₗ
            TensorProduct.map
              (TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
                Coalgebra.comul (R := R))
              LinearMap.id := by
        have hstep1 :
            canInv ∘ₗ coGaloisCan act =
            TensorProduct.map LinearMap.id (LinearMap.mul' R H ∘ₗ
              TensorProduct.map γbar (γ ∘ₗ act)) ∘ₗ
            (TensorProduct.assoc R D D (D ⊗[R] H)).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
            (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id := by
          simp only [canInv, coGaloisCan, coassoc_simps]
        rw [hstep1, hγact]
        simpa only [LinearMap.convMul_def, WithConv.ofConv_toConv, coassoc_simps] using hcomp
      rw [hmid, hrl]
      apply TensorProduct.ext'
      intro d h
      change (TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
        (TensorProduct.assoc R D H H).toLinearMap)
        ((TensorProduct.map LinearMap.id (Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)))
          (Coalgebra.comul (R := R) d) ⊗ₜ[R] h) = d ⊗ₜ[R] h
      rw [← (ℛ R d).eq]
      calc
        (TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ (TensorProduct.assoc R D H H).toLinearMap)
            ((TensorProduct.map LinearMap.id (Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)))
              (∑ i ∈ (ℛ R d).index, (ℛ R d).left i ⊗ₜ[R] (ℛ R d).right i) ⊗ₜ[R] h)
          = (∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • (ℛ R d).left i) ⊗ₜ[R] h := by
            simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
              Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.sum_tmul,
              LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.mul'_apply,
              one_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = d ⊗ₜ[R] h := by rw [repr_sum_right_counit (R := R) d]
    exact Function.LeftInverse.injective (fun x => by simpa using LinearMap.congr_fun hleft x)
  · -- Surjectivity of `coGaloisCan act` onto `cotensorSquare π`
    intro y hy
    let canInv : D ⊗[R] D →ₗ[R] D ⊗[R] H :=
      TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
        (TensorProduct.assoc R D H H).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)) γ
    refine ⟨canInv y, ?_⟩
    rw [cotensorSquare, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy
    have h1 :
        coGaloisCan act (canInv y) =
        (TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map σ γ))
          ((TensorProduct.assoc R D C D).toLinearMap
            ((TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id) y)) := by
      have hlin :
          coGaloisCan act ∘ₗ canInv =
          TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map σ γ) ∘ₗ
            (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id := by
        have hpt :
            coGaloisCan act ∘ₗ canInv =
            TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map (σ ∘ₗ π.toLinearMap) γ) ∘ₗ
              (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id := by
          rw [hσ]
          have hpt2 :
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
                (TensorProduct.assoc R D H H).toLinearMap) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] H) H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id γbar)) γ =
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map
                (act ∘ₗ TensorProduct.map LinearMap.id γbar) γ) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap := by
            apply TensorProduct.ext'
            intro ddd d₄
            refine TensorProduct.induction_on ddd (by simp) (fun d₁ d₂₃ => ?_) (fun x z hx hz => by
              simp only [TensorProduct.add_tmul, map_add, hx, hz])
            refine TensorProduct.induction_on d₂₃ (by simp) (fun d₂ d₃ => ?_) (fun x z hx hz => by
              simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hz])
            simp [hact.2.1]
          have hpt3 :
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
                (TensorProduct.assoc R D H H).toLinearMap) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] H) H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id γbar)) γ ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id =
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map
                (act ∘ₗ TensorProduct.map LinearMap.id γbar) γ) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id :=
            congrArg (fun f => f ∘ₗ TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id) hpt2
          have h2 := congrArg (fun f => f ∘ₗ
            TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id) hpt3
          -- Both sides of h2 equal coGaloisCan ∘ canInv and the RHS after coassoc!
          have hL :
              coGaloisCan act ∘ₗ canInv =
              (TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
                (TensorProduct.assoc R D H H).toLinearMap) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] H) H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id γbar)) γ ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id) ∘ₗ
              TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
                Coalgebra.comul (R := R)) LinearMap.id := by
            apply TensorProduct.ext'
            intro a b
            simp only [coGaloisCan, canInv, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
            rw [← (ℛ R a).eq]
            simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
              TensorProduct.map_tmul, LinearMap.id_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← (ℛ R ((ℛ R a).left i)).eq]
            simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
              TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
          have hR :
              (TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map
                (act ∘ₗ TensorProduct.map LinearMap.id γbar) γ) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id) ∘ₗ
              TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
                Coalgebra.comul (R := R)) LinearMap.id =
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map
                (act ∘ₗ TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)) γ) ∘ₗ
              (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id := by
            have hco1 := Coalgebra.coassoc (R := R) (A := D)
            simp only [LinearMap.lTensor_def, LinearMap.rTensor_def] at hco1
            have haux :
                TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap (LinearMap.id : D →ₗ[R] D) ∘ₗ
                  TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
                    Coalgebra.comul (R := R)) (LinearMap.id : D →ₗ[R] D) =
                TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
                  Coalgebra.comul (R := R)) (LinearMap.id : D →ₗ[R] D) := by
              apply TensorProduct.ext'
              intro a b
              simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
              congr 1
              exact LinearMap.congr_fun hco1 a
            rw [LinearMap.comp_assoc, LinearMap.comp_assoc, haux]
            simp only [coassoc_simps]
          rw [hL, h2, hR]
        rw [hpt]
        simp only [coassoc_simps]
      exact LinearMap.congr_fun hlin y
    rw [h1]
    have hy' :
        (TensorProduct.assoc R D C D).toLinearMap
          ((TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id) y) =
        (TensorProduct.map LinearMap.id
          (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R))) y := by
      simpa only [LinearMap.comp_apply] using hy
    rw [hy']
    have h2 :
        TensorProduct.map (LinearMap.id : D →ₗ[R] D) (act ∘ₗ TensorProduct.map σ γ) ∘ₗ
          TensorProduct.map (LinearMap.id : D →ₗ[R] D) (TensorProduct.map π.toLinearMap (LinearMap.id : D →ₗ[R] D) ∘ₗ
            Coalgebra.comul (R := R)) = LinearMap.id := by
      have hre :
          act ∘ₗ TensorProduct.map σ γ ∘ₗ TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
            Coalgebra.comul (R := R) = LinearMap.id := by
        calc
          act ∘ₗ TensorProduct.map σ γ ∘ₗ TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)
            = Φ.symm.toLinearMap ∘ₗ Φ.toLinearMap := by
              rw [hΦ, hΦs]; simp only [coassoc_simps]
          _ = LinearMap.id := LinearMap.ext fun x => Φ.symm_apply_apply x
      calc
        TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map σ γ) ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
              Coalgebra.comul (R := R))
          = TensorProduct.map LinearMap.id
              (act ∘ₗ TensorProduct.map σ γ ∘ₗ TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
                Coalgebra.comul (R := R)) := by
            simp only [coassoc_simps]
        _ = TensorProduct.map LinearMap.id LinearMap.id := by rw [hre]
        _ = LinearMap.id := TensorProduct.map_id
    exact LinearMap.congr_fun h2 y

/-- `(3) ⟹ (2)`: Every Hopf-Galois `H`-coextension with the normal basis property is cleft. -/
private lemma galois_and_normal_basis_to_cleft {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hact : IsRightHModCoalg act) (hgal : IsHopfGaloisCoext act π)
    (hnb : HasNormalBasis act π) :
    IsCleftCoext act := by
  rcases hnb with ⟨Φ, hΦact, hΦcol⟩
  let γ : D →ₗ[R] H :=
    (TensorProduct.lid R H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap
  have hγ : ∀ (d : D) (h : H), γ (act (d ⊗ₜ[R] h)) = γ d * h := by
    intro d h
    dsimp only [γ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦact, tensorRightAct]
    refine TensorProduct.induction_on (Φ d) (by simp) (fun c k => ?_) (fun a b ha hb => by
      simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb])
    simp
  -- Φ = (π ⊗ γ) ∘ Δ_D
  have hΦ_eq : Φ.toLinearMap = TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R) := by
    have h1 := congrArg (fun f =>
      TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ f) hΦcol
    have hL :
        TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ
        (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap =
        Φ.toLinearMap := by
      have hpt :
          TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ
          (TensorProduct.assoc R C C H).toLinearMap =
          TensorProduct.map ((TensorProduct.rid R C).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))) LinearMap.id := by
        apply TensorProduct.ext'
        intro cc h
        refine TensorProduct.induction_on cc (by simp) (fun c₁ c₂ => ?_) (fun a b ha hb => by
          simp only [TensorProduct.add_tmul, map_add, ha, hb])
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      calc
        TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ
          (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap
          = TensorProduct.map ((TensorProduct.rid R C).toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap := by
            have h := congrArg (fun f => f ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Φ.toLinearMap) hpt
            simpa only [coassoc_simps] using h
        _ = Φ.toLinearMap := by
            rw [rid_counit_comul, TensorProduct.map_id, LinearMap.id_comp]
    rw [← hL]
    simpa only [γ, coassoc_simps] using h1
  -- Section σ(c) = Φ⁻¹(c ⊗ 1)
  let σ : C →ₗ[R] D :=
    { toFun := fun c => Φ.symm (c ⊗ₜ[R] (1 : H))
      map_add' := fun a b => by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r a => by rw [← TensorProduct.smul_tmul', map_smul]; rfl }
  have hΦs_act : ∀ (c : C) (h : H), Φ.symm (c ⊗ₜ[R] h) = act (σ c ⊗ₜ[R] h) := by
    intro c h
    apply Φ.injective
    rw [Φ.apply_symm_apply, hΦact]
    simp [σ, tensorRightAct]
  -- Left C-colinearity of σ: (π ⊗ id)(Δ_D(σ c)) = (id ⊗ σ)(Δ_C c)
  have hΦs_col :
      TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) ∘ₗ
        Φ.symm.toLinearMap =
      TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
        (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id := by
    have h1 := congrArg (fun f => TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ f ∘ₗ
      Φ.symm.toLinearMap) hΦcol
    have hL :
        TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
          ((TensorProduct.assoc R C C H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap) ∘ₗ
          Φ.symm.toLinearMap =
        TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
          (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id := by
      have hss : Φ.toLinearMap ∘ₗ Φ.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => Φ.apply_symm_apply x
      simp only [LinearMap.comp_assoc, hss, LinearMap.comp_id]
    have hR :
        TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
          (TensorProduct.map LinearMap.id Φ.toLinearMap ∘ₗ
            TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
          Φ.symm.toLinearMap =
        TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) ∘ₗ
          Φ.symm.toLinearMap := by
      have hss : Φ.symm.toLinearMap ∘ₗ Φ.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => Φ.symm_apply_apply x
      have hm : TensorProduct.map (LinearMap.id : C →ₗ[R] C) Φ.symm.toLinearMap ∘ₗ
          TensorProduct.map (LinearMap.id : C →ₗ[R] C) Φ.toLinearMap = LinearMap.id := by
        apply TensorProduct.ext'
        intro c d
        simp [Φ.symm_apply_apply]
      calc
        TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
            (TensorProduct.map LinearMap.id Φ.toLinearMap ∘ₗ
              TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
            Φ.symm.toLinearMap
          = (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id Φ.toLinearMap) ∘ₗ
            (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) ∘ₗ
              Φ.symm.toLinearMap) := by simp only [LinearMap.comp_assoc]
        _ = TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) ∘ₗ
              Φ.symm.toLinearMap := by rw [hm, LinearMap.id_comp]
    rw [hL, hR] at h1
    exact h1.symm
  have hσ_col :
      TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) ∘ₗ σ =
      TensorProduct.map LinearMap.id σ ∘ₗ Coalgebra.comul (R := R) := by
    ext c
    have hc := LinearMap.congr_fun hΦs_col (c ⊗ₜ[R] (1 : H))
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] at hc ⊢
    rw [← (ℛ R c).eq] at hc ⊢
    simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply] at hc
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
    exact hc
  -- z(d) = ∑ d₁ ⊗ σ(π d₂) lies in cotensorSquare π
  let z : D →ₗ[R] D ⊗[R] D := TensorProduct.map LinearMap.id (σ ∘ₗ π.toLinearMap) ∘ₗ Coalgebra.comul (R := R)
  have hz_mem : ∀ d : D, z d ∈ cotensorSquare π := by
    intro d
    rw [cotensorSquare, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have hlin :
        (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
            LinearMap.id ∘ₗ z =
        TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)) ∘ₗ z := by
      have hπc : Coalgebra.comul (R := R) ∘ₗ π.toLinearMap =
          TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ Coalgebra.comul (R := R) :=
        π.map_comp_comul.symm
      calc
        (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
              LinearMap.id ∘ₗ z
          = TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id σ ∘ₗ
              TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R) := by
            simp only [z, coassoc_simps]
        _ = TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id σ ∘ₗ
              Coalgebra.comul (R := R) ∘ₗ π.toLinearMap) ∘ₗ Coalgebra.comul (R := R) := by
            rw [← hπc]
        _ = TensorProduct.map LinearMap.id ((TensorProduct.map LinearMap.id σ ∘ₗ
              Coalgebra.comul (R := R)) ∘ₗ π.toLinearMap) ∘ₗ Coalgebra.comul (R := R) := by
            simp only [LinearMap.comp_assoc]
        _ = TensorProduct.map LinearMap.id ((TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
              Coalgebra.comul (R := R) ∘ₗ σ) ∘ₗ π.toLinearMap) ∘ₗ Coalgebra.comul (R := R) := by
            rw [← hσ_col]
        _ = TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) ∘ₗ z := by
            simp only [z, coassoc_simps]
    exact LinearMap.congr_fun hlin d
  -- Build inverse of `coGaloisCan act` on `cotensorSquare π`
  let canSub : D ⊗[R] H →ₗ[R] cotensorSquare π :=
    (coGaloisCan act).codRestrict (cotensorSquare π) hgal.1
  have hcanSub_bij : Function.Bijective canSub := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact hgal.2.1 (congrArg Subtype.val hab)
    · rintro ⟨y, hy⟩
      rcases hgal.2.2 y hy with ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  let canEquiv : D ⊗[R] H ≃ₗ[R] cotensorSquare π := LinearEquiv.ofBijective canSub hcanSub_bij
  let gMap : D →ₗ[R] D ⊗[R] H := canEquiv.symm.toLinearMap ∘ₗ z.codRestrict (cotensorSquare π) hz_mem
  have hgMap_can : coGaloisCan act ∘ₗ gMap = z := by
    ext d
    exact congrArg Subtype.val (canEquiv.apply_symm_apply ⟨z d, hz_mem d⟩)
  let γbar : D →ₗ[R] H :=
    (TensorProduct.lid R H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ gMap
  -- Direct-summand retraction `rSplit : D ⊗ D → D ⊗ D` onto `cotensorSquare π`
  let rSplit : D ⊗[R] D →ₗ[R] D ⊗[R] D :=
    TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
      (TensorProduct.assoc R D C H).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R)) γ
  have hrSplit_mem : ∀ y : D ⊗[R] D, rSplit y ∈ cotensorSquare π := by
    intro y
    refine TensorProduct.induction_on y (by simp) (fun a b => ?_) (fun u v hu hv => by
      rw [map_add]; exact Submodule.add_mem _ hu hv)
    rw [cotensorSquare, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have hπc : Coalgebra.comul (R := R) ∘ₗ π.toLinearMap =
        TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ Coalgebra.comul (R := R) :=
      π.map_comp_comul.symm
    have hlin :
        (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
            LinearMap.id ∘ₗ rSplit =
        TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)) ∘ₗ rSplit := by
      have h1 :
          (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
              LinearMap.id ∘ₗ rSplit =
          TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
            (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) ∘ₗ
          (TensorProduct.assoc R D C H).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R)) γ := by
        have hstep :
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R) ∘ₗ π.toLinearMap) LinearMap.id) ∘ₗ
            (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) γ =
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) ∘ₗ
            (TensorProduct.assoc R D C H).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R)) γ := by
          apply TensorProduct.ext'
          intro a b
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
          rw [← (ℛ R a).eq]
          simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
            TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.comp_apply]
        rw [← hstep, hπc]
        have hpt2 :
            (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap) Φ.symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R (D ⊗[R] D) C H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap) γ =
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
                (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
                TensorProduct.map (TensorProduct.map π.toLinearMap π.toLinearMap) LinearMap.id) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] D) H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap γ := by
          apply TensorProduct.ext'
          intro ddd b
          refine TensorProduct.induction_on ddd (by simp) (fun dd d₃ => ?_) (fun x z hx hz => by
            simp only [TensorProduct.add_tmul, map_add, hx, hz])
          refine TensorProduct.induction_on dd (by simp) (fun d₁ d₂ => ?_) (fun x z hx hz => by
            simp only [TensorProduct.add_tmul, map_add, hx, hz])
          simp
        have hcomp2 := congrArg (fun f => f ∘ₗ
          TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id) hpt2
        have hL2 :
            (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
                LinearMap.id ∘ₗ rSplit =
            ((TensorProduct.assoc R D C D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap) Φ.symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R (D ⊗[R] D) C H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap) γ) ∘ₗ
            TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id := by
          apply TensorProduct.ext'
          intro a b
          simp only [rSplit, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
          rw [← (ℛ R a).eq]
          simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        have hR2 :
            (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
                (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
                TensorProduct.map (TensorProduct.map π.toLinearMap π.toLinearMap) LinearMap.id) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] D) H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap γ) ∘ₗ
            TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id =
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Φ.symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ
                Coalgebra.comul (R := R)) LinearMap.id) ∘ₗ
            (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) γ := by
          have hco1 := Coalgebra.coassoc (R := R) (A := D)
          simp only [LinearMap.lTensor_def, LinearMap.rTensor_def] at hco1
          have haux :
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap γ ∘ₗ
                TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
                  Coalgebra.comul (R := R)) LinearMap.id =
              TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
                Coalgebra.comul (R := R)) γ := by
            apply TensorProduct.ext'
            intro a b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
            congr 1
            exact LinearMap.congr_fun hco1 a
          rw [LinearMap.comp_assoc, LinearMap.comp_assoc, haux]
          apply TensorProduct.ext'
          intro a b
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
          rw [← (ℛ R a).eq]
          simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        rw [hL2, hcomp2, hR2]
      rw [h1, ← hΦs_col]
      simp only [rSplit, coassoc_simps]
    exact LinearMap.congr_fun hlin (a ⊗ₜ[R] b)
  have hrSplit_id : ∀ y ∈ cotensorSquare π, rSplit y = y := by
    intro y hy
    rw [cotensorSquare, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy
    have h1 :
        rSplit y =
        (TensorProduct.map LinearMap.id
          (Φ.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ))
          ((TensorProduct.assoc R D C D).toLinearMap
            ((TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id) y)) := by
      have hlin :
          rSplit =
          TensorProduct.map LinearMap.id (Φ.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ) ∘ₗ
            (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id := by
        simp only [rSplit, coassoc_simps]
      exact LinearMap.congr_fun hlin y
    rw [h1]
    have hy' :
        (TensorProduct.assoc R D C D).toLinearMap
          ((TensorProduct.map (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id) y) =
        (TensorProduct.map LinearMap.id
          (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R))) y := by
      simpa only [LinearMap.comp_apply] using hy
    rw [hy']
    have h2 :
        TensorProduct.map (LinearMap.id : D →ₗ[R] D) (Φ.symm.toLinearMap ∘ₗ TensorProduct.map (LinearMap.id : C →ₗ[R] C) γ) ∘ₗ
          TensorProduct.map (LinearMap.id : D →ₗ[R] D) (TensorProduct.map π.toLinearMap (LinearMap.id : D →ₗ[R] D) ∘ₗ
            Coalgebra.comul (R := R)) = LinearMap.id := by
      have hinner :
          Φ.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ ∘ₗ
            TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R) = LinearMap.id := by
        calc
          Φ.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ ∘ₗ
              TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)
            = Φ.symm.toLinearMap ∘ₗ (TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)) := by
              simp only [coassoc_simps]
          _ = Φ.symm.toLinearMap ∘ₗ Φ.toLinearMap := by rw [← hΦ_eq]
          _ = LinearMap.id := LinearMap.ext fun x => Φ.symm_apply_apply x
      calc
        TensorProduct.map LinearMap.id (Φ.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ) ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ
              Coalgebra.comul (R := R))
          = TensorProduct.map LinearMap.id
              (Φ.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ ∘ₗ
                TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)) := by
            simp only [coassoc_simps]
        _ = LinearMap.id := by rw [hinner, TensorProduct.map_id]
    exact LinearMap.congr_fun h2 y
  let rSplitSub : D ⊗[R] D →ₗ[R] cotensorSquare π := rSplit.codRestrict (cotensorSquare π) hrSplit_mem
  have hrSplitSub_left : rSplitSub ∘ₗ (cotensorSquare π).subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨y, hy⟩
    exact Subtype.ext (hrSplit_id y hy)
  -- Key left D-colinearity: gMap = (id ⊗ γbar) ∘ Δ_D
  have hgMap_eq : gMap = TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R) := by
    have hcol :
        TensorProduct.map LinearMap.id gMap ∘ₗ Coalgebra.comul (R := R) =
        (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap := by
      have hcan_col :
          (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ coGaloisCan act =
          TensorProduct.map LinearMap.id (coGaloisCan act) ∘ₗ
            (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id := by
        have hpt :
            (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id act ∘ₗ
              (TensorProduct.assoc R (D ⊗[R] D) D H).toLinearMap =
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id act ∘ₗ
                (TensorProduct.assoc R D D H).toLinearMap) ∘ₗ
              (TensorProduct.assoc R D (D ⊗[R] D) H).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.assoc R D D D).toLinearMap LinearMap.id := by
          apply TensorProduct.ext'
          intro ddd h
          refine TensorProduct.induction_on ddd (by simp) (fun dd d₃ => ?_) (fun a b ha hb => by
            simp only [TensorProduct.add_tmul, map_add, ha, hb])
          refine TensorProduct.induction_on dd (by simp) (fun d₁ d₂ => ?_) (fun a b ha hb => by
            simp only [TensorProduct.add_tmul, map_add, ha, hb])
          simp
        have hcomp := congrArg (fun f => f ∘ₗ
          TensorProduct.map (TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id) hpt
        simpa only [coGaloisCan, coassoc_simps] using hcomp
      have hz_col :
          (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ z =
          TensorProduct.map LinearMap.id z ∘ₗ Coalgebra.comul (R := R) := by
        simp only [z, coassoc_simps]
      have hsub_can : (cotensorSquare π).subtype ∘ₗ canEquiv.toLinearMap = coGaloisCan act := rfl
      have hEq1 :
          TensorProduct.map LinearMap.id (coGaloisCan act) ∘ₗ
            TensorProduct.map LinearMap.id gMap ∘ₗ Coalgebra.comul (R := R) =
          TensorProduct.map LinearMap.id (coGaloisCan act) ∘ₗ
            (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap := by
        calc
          TensorProduct.map LinearMap.id (coGaloisCan act) ∘ₗ
              TensorProduct.map LinearMap.id gMap ∘ₗ Coalgebra.comul (R := R)
            = TensorProduct.map LinearMap.id (coGaloisCan act ∘ₗ gMap) ∘ₗ Coalgebra.comul (R := R) := by
              simp only [coassoc_simps]
          _ = TensorProduct.map LinearMap.id z ∘ₗ Coalgebra.comul (R := R) := by rw [hgMap_can]
          _ = (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ z := hz_col.symm
          _ = (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
                (coGaloisCan act ∘ₗ gMap) := by rw [hgMap_can]
          _ = TensorProduct.map LinearMap.id (coGaloisCan act) ∘ₗ
                (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap := by
              have h := congrArg (fun f => f ∘ₗ gMap) hcan_col
              simpa only [LinearMap.comp_assoc] using h
      have hleft_inv :
          (canEquiv.symm.toLinearMap ∘ₗ rSplitSub) ∘ₗ coGaloisCan act = LinearMap.id := by
        rw [← hsub_can]
        calc
          (canEquiv.symm.toLinearMap ∘ₗ rSplitSub) ∘ₗ ((cotensorSquare π).subtype ∘ₗ canEquiv.toLinearMap)
            = canEquiv.symm.toLinearMap ∘ₗ (rSplitSub ∘ₗ (cotensorSquare π).subtype) ∘ₗ canEquiv.toLinearMap := by
              simp only [LinearMap.comp_assoc]
          _ = canEquiv.symm.toLinearMap ∘ₗ canEquiv.toLinearMap := by
              rw [hrSplitSub_left, LinearMap.id_comp]
          _ = LinearMap.id := LinearMap.ext fun x => canEquiv.symm_apply_apply x
      have hfin := congrArg (fun f =>
        TensorProduct.map LinearMap.id (canEquiv.symm.toLinearMap ∘ₗ rSplitSub) ∘ₗ f) hEq1
      have hM : TensorProduct.map (LinearMap.id : D →ₗ[R] D) (canEquiv.symm.toLinearMap ∘ₗ rSplitSub) ∘ₗ
          TensorProduct.map (LinearMap.id : D →ₗ[R] D) (coGaloisCan act) = LinearMap.id := by
        apply TensorProduct.ext'
        intro a b
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1
        exact LinearMap.congr_fun hleft_inv b
      have hfin' :
          (TensorProduct.map LinearMap.id (canEquiv.symm.toLinearMap ∘ₗ rSplitSub) ∘ₗ
            TensorProduct.map LinearMap.id (coGaloisCan act)) ∘ₗ
            (TensorProduct.map LinearMap.id gMap ∘ₗ Coalgebra.comul (R := R)) =
          (TensorProduct.map LinearMap.id (canEquiv.symm.toLinearMap ∘ₗ rSplitSub) ∘ₗ
            TensorProduct.map LinearMap.id (coGaloisCan act)) ∘ₗ
            ((TensorProduct.assoc R D D H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap) := by
        simpa only [LinearMap.comp_assoc] using hfin
      rw [hM, LinearMap.id_comp, LinearMap.id_comp] at hfin'
      exact hfin'
    -- Apply `id ⊗ ε_D ⊗ id` to `hcol`!
    have h2 := congrArg (fun f =>
      TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ f) hcol
    have hR :
        TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ
        (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap = gMap := by
      have hpt :
          TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ
          (TensorProduct.assoc R D D H).toLinearMap =
          TensorProduct.map ((TensorProduct.rid R D).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))) LinearMap.id := by
        apply TensorProduct.ext'
        intro dd h
        refine TensorProduct.induction_on dd (by simp) (fun d₁ d₂ => ?_) (fun a b ha hb => by
          simp only [TensorProduct.add_tmul, map_add, ha, hb])
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      calc
        TensorProduct.map LinearMap.id ((TensorProduct.lid R H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) ∘ₗ
          (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap
          = TensorProduct.map ((TensorProduct.rid R D).toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id ∘ₗ gMap := by
            have h := congrArg (fun f => f ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              gMap) hpt
            simpa only [coassoc_simps] using h
        _ = gMap := by
            rw [rid_counit_comul, TensorProduct.map_id, LinearMap.id_comp]
    rw [hR] at h2
    simpa only [γbar, coassoc_simps] using h2.symm
  -- Now prove `γ * γbar = 1` and `γbar * γ = 1` in `WithConv (D →ₗ[R] H)`!
  have hcan_γbar : coGaloisCan act ∘ₗ (TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)) = z := by
    rw [← hgMap_eq]; exact hgMap_can
  have hlr : WithConv.toConv γ * WithConv.toConv γbar = 1 := by
    apply WithConv.ext
    ext d
    have hz1 := congrArg ((TensorProduct.lid R H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) γ) (LinearMap.congr_fun hcan_γbar d)
    have hL :
        ((TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R)) γ)
          ((coGaloisCan act ∘ₗ (TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R))) d) =
        (WithConv.toConv γ * WithConv.toConv γbar).ofConv d := by
      have hγact : γ ∘ₗ act = LinearMap.mul' R H ∘ₗ TensorProduct.map γ LinearMap.id := by
        apply TensorProduct.ext'; intro x h; exact hγ x h
      have hlin :
          (TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R)) γ ∘ₗ
            coGaloisCan act ∘ₗ TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R) =
          (WithConv.toConv γ * WithConv.toConv γbar).ofConv := by
        have hpt :
            (TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R))
              (LinearMap.mul' R H ∘ₗ TensorProduct.map γ LinearMap.id) ∘ₗ
            (TensorProduct.assoc R D D H).toLinearMap =
            LinearMap.mul' R H ∘ₗ TensorProduct.map
              (γ ∘ₗ (TensorProduct.lid R D).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) LinearMap.id := by
          apply TensorProduct.ext'
          intro dd h
          refine TensorProduct.induction_on dd (by simp) (fun d₁ d₂ => ?_) (fun a b ha hb => by
            simp only [TensorProduct.add_tmul, map_add, ha, hb])
          simp
        calc
          (TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R)) γ ∘ₗ
              coGaloisCan act ∘ₗ TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)
            = (TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R))
                (γ ∘ₗ act) ∘ₗ
              (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) γbar ∘ₗ Coalgebra.comul (R := R) := by
              simp only [coGaloisCan, coassoc_simps]
          _ = (TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R))
                (LinearMap.mul' R H ∘ₗ TensorProduct.map γ LinearMap.id) ∘ₗ
              (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) γbar ∘ₗ Coalgebra.comul (R := R) := by
              rw [hγact]
          _ = LinearMap.mul' R H ∘ₗ TensorProduct.map
                (γ ∘ₗ (TensorProduct.lid R D).toLinearMap ∘ₗ
                  TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ
                  Coalgebra.comul (R := R)) γbar ∘ₗ Coalgebra.comul (R := R) := by
              have h := congrArg (fun f => f ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) γbar ∘ₗ
                Coalgebra.comul (R := R)) hpt
              simpa only [coassoc_simps] using h
          _ = (WithConv.toConv γ * WithConv.toConv γbar).ofConv := by
              rw [lid_counit_comul, LinearMap.comp_id]; rfl
      exact LinearMap.congr_fun hlin d
    have hR :
        ((TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R)) γ) (z d) =
        (1 : WithConv (D →ₗ[R] H)).ofConv d := by
      have hγσ : ∀ c : C, γ (σ c) = Algebra.linearMap R H (Coalgebra.counit (R := R) c) := by
        intro c
        dsimp only [γ, σ]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        change (TensorProduct.lid R H)
          ((TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) (Φ (Φ.symm (c ⊗ₜ[R] (1 : H))))) = _
        rw [Φ.apply_symm_apply]
        simp [Algebra.algebraMap_eq_smul_one]
      change ((TensorProduct.lid R H).toLinearMap ∘ₗ TensorProduct.map (Coalgebra.counit (R := R)) γ) (z d) =
        Algebra.linearMap R H (Coalgebra.counit (R := R) d)
      dsimp only [z]
      simp only [LinearMap.comp_apply]
      rw [← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        pi_toLinearMap_apply, hγσ, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_smul, ← Finset.sum_smul]
      congr 1
      have hπe := fun a => LinearMap.congr_fun π.counit_comp a
      simp only [LinearMap.comp_apply, pi_toLinearMap_apply] at hπe
      calc
        ∑ i ∈ (ℛ R d).index,
            Coalgebra.counit (R := R) ((ℛ R d).left i) *
              Coalgebra.counit (R := R) (π ((ℛ R d).right i))
          = ∑ i ∈ (ℛ R d).index,
              Coalgebra.counit (R := R) ((ℛ R d).left i) *
                Coalgebra.counit (R := R) ((ℛ R d).right i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hπe]
        _ = Coalgebra.counit (R := R)
              (∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).left i) • (ℛ R d).right i) := by
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = Coalgebra.counit (R := R) d := by rw [repr_sum_left_counit (R := R) d]
    rw [← hL, hz1, hR]
  have hrl : WithConv.toConv γbar * WithConv.toConv γ = 1 := by
    apply WithConv.ext
    ext d
    have hrecon : act ∘ₗ TensorProduct.map (σ ∘ₗ π.toLinearMap) γ ∘ₗ Coalgebra.comul (R := R) =
        LinearMap.id := by
      have hact_Φs : act ∘ₗ TensorProduct.map σ LinearMap.id = Φ.symm.toLinearMap := by
        apply TensorProduct.ext'; intro c h; exact (hΦs_act c h).symm
      calc
        act ∘ₗ TensorProduct.map (σ ∘ₗ π.toLinearMap) γ ∘ₗ Coalgebra.comul (R := R)
          = (act ∘ₗ TensorProduct.map σ LinearMap.id) ∘ₗ
              (TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)) := by
            simp only [coassoc_simps]
        _ = Φ.symm.toLinearMap ∘ₗ Φ.toLinearMap := by rw [hact_Φs, ← hΦ_eq]
        _ = LinearMap.id := LinearMap.ext fun x => Φ.symm_apply_apply x
    have hcan_eq :
        coGaloisCan act ((TensorProduct.map LinearMap.id
          (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ Coalgebra.comul (R := R)) d) =
        coGaloisCan act (d ⊗ₜ[R] (1 : H)) := by
      have hlin :
          coGaloisCan act ∘ₗ
            TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
            Coalgebra.comul (R := R) =
          Coalgebra.comul (R := R) := by
        have hstep1 :
            coGaloisCan act ∘ₗ
              TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
              Coalgebra.comul (R := R) =
            TensorProduct.map LinearMap.id act ∘ₗ
              (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
              TensorProduct.map (coGaloisCan act ∘ₗ
                TensorProduct.map LinearMap.id γbar ∘ₗ Coalgebra.comul (R := R)) γ ∘ₗ
              Coalgebra.comul (R := R) := by
          have hpt :
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R H)) ∘ₗ
                (TensorProduct.assoc R D D (H ⊗[R] H)).toLinearMap =
              TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map act LinearMap.id) ∘ₗ
                (TensorProduct.assoc R D (D ⊗[R] H) H).toLinearMap ∘ₗ
                TensorProduct.map (TensorProduct.assoc R D D H).toLinearMap LinearMap.id ∘ₗ
                (TensorProduct.assoc R (D ⊗[R] D) H H).symm.toLinearMap := by
            apply TensorProduct.ext'
            intro a b
            refine TensorProduct.induction_on a (by simp) (fun d₁ d₂ => ?_) (fun x y hx hy => by
              simp only [TensorProduct.add_tmul, map_add, hx, hy])
            refine TensorProduct.induction_on b (by simp) (fun h₁ h₂ => ?_) (fun x y hx hy => by
              simp only [TensorProduct.tmul_add, map_add, hx, hy])
            simp [hact.2.1]
          have hc := congrArg (fun f => f ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) (TensorProduct.map γbar γ ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R)) hpt
          simpa only [coGaloisCan, LinearMap.convMul_def, WithConv.ofConv_toConv, coassoc_simps] using hc
        rw [hstep1, hcan_γbar]
        calc
          TensorProduct.map LinearMap.id act ∘ₗ (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
              TensorProduct.map z γ ∘ₗ Coalgebra.comul (R := R)
            = TensorProduct.map LinearMap.id (act ∘ₗ TensorProduct.map (σ ∘ₗ π.toLinearMap) γ ∘ₗ
                Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
              simp only [z, coassoc_simps]
          _ = Coalgebra.comul (R := R) := by
              rw [hrecon, TensorProduct.map_id, LinearMap.id_comp]
      have hd := LinearMap.congr_fun hlin d
      change (coGaloisCan act ∘ₗ TensorProduct.map LinearMap.id
        (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ Coalgebra.comul (R := R)) d = _
      rw [hd]
      unfold coGaloisCan
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [← (ℛ R d).eq]
      simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, hact.1]
    have hinj := hgal.2.1 hcan_eq
    have happ := congrArg ((TensorProduct.lid R H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) hinj
    have hL :
        ((TensorProduct.lid R H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id)
          ((TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
            Coalgebra.comul (R := R)) d) =
        (WithConv.toConv γbar * WithConv.toConv γ).ofConv d := by
      have hlin :
          (TensorProduct.lid R H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ
            TensorProduct.map LinearMap.id (WithConv.toConv γbar * WithConv.toConv γ).ofConv ∘ₗ
            Coalgebra.comul (R := R) =
          (WithConv.toConv γbar * WithConv.toConv γ).ofConv := by
        ext x
        simp only [LinearMap.comp_apply]
        rw [← (ℛ R x).eq]
        simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul]
        rw [← Finset.sum_congr rfl (fun i _ => map_smul (WithConv.toConv γbar * WithConv.toConv γ).ofConv _ _),
          ← map_sum, repr_sum_left_counit (R := R) x]
      exact LinearMap.congr_fun hlin d
    rw [hL] at happ
    change (WithConv.toConv γbar * WithConv.toConv γ).ofConv d =
      Algebra.linearMap R H (Coalgebra.counit (R := R) d)
    simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one] using happ
  refine ⟨γ, hγ, ⟨⟨WithConv.toConv γ, WithConv.toConv γbar, hlr, hrl⟩, rfl⟩⟩

end CleftAndGalois


section CrossedToCleft

variable {R C D H : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]
  [Ring H] [HopfAlgebra R H]

omit [Coalgebra R C] in
/-- Explicit evaluation of `crossedAssemble` on pure tensors. -/
private lemma crossedAssemble_tmul (c₁ c₂ : C) (k p₁ p₂ h₁ h₂ : H) :
    crossedAssemble R C H ((c₁ ⊗ₜ[R] (k ⊗ₜ[R] c₂)) ⊗ₜ[R] ((p₁ ⊗ₜ[R] p₂) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂))) =
      (c₁ ⊗ₜ[R] (k * (p₁ * h₁))) ⊗ₜ[R] (c₂ ⊗ₜ[R] (p₂ * h₂)) := by
  simp [crossedAssemble, Algebra.TensorProduct.tmul_mul_tmul]

/-- `(1) ⟹ (2)`: Every cocycle crossed coproduct coextension is cleft. -/
private lemma crossed_coproduct_to_cleft {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hcross : IsCrossedCoproductCoext act π) :
    IsCleftCoext act := by
  rcases hcross with ⟨β, ψ, Φ, hβ, hψ, hcomul, hcounit, hactΦ, _⟩
  rcases hψ with ⟨⟨uψ, huψ⟩, hψ_lid, _⟩
  let ψbar : C →ₗ[R] H ⊗[R] H := (↑uψ⁻¹ : WithConv (C →ₗ[R] H ⊗[R] H)).ofConv
  have hrl_ψ : WithConv.toConv ψbar * WithConv.toConv ψ = 1 := by
    rw [← huψ]; exact uψ.inv_mul
  -- Define γ₀(c ⊗ h) = ε_C(c) • h, α(c) = ∑ S(ψbar(c)⁽¹⁾) * ψbar(c)⁽²⁾, γbar₀(c ⊗ h) = S(h) * α(c)
  let γ₀ : C ⊗[R] H →ₗ[R] H :=
    (TensorProduct.lid R H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id
  let α : C →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id ∘ₗ ψbar
  let γbar₀ : C ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map (HopfAlgebra.antipode R) α ∘ₗ
      (TensorProduct.comm R C H).toLinearMap
  let γ : D →ₗ[R] H := γ₀ ∘ₗ Φ.toLinearMap
  let γbar : D →ₗ[R] H := γbar₀ ∘ₗ Φ.toLinearMap
  -- Right H-linearity of γ
  have hγ : ∀ (d : D) (h : H), γ (act (d ⊗ₜ[R] h)) = γ d * h := by
    intro d h
    dsimp only [γ, γ₀]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hactΦ, tensorRightAct]
    refine TensorProduct.induction_on (Φ d) (by simp) (fun c k => ?_) (fun a b ha hb => by
      simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb])
    simp
  -- Helper: evaluate `(f ∘ Φ) * (g ∘ Φ)` via `crossedComul β ψ`
  have hconv_Phi : ∀ (f g : C ⊗[R] H →ₗ[R] H) (x : C ⊗[R] H),
      (WithConv.toConv (f ∘ₗ Φ.toLinearMap) * WithConv.toConv (g ∘ₗ Φ.toLinearMap)).ofConv (Φ.symm x) =
      (LinearMap.mul' R H ∘ₗ TensorProduct.map f g ∘ₗ crossedComul β ψ) x := by
    intro f g x
    have hlin :
        (WithConv.toConv (f ∘ₗ Φ.toLinearMap) * WithConv.toConv (g ∘ₗ Φ.toLinearMap)).ofConv =
        LinearMap.mul' R H ∘ₗ TensorProduct.map f g ∘ₗ crossedComul β ψ ∘ₗ Φ.toLinearMap := by
      calc
        (WithConv.toConv (f ∘ₗ Φ.toLinearMap) * WithConv.toConv (g ∘ₗ Φ.toLinearMap)).ofConv
          = LinearMap.mul' R H ∘ₗ TensorProduct.map f g ∘ₗ
              (TensorProduct.map Φ.toLinearMap Φ.toLinearMap ∘ₗ Coalgebra.comul (R := R)) := by
            simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, coassoc_simps]
        _ = LinearMap.mul' R H ∘ₗ TensorProduct.map f g ∘ₗ crossedComul β ψ ∘ₗ Φ.toLinearMap := by
            rw [hcomul]
    have hx := LinearMap.congr_fun hlin (Φ.symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Φ.apply_symm_apply] using hx
  -- Helper: `(id ⊗ γ₀) ∘ crossedComul β ψ` collapses `β` using right normalization `hβ.2`
  let T : (C ⊗[R] (H ⊗[R] H)) ⊗[R] (H ⊗[R] H) →ₗ[R] (C ⊗[R] H) ⊗[R] H :=
    (TensorProduct.assoc R C H H).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.mul' R (H ⊗[R] H)) ∘ₗ
      (TensorProduct.assoc R C (H ⊗[R] H) (H ⊗[R] H)).toLinearMap
  have hT_tmul : ∀ (c : C) (p₁ p₂ h₁ h₂ : H),
      T ((c ⊗ₜ[R] (p₁ ⊗ₜ[R] p₂)) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)) =
        (c ⊗ₜ[R] (p₁ * h₁)) ⊗ₜ[R] (p₂ * h₂) := by
    intro c p₁ p₂ h₁ h₂
    simp [T, Algebra.TensorProduct.tmul_mul_tmul]
  have h_id_γ₀ :
      TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedComul β ψ =
      T ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id ψ ∘ₗ Coalgebra.comul (R := R))
        (Coalgebra.comul (R := R)) := by
    let Q_map : (C ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) →ₗ[R] (C ⊗[R] H) ⊗[R] H :=
      (TensorProduct.assoc R C H H).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (TensorProduct.map (LinearMap.mul' R H) LinearMap.id ∘ₗ
            (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (LinearMap.mul' R (H ⊗[R] H))) ∘ₗ
        (TensorProduct.assoc R C H ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))).toLinearMap
    have hfactor :
        TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedAssemble R C H =
        Q_map ∘ₗ
          TensorProduct.map
            (TensorProduct.map LinearMap.id
              ((TensorProduct.rid R H).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))))
            LinearMap.id := by
      apply TensorProduct.ext'
      intro a b
      refine TensorProduct.induction_on a (by simp) (fun c₁ kc₂ => ?_) (fun x y hx hy => by
        simp only [TensorProduct.add_tmul, map_add, hx, hy])
      refine TensorProduct.induction_on kc₂ (by simp) (fun k c₂ => ?_) (fun x y hx hy => by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy])
      refine TensorProduct.induction_on b (by simp) (fun pp hh => ?_) (fun x y hx hy => by
        simp only [TensorProduct.tmul_add, map_add, hx, hy])
      refine TensorProduct.induction_on pp (by simp) (fun p₁ p₂ => ?_) (fun x y hx hy => by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy])
      refine TensorProduct.induction_on hh (by simp) (fun h₁ h₂ => ?_) (fun x y hx hy => by
        simp only [TensorProduct.tmul_add, map_add, hx, hy])
      simp [crossedAssemble_tmul, Q_map, γ₀, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
    -- Now compose `hfactor` with the input of `crossedComul β ψ` and use `hβ.2` and `rid_counit_comul`!
    apply TensorProduct.ext'
    intro c h
    have hcomp := LinearMap.congr_fun
      (congrArg (fun f => f ∘ₗ
        TensorProduct.map
          (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
          (TensorProduct.map ψ (Coalgebra.comul (R := R))) ∘ₗ
        (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) hfactor) (c ⊗ₜ[R] h)
    have hβ_red :
        TensorProduct.map LinearMap.id
            ((TensorProduct.rid R H).toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))) ∘ₗ
          TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R) =
        TensorProduct.map LinearMap.id (Algebra.linearMap R H) ∘ₗ
          (TensorProduct.rid R C).symm.toLinearMap := by
      have h1 :
          TensorProduct.map LinearMap.id
              ((TensorProduct.rid R H).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ β) ∘ₗ
            Coalgebra.comul (R := R) =
          TensorProduct.map LinearMap.id (Algebra.linearMap R H) ∘ₗ
            (TensorProduct.rid R C).symm.toLinearMap := by
        rw [hβ.2]
        ext x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply]
        rw [← (ℛ R x).eq, map_sum]
        calc
          ∑ i ∈ (ℛ R x).index,
              (TensorProduct.map LinearMap.id (Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)))
                ((ℛ R x).left i ⊗ₜ[R] (ℛ R x).right i)
            = (∑ i ∈ (ℛ R x).index, Coalgebra.counit (R := R) ((ℛ R x).right i) • (ℛ R x).left i) ⊗ₜ[R]
                (1 : H) := by
              simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
                Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
                TensorProduct.sum_tmul, TensorProduct.smul_tmul']
          _ = x ⊗ₜ[R] (1 : H) := by rw [repr_sum_right_counit (R := R) x]
          _ = (TensorProduct.map LinearMap.id (Algebra.linearMap R H)) (x ⊗ₜ[R] (1 : R)) := by
              simp [Algebra.algebraMap_eq_smul_one]
      calc
        TensorProduct.map LinearMap.id
              ((TensorProduct.rid R H).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))) ∘ₗ
            TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R)
          = TensorProduct.map LinearMap.id
              ((TensorProduct.rid R H).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ β) ∘ₗ
            Coalgebra.comul (R := R) := by simp only [coassoc_simps]
        _ = TensorProduct.map LinearMap.id (Algebra.linearMap R H) ∘ₗ
              (TensorProduct.rid R C).symm.toLinearMap := h1
    change (TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedComul β ψ) (c ⊗ₜ[R] h) = _
    have hL :
        (TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedComul β ψ) (c ⊗ₜ[R] h) =
        ((TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedAssemble R C H) ∘ₗ
          TensorProduct.map
            (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
            (TensorProduct.map ψ (Coalgebra.comul (R := R))) ∘ₗ
          (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) (c ⊗ₜ[R] h) := rfl
    rw [hL, hcomp]
    -- Rewrite the inner `(id ⊗ (rid ∘ (id ⊗ ε) ∘ β)) ∘ comul` using `hβ_red`
    have hstep :
        (TensorProduct.map
            (TensorProduct.map LinearMap.id
              ((TensorProduct.rid R H).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (Coalgebra.counit (R := R))))
            LinearMap.id ∘ₗ
          TensorProduct.map
            (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
            (TensorProduct.map ψ (Coalgebra.comul (R := R) (A := H)))) =
        TensorProduct.map
          (TensorProduct.map LinearMap.id (Algebra.linearMap R H) ∘ₗ (TensorProduct.rid R C).symm.toLinearMap)
          (TensorProduct.map ψ (Coalgebra.comul (R := R))) := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      exact LinearMap.congr_fun hβ_red a
    have hstep_app := congrArg (fun f =>
Q_map
        (f (((TensorProduct.assoc R C C H).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) (c ⊗ₜ[R] h)))) hstep
    simp only [LinearMap.comp_apply] at hstep_app ⊢
    rw [hstep_app]
    -- Now both sides apply `Δ_C c` and `Δ_H h` and `ψ`!
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    rw [← (ℛ R c).eq]
    simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      TensorProduct.rid_symm_apply, Algebra.linearMap_apply, map_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine TensorProduct.induction_on (ψ ((ℛ R c).right i)) (by simp) (fun p₁ p₂ => ?_) (fun u v hu hv => by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hu, hv])
    rw [← (ℛ R h).eq]
    simp only [TensorProduct.tmul_sum, map_sum, hT_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Q_map, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  -- Step 1: Prove `WithConv.toConv γbar * WithConv.toConv γ = 1`
  have hrl : WithConv.toConv γbar * WithConv.toConv γ = 1 := by
    apply WithConv.ext
    ext d
    have hΦd : d = Φ.symm (Φ d) := (Φ.symm_apply_apply d).symm
    rw [hΦd]
    refine TensorProduct.induction_on (Φ d) (by simp) (fun c h => ?_) (fun a b ha hb => by
      simp only [map_add, ha, hb])
    rw [hconv_Phi γbar₀ γ₀ (c ⊗ₜ[R] h)]
    have hcomp1 :
        (LinearMap.mul' R H ∘ₗ TensorProduct.map γbar₀ γ₀ ∘ₗ crossedComul β ψ) (c ⊗ₜ[R] h) =
        (LinearMap.mul' R H ∘ₗ TensorProduct.map γbar₀ (LinearMap.id : H →ₗ[R] H))
          ((TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedComul β ψ) (c ⊗ₜ[R] h)) := by
      simp only [LinearMap.comp_apply]
      congr 1
      have hmt : TensorProduct.map γbar₀ γ₀ =
          TensorProduct.map γbar₀ (LinearMap.id : H →ₗ[R] H) ∘ₗ
            TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ := by
        apply TensorProduct.ext'; intro a b; simp
      rw [hmt]; rfl
    rw [hcomp1, h_id_γ₀]
    -- Define M : (H ⊗ H) →ₗ[R] H, a ⊗ b ↦ S(a) * b
    let M : H ⊗[R] H →ₗ[R] H :=
      LinearMap.mul' R H ∘ₗ TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id
    have hstep :
        (LinearMap.mul' R H ∘ₗ TensorProduct.map γbar₀ (LinearMap.id : H →ₗ[R] H))
          ((T ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id ψ ∘ₗ Coalgebra.comul (R := R))
            (Coalgebra.comul (R := R))) (c ⊗ₜ[R] h)) =
        ∑ j ∈ (ℛ R h).index,
          HopfAlgebra.antipode R ((ℛ R h).left j) *
            M ((WithConv.toConv ψbar * WithConv.toConv ψ).ofConv c) *
            (ℛ R h).right j := by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.convMul_def,
        WithConv.ofConv_toConv]
      rw [← (ℛ R c).eq, ← (ℛ R h).eq]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, TensorProduct.map_tmul,
        LinearMap.id_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine TensorProduct.induction_on (ψ ((ℛ R c).right i)) (by simp) (fun p₁ p₂ => ?_) (fun u v hu hv => by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, mul_add, add_mul, hu, hv])
      simp only [hT_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        γbar₀, α, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        HopfAlgebra.antipode_mul_antidistrib]
      refine TensorProduct.induction_on (ψbar ((ℛ R c).left i)) (by simp) (fun q₁ q₂ => ?_) (fun u v hu hv => by
        simp only [map_add, mul_add, add_mul, hu, hv])
      simp [M, Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    rw [hstep, hrl_ψ]
    change ∑ j ∈ (ℛ R h).index,
      HopfAlgebra.antipode R ((ℛ R h).left j) *
        M (Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) c)) *
        (ℛ R h).right j =
      Algebra.linearMap R H (Coalgebra.counit (R := R) (Φ.symm (c ⊗ₜ[R] h)))
    have hM1 : M (Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) c)) =
        Coalgebra.counit (R := R) c • (1 : H) := by
      simp only [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul]
      congr 1
      change M ((1 : H) ⊗ₜ[R] (1 : H)) = 1
      simp [M]
    rw [hM1]
    have hε : Coalgebra.counit (R := R) (Φ.symm (c ⊗ₜ[R] h)) =
        Coalgebra.counit (R := R) c * Coalgebra.counit (R := R) h := by
      have hc := LinearMap.congr_fun hcounit (Φ.symm (c ⊗ₜ[R] h))
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Φ.apply_symm_apply, crossedCounit,
        TensorProduct.map_tmul, LinearMap.mul'_apply] using hc.symm
    rw [hε]
    calc
      ∑ j ∈ (ℛ R h).index,
          HopfAlgebra.antipode R ((ℛ R h).left j) * (Coalgebra.counit (R := R) c • (1 : H)) *
            (ℛ R h).right j
        = Coalgebra.counit (R := R) c •
            ∑ j ∈ (ℛ R h).index, HopfAlgebra.antipode R ((ℛ R h).left j) * (ℛ R h).right j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      _ = Coalgebra.counit (R := R) c • (Coalgebra.counit (R := R) h • (1 : H)) := by
          rw [HopfAlgebra.sum_antipode_mul_eq_smul (ℛ R h)]
      _ = Algebra.linearMap R H (Coalgebra.counit (R := R) c * Coalgebra.counit (R := R) h) := by
          rw [smul_smul, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  -- Step 2: Deduce `g := γ * γbar = 1` from `γbar * γ = 1`!
  let g : WithConv (D →ₗ[R] H) := WithConv.toConv γ * WithConv.toConv γbar
  have hg_act : ∀ (c : C) (h : H),
      g.ofConv (Φ.symm (c ⊗ₜ[R] h)) =
        Coalgebra.counit (R := R) h • g.ofConv (Φ.symm (c ⊗ₜ[R] (1 : H))) := by
    intro c h
    dsimp only [g]
    rw [hconv_Phi γ₀ γbar₀ (c ⊗ₜ[R] h), hconv_Phi γ₀ γbar₀ (c ⊗ₜ[R] (1 : H))]
    simp only [crossedComul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [← (ℛ R c).eq]
    simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine TensorProduct.induction_on ((TensorProduct.map LinearMap.id β) (Coalgebra.comul (R := R) ((ℛ R c).left i)))
      (by simp) (fun c₁ kc₂ => ?_) (fun u v hu hv => by
        simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv])
    refine TensorProduct.induction_on kc₂ (by simp) (fun k c₂ => ?_) (fun u v hu hv => by
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, smul_add, hu, hv])
    refine TensorProduct.induction_on (ψ ((ℛ R c).right i)) (by simp) (fun p₁ p₂ => ?_) (fun u v hu hv => by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, smul_add, hu, hv])
    rw [← (ℛ R h).eq, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp only [TensorProduct.tmul_sum, map_sum, crossedAssemble_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, γ₀, γbar₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, TensorProduct.comm_tmul, HopfAlgebra.antipode_mul_antidistrib,
      mul_one]
    calc
      ∑ j ∈ (ℛ R h).index,
          (Coalgebra.counit (R := R) c₁ • (k * (p₁ * (ℛ R h).left j))) *
            (HopfAlgebra.antipode R ((ℛ R h).right j) * HopfAlgebra.antipode R p₂ * α c₂)
        = (Coalgebra.counit (R := R) c₁ • (k * p₁)) *
            (∑ j ∈ (ℛ R h).index, (ℛ R h).left j * HopfAlgebra.antipode R ((ℛ R h).right j)) *
            (HopfAlgebra.antipode R p₂ * α c₂) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [smul_mul_assoc, mul_assoc]
      _ = Coalgebra.counit (R := R) h •
            ((Coalgebra.counit (R := R) c₁ • (k * p₁)) * (HopfAlgebra.antipode R p₂ * α c₂)) := by
          rw [HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R h)]
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
  have hg_mul_γ : g * WithConv.toConv γ = WithConv.toConv γ := by
    calc
      g * WithConv.toConv γ = WithConv.toConv γ * (WithConv.toConv γbar * WithConv.toConv γ) := by
        simp only [g, mul_assoc]
      _ = WithConv.toConv γ := by rw [hrl, mul_one]
  have hg_one : ∀ c : C, g.ofConv (Φ.symm (c ⊗ₜ[R] (1 : H))) = Coalgebra.counit (R := R) c • (1 : H) := by
    intro c
    have h1 := congrArg (fun f : WithConv (D →ₗ[R] H) => f.ofConv (Φ.symm (c ⊗ₜ[R] (1 : H)))) hg_mul_γ
    have hL :
        (g * WithConv.toConv γ).ofConv (Φ.symm (c ⊗ₜ[R] (1 : H))) =
        g.ofConv (Φ.symm (c ⊗ₜ[R] (1 : H))) := by
      have hg_eq : g.ofConv = (g.ofConv ∘ₗ Φ.symm.toLinearMap) ∘ₗ Φ.toLinearMap := by
        ext x; simp [Φ.symm_apply_apply]
      have hconv_g :
          (g * WithConv.toConv γ).ofConv (Φ.symm (c ⊗ₜ[R] (1 : H))) =
          (LinearMap.mul' R H ∘ₗ TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) γ₀ ∘ₗ
            crossedComul β ψ) (c ⊗ₜ[R] (1 : H)) := by
        have h := hconv_Phi (g.ofConv ∘ₗ Φ.symm.toLinearMap) γ₀ (c ⊗ₜ[R] (1 : H))
        have hg' : WithConv.toConv ((g.ofConv ∘ₗ Φ.symm.toLinearMap) ∘ₗ Φ.toLinearMap) = g := by
          apply WithConv.ext; exact hg_eq.symm
        simpa only [hg'] using h
      rw [hconv_g]
      have hcomp2 :
          (LinearMap.mul' R H ∘ₗ TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) γ₀ ∘ₗ
            crossedComul β ψ) (c ⊗ₜ[R] (1 : H)) =
          (LinearMap.mul' R H ∘ₗ TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) (LinearMap.id : H →ₗ[R] H))
            ((TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ ∘ₗ crossedComul β ψ)
              (c ⊗ₜ[R] (1 : H))) := by
        simp only [LinearMap.comp_apply]
        congr 1
        have hmt : TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) γ₀ =
            TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) (LinearMap.id : H →ₗ[R] H) ∘ₗ
              TensorProduct.map (LinearMap.id : C ⊗[R] H →ₗ[R] C ⊗[R] H) γ₀ := by
          apply TensorProduct.ext'; intro a b; simp
        rw [hmt]; rfl
      rw [hcomp2, h_id_γ₀]
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      rw [← (ℛ R c).eq]
      simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
      have hsum_step :
          ∑ i ∈ (ℛ R c).index,
            (LinearMap.mul' R H ∘ₗ TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) (LinearMap.id : H →ₗ[R] H))
              (T (((ℛ R c).left i ⊗ₜ[R] ψ ((ℛ R c).right i)) ⊗ₜ[R] ((1 : H) ⊗ₜ[R] (1 : H)))) =
          ∑ i ∈ (ℛ R c).index,
            Coalgebra.counit (R := R) ((ℛ R c).right i) •
              g.ofConv (Φ.symm ((ℛ R c).left i ⊗ₜ[R] (1 : H))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hψi :
            ((TensorProduct.lid R H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) (ψ ((ℛ R c).right i)) =
            Coalgebra.counit (R := R) ((ℛ R c).right i) • (1 : H) := by
          have h := LinearMap.congr_fun hψ_lid ((ℛ R c).right i)
          simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using h
        have hpt_ψ : ∀ x : H ⊗[R] H,
            (LinearMap.mul' R H ∘ₗ TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) (LinearMap.id : H →ₗ[R] H))
              (T (((ℛ R c).left i ⊗ₜ[R] x) ⊗ₜ[R] ((1 : H) ⊗ₜ[R] (1 : H)))) =
            g.ofConv (Φ.symm ((ℛ R c).left i ⊗ₜ[R] (1 : H))) *
              ((TensorProduct.lid R H).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id) x := by
          intro x
          refine TensorProduct.induction_on x (by simp) (fun p₁ p₂ => ?_) (fun u v hu hv => by
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, mul_add, hu, hv])
          simp only [hT_tmul, mul_one, LinearMap.comp_apply, TensorProduct.map_tmul,
            LinearMap.id_apply, LinearEquiv.coe_coe, LinearMap.mul'_apply, TensorProduct.lid_tmul]
          rw [hg_act, smul_mul_assoc, mul_smul_comm]
        rw [hpt_ψ (ψ ((ℛ R c).right i)), hψi, mul_smul_comm, mul_one]
      have hsum_step' :
          ∑ i ∈ (ℛ R c).index,
            (LinearMap.mul' R H) ((TensorProduct.map (g.ofConv ∘ₗ Φ.symm.toLinearMap) (LinearMap.id : H →ₗ[R] H))
              (T (((ℛ R c).left i ⊗ₜ[R] ψ ((ℛ R c).right i)) ⊗ₜ[R] ((1 : H) ⊗ₜ[R] (1 : H))))) =
          ∑ i ∈ (ℛ R c).index,
            Coalgebra.counit (R := R) ((ℛ R c).right i) •
              g.ofConv (Φ.symm ((ℛ R c).left i ⊗ₜ[R] (1 : H))) := hsum_step
      rw [hsum_step']
      calc
        ∑ i ∈ (ℛ R c).index,
            Coalgebra.counit (R := R) ((ℛ R c).right i) •
              g.ofConv (Φ.symm ((ℛ R c).left i ⊗ₜ[R] (1 : H)))
          = g.ofConv (Φ.symm ((∑ i ∈ (ℛ R c).index,
              Coalgebra.counit (R := R) ((ℛ R c).right i) • (ℛ R c).left i) ⊗ₜ[R] (1 : H))) := by
            simp only [TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← TensorProduct.smul_tmul', map_smul, map_smul]
        _ = g.ofConv (Φ.symm (c ⊗ₜ[R] (1 : H))) := by rw [repr_sum_right_counit (R := R) c]
    rw [hL] at h1
    simpa only [γ, γ₀, LinearMap.comp_apply, LinearEquiv.coe_coe, Φ.apply_symm_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul] using h1
  have hlr : WithConv.toConv γ * WithConv.toConv γbar = 1 := by
    apply WithConv.ext
    ext d
    have hΦd : d = Φ.symm (Φ d) := (Φ.symm_apply_apply d).symm
    rw [hΦd]
    refine TensorProduct.induction_on (Φ d) (by simp) (fun c h => ?_) (fun a b ha hb => by
      simp only [map_add, ha, hb])
    change g.ofConv (Φ.symm (c ⊗ₜ[R] h)) =
      Algebra.linearMap R H (Coalgebra.counit (R := R) (Φ.symm (c ⊗ₜ[R] h)))
    rw [hg_act, hg_one, smul_smul, mul_comm]
    have hε : Coalgebra.counit (R := R) (Φ.symm (c ⊗ₜ[R] h)) =
        Coalgebra.counit (R := R) c * Coalgebra.counit (R := R) h := by
      have hc := LinearMap.congr_fun hcounit (Φ.symm (c ⊗ₜ[R] h))
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Φ.apply_symm_apply, crossedCounit,
        TensorProduct.map_tmul, LinearMap.mul'_apply] using hc.symm
    rw [hε, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  refine ⟨γ, hγ, ⟨⟨WithConv.toConv γ, WithConv.toConv γbar, hlr, hrl⟩, rfl⟩⟩

end CrossedToCleft


section CleftToCrossed

variable {R C D H : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]
  [Ring H] [HopfAlgebra R H]

/-- Helper: convolution product of `(f ∘ π)` and `(g ∘ π)` factors through `π` as `(f * g) ∘ π`. -/
private lemma convMul_comp_coalgHom {A : Type*} [Ring A] [Algebra R A]
    (π : D →ₗc[R] C) (f g : C →ₗ[R] A) :
    (WithConv.toConv (f ∘ₗ π.toLinearMap) * WithConv.toConv (g ∘ₗ π.toLinearMap)).ofConv =
    (WithConv.toConv f * WithConv.toConv g).ofConv ∘ₗ π.toLinearMap := by
  have hπc : Coalgebra.comul (R := R) ∘ₗ π.toLinearMap =
      TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ Coalgebra.comul (R := R) :=
    π.map_comp_comul.symm
  ext d
  simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun hπc d
  simp only [LinearMap.comp_apply] at h1
  rw [h1, ← (ℛ R d).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply]

/-- Helper: 4-fold comultiplication reassociation from `((d₁ ⊗ d₂) ⊗ (d₃ ⊗ d₄))` to `((d₁ ⊗ (d₂ ⊗ d₃)) ⊗ d₄)`. -/
private lemma comul4_reassoc (A : Type*) [AddCommGroup A] [Module R A] [Coalgebra R A] :
    TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
      Coalgebra.comul (R := R) =
    (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      (TensorProduct.assoc R A (A ⊗[R] A) A).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
        Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
      Coalgebra.comul (R := R) := by
  have hco := Coalgebra.coassoc (R := R) (A := A)
  simp only [LinearMap.lTensor_def, LinearMap.rTensor_def] at hco
  have hsym : (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => (TensorProduct.assoc R A A (A ⊗[R] A)).symm_apply_apply x
  -- Show `(assoc R A A (A ⊗ A)) ∘ LHS = (assoc R A A (A ⊗ A)) ∘ RHS`!
  have hmain :
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
        Coalgebra.comul (R := R) =
      TensorProduct.map LinearMap.id (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (TensorProduct.assoc R A (A ⊗[R] A) A).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
        Coalgebra.comul (R := R) := by
    have hL :
        (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
          Coalgebra.comul (R := R) =
        TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
      calc
        (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
            Coalgebra.comul (R := R)
          = TensorProduct.map (LinearMap.id : A →ₗ[R] A)
              (TensorProduct.map (LinearMap.id : A →ₗ[R] A) (Coalgebra.comul (R := R))) ∘ₗ
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)) := by
            ext x
            simp only [LinearMap.comp_apply]
            rw [← (ℛ R x).eq]
            simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← (ℛ R ((ℛ R x).left i)).eq]
            simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
              TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        _ = TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
            rw [hco]
            ext x
            simp only [LinearMap.comp_apply]
            rw [← (ℛ R x).eq]
            simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    have hR :
        TensorProduct.map LinearMap.id (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (TensorProduct.assoc R A (A ⊗[R] A) A).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
          Coalgebra.comul (R := R) =
        TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
      calc
        TensorProduct.map LinearMap.id (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            (TensorProduct.assoc R A (A ⊗[R] A) A).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)
          = TensorProduct.map (LinearMap.id : A →ₗ[R] A)
              ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
                TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) ∘ₗ
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)) := by
            ext x
            simp only [LinearMap.comp_apply]
            rw [← (ℛ R x).eq]
            simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← (ℛ R ((ℛ R x).left i)).eq]
            simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
              TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        _ = TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
            rw [hco]
            ext x
            simp only [LinearMap.comp_apply]
            rw [← (ℛ R x).eq]
            simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            exact LinearMap.congr_fun hco ((ℛ R x).right i)
    rw [hL, hR]
  have hfin := congrArg (fun f => (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ f) hmain
  have hfinL :
      (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
        ((TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
          Coalgebra.comul (R := R)) =
      TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
        Coalgebra.comul (R := R) := by
    calc
      (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
          ((TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
            Coalgebra.comul (R := R))
        = ((TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
            (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap) ∘ₗ
          (TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
            Coalgebra.comul (R := R)) := by simp only [LinearMap.comp_assoc]
      _ = TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A)) ∘ₗ
            Coalgebra.comul (R := R) := by rw [hsym, LinearMap.id_comp]
  rw [hfinL] at hfin
  simpa only [LinearMap.comp_assoc] using hfin

/-- `(2) ⟹ (1)`: Every cleft `H`-coextension is isomorphic to a cocycle crossed coproduct `C^ψ ⋊ H`. -/
private lemma cleft_to_crossed_coproduct {act : D ⊗[R] H →ₗ[R] D} {π : D →ₗc[R] C}
    (hact : IsRightHModCoalg act) (hπ : IsQuotientCoalg act π)
    (hcleft : IsCleftCoext act) :
    IsCrossedCoproductCoext act π := by
  rcases cleft_normalize hact hcleft with ⟨γ, γbar, hγ, hlr, hrl, hεγ, hεγbar⟩
  rcases cleft_data hact hπ γ γbar hγ hlr hrl with ⟨σ, Φ, hσ, hΦ, hΦs, hΦact, _⟩
  have hinv := cleft_inv_right_linear hact γ γbar hγ hrl hlr
  have hεγ_app : ∀ d : D, Coalgebra.counit (R := R) (γ d) = Coalgebra.counit (R := R) d :=
    fun d => LinearMap.congr_fun hεγ d
  have hεγbar_app : ∀ d : D, Coalgebra.counit (R := R) (γbar d) = Coalgebra.counit (R := R) d :=
    fun d => LinearMap.congr_fun hεγbar d
  have hεπ_app : ∀ d : D, Coalgebra.counit (R := R) (π d) = Coalgebra.counit (R := R) d :=
    fun d => LinearMap.congr_fun π.counit_comp d
  have hlr_app : ∀ d : D,
      ∑ i ∈ (ℛ R d).index, γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) =
      Coalgebra.counit (R := R) d • (1 : H) := by
    intro d
    have h := congrArg (fun f : WithConv (D →ₗ[R] H) => f.ofConv d) hlr
    rw [(ℛ R d).convMul_apply] at h
    simpa only [WithConv.ofConv_toConv, LinearMap.convOne_def, LinearMap.comp_apply,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using h
  -- 1. Construct weak left H-coaction `β : C →ₗ[R] H ⊗[R] C` from `β_D(d) = ∑ (γ d₁ * γbar d₃) ⊗ₜ π d₂`
  let β_core : (D ⊗[R] D) ⊗[R] D →ₗ[R] H ⊗[R] C :=
    TensorProduct.map (LinearMap.mul' R H) LinearMap.id ∘ₗ
      (TensorProduct.assoc R H H C).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.comm R C H).toLinearMap ∘ₗ
      (TensorProduct.assoc R H C H).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map γ π.toLinearMap) γbar
  have hβ_core_tmul : ∀ d₁ d₂ d₃ : D,
      β_core ((d₁ ⊗ₜ[R] d₂) ⊗ₜ[R] d₃) = (γ d₁ * γbar d₃) ⊗ₜ[R] π d₂ := by
    intro d₁ d₂ d₃; simp [β_core]
  let β_D : D →ₗ[R] H ⊗[R] C :=
    β_core ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)
  have hβD_act : ∀ (d : D) (h : H), β_D (act (d ⊗ₜ[R] h)) = Coalgebra.counit (R := R) h • β_D d := by
    intro d h
    dsimp only [β_D]
    simp only [LinearMap.comp_apply]
    rw [comul_act_repr hact d h, ← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ R ((ℛ R d).left i)).eq]
    simp only [TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
    calc
      ∑ j ∈ (ℛ R h).index,
          β_core (Coalgebra.comul (R := R) (act ((ℛ R d).left i ⊗ₜ[R] (ℛ R h).left j)) ⊗ₜ[R]
            act ((ℛ R d).right i ⊗ₜ[R] (ℛ R h).right j))
        = ∑ j ∈ (ℛ R h).index, ∑ a ∈ (ℛ R ((ℛ R d).left i)).index, ∑ b ∈ (ℛ R ((ℛ R h).left j)).index,
            (γ ((ℛ R ((ℛ R d).left i)).left a) *
              (Coalgebra.counit (R := R) ((ℛ R ((ℛ R h).left j)).right b) •
                (ℛ R ((ℛ R h).left j)).left b) *
              (HopfAlgebra.antipode R ((ℛ R h).right j) * γbar ((ℛ R d).right i))) ⊗ₜ[R]
            π ((ℛ R ((ℛ R d).left i)).right a) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [comul_act_repr hact ((ℛ R d).left i) ((ℛ R h).left j)]
          simp only [TensorProduct.sum_tmul, map_sum, hβ_core_tmul, hγ, hinv, pi_act hπ,
            TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_mul_assoc, mul_smul_comm,
            mul_assoc]
      _ = ∑ a ∈ (ℛ R ((ℛ R d).left i)).index,
            (γ ((ℛ R ((ℛ R d).left i)).left a) *
              (∑ j ∈ (ℛ R h).index, (ℛ R h).left j * HopfAlgebra.antipode R ((ℛ R h).right j)) *
              γbar ((ℛ R d).right i)) ⊗ₜ[R]
            π ((ℛ R ((ℛ R d).left i)).right a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hinner : ∀ j ∈ (ℛ R h).index,
              ∑ b ∈ (ℛ R ((ℛ R h).left j)).index,
                (γ ((ℛ R ((ℛ R d).left i)).left a) *
                  (Coalgebra.counit (R := R) ((ℛ R ((ℛ R h).left j)).right b) •
                    (ℛ R ((ℛ R h).left j)).left b) *
                  (HopfAlgebra.antipode R ((ℛ R h).right j) * γbar ((ℛ R d).right i))) ⊗ₜ[R]
                π ((ℛ R ((ℛ R d).left i)).right a) =
              (γ ((ℛ R ((ℛ R d).left i)).left a) * (ℛ R h).left j *
                (HopfAlgebra.antipode R ((ℛ R h).right j) * γbar ((ℛ R d).right i))) ⊗ₜ[R]
                π ((ℛ R ((ℛ R d).left i)).right a) := by
            intro j _
            rw [← TensorProduct.sum_tmul, ← Finset.sum_mul, ← Finset.mul_sum,
              repr_sum_right_counit (R := R) ((ℛ R h).left j)]
          rw [Finset.sum_congr rfl hinner, ← TensorProduct.sum_tmul, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
      _ = ∑ a ∈ (ℛ R ((ℛ R d).left i)).index,
            Coalgebra.counit (R := R) h •
              β_core (((ℛ R ((ℛ R d).left i)).left a ⊗ₜ[R] (ℛ R ((ℛ R d).left i)).right a) ⊗ₜ[R]
                (ℛ R d).right i) := by
          rw [HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R h)]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hβ_core_tmul, mul_smul_comm, smul_mul_assoc, mul_one, TensorProduct.smul_tmul']
  rcases factor_through_pi hπ β_D hβD_act with ⟨β, hβ_eq⟩
  -- 2. Construct co-2-cocycle `ψ` and its convolution inverse `ψbar` using `WithConv`!
  let A : WithConv (D →ₗ[R] H ⊗[R] H) :=
    WithConv.toConv (TensorProduct.map γ γ ∘ₗ Coalgebra.comul (R := R))
  let Abar : WithConv (D →ₗ[R] H ⊗[R] H) :=
    WithConv.toConv (TensorProduct.map γbar γbar ∘ₗ (TensorProduct.comm R D D).toLinearMap ∘ₗ
      Coalgebra.comul (R := R))
  let B : WithConv (D →ₗ[R] H ⊗[R] H) :=
    WithConv.toConv ((Bialgebra.comulAlgHom R H).toLinearMap ∘ₗ γbar)
  let Binv : WithConv (D →ₗ[R] H ⊗[R] H) :=
    WithConv.toConv ((Bialgebra.comulAlgHom R H).toLinearMap ∘ₗ γ)
  have hB_lr : B * Binv = 1 := by
    apply WithConv.ext
    change ((WithConv.toConv ((Bialgebra.comulAlgHom R H).toLinearMap ∘ₗ (WithConv.toConv γbar).ofConv) *
      WithConv.toConv ((Bialgebra.comulAlgHom R H).toLinearMap ∘ₗ (WithConv.toConv γ).ofConv)).ofConv) = _
    rw [← LinearMap.algHom_comp_convMul_distrib (Bialgebra.comulAlgHom R H) (WithConv.toConv γbar) (WithConv.toConv γ),
      hrl]
    ext d; simp [LinearMap.convOne_def]
  have hB_rl : Binv * B = 1 := by
    apply WithConv.ext
    change ((WithConv.toConv ((Bialgebra.comulAlgHom R H).toLinearMap ∘ₗ (WithConv.toConv γ).ofConv) *
      WithConv.toConv ((Bialgebra.comulAlgHom R H).toLinearMap ∘ₗ (WithConv.toConv γbar).ofConv)).ofConv) = _
    rw [← LinearMap.algHom_comp_convMul_distrib (Bialgebra.comulAlgHom R H) (WithConv.toConv γ) (WithConv.toConv γbar),
      hlr]
    ext d; simp [LinearMap.convOne_def]
  have hA_lr : A * Abar = 1 := by
    apply WithConv.ext
    let P_raw : (D ⊗[R] D) ⊗[R] (D ⊗[R] D) →ₗ[R] H ⊗[R] H :=
      LinearMap.mul' R (H ⊗[R] H) ∘ₗ
        TensorProduct.map (TensorProduct.map γ γ)
          (TensorProduct.map γbar γbar ∘ₗ (TensorProduct.comm R D D).toLinearMap)
    let P : (D ⊗[R] (D ⊗[R] D)) ⊗[R] D →ₗ[R] H ⊗[R] H :=
      TensorProduct.map (LinearMap.mul' R H) LinearMap.id ∘ₗ
        (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap ∘ₗ
        (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map γ (LinearMap.mul' R H ∘ₗ TensorProduct.map γ γbar)) γbar
    have hP_eq :
        P_raw ∘ₗ (TensorProduct.assoc R D D (D ⊗[R] D)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
          (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap = P := by
      apply TensorProduct.ext'
      intro a d₄
      refine TensorProduct.induction_on a (by simp) (fun d₁ d₂₃ => ?_) (fun u v hu hv => by
        simp only [TensorProduct.add_tmul, map_add, hu, hv])
      refine TensorProduct.induction_on d₂₃ (by simp) (fun d₂ d₃ => ?_) (fun u v hu hv => by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv])
      simp [P_raw, P, Algebra.TensorProduct.tmul_mul_tmul]
    have hAA : (A * Abar).ofConv =
        P ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R) := by
      have h1 : (A * Abar).ofConv =
          P_raw ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R) := by
        ext x
        simp only [A, Abar, P_raw, LinearMap.convMul_def, WithConv.ofConv_toConv,
          LinearMap.comp_apply]
        rw [← (ℛ R x).eq]
        simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply]
      rw [h1, comul4_reassoc (R := R) D, ← hP_eq]
      simp only [LinearMap.comp_assoc]
    rw [hAA]
    ext d
    change (P ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
      Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)) d =
      Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) d)
    simp only [LinearMap.comp_apply]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    have hinner : ∀ i ∈ (ℛ R d).index,
        P ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
          (Coalgebra.comul (R := R) ((ℛ R d).left i)) ⊗ₜ[R] (ℛ R d).right i) =
        (γ ((ℛ R d).left i) * γbar ((ℛ R d).right i)) ⊗ₜ[R] (1 : H) := by
      intro i _
      rw [← (ℛ R ((ℛ R d).left i)).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.sum_tmul]
      have h2 : ∀ j ∈ (ℛ R ((ℛ R d).left i)).index,
          P (((ℛ R ((ℛ R d).left i)).left j ⊗ₜ[R] Coalgebra.comul (R := R) ((ℛ R ((ℛ R d).left i)).right j)) ⊗ₜ[R]
            (ℛ R d).right i) =
          (γ (Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right j) • (ℛ R ((ℛ R d).left i)).left j) *
            γbar ((ℛ R d).right i)) ⊗ₜ[R] (1 : H) := by
        intro j _
        rw [← (ℛ R ((ℛ R ((ℛ R d).left i)).right j)).eq]
        simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum, P, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
          TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply]
        rw [← TensorProduct.tmul_sum, hlr_app, TensorProduct.tmul_smul, map_smul, smul_mul_assoc,
          TensorProduct.smul_tmul']
      rw [Finset.sum_congr rfl h2, ← TensorProduct.sum_tmul, ← Finset.sum_mul, ← map_sum,
        repr_sum_right_counit (R := R) ((ℛ R d).left i)]
    rw [Finset.sum_congr rfl hinner, ← TensorProduct.sum_tmul, hlr_app,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul']
  have hA_rl : Abar * A = 1 := by
    apply WithConv.ext
    let Q_raw : (D ⊗[R] D) ⊗[R] (D ⊗[R] D) →ₗ[R] H ⊗[R] H :=
      LinearMap.mul' R (H ⊗[R] H) ∘ₗ
        TensorProduct.map (TensorProduct.map γbar γbar ∘ₗ (TensorProduct.comm R D D).toLinearMap)
          (TensorProduct.map γ γ)
    let Q : (D ⊗[R] (D ⊗[R] D)) ⊗[R] D →ₗ[R] H ⊗[R] H :=
      TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
        (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.comm R H H).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map (TensorProduct.map γbar (LinearMap.mul' R H ∘ₗ TensorProduct.map γbar γ)) γ
    have hQ_eq :
        Q_raw ∘ₗ (TensorProduct.assoc R D D (D ⊗[R] D)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
          (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap = Q := by
      apply TensorProduct.ext'
      intro a d₄
      refine TensorProduct.induction_on a (by simp) (fun d₁ d₂₃ => ?_) (fun u v hu hv => by
        simp only [TensorProduct.add_tmul, map_add, hu, hv])
      refine TensorProduct.induction_on d₂₃ (by simp) (fun d₂ d₃ => ?_) (fun u v hu hv => by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv])
      simp [Q_raw, Q, Algebra.TensorProduct.tmul_mul_tmul]
    have hAA : (Abar * A).ofConv =
        Q ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R) := by
      have h1 : (Abar * A).ofConv =
          Q_raw ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R) := by
        ext x
        simp only [A, Abar, Q_raw, LinearMap.convMul_def, WithConv.ofConv_toConv,
          LinearMap.comp_apply]
        rw [← (ℛ R x).eq]
        simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply]
      rw [h1, comul4_reassoc (R := R) D, ← hQ_eq]
      simp only [LinearMap.comp_assoc]
    rw [hAA]
    ext d
    change (Q ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
      Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R)) d =
      Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) d)
    simp only [LinearMap.comp_apply]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    have hrl_app : ∀ x : D,
        ∑ i ∈ (ℛ R x).index, γbar ((ℛ R x).left i) * γ ((ℛ R x).right i) =
        Coalgebra.counit (R := R) x • (1 : H) := by
      intro x
      have h := congrArg (fun f : WithConv (D →ₗ[R] H) => f.ofConv x) hrl
      rw [(ℛ R x).convMul_apply] at h
      simpa only [WithConv.ofConv_toConv, LinearMap.convOne_def, LinearMap.comp_apply,
        Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using h
    have hinner : ∀ i ∈ (ℛ R d).index,
        Q ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
          (Coalgebra.comul (R := R) ((ℛ R d).left i)) ⊗ₜ[R] (ℛ R d).right i) =
        (1 : H) ⊗ₜ[R] (γbar ((ℛ R d).left i) * γ ((ℛ R d).right i)) := by
      intro i _
      rw [← (ℛ R ((ℛ R d).left i)).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.sum_tmul]
      have h2 : ∀ j ∈ (ℛ R ((ℛ R d).left i)).index,
          Q (((ℛ R ((ℛ R d).left i)).left j ⊗ₜ[R] Coalgebra.comul (R := R) ((ℛ R ((ℛ R d).left i)).right j)) ⊗ₜ[R]
            (ℛ R d).right i) =
          (1 : H) ⊗ₜ[R] (γbar (Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right j) •
            (ℛ R ((ℛ R d).left i)).left j) * γ ((ℛ R d).right i)) := by
        intro j _
        rw [← (ℛ R ((ℛ R ((ℛ R d).left i)).right j)).eq]
        simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum, Q, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
          TensorProduct.comm_tmul, LinearMap.mul'_apply]
        rw [← TensorProduct.sum_tmul, hrl_app, TensorProduct.smul_tmul, ← smul_mul_assoc,
          ← map_smul]
      rw [Finset.sum_congr rfl h2, ← TensorProduct.tmul_sum, ← Finset.sum_mul, ← map_sum,
        repr_sum_right_counit (R := R) ((ℛ R d).left i)]
    rw [Finset.sum_congr rfl hinner, ← TensorProduct.tmul_sum, hrl_app,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.tmul_smul]
  -- Define `ψ_D = (A * B).ofConv`, `ψbar_D = (Binv * Abar).ofConv`
  let ψ_D : D →ₗ[R] H ⊗[R] H := (A * B).ofConv
  let ψbar_D : D →ₗ[R] H ⊗[R] H := (Binv * Abar).ofConv
  have hψD_act : ∀ (d : D) (h : H), ψ_D (act (d ⊗ₜ[R] h)) = Coalgebra.counit (R := R) h • ψ_D d := by
    intro d h
    dsimp only [ψ_D, A, B]
    simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
    rw [comul_act_repr hact d h, ← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ R ((ℛ R d).left i)).eq]
    simp only [map_sum, TensorProduct.map_tmul, Finset.sum_mul, Finset.smul_sum]
    calc
      ∑ j ∈ (ℛ R h).index,
          (TensorProduct.map γ γ) (Coalgebra.comul (R := R) (act ((ℛ R d).left i ⊗ₜ[R] (ℛ R h).left j))) *
            Coalgebra.comul (R := R) (γbar (act ((ℛ R d).right i ⊗ₜ[R] (ℛ R h).right j)))
        = ∑ a ∈ (ℛ R ((ℛ R d).left i)).index,
            (γ ((ℛ R ((ℛ R d).left i)).left a) ⊗ₜ[R] γ ((ℛ R ((ℛ R d).left i)).right a)) *
              (∑ j ∈ (ℛ R h).index, ∑ b ∈ (ℛ R ((ℛ R h).left j)).index,
                ((ℛ R ((ℛ R h).left j)).left b ⊗ₜ[R] (ℛ R ((ℛ R h).left j)).right b) *
                  Coalgebra.comul (R := R) (HopfAlgebra.antipode R ((ℛ R h).right j))) *
              Coalgebra.comul (R := R) (γbar ((ℛ R d).right i)) := by
          have hexp : ∀ j ∈ (ℛ R h).index,
              (TensorProduct.map γ γ) (Coalgebra.comul (R := R) (act ((ℛ R d).left i ⊗ₜ[R] (ℛ R h).left j))) *
                Coalgebra.comul (R := R) (γbar (act ((ℛ R d).right i ⊗ₜ[R] (ℛ R h).right j))) =
              ∑ a ∈ (ℛ R ((ℛ R d).left i)).index, ∑ b ∈ (ℛ R ((ℛ R h).left j)).index,
                (γ ((ℛ R ((ℛ R d).left i)).left a) ⊗ₜ[R] γ ((ℛ R ((ℛ R d).left i)).right a)) *
                  (((ℛ R ((ℛ R h).left j)).left b ⊗ₜ[R] (ℛ R ((ℛ R h).left j)).right b) *
                    Coalgebra.comul (R := R) (HopfAlgebra.antipode R ((ℛ R h).right j))) *
                  Coalgebra.comul (R := R) (γbar ((ℛ R d).right i)) := by
            intro j _
            rw [comul_act_repr hact ((ℛ R d).left i) ((ℛ R h).left j), hinv, Bialgebra.comul_mul]
            simp only [map_sum, TensorProduct.map_tmul, hγ, Finset.sum_mul,
              ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ a ∈ (ℛ R ((ℛ R d).left i)).index,
            Coalgebra.counit (R := R) h •
              ((γ ((ℛ R ((ℛ R d).left i)).left a) ⊗ₜ[R] γ ((ℛ R ((ℛ R d).left i)).right a)) *
                Coalgebra.comul (R := R) (γbar ((ℛ R d).right i))) := by
          have hmid :
              ∑ j ∈ (ℛ R h).index, ∑ b ∈ (ℛ R ((ℛ R h).left j)).index,
                ((ℛ R ((ℛ R h).left j)).left b ⊗ₜ[R] (ℛ R ((ℛ R h).left j)).right b) *
                  Coalgebra.comul (R := R) (HopfAlgebra.antipode R ((ℛ R h).right j)) =
              Coalgebra.counit (R := R) h • (1 : H ⊗[R] H) := by
            have h1 :
                ∑ j ∈ (ℛ R h).index, ∑ b ∈ (ℛ R ((ℛ R h).left j)).index,
                  ((ℛ R ((ℛ R h).left j)).left b ⊗ₜ[R] (ℛ R ((ℛ R h).left j)).right b) *
                    Coalgebra.comul (R := R) (HopfAlgebra.antipode R ((ℛ R h).right j)) =
                ∑ j ∈ (ℛ R h).index,
                  Coalgebra.comul (R := R) ((ℛ R h).left j * HopfAlgebra.antipode R ((ℛ R h).right j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Bialgebra.comul_mul, ← Finset.sum_mul, (ℛ R ((ℛ R h).left j)).eq]
            rw [h1, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R h), map_smul,
              Bialgebra.comul_one]
          rw [hmid]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
  have hψbarD_act : ∀ (d : D) (h : H), ψbar_D (act (d ⊗ₜ[R] h)) = Coalgebra.counit (R := R) h • ψbar_D d := by
    intro d h
    dsimp only [ψbar_D, Binv, Abar]
    simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
    rw [comul_act_repr hact d h, ← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ R ((ℛ R d).right i)).eq]
    simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
    calc
      ∑ j ∈ (ℛ R h).index,
          Coalgebra.comul (R := R) (γ (act ((ℛ R d).left i ⊗ₜ[R] (ℛ R h).left j))) *
            (TensorProduct.map γbar γbar) ((TensorProduct.comm R D D)
              (Coalgebra.comul (R := R) (act ((ℛ R d).right i ⊗ₜ[R] (ℛ R h).right j))))
        = ∑ a ∈ (ℛ R ((ℛ R d).right i)).index,
            Coalgebra.comul (R := R) (γ ((ℛ R d).left i)) *
              (∑ j ∈ (ℛ R h).index, ∑ b ∈ (ℛ R ((ℛ R h).right j)).index,
                Coalgebra.comul (R := R) ((ℛ R h).left j) *
                  (HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).right b) ⊗ₜ[R]
                    HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).left b))) *
              (γbar ((ℛ R ((ℛ R d).right i)).right a) ⊗ₜ[R] γbar ((ℛ R ((ℛ R d).right i)).left a)) := by
          have hexp : ∀ j ∈ (ℛ R h).index,
              Coalgebra.comul (R := R) (γ (act ((ℛ R d).left i ⊗ₜ[R] (ℛ R h).left j))) *
                (TensorProduct.map γbar γbar) ((TensorProduct.comm R D D)
                  (Coalgebra.comul (R := R) (act ((ℛ R d).right i ⊗ₜ[R] (ℛ R h).right j)))) =
              ∑ a ∈ (ℛ R ((ℛ R d).right i)).index, ∑ b ∈ (ℛ R ((ℛ R h).right j)).index,
                Coalgebra.comul (R := R) (γ ((ℛ R d).left i)) *
                  (Coalgebra.comul (R := R) ((ℛ R h).left j) *
                    (HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).right b) ⊗ₜ[R]
                      HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).left b))) *
                  (γbar ((ℛ R ((ℛ R d).right i)).right a) ⊗ₜ[R] γbar ((ℛ R ((ℛ R d).right i)).left a)) := by
            intro j _
            rw [comul_act_repr hact ((ℛ R d).right i) ((ℛ R h).right j), hγ, Bialgebra.comul_mul]
            simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul, hinv, Finset.mul_sum,
              ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ a ∈ (ℛ R ((ℛ R d).right i)).index,
            Coalgebra.counit (R := R) h •
              (Coalgebra.comul (R := R) (γ ((ℛ R d).left i)) *
                (γbar ((ℛ R ((ℛ R d).right i)).right a) ⊗ₜ[R] γbar ((ℛ R ((ℛ R d).right i)).left a))) := by
          have hmid :
              ∑ j ∈ (ℛ R h).index, ∑ b ∈ (ℛ R ((ℛ R h).right j)).index,
                Coalgebra.comul (R := R) ((ℛ R h).left j) *
                  (HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).right b) ⊗ₜ[R]
                    HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).left b)) =
              Coalgebra.counit (R := R) h • (1 : H ⊗[R] H) := by
            have h1 :
                ∑ j ∈ (ℛ R h).index, ∑ b ∈ (ℛ R ((ℛ R h).right j)).index,
                  Coalgebra.comul (R := R) ((ℛ R h).left j) *
                    (HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).right b) ⊗ₜ[R]
                      HopfAlgebra.antipode R ((ℛ R ((ℛ R h).right j)).left b)) =
                ∑ j ∈ (ℛ R h).index,
                  Coalgebra.comul (R := R) ((ℛ R h).left j * HopfAlgebra.antipode R ((ℛ R h).right j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Bialgebra.comul_mul, ← Finset.mul_sum]
              congr 1
              have hca := LinearMap.congr_fun (comul_antipode (R := R) (H := H)) ((ℛ R h).right j)
              simp only [LinearMap.comp_apply] at hca
              rw [hca, ← (ℛ R ((ℛ R h).right j)).eq]
              simp only [map_sum, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul]
            rw [h1, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R h), map_smul,
              Bialgebra.comul_one]
          rw [hmid]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
  rcases factor_through_pi hπ ψ_D hψD_act with ⟨ψ, hψ_eq⟩
  rcases factor_through_pi hπ ψbar_D hψbarD_act with ⟨ψbar, hψbar_eq⟩
  -- 3. Prove `ψ * ψbar = 1` and `ψbar * ψ = 1` in `WithConv (C →ₗ[R] H ⊗[R] H)`
  have hψ_lr : WithConv.toConv ψ * WithConv.toConv ψbar = 1 := by
    apply WithConv.ext
    ext c
    rcases hπ.1 c with ⟨d, rfl⟩
    have h1 := LinearMap.congr_fun (convMul_comp_coalgHom π ψ ψbar) d
    simp only [LinearMap.comp_apply, pi_toLinearMap_apply] at h1
    rw [← h1, hψ_eq, hψbar_eq]
    have hD : WithConv.toConv ψ_D * WithConv.toConv ψbar_D = 1 := by
      change (A * B) * (Binv * Abar) = 1
      calc
        (A * B) * (Binv * Abar) = A * (B * Binv) * Abar := by simp only [mul_assoc]
        _ = 1 := by rw [hB_lr, mul_one, hA_lr]
    rw [hD]
    change Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) d) =
      Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) (π d))
    rw [hεπ_app]
  have hψ_rl : WithConv.toConv ψbar * WithConv.toConv ψ = 1 := by
    apply WithConv.ext
    ext c
    rcases hπ.1 c with ⟨d, rfl⟩
    have h1 := LinearMap.congr_fun (convMul_comp_coalgHom π ψbar ψ) d
    simp only [LinearMap.comp_apply, pi_toLinearMap_apply] at h1
    rw [← h1, hψ_eq, hψbar_eq]
    have hD : WithConv.toConv ψbar_D * WithConv.toConv ψ_D = 1 := by
      change (Binv * Abar) * (A * B) = 1
      calc
        (Binv * Abar) * (A * B) = Binv * (Abar * A) * B := by simp only [mul_assoc]
        _ = 1 := by rw [hA_rl, mul_one, hB_rl]
    rw [hD]
    change Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) d) =
      Algebra.linearMap R (H ⊗[R] H) (Coalgebra.counit (R := R) (π d))
    rw [hεπ_app]
  -- 4. Normalization of `β`
  have hβ_norm : IsNormalizedWeakCoaction β := by
    refine ⟨?_, ?_⟩
    · ext c
      rcases hπ.1 c with ⟨d, rfl⟩
      have hβd : β (π d) = β_D d := LinearMap.congr_fun hβ_eq d
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hβd]
      dsimp only [β_D]
      simp only [LinearMap.comp_apply]
      rw [← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
      have hinner : ∀ i ∈ (ℛ R d).index,
          (TensorProduct.lid R C)
            ((TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id)
              (β_core (Coalgebra.comul (R := R) ((ℛ R d).left i) ⊗ₜ[R] (ℛ R d).right i))) =
          Coalgebra.counit (R := R) ((ℛ R d).right i) • π ((ℛ R d).left i) := by
        intro i _
        rw [← (ℛ R ((ℛ R d).left i)).eq]
        simp only [TensorProduct.sum_tmul, map_sum, hβ_core_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.lid_tmul, Bialgebra.counit_mul, hεγ_app, hεγbar_app]
        calc
          ∑ j ∈ (ℛ R ((ℛ R d).left i)).index,
              (Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).left j) *
                Coalgebra.counit (R := R) ((ℛ R d).right i)) •
              π ((ℛ R ((ℛ R d).left i)).right j)
            = Coalgebra.counit (R := R) ((ℛ R d).right i) •
                π (∑ j ∈ (ℛ R ((ℛ R d).left i)).index,
                  Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).left j) •
                    (ℛ R ((ℛ R d).left i)).right j) := by
              rw [map_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                rw [map_smul, smul_smul, mul_comm]
          _ = Coalgebra.counit (R := R) ((ℛ R d).right i) • π ((ℛ R d).left i) := by
              rw [repr_sum_left_counit (R := R) ((ℛ R d).left i)]
      rw [Finset.sum_congr rfl hinner]
      calc
        ∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • π ((ℛ R d).left i)
          = π (∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • (ℛ R d).left i) := by
            simp only [map_sum, map_smul]
        _ = π d := by rw [repr_sum_right_counit (R := R) d]
    · ext c
      rcases hπ.1 c with ⟨d, rfl⟩
      have hβd : β (π d) = β_D d := LinearMap.congr_fun hβ_eq d
      simp only [LinearMap.comp_apply, hβd, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        hεπ_app]
      dsimp only [β_D]
      simp only [LinearMap.comp_apply]
      rw [← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
      have hinner : ∀ i ∈ (ℛ R d).index,
          (TensorProduct.rid R H)
            ((TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)))
              (β_core (Coalgebra.comul (R := R) ((ℛ R d).left i) ⊗ₜ[R] (ℛ R d).right i))) =
          γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) := by
        intro i _
        rw [← (ℛ R ((ℛ R d).left i)).eq]
        simp only [TensorProduct.sum_tmul, map_sum, hβ_core_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.rid_tmul, hεπ_app]
        calc
          ∑ j ∈ (ℛ R ((ℛ R d).left i)).index,
              Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right j) •
                (γ ((ℛ R ((ℛ R d).left i)).left j) * γbar ((ℛ R d).right i))
            = γ (∑ j ∈ (ℛ R ((ℛ R d).left i)).index,
                Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right j) •
                  (ℛ R ((ℛ R d).left i)).left j) * γbar ((ℛ R d).right i) := by
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_mul_assoc]
          _ = γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) := by
              rw [repr_sum_right_counit (R := R) ((ℛ R d).left i)]
      rw [Finset.sum_congr rfl hinner, hlr_app]
  -- 5. Normalization of `ψ`
  have hψ_norm : IsNormalizedCoCocycle ψ := by
    refine ⟨⟨⟨WithConv.toConv ψ, WithConv.toConv ψbar, hψ_lr, hψ_rl⟩, rfl⟩, ?_, ?_⟩
    · ext c
      rcases hπ.1 c with ⟨d, rfl⟩
      have hψd : ψ (π d) = ψ_D d := LinearMap.congr_fun hψ_eq d
      simp only [LinearMap.comp_apply, hψd, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        hεπ_app]
      dsimp only [ψ_D, A, B]
      simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
      rw [← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply, LinearEquiv.coe_coe]
      have hinner : ∀ i ∈ (ℛ R d).index,
          (TensorProduct.lid R H)
            ((TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id)
              ((TensorProduct.map γ γ) (Coalgebra.comul (R := R) ((ℛ R d).left i)) *
                Coalgebra.comul (R := R) (γbar ((ℛ R d).right i)))) =
          γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) := by
        intro i _
        rw [← (ℛ R ((ℛ R d).left i)).eq, ← (ℛ R (γbar ((ℛ R d).right i))).eq]
        simp only [map_sum, TensorProduct.map_tmul, Finset.sum_mul, Finset.mul_sum,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
          Bialgebra.counit_mul, hεγ_app]
        rw [Finset.sum_comm]
        calc
          ∑ j ∈ (ℛ R ((ℛ R d).left i)).index, ∑ k ∈ (ℛ R (γbar ((ℛ R d).right i))).index,
              (Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).left j) *
                Coalgebra.counit (R := R) ((ℛ R (γbar ((ℛ R d).right i))).left k)) •
              (γ ((ℛ R ((ℛ R d).left i)).right j) * (ℛ R (γbar ((ℛ R d).right i))).right k)
            = γ (∑ j ∈ (ℛ R ((ℛ R d).left i)).index,
                Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).left j) •
                  (ℛ R ((ℛ R d).left i)).right j) *
              (∑ k ∈ (ℛ R (γbar ((ℛ R d).right i))).index,
                Coalgebra.counit (R := R) ((ℛ R (γbar ((ℛ R d).right i))).left k) •
                  (ℛ R (γbar ((ℛ R d).right i))).right k) := by
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by
                rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) := by
              rw [repr_sum_left_counit (R := R) ((ℛ R d).left i),
                repr_sum_left_counit (R := R) (γbar ((ℛ R d).right i))]
      rw [Finset.sum_congr rfl hinner, hlr_app]
    · ext c
      rcases hπ.1 c with ⟨d, rfl⟩
      have hψd : ψ (π d) = ψ_D d := LinearMap.congr_fun hψ_eq d
      simp only [LinearMap.comp_apply, hψd, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        hεπ_app]
      dsimp only [ψ_D, A, B]
      simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
      rw [← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply, LinearEquiv.coe_coe]
      have hinner : ∀ i ∈ (ℛ R d).index,
          (TensorProduct.rid R H)
            ((TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)))
              ((TensorProduct.map γ γ) (Coalgebra.comul (R := R) ((ℛ R d).left i)) *
                Coalgebra.comul (R := R) (γbar ((ℛ R d).right i)))) =
          γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) := by
        intro i _
        rw [← (ℛ R ((ℛ R d).left i)).eq, ← (ℛ R (γbar ((ℛ R d).right i))).eq]
        simp only [map_sum, TensorProduct.map_tmul, Finset.sum_mul, Finset.mul_sum,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
          Bialgebra.counit_mul, hεγ_app]
        rw [Finset.sum_comm]
        calc
          ∑ j ∈ (ℛ R ((ℛ R d).left i)).index, ∑ k ∈ (ℛ R (γbar ((ℛ R d).right i))).index,
              (Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right j) *
                Coalgebra.counit (R := R) ((ℛ R (γbar ((ℛ R d).right i))).right k)) •
              (γ ((ℛ R ((ℛ R d).left i)).left j) * (ℛ R (γbar ((ℛ R d).right i))).left k)
            = γ (∑ j ∈ (ℛ R ((ℛ R d).left i)).index,
                Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right j) •
                  (ℛ R ((ℛ R d).left i)).left j) *
              (∑ k ∈ (ℛ R (γbar ((ℛ R d).right i))).index,
                Coalgebra.counit (R := R) ((ℛ R (γbar ((ℛ R d).right i))).right k) •
                  (ℛ R (γbar ((ℛ R d).right i))).left k) := by
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by
                rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = γ ((ℛ R d).left i) * γbar ((ℛ R d).right i) := by
              rw [repr_sum_right_counit (R := R) ((ℛ R d).left i),
                repr_sum_right_counit (R := R) (γbar ((ℛ R d).right i))]
      rw [Finset.sum_congr rfl hinner, hlr_app]
  -- 6. Comultiplication compatibility: `(Φ ⊗ Φ) ∘ Δ_D = crossedComul β ψ ∘ Φ`
  have hcomul_eq :
      TensorProduct.map Φ.toLinearMap Φ.toLinearMap ∘ₗ Coalgebra.comul (R := R) =
      crossedComul β ψ ∘ₗ Φ.toLinearMap := by
    have hψBinv : WithConv.toConv ψ_D * Binv = A := by
      change (A * B) * Binv = A
      rw [mul_assoc, hB_lr, mul_one]
    have hπc : Coalgebra.comul (R := R) ∘ₗ π.toLinearMap =
        TensorProduct.map π.toLinearMap π.toLinearMap ∘ₗ Coalgebra.comul (R := R) :=
      π.map_comp_comul.symm
    -- Assemble map after multiplying `ψ_D` and `Binv` (which gives `A = (γ ⊗ γ) ∘ Δ_D`):
    let G_map : (C ⊗[R] (H ⊗[R] C)) ⊗[R] (H ⊗[R] H) →ₗ[R] (C ⊗[R] H) ⊗[R] (C ⊗[R] H) :=
      (TensorProduct.tensorTensorTensorComm R C C H H).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (TensorProduct.map (LinearMap.mul' R H) LinearMap.id ∘ₗ
            (TensorProduct.assoc R H H H).symm.toLinearMap) ∘ₗ
        (TensorProduct.assoc R (C ⊗[R] C) H (H ⊗[R] H)).toLinearMap ∘ₗ
        TensorProduct.map
          ((TensorProduct.assoc R C C H).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.comm R H C).toLinearMap)
          LinearMap.id
    have hG_tmul : ∀ (c₁ c₂ : C) (k h₁ h₂ : H),
        G_map ((c₁ ⊗ₜ[R] (k ⊗ₜ[R] c₂)) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)) =
          (c₁ ⊗ₜ[R] (k * h₁)) ⊗ₜ[R] (c₂ ⊗ₜ[R] h₂) := by
      intro c₁ c₂ k h₁ h₂; simp [G_map]
    -- Step A: `crossedComul β ψ ∘ Φ = G_map ∘ ((π ⊗ β_D) ∘ Δ_D ⊗ A) ∘ Δ_D`
    have hstepA :
        crossedComul β ψ ∘ₗ Φ.toLinearMap =
        G_map ∘ₗ
          TensorProduct.map (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) A.ofConv ∘ₗ
          Coalgebra.comul (R := R) := by
      have h1 :
          crossedAssemble R C H =
          G_map ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R (H ⊗[R] H)) := by
        apply TensorProduct.ext'
        intro a b
        refine TensorProduct.induction_on a (by simp) (fun c₁ kc₂ => ?_) (fun u v hu hv => by
          simp only [TensorProduct.add_tmul, map_add, hu, hv])
        refine TensorProduct.induction_on kc₂ (by simp) (fun k c₂ => ?_) (fun u v hu hv => by
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv])
        refine TensorProduct.induction_on b (by simp) (fun pp hh => ?_) (fun u v hu hv => by
          simp only [TensorProduct.tmul_add, map_add, hu, hv])
        refine TensorProduct.induction_on pp (by simp) (fun p₁ p₂ => ?_) (fun u v hu hv => by
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hu, hv])
        refine TensorProduct.induction_on hh (by simp) (fun h₁ h₂ => ?_) (fun u v hu hv => by
          simp only [TensorProduct.tmul_add, map_add, hu, hv])
        simp [crossedAssemble_tmul, hG_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have h2 :
          TensorProduct.map
              (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
              (LinearMap.mul' R (H ⊗[R] H) ∘ₗ TensorProduct.map ψ (Coalgebra.comul (R := R))) ∘ₗ
            (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap =
          TensorProduct.map (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) A.ofConv ∘ₗ
            Coalgebra.comul (R := R) := by
        rw [hΦ]
        have hcoD := Coalgebra.coassoc (R := R) (A := D)
        simp only [LinearMap.lTensor_def, LinearMap.rTensor_def] at hcoD
        calc
          TensorProduct.map
                (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
                (LinearMap.mul' R (H ⊗[R] H) ∘ₗ TensorProduct.map ψ (Coalgebra.comul (R := R))) ∘ₗ
              (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              TensorProduct.map π.toLinearMap γ ∘ₗ Coalgebra.comul (R := R)
            = TensorProduct.map
                (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R))
                (LinearMap.mul' R (H ⊗[R] H) ∘ₗ TensorProduct.map ψ_D Binv.ofConv) ∘ₗ
              (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Coalgebra.comul (R := R) := by
              ext x
              simp only [LinearMap.comp_apply]
              rw [← (ℛ R x).eq]
              simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hπi := LinearMap.congr_fun hπc ((ℛ R x).left i)
              simp only [LinearMap.comp_apply] at hπi
              rw [hπi, ← (ℛ R ((ℛ R x).left i)).eq]
              simp only [map_sum, TensorProduct.map_tmul, TensorProduct.sum_tmul, LinearEquiv.coe_coe,
                TensorProduct.assoc_tmul, LinearMap.comp_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              · have hπj := LinearMap.congr_fun hπc ((ℛ R ((ℛ R x).left i)).left j)
                simp only [LinearMap.comp_apply] at hπj
                rw [hπj, ← (ℛ R ((ℛ R ((ℛ R x).left i)).left j)).eq]
                simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1
                exact LinearMap.congr_fun hβ_eq _
              · congr 1
                have hψj : ψ (π.toLinearMap ((ℛ R ((ℛ R x).left i)).right j)) =
                    ψ_D ((ℛ R ((ℛ R x).left i)).right j) :=
                  LinearMap.congr_fun hψ_eq _
                rw [hψj]; rfl
          _ = TensorProduct.map
                (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R))
                (WithConv.toConv ψ_D * Binv).ofConv ∘ₗ Coalgebra.comul (R := R) := by
              rw [hcoD]
              ext x
              simp only [LinearMap.comp_apply, LinearMap.convMul_def, WithConv.ofConv_toConv]
              rw [← (ℛ R x).eq]
              simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
          _ = TensorProduct.map (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) A.ofConv ∘ₗ
                Coalgebra.comul (R := R) := by rw [hψBinv]
      calc
        crossedComul β ψ ∘ₗ Φ.toLinearMap
          = G_map ∘ₗ
              (TensorProduct.map
                (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
                (LinearMap.mul' R (H ⊗[R] H) ∘ₗ TensorProduct.map ψ (Coalgebra.comul (R := R))) ∘ₗ
              (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap) := by
            unfold crossedComul
            rw [h1]
            ext x
            simp only [LinearMap.comp_apply]
            refine TensorProduct.induction_on (((TensorProduct.assoc R C C H).toLinearMap ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) (Φ x)) (by simp)
              (fun a b => by simp) (fun u v hu hv => by simp [map_add, hu, hv])
        _ = G_map ∘ₗ
              TensorProduct.map (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) A.ofConv ∘ₗ
              Coalgebra.comul (R := R) := by rw [h2]
    rw [hstepA]
    -- Step B: Simplify `G_map ∘ ((π ⊗ β_D) ∘ Δ_D ⊗ A) ∘ Δ_D` to `(Φ ⊗ Φ) ∘ Δ_D` using `comul4_reassoc` + `hrl`!
    let K_raw : (D ⊗[R] D) ⊗[R] (D ⊗[R] D) →ₗ[R] (C ⊗[R] H) ⊗[R] (C ⊗[R] H) :=
      G_map ∘ₗ TensorProduct.map
        (TensorProduct.map LinearMap.id β_core ∘ₗ
          (TensorProduct.assoc R C (D ⊗[R] D) D).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map π.toLinearMap (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id)
        (TensorProduct.map γ γ)
    have hK_lhs :
        G_map ∘ₗ
          TensorProduct.map (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) A.ofConv ∘ₗ
          Coalgebra.comul (R := R) =
        K_raw ∘ₗ
          TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R) := by
      have hcoD := Coalgebra.coassoc (R := R) (A := D)
      simp only [LinearMap.lTensor_def, LinearMap.rTensor_def] at hcoD
      ext d
      simp only [LinearMap.comp_apply, A]
      rw [← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [K_raw]
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
      congr 2
      -- Show `(π ⊗ β_D)(Δ x) = (id ⊗ β_core)(assoc((π ⊗ Δ)(Δ x₁) ⊗ x₂))` for `x = (ℛ R d).left i`!
      have h1 :
          (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) ((ℛ R d).left i) =
          (TensorProduct.map LinearMap.id β_core ∘ₗ
            (TensorProduct.assoc R C (D ⊗[R] D) D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map π.toLinearMap (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)) ((ℛ R d).left i) := by
        have hcoi := LinearMap.congr_fun hcoD ((ℛ R d).left i)
        simp only [LinearMap.comp_apply] at hcoi
        have h2 :
            (TensorProduct.map π.toLinearMap
              (β_core ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) ∘ₗ
              TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) ((ℛ R d).left i) =
            (TensorProduct.map LinearMap.id β_core ∘ₗ
              (TensorProduct.assoc R C (D ⊗[R] D) D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map π.toLinearMap (Coalgebra.comul (R := R))) LinearMap.id ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) ((ℛ R d).left i) := by
          simp only [LinearMap.comp_apply]
          rw [← hcoi, ← (ℛ R ((ℛ R d).left i)).eq]
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← (ℛ R ((ℛ R ((ℛ R d).left i)).left j)).eq]
          simp only [TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        have hL2 :
            (TensorProduct.map π.toLinearMap β_D ∘ₗ Coalgebra.comul (R := R)) ((ℛ R d).left i) =
            (TensorProduct.map π.toLinearMap
              (β_core ∘ₗ TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id) ∘ₗ
              TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) ((ℛ R d).left i) := by
          simp only [β_D, LinearMap.comp_apply]
          rw [← (ℛ R ((ℛ R d).left i)).eq]
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        have hR2 :
            (TensorProduct.map LinearMap.id β_core ∘ₗ
              (TensorProduct.assoc R C (D ⊗[R] D) D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map π.toLinearMap (Coalgebra.comul (R := R))) LinearMap.id ∘ₗ
              TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) ((ℛ R d).left i) =
            (TensorProduct.map LinearMap.id β_core ∘ₗ
              (TensorProduct.assoc R C (D ⊗[R] D) D).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map π.toLinearMap (Coalgebra.comul (R := R)) ∘ₗ
                Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) ((ℛ R d).left i) := by
          simp only [LinearMap.comp_apply]
          rw [← (ℛ R ((ℛ R d).left i)).eq]
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        rw [hL2, h2, hR2]
      exact h1
    -- Define `K_reassoc : (D ⊗ (D ⊗ D)) ⊗ D → (C ⊗ H) ⊗ (C ⊗ H)` pairing `(d₂, d₃)` via `γbar * γ`!
    let K_reassoc : (D ⊗[R] (D ⊗[R] D)) ⊗[R] D →ₗ[R] (C ⊗[R] H) ⊗[R] (C ⊗[R] H) :=
      K_raw ∘ₗ (TensorProduct.assoc R D D (D ⊗[R] D)).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
        (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap
    have hK_reassoc_eval : ∀ (d₁ x d₄ : D),
        K_reassoc ((d₁ ⊗ₜ[R] Coalgebra.comul (R := R) x) ⊗ₜ[R] d₄) =
        Coalgebra.counit (R := R) x •
          (TensorProduct.map (TensorProduct.map π.toLinearMap γ) (TensorProduct.map π.toLinearMap γ))
            ((TensorProduct.assoc R (D ⊗[R] D) D D).toLinearMap
              ((TensorProduct.assoc R D D D).symm.toLinearMap
                ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
                  (Coalgebra.comul (R := R) d₁)) ⊗ₜ[R] d₄)) := by
      intro d₁ x d₄
      have hrl_x :
          ∑ k ∈ (ℛ R x).index, γbar ((ℛ R x).left k) * γ ((ℛ R x).right k) =
          Coalgebra.counit (R := R) x • (1 : H) := by
        have h := congrArg (fun f : WithConv (D →ₗ[R] H) => f.ofConv x) hrl
        rw [(ℛ R x).convMul_apply] at h
        simpa only [WithConv.ofConv_toConv, LinearMap.convOne_def, LinearMap.comp_apply,
          Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using h
      dsimp only [K_reassoc, K_raw]
      simp only [LinearMap.comp_apply]
      rw [← (ℛ R x).eq]
      simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.comp_apply]
      rw [← (ℛ R d₁).eq]
      simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← (ℛ R ((ℛ R d₁).right a)).eq]
      simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
        TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        hβ_core_tmul, hG_tmul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc
        ∑ k ∈ (ℛ R x).index,
            (π ((ℛ R d₁).left a) ⊗ₜ[R]
              (γ ((ℛ R ((ℛ R d₁).right a)).left b) * γbar ((ℛ R x).left k) * γ ((ℛ R x).right k))) ⊗ₜ[R]
            (π ((ℛ R ((ℛ R d₁).right a)).right b) ⊗ₜ[R] γ d₄)
          = (π ((ℛ R d₁).left a) ⊗ₜ[R]
              (γ ((ℛ R ((ℛ R d₁).right a)).left b) *
                ∑ k ∈ (ℛ R x).index, γbar ((ℛ R x).left k) * γ ((ℛ R x).right k))) ⊗ₜ[R]
            (π ((ℛ R ((ℛ R d₁).right a)).right b) ⊗ₜ[R] γ d₄) := by
            simp only [Finset.mul_sum, TensorProduct.tmul_sum, TensorProduct.sum_tmul, mul_assoc]
        _ = Coalgebra.counit (R := R) x •
              ((π.toLinearMap ((ℛ R d₁).left a) ⊗ₜ[R] γ ((ℛ R ((ℛ R d₁).right a)).left b)) ⊗ₜ[R]
                (π.toLinearMap ((ℛ R ((ℛ R d₁).right a)).right b) ⊗ₜ[R] γ d₄)) := by
            rw [hrl_x, mul_smul_comm, mul_one, TensorProduct.tmul_smul,
              ← TensorProduct.smul_tmul']
            simp only [pi_toLinearMap_apply]
    rw [hK_lhs, comul4_reassoc (R := R) D]
    ext d
    have hLHS :
        (K_raw ∘ₗ
          ((TensorProduct.assoc R D D (D ⊗[R] D)).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
            (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R))) d =
        (K_reassoc ∘ₗ
          TensorProduct.map (TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id ∘ₗ
          Coalgebra.comul (R := R)) d := by
      dsimp only [K_reassoc]
      simp only [LinearMap.comp_apply]
    rw [hLHS]
    simp only [LinearMap.comp_apply]
    rw [hΦ]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    have h1 : ∀ i ∈ (ℛ R d).index,
        K_reassoc ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
          (Coalgebra.comul (R := R) ((ℛ R d).left i)) ⊗ₜ[R] (ℛ R d).right i) =
        (TensorProduct.map (TensorProduct.map π.toLinearMap γ) (TensorProduct.map π.toLinearMap γ))
          ((TensorProduct.assoc R (D ⊗[R] D) D D).toLinearMap
            ((TensorProduct.assoc R D D D).symm.toLinearMap
              ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
                (Coalgebra.comul (R := R) ((ℛ R d).left i))) ⊗ₜ[R] (ℛ R d).right i)) := by
      intro i _
      conv_lhs => rw [← (ℛ R ((ℛ R d).left i)).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.sum_tmul,
        hK_reassoc_eval]
      have hsum :
          ∑ k ∈ (ℛ R ((ℛ R d).left i)).index,
            Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right k) •
              (TensorProduct.map (TensorProduct.map π.toLinearMap γ) (TensorProduct.map π.toLinearMap γ))
                ((TensorProduct.assoc R (D ⊗[R] D) D D).toLinearMap
                  ((TensorProduct.assoc R D D D).symm.toLinearMap
                    ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
                      (Coalgebra.comul (R := R) ((ℛ R ((ℛ R d).left i)).left k))) ⊗ₜ[R] (ℛ R d).right i)) =
          (TensorProduct.map (TensorProduct.map π.toLinearMap γ) (TensorProduct.map π.toLinearMap γ))
            ((TensorProduct.assoc R (D ⊗[R] D) D D).toLinearMap
              ((TensorProduct.assoc R D D D).symm.toLinearMap
                ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
                  (Coalgebra.comul (R := R)
                    (∑ k ∈ (ℛ R ((ℛ R d).left i)).index,
                      Coalgebra.counit (R := R) ((ℛ R ((ℛ R d).left i)).right k) •
                        (ℛ R ((ℛ R d).left i)).left k))) ⊗ₜ[R] (ℛ R d).right i)) := by
        simp only [map_sum, map_smul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
      rw [hsum, repr_sum_right_counit (R := R) ((ℛ R d).left i)]
    rw [Finset.sum_congr rfl h1, ← map_sum]
    have h4_eq :
        ∑ i ∈ (ℛ R d).index,
          (TensorProduct.assoc R (D ⊗[R] D) D D).toLinearMap
            ((TensorProduct.assoc R D D D).symm.toLinearMap
              ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
                (Coalgebra.comul (R := R) ((ℛ R d).left i))) ⊗ₜ[R] (ℛ R d).right i) =
        (TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)))
          (Coalgebra.comul (R := R) d) := by
      have hco4 := LinearMap.congr_fun (comul4_reassoc (R := R) D) d
      simp only [LinearMap.comp_apply] at hco4
      rw [hco4, ← (ℛ R d).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpt4 :
          (TensorProduct.assoc R (D ⊗[R] D) D D).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.assoc R D D D).symm.toLinearMap LinearMap.id =
          (TensorProduct.assoc R D D (D ⊗[R] D)).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
            (TensorProduct.assoc R D (D ⊗[R] D) D).toLinearMap := by
        apply TensorProduct.ext'
        intro a d₄
        refine TensorProduct.induction_on a (by simp) (fun d₁ d₂₃ => ?_) (fun u v hu hv => by
          simp only [TensorProduct.add_tmul, map_add, hu, hv])
        refine TensorProduct.induction_on d₂₃ (by simp) (fun d₂ d₃ => ?_) (fun u v hu hv => by
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv])
        simp
      exact LinearMap.congr_fun hpt4
        ((TensorProduct.map LinearMap.id (Coalgebra.comul (R := R)))
          (Coalgebra.comul (R := R) ((ℛ R d).left i)) ⊗ₜ[R] (ℛ R d).right i)
    rw [h4_eq, ← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul]
  -- 7. Counit and projection compatibility
  have hcounit_eq : crossedCounit R C H ∘ₗ Φ.toLinearMap = Coalgebra.counit (R := R) := by
    rw [hΦ]
    ext d
    simp only [crossedCounit, LinearMap.comp_apply]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, pi_toLinearMap_apply,
      hεπ_app, hεγ_app]
    calc
      ∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).left i) *
          Coalgebra.counit (R := R) ((ℛ R d).right i)
        = Coalgebra.counit (R := R) (∑ i ∈ (ℛ R d).index,
            Coalgebra.counit (R := R) ((ℛ R d).left i) • (ℛ R d).right i) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = Coalgebra.counit (R := R) d := by rw [repr_sum_left_counit (R := R) d]
  have hproj_eq :
      (TensorProduct.rid R C).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ Φ.toLinearMap =
      π.toLinearMap := by
    rw [hΦ]
    ext d
    simp only [LinearMap.comp_apply, pi_toLinearMap_apply]
    rw [← (ℛ R d).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, pi_toLinearMap_apply, hεγ_app]
    calc
      ∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • π ((ℛ R d).left i)
        = π (∑ i ∈ (ℛ R d).index, Coalgebra.counit (R := R) ((ℛ R d).right i) • (ℛ R d).left i) := by
          simp only [map_sum, map_smul]
      _ = π d := by rw [repr_sum_right_counit (R := R) d]
  exact ⟨β, ψ, Φ, hβ_norm, hψ_norm, hcomul_eq, hcounit_eq, hΦact, hproj_eq⟩

end CleftToCrossed

section ConcreteWitnessProof

private noncomputable def prodFstCoalgHom :
    MonoidAlgebra ℤ (ℤˣ × ℤˣ) →ₗc[ℤ] MonoidAlgebra ℤ ℤˣ where
  toLinearMap := (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.fst ℤˣ ℤˣ)).toLinearMap
  counit_comp := by
    apply MonoidAlgebra.lhom_ext'
    intro g
    ext
    simp
  map_comp_comul := by
    apply MonoidAlgebra.lhom_ext'
    intro g
    ext
    simp

private lemma prodFstCoalgHom_single (g : ℤˣ × ℤˣ) :
    prodFstCoalgHom (MonoidAlgebra.single g 1) = MonoidAlgebra.single g.1 1 := by
  change MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.fst ℤˣ ℤˣ) (MonoidAlgebra.single g 1) = _
  simp

private lemma prodGroupAct_apply (d : MonoidAlgebra ℤ (ℤˣ × ℤˣ)) (h : MonoidAlgebra ℤ ℤˣ) :
    prodGroupAct (d ⊗ₜ[ℤ] h) =
      d * MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inr ℤˣ ℤˣ) h := by
  change LinearMap.mul' ℤ (MonoidAlgebra ℤ (ℤˣ × ℤˣ))
    (d ⊗ₜ[ℤ] MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inr ℤˣ ℤˣ) h) = _
  exact LinearMap.mul'_apply

private lemma prodGroupAct_single (g : ℤˣ × ℤˣ) (b : ℤˣ) :
    prodGroupAct (MonoidAlgebra.single g (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single b (1 : ℤ)) =
      MonoidAlgebra.single (g.1, g.2 * b) 1 := by
  rw [prodGroupAct_apply]
  simp [MonoidAlgebra.single_mul_single, Prod.mul_def]

private lemma prodGroupAct_isRightHModCoalg : IsRightHModCoalg prodGroupAct := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    change prodGroupAct (d ⊗ₜ[ℤ] (1 : MonoidAlgebra ℤ ℤˣ)) = d
    rw [prodGroupAct_apply]
    simp
  · intro d h₁ h₂
    change prodGroupAct (prodGroupAct (d ⊗ₜ[ℤ] h₁) ⊗ₜ[ℤ] h₂) = prodGroupAct (d ⊗ₜ[ℤ] (h₁ * h₂))
    rw [prodGroupAct_apply, prodGroupAct_apply, prodGroupAct_apply, map_mul, mul_assoc]
  · apply TensorProduct.ext'
    intro d h
    refine MonoidAlgebra.induction_linear d (by simp) (fun d₁ d₂ h₁ h₂ => by
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂]) (fun g r => ?_)
    refine MonoidAlgebra.induction_linear h (by simp) (fun h₁ h₂ ih₁ ih₂ => by
      simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]) (fun b s => ?_)
    have hact_rs : ∀ (g' : ℤˣ × ℤˣ) (r' : ℤ) (b' : ℤˣ) (s' : ℤ),
        prodGroupAct (MonoidAlgebra.single g' r' ⊗ₜ[ℤ] MonoidAlgebra.single b' s') =
          MonoidAlgebra.single (g'.1, g'.2 * b') (r' * s') := by
      intro g' r' b' s'
      rw [prodGroupAct_apply]
      simp [MonoidAlgebra.single_mul_single, Prod.mul_def]
    change Coalgebra.comul (R := ℤ)
        (prodGroupAct (MonoidAlgebra.single g r ⊗ₜ[ℤ] MonoidAlgebra.single b s)) =
      TensorProduct.map prodGroupAct prodGroupAct
        ((TensorProduct.tensorTensorTensorComm ℤ
          (MonoidAlgebra ℤ (ℤˣ × ℤˣ)) (MonoidAlgebra ℤ (ℤˣ × ℤˣ))
          (MonoidAlgebra ℤ ℤˣ) (MonoidAlgebra ℤ ℤˣ))
          (Coalgebra.comul (R := ℤ) (MonoidAlgebra.single g r) ⊗ₜ[ℤ]
            Coalgebra.comul (R := ℤ) (MonoidAlgebra.single b s)))
    simp [hact_rs]
    erw [TensorProduct.map_tmul]
    rw [hact_rs, hact_rs, one_mul]
  · intro d h
    change Coalgebra.counit (R := ℤ) (prodGroupAct (d ⊗ₜ[ℤ] h)) =
      Coalgebra.counit (R := ℤ) d * Coalgebra.counit (R := ℤ) h
    refine MonoidAlgebra.induction_linear d (by simp) (fun d₁ d₂ h₁ h₂ => by
      simp only [TensorProduct.add_tmul, map_add, add_mul, h₁, h₂]) (fun g r => ?_)
    refine MonoidAlgebra.induction_linear h (by simp) (fun h₁ h₂ ih₁ ih₂ => by
      simp only [TensorProduct.tmul_add, map_add, mul_add, ih₁, ih₂]) (fun b s => ?_)
    have hact_rs : prodGroupAct (MonoidAlgebra.single g r ⊗ₜ[ℤ] MonoidAlgebra.single b s) =
        MonoidAlgebra.single (g.1, g.2 * b) (r * s) := by
      rw [prodGroupAct_apply]
      simp [MonoidAlgebra.single_mul_single, Prod.mul_def]
    rw [hact_rs]
    simp

private lemma prodGroupAct_isQuotientCoalg :
    IsQuotientCoalg prodGroupAct prodFstCoalgHom := by
  constructor
  · intro c
    refine ⟨MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inl ℤˣ ℤˣ) c, ?_⟩
    have hcomp : prodFstCoalgHom.toLinearMap ∘ₗ
        (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inl ℤˣ ℤˣ)).toLinearMap =
        LinearMap.id := by
      apply MonoidAlgebra.lhom_ext'
      intro a
      ext
      simp [prodFstCoalgHom]
    exact LinearMap.congr_fun hcomp c
  · apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      let s : MonoidAlgebra ℤ (ℤˣ × ℤˣ) →ₗ[ℤ] MonoidAlgebra ℤ (ℤˣ × ℤˣ) :=
        (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inl ℤˣ ℤˣ)).toLinearMap ∘ₗ
          prodFstCoalgHom.toLinearMap
      have hsx : s x = 0 := by
        dsimp only [s]
        rw [LinearMap.comp_apply, hx, map_zero]
      have hsub : ∀ y : MonoidAlgebra ℤ (ℤˣ × ℤˣ), y - s y ∈ dHPlus prodGroupAct := by
        intro y
        refine MonoidAlgebra.induction_linear y (by simp) (fun y₁ y₂ h₁ h₂ => ?_) (fun g r => ?_)
        · have : (y₁ + y₂) - s (y₁ + y₂) = (y₁ - s y₁) + (y₂ - s y₂) := by
            rw [map_add]; abel
          rw [this]
          exact Submodule.add_mem _ h₁ h₂
        · have hr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℤ) := by
            simp [MonoidAlgebra.smul_single]
          rw [hr, map_smul, ← smul_sub]
          refine Submodule.smul_mem _ r ?_
          have hgen :
              MonoidAlgebra.single g (1 : ℤ) - s (MonoidAlgebra.single g (1 : ℤ)) =
              prodGroupAct (MonoidAlgebra.single (g.1, 1) (1 : ℤ) ⊗ₜ[ℤ]
                MonoidAlgebra.single g.2 (1 : ℤ)) -
                Coalgebra.counit (R := ℤ) (MonoidAlgebra.single g.2 (1 : ℤ)) •
                  MonoidAlgebra.single (g.1, 1) (1 : ℤ) := by
            simp [s, prodFstCoalgHom_single, prodGroupAct_single]
          rw [hgen]
          exact Submodule.subset_span ⟨MonoidAlgebra.single (g.1, 1) 1,
            MonoidAlgebra.single g.2 1, rfl⟩
      have hxs := hsub x
      rw [hsx, sub_zero] at hxs
      exact hxs
    · unfold dHPlus
      rw [Submodule.span_le]
      rintro _ ⟨d, h, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
      change prodFstCoalgHom (prodGroupAct (d ⊗ₜ[ℤ] h)) =
        Coalgebra.counit (R := ℤ) h • prodFstCoalgHom d
      refine MonoidAlgebra.induction_linear d (by simp) (fun d₁ d₂ h₁ h₂ => by
        simp only [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]) (fun g r => ?_)
      refine MonoidAlgebra.induction_linear h (by simp) (fun h₁ h₂ ih₁ ih₂ => by
        simp only [TensorProduct.tmul_add, map_add, add_smul, ih₁, ih₂]) (fun b s => ?_)
      have hr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℤ) := by
        simp [MonoidAlgebra.smul_single]
      have hs : MonoidAlgebra.single b s = s • MonoidAlgebra.single b (1 : ℤ) := by
        simp [MonoidAlgebra.smul_single]
      rw [hr, hs]
      simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, smul_smul,
        smul_eq_mul, prodGroupAct_single, prodFstCoalgHom_single]
      simp [mul_comm]

private lemma prodGroupAct_isCleftCoext : IsCleftCoext prodGroupAct := by
  let γ : MonoidAlgebra ℤ (ℤˣ × ℤˣ) →ₗ[ℤ] MonoidAlgebra ℤ ℤˣ :=
    (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.snd ℤˣ ℤˣ)).toLinearMap
  let γbar : MonoidAlgebra ℤ (ℤˣ × ℤˣ) →ₗ[ℤ] MonoidAlgebra ℤ ℤˣ :=
    HopfAlgebra.antipode ℤ ∘ₗ γ
  have hγ_single : ∀ g : ℤˣ × ℤˣ, γ (MonoidAlgebra.single g 1) = MonoidAlgebra.single g.2 1 := by
    intro g; simp [γ]
  have hγbar_single : ∀ g : ℤˣ × ℤˣ,
      γbar (MonoidAlgebra.single g 1) = MonoidAlgebra.single g.2⁻¹ 1 := by
    intro g; simp [γbar, hγ_single, MonoidAlgebra.antipode_single]
  have hlr : WithConv.toConv γ * WithConv.toConv γbar = 1 := by
    apply WithConv.ext
    apply MonoidAlgebra.lhom_ext'
    intro g
    refine LinearMap.ext_ring ?_
    change (LinearMap.mul' ℤ (MonoidAlgebra ℤ ℤˣ) ∘ₗ TensorProduct.map γ γbar ∘ₗ
        Coalgebra.comul (R := ℤ)) (MonoidAlgebra.single g (1 : ℤ)) =
      (Algebra.linearMap ℤ (MonoidAlgebra ℤ ℤˣ) ∘ₗ Coalgebra.counit (R := ℤ))
        (MonoidAlgebra.single g (1 : ℤ))
    simp [hγ_single, hγbar_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have hrl : WithConv.toConv γbar * WithConv.toConv γ = 1 := by
    apply WithConv.ext
    apply MonoidAlgebra.lhom_ext'
    intro g
    refine LinearMap.ext_ring ?_
    change (LinearMap.mul' ℤ (MonoidAlgebra ℤ ℤˣ) ∘ₗ TensorProduct.map γbar γ ∘ₗ
        Coalgebra.comul (R := ℤ)) (MonoidAlgebra.single g (1 : ℤ)) =
      (Algebra.linearMap ℤ (MonoidAlgebra ℤ ℤˣ) ∘ₗ Coalgebra.counit (R := ℤ))
        (MonoidAlgebra.single g (1 : ℤ))
    simp [hγ_single, hγbar_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  refine ⟨γ, ?_, ⟨⟨WithConv.toConv γ, WithConv.toConv γbar, hlr, hrl⟩, rfl⟩⟩
  intro d h
  change γ (prodGroupAct (d ⊗ₜ[ℤ] h)) = γ d * h
  rw [prodGroupAct_apply]
  change MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.snd ℤˣ ℤˣ)
    (d * MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inr ℤˣ ℤˣ) h) =
    MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.snd ℤˣ ℤˣ) d * h
  rw [map_mul]
  congr 1
  have hcomp : (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.snd ℤˣ ℤˣ)).toLinearMap ∘ₗ
      (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inr ℤˣ ℤˣ)).toLinearMap = LinearMap.id := by
    apply MonoidAlgebra.lhom_ext'
    intro b
    ext
    simp
  exact LinearMap.congr_fun hcomp h

end ConcreteWitnessProof

end OMA.P_mo_158395

theorem OMA.solution : type_of% @OMA.S_mo_158395.main := by
  constructor
  · intro R C D H _ _ _ _ _ _ _ _ _ act π hact hπ
    exact ⟨⟨OMA.P_mo_158395.crossed_coproduct_to_cleft,
            OMA.P_mo_158395.cleft_to_crossed_coproduct hact hπ⟩,
           ⟨OMA.P_mo_158395.cleft_to_galois_and_normal_basis hact hπ,
            fun ⟨hgal, hnb⟩ => OMA.P_mo_158395.galois_and_normal_basis_to_cleft hact hgal hnb⟩⟩
  · refine ⟨OMA.P_mo_158395.prodFstCoalgHom,
      OMA.P_mo_158395.prodFstCoalgHom_single,
      OMA.P_mo_158395.prodGroupAct_isRightHModCoalg,
      OMA.P_mo_158395.prodGroupAct_isQuotientCoalg,
      OMA.P_mo_158395.prodGroupAct_isCleftCoext, ?_, ?_, ?_⟩
    · exact (OMA.P_mo_158395.cleft_to_galois_and_normal_basis
        OMA.P_mo_158395.prodGroupAct_isRightHModCoalg
        OMA.P_mo_158395.prodGroupAct_isQuotientCoalg
        OMA.P_mo_158395.prodGroupAct_isCleftCoext).1
    · exact (OMA.P_mo_158395.cleft_to_galois_and_normal_basis
        OMA.P_mo_158395.prodGroupAct_isRightHModCoalg
        OMA.P_mo_158395.prodGroupAct_isQuotientCoalg
        OMA.P_mo_158395.prodGroupAct_isCleftCoext).2
    · exact OMA.P_mo_158395.cleft_to_crossed_coproduct
        OMA.P_mo_158395.prodGroupAct_isRightHModCoalg
        OMA.P_mo_158395.prodGroupAct_isQuotientCoalg
        OMA.P_mo_158395.prodGroupAct_isCleftCoext
