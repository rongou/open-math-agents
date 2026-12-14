import OMAStatements.S_mo_216256

/-!
# Proof of MathOverflow 216256: Half-twists, star structures, and bar involutions on Hopf algebras

Proves all five parts of `OMA.S_mo_216256.main` in full generality over any commutative
`StarRing R` and any `HopfAlgebra R H`, with a concrete non-commutative witness over
`(ℤ√(-1))[DihedralGroup 4]`.
-/

namespace OMA.P_mo_216256

open scoped TensorProduct
open Coalgebra Bialgebra HopfAlgebra OMA.S_mo_216256

section TensorMapApi

variable {R : Type*} {H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

private lemma tensorMap₂_tmul [StarRing R] (f : H →ₛₗ[starRingEnd R] H) (a b : H) :
    tensorMap₂ R H f (a ⊗ₜ[R] b) = f a ⊗ₜ[R] f b := rfl

private lemma tensorMap₂_comp_linear [StarRing R] (g : H →ₗ[R] H) (f : H →ₛₗ[starRingEnd R] H)
    (t : H ⊗[R] H) :
    tensorMap₂ R H (g.comp f) t = TensorProduct.map g g (tensorMap₂ R H f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma tensorMap₂_comm [StarRing R] (f : H →ₛₗ[starRingEnd R] H) (t : H ⊗[R] H) :
    tensorMap₂ R H f (TensorProduct.comm R H H t) =
      TensorProduct.comm R H H (tensorMap₂ R H f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma comm_involutive (t : H ⊗[R] H) :
    TensorProduct.comm R H H (TensorProduct.comm R H H t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma map_comm_apply (g : H →ₗ[R] H) (t : H ⊗[R] H) :
    TensorProduct.map g g (TensorProduct.comm R H H t) =
      TensorProduct.comm R H H (TensorProduct.map g g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorMapApi

section AntipodeIdentities

variable {R : Type*} {H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

private lemma sum_smul_counit {a : H} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    ∑ i ∈ r.index, counit (R := R) (r.right i) • r.left i = a := by
  have h1 := congrArg (TensorProduct.rid R H) (Coalgebra.sum_tmul_counit_eq (R := R) r)
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h1

private lemma counit_antipode (h : H) :
    counit (R := R) (antipode R h) = counit (R := R) h := by
  let r := Coalgebra.Repr.arbitrary R h
  have h1 := HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit r
  have h2 := congrArg (counit (R := R)) h1
  simp only [map_sum, Bialgebra.counit_mul, Bialgebra.counit_algebraMap] at h2
  have h3 : ∑ i ∈ r.index, counit (R := R) (r.left i) * counit (R := R) (antipode R (r.right i)) =
      counit (R := R) (antipode R (∑ i ∈ r.index, counit (R := R) (r.left i) • r.right i)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h3, Coalgebra.sum_counit_smul r] at h2
  exact h2

private def comulAntipodeΦ : H →ₗ[R] H →ₗ[R] H →ₗ[R] H ⊗[R] H where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c => (antipode R b ⊗ₜ[R] antipode R a) * comul (R := R) c
          map_add' := fun c₁ c₂ => by rw [map_add, mul_add]
          map_smul' := fun s c => by rw [map_smul, mul_smul_comm, RingHom.id_apply] }
      map_add' := fun b₁ b₂ => by
        ext c; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul, add_mul]
      map_smul' := fun s b => by
        ext c; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          ← TensorProduct.smul_tmul', smul_mul_assoc, RingHom.id_apply] }
  map_add' a₁ a₂ := by
    ext b c; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      TensorProduct.tmul_add, add_mul]
  map_smul' s a := by
    ext b c; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      TensorProduct.tmul_smul, smul_mul_assoc, RingHom.id_apply]

private def comulAntipodeL : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
  TensorProduct.lift (TensorProduct.lift (comulAntipodeΦ (R := R) (H := H)))

private def comulAntipodeΨ (a : H) : H →ₗ[R] H →ₗ[R] H →ₗ[R] H ⊗[R] H where
  toFun b :=
    { toFun := fun c =>
        { toFun := fun e => (antipode R b * c) ⊗ₜ[R] (antipode R a * e)
          map_add' := fun e₁ e₂ => by rw [mul_add, TensorProduct.tmul_add]
          map_smul' := fun s e => by rw [mul_smul_comm, TensorProduct.tmul_smul, RingHom.id_apply] }
      map_add' := fun c₁ c₂ => by
        ext e; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          mul_add, TensorProduct.add_tmul]
      map_smul' := fun s c => by
        ext e; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          mul_smul_comm, ← TensorProduct.smul_tmul', RingHom.id_apply] }
  map_add' b₁ b₂ := by
    ext c e; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, add_mul, TensorProduct.add_tmul]
  map_smul' s b := by
    ext c e; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      map_smul, smul_mul_assoc, ← TensorProduct.smul_tmul', RingHom.id_apply]

private def comulAntipodeM (a : H) : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
  TensorProduct.lift (TensorProduct.lift (comulAntipodeΨ (R := R) a))

private lemma comulAntipodeL_inner (a d : H) :
    comulAntipodeL (R := R) ((TensorProduct.assoc R H H H).symm (a ⊗ₜ[R] comul (R := R) d)) =
      (1 : H) ⊗ₜ[R] (antipode R a * d) := by
  have h1 : comulAntipodeL (R := R) ((TensorProduct.assoc R H H H).symm (a ⊗ₜ[R] comul (R := R) d)) =
      comulAntipodeM (R := R) a
        ((TensorProduct.assoc R H H H).symm (comul.lTensor H (comul (R := R) d))) := by
    let r₁ := Coalgebra.Repr.arbitrary R d
    rw [← r₁.eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul]
    change (antipode R (r₁.left j) ⊗ₜ[R] antipode R a) * comul (R := R) (r₁.right j) =
      comulAntipodeM (R := R) a
        ((TensorProduct.assoc R H H H).symm (r₁.left j ⊗ₜ[R] comul (R := R) (r₁.right j)))
    let r₂ := Coalgebra.Repr.arbitrary R (r₁.right j)
    rw [← r₂.eq, Finset.mul_sum, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  rw [h1]
  have hco2 : (TensorProduct.assoc R H H H).symm (comul.lTensor H (comul (R := R) d)) =
      comul.rTensor H (comul (R := R) d) := by
    have hc := congrArg (fun f => f d) (Coalgebra.coassoc_symm (R := R) (A := H))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hc
  rw [hco2]
  let r₁ := Coalgebra.Repr.arbitrary R d
  rw [← r₁.eq, map_sum, map_sum]
  have hstep : ∀ j ∈ r₁.index,
      comulAntipodeM (R := R) a ((comul (R := R) (r₁.left j)) ⊗ₜ[R] r₁.right j) =
        (1 : H) ⊗ₜ[R] (counit (R := R) (r₁.left j) • (antipode R a * r₁.right j)) := by
    intro j _
    let r₂ := Coalgebra.Repr.arbitrary R (r₁.left j)
    rw [← r₂.eq, TensorProduct.sum_tmul, map_sum]
    have hsum : ∑ k ∈ r₂.index,
        comulAntipodeM (R := R) a ((r₂.left k ⊗ₜ[R] r₂.right k) ⊗ₜ[R] r₁.right j) =
        (∑ k ∈ r₂.index, antipode R (r₂.left k) * r₂.right k) ⊗ₜ[R] (antipode R a * r₁.right j) := by
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hsum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r₂,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  calc ∑ j ∈ r₁.index, comulAntipodeM (R := R) a (comul.rTensor H (r₁.left j ⊗ₜ[R] r₁.right j))
      = ∑ j ∈ r₁.index, (1 : H) ⊗ₜ[R] (counit (R := R) (r₁.left j) • (antipode R a * r₁.right j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simpa only [LinearMap.rTensor_tmul] using hstep j hj
    _ = (1 : H) ⊗ₜ[R] (antipode R a * ∑ j ∈ r₁.index, counit (R := R) (r₁.left j) • r₁.right j) := by
        rw [Finset.mul_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
    _ = (1 : H) ⊗ₜ[R] (antipode R a * d) := by rw [Coalgebra.sum_counit_smul r₁]

private lemma comul_antipode_left_inv :
    let δ : H →ₗ[R] H ⊗[R] H := comul (R := R)
    let S : H →ₗ[R] H := antipode R
    let G : H →ₗ[R] H ⊗[R] H :=
      (TensorProduct.map S S).comp ((TensorProduct.comm R H H).toLinearMap.comp δ)
    WithConv.toConv G * WithConv.toConv δ = 1 := by
  intro δ S G
  apply WithConv.ofConv_injective
  ext h
  simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
    LinearMap.comp_apply]
  let r := Coalgebra.Repr.arbitrary R h
  have hcomul : comul (R := R) h = ∑ i ∈ r.index, r.left i ⊗ₜ[R] r.right i := r.eq.symm
  have hG : ∀ x : H, G x = TensorProduct.map S S (TensorProduct.comm R H H (comul (R := R) x)) :=
    fun _ => rfl
  have hlhs :
      (LinearMap.mul' R (H ⊗[R] H)) ((TensorProduct.map G δ) (comul (R := R) h)) =
        ∑ i ∈ r.index, G (r.left i) * comul (R := R) (r.right i) := by
    rw [hcomul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  rw [hlhs]
  have hL_left : comulAntipodeL (R := R) (comul.rTensor H (comul (R := R) h)) =
      ∑ i ∈ r.index, G (r.left i) * comul (R := R) (r.right i) := by
    rw [hcomul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.rTensor_tmul]
    let r' := Coalgebra.Repr.arbitrary R (r.left i)
    rw [← r'.eq, hG, ← r'.eq, map_sum, map_sum, Finset.sum_mul, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul]
    rfl
  rw [← hL_left]
  have hcoassoc : comul.rTensor H (comul (R := R) h) =
      (TensorProduct.assoc R H H H).symm (comul.lTensor H (comul (R := R) h)) := by
    have hc := congrArg (fun f => f h) (Coalgebra.coassoc_symm (R := R) (A := H))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hc.symm
  rw [hcoassoc, hcomul, map_sum, map_sum, map_sum]
  have hsum2 :
      ∑ i ∈ r.index, comulAntipodeL (R := R) ((TensorProduct.assoc R H H H).symm
          (comul.lTensor H (r.left i ⊗ₜ[R] r.right i))) =
        (1 : H) ⊗ₜ[R] (∑ i ∈ r.index, S (r.left i) * r.right i) := by
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [LinearMap.lTensor_tmul] using comulAntipodeL_inner (R := R) (r.left i) (r.right i)
  rw [hsum2, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

private lemma comul_antipode (h : H) :
    comul (R := R) (antipode R h) =
      TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H (comul (R := R) h)) := by
  let δ : H →ₗ[R] H ⊗[R] H := comul (R := R)
  let S : H →ₗ[R] H := antipode R
  let F : H →ₗ[R] H ⊗[R] H := δ.comp S
  let G : H →ₗ[R] H ⊗[R] H :=
    (TensorProduct.map S S).comp ((TensorProduct.comm R H H).toLinearMap.comp δ)
  have hR : WithConv.toConv δ * WithConv.toConv F = 1 :=
    LinearMap.comul_right_inv (R := R) (C := H)
  have hL : WithConv.toConv G * WithConv.toConv δ = 1 := comul_antipode_left_inv
  have hGF : WithConv.toConv G = WithConv.toConv F := calc
    WithConv.toConv G = WithConv.toConv G * 1 := (mul_one _).symm
    _ = WithConv.toConv G * (WithConv.toConv δ * WithConv.toConv F) := by rw [hR]
    _ = (WithConv.toConv G * WithConv.toConv δ) * WithConv.toConv F := (mul_assoc _ _ _).symm
    _ = 1 * WithConv.toConv F := by rw [hL]
    _ = WithConv.toConv F := one_mul _
  have hGF' : G = F := WithConv.toConv_injective hGF
  exact (congrArg (fun f => f h) hGF').symm

/-- For any involutive `R`-linear algebra automorphism and coalgebra antiautomorphism `α`,
the antipode satisfies `S ∘ α ∘ S ∘ α = id` and `α ∘ S ∘ α ∘ S = id`. -/
private lemma antipode_inv_of_lin_algAut_coalgAntiAut
    (α : H →ₗ[R] H)
    (hα_one : α 1 = 1)
    (hα_mul : ∀ x y : H, α (x * y) = α x * α y)
    (hα_inv : ∀ x : H, α (α x) = x)
    (hα_comul : ∀ x : H, comul (R := R) (α x) =
      TensorProduct.map α α (TensorProduct.comm R H H (comul (R := R) x)))
    (hα_counit : ∀ x : H, counit (R := R) (α x) = counit (R := R) x) :
    (∀ h : H, antipode R (α (antipode R (α h))) = h) ∧
    (∀ h : H, α (antipode R (α (antipode R h))) = h) := by
  let S : H →ₗ[R] H := antipode R
  let T : H →ₗ[R] H := S.comp (α.comp (S.comp α))
  have hST : WithConv.toConv S * WithConv.toConv T = 1 := by
    apply WithConv.ofConv_injective
    ext y
    simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
      LinearMap.comp_apply]
    let r := Coalgebra.Repr.arbitrary R (α y)
    have hcomul_y : comul (R := R) y = ∑ i ∈ r.index, α (r.right i) ⊗ₜ[R] α (r.left i) := by
      calc comul (R := R) y = comul (R := R) (α (α y)) := by rw [hα_inv]
        _ = TensorProduct.map α α (TensorProduct.comm R H H (comul (R := R) (α y))) := hα_comul (α y)
        _ = TensorProduct.map α α (TensorProduct.comm R H H
              (∑ i ∈ r.index, r.left i ⊗ₜ[R] r.right i)) := by rw [← r.eq]
        _ = ∑ i ∈ r.index, α (r.right i) ⊗ₜ[R] α (r.left i) := by
            simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul]
    rw [hcomul_y, map_sum, map_sum]
    have hsum : ∑ i ∈ r.index,
        LinearMap.mul' R H ((TensorProduct.map S T) (α (r.right i) ⊗ₜ[R] α (r.left i))) =
        ∑ i ∈ r.index, S (α (r.right i)) * S (α (S (r.left i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, T, LinearMap.comp_apply, hα_inv]
    rw [hsum]
    have h0 := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r
    have h1 := congrArg (fun z => S (α z)) h0
    simp only [map_sum] at h1
    have h1L : ∑ i ∈ r.index, S (α (S (r.left i) * r.right i)) =
        ∑ i ∈ r.index, S (α (r.right i)) * S (α (S (r.left i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hα_mul, HopfAlgebra.antipode_mul_antidistrib]
    rw [h1L] at h1
    rw [h1, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hα_one,
      HopfAlgebra.antipode_one, hα_counit, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  have hTid : WithConv.toConv T = WithConv.toConv LinearMap.id := calc
    WithConv.toConv T = 1 * WithConv.toConv T := (one_mul _).symm
    _ = (WithConv.toConv LinearMap.id * WithConv.toConv S) * WithConv.toConv T := by
        rw [LinearMap.id_mul_antipode]
    _ = WithConv.toConv LinearMap.id * (WithConv.toConv S * WithConv.toConv T) := mul_assoc _ _ _
    _ = WithConv.toConv LinearMap.id * 1 := by rw [hST]
    _ = WithConv.toConv LinearMap.id := mul_one _
  have hT_eq : T = LinearMap.id := WithConv.toConv_injective hTid
  have h1 : ∀ h : H, S (α (S (α h))) = h := fun h => congrArg (fun f => f h) hT_eq
  refine ⟨h1, fun h => ?_⟩
  have h2 := congrArg α (h1 (α h))
  simpa only [hα_inv] using h2

end AntipodeIdentities

section StarAntipodeIdentities

variable {R : Type*} {H : Type*} [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]

/-- For any Type I Hopf `*`-structure `s`, `(S ∘ s)² = id` on `H`. -/
private lemma antipode_star_involutive (s : HopfStarStructure R H) :
    ∀ h : H, antipode R (s.toFun (antipode R (s.toFun h))) = h := by
  let S : H →ₗ[R] H := antipode R
  let T : H →ₗ[R] H :=
    { toFun := fun h => S (s.toFun (S (s.toFun h)))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        simp only [map_smulₛₗ, starRingEnd_apply, star_star, RingHom.id_apply] }
  have hTS : WithConv.toConv T * WithConv.toConv S = 1 := by
    apply WithConv.ofConv_injective
    ext h
    simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
      LinearMap.comp_apply]
    let r := Coalgebra.Repr.arbitrary R (s.toFun h)
    have hcomul_h : comul (R := R) h =
        ∑ i ∈ r.index, s.toFun (r.left i) ⊗ₜ[R] s.toFun (r.right i) := by
      calc comul (R := R) h = comul (R := R) (s.toFun (s.toFun h)) := by rw [s.involutive]
        _ = tensorMap₂ R H s.toFun (comul (R := R) (s.toFun h)) := s.comul_map (s.toFun h)
        _ = tensorMap₂ R H s.toFun (∑ i ∈ r.index, r.left i ⊗ₜ[R] r.right i) := by rw [← r.eq]
        _ = ∑ i ∈ r.index, s.toFun (r.left i) ⊗ₜ[R] s.toFun (r.right i) := by
            simp only [map_sum, tensorMap₂_tmul]
    rw [hcomul_h, map_sum, map_sum]
    have hsum : ∑ i ∈ r.index,
        LinearMap.mul' R H ((TensorProduct.map T S) (s.toFun (r.left i) ⊗ₜ[R] s.toFun (r.right i))) =
        ∑ i ∈ r.index, S (s.toFun (S (r.left i))) * S (s.toFun (r.right i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, T, LinearMap.coe_mk, AddHom.coe_mk,
        s.involutive]
    rw [hsum]
    have h0 := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r
    have h1 := congrArg (fun z => S (s.toFun z)) h0
    simp only [map_sum] at h1
    have h1L : ∑ i ∈ r.index, S (s.toFun (S (r.left i) * r.right i)) =
        ∑ i ∈ r.index, S (s.toFun (S (r.left i))) * S (s.toFun (r.right i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [s.map_mul', HopfAlgebra.antipode_mul_antidistrib]
    rw [h1L] at h1
    rw [h1, Algebra.algebraMap_eq_smul_one, map_smulₛₗ, map_smul, s.map_one',
      HopfAlgebra.antipode_one, starRingEnd_apply, s.counit_map, star_star,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  have hTid : WithConv.toConv T = WithConv.toConv LinearMap.id := calc
    WithConv.toConv T = WithConv.toConv T * 1 := (mul_one _).symm
    _ = WithConv.toConv T * (WithConv.toConv S * WithConv.toConv LinearMap.id) := by
        rw [LinearMap.antipode_mul_id]
    _ = (WithConv.toConv T * WithConv.toConv S) * WithConv.toConv LinearMap.id := (mul_assoc _ _ _).symm
    _ = 1 * WithConv.toConv LinearMap.id := by rw [hTS]
    _ = WithConv.toConv LinearMap.id := one_mul _
  have hT_eq : T = LinearMap.id := WithConv.toConv_injective hTid
  exact fun h => congrArg (fun f => f h) hT_eq

private def antipodeCommC (f : H →ₛₗ[starRingEnd R] H) (a b : H) :
    H →ₗ[R] ConjMod R H where
  toFun c := ⟨antipode R (f a) * f b * f (antipode R c)⟩
  map_add' c₁ c₂ := congrArg ConjMod.mk (by rw [map_add, map_add, mul_add])
  map_smul' r c := congrArg ConjMod.mk (by
    change antipode R (f a) * f b * f (antipode R (r • c)) =
      star r • (antipode R (f a) * f b * f (antipode R c))
    rw [map_smul, map_smulₛₗ, starRingEnd_apply, mul_smul_comm])

private def antipodeCommBC (f : H →ₛₗ[starRingEnd R] H) (a : H) :
    H →ₗ[R] H →ₗ[R] ConjMod R H where
  toFun b := antipodeCommC f a b
  map_add' b₁ b₂ := LinearMap.ext fun c =>
    congrArg ConjMod.mk (by
      change antipode R (f a) * f (b₁ + b₂) * f (antipode R c) =
        antipode R (f a) * f b₁ * f (antipode R c) + antipode R (f a) * f b₂ * f (antipode R c)
      rw [map_add, mul_add, add_mul])
  map_smul' r b := LinearMap.ext fun c =>
    congrArg ConjMod.mk (by
      change antipode R (f a) * f (r • b) * f (antipode R c) =
        star r • (antipode R (f a) * f b * f (antipode R c))
      rw [map_smulₛₗ, starRingEnd_apply, mul_smul_comm, smul_mul_assoc])

private def antipodeCommTrilinear (f : H →ₛₗ[starRingEnd R] H) :
    H →ₗ[R] H →ₗ[R] H →ₗ[R] ConjMod R H where
  toFun a := antipodeCommBC f a
  map_add' a₁ a₂ := LinearMap.ext fun b => LinearMap.ext fun c =>
    congrArg ConjMod.mk (by
      change antipode R (f (a₁ + a₂)) * f b * f (antipode R c) =
        antipode R (f a₁) * f b * f (antipode R c) + antipode R (f a₂) * f b * f (antipode R c)
      rw [map_add, map_add, add_mul, add_mul])
  map_smul' r a := LinearMap.ext fun b => LinearMap.ext fun c =>
    congrArg ConjMod.mk (by
      change antipode R (f (r • a)) * f b * f (antipode R c) =
        star r • (antipode R (f a) * f b * f (antipode R c))
      rw [map_smulₛₗ, starRingEnd_apply, map_smul, smul_mul_assoc, smul_mul_assoc])

private def antipodeCommL (f : H →ₛₗ[starRingEnd R] H) :
    (H ⊗[R] H) ⊗[R] H →ₗ[R] ConjMod R H :=
  TensorProduct.lift (TensorProduct.lift (antipodeCommTrilinear f))

omit [StarRing R] [HopfAlgebra R H] in
private lemma conjMod_val_sum [Module R H] [StarRing R] {α : Type*} (s : Finset α)
    (g : α → ConjMod R H) :
    (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((g a).val + ·) ih

/-- Any antilinear bialgebra endomorphism automatically commutes with the antipode `S`. -/
private lemma antilinear_bialg_antipode_comm
    (f : H →ₛₗ[starRingEnd R] H)
    (hf_one : f 1 = 1)
    (hf_mul : ∀ x y : H, f (x * y) = f x * f y)
    (hf_comul : ∀ x : H, comul (R := R) (f x) = tensorMap₂ R H f (comul (R := R) x))
    (hf_counit : ∀ x : H, counit (R := R) (f x) = star (counit (R := R) x)) :
    ∀ x : H, f (antipode R x) = antipode R (f x) := by
  intro x
  let S : H →ₗ[R] H := antipode R
  let L := antipodeCommL (R := R) f
  have hL_tmul : ∀ a b c : H, (L ((a ⊗ₜ[R] b) ⊗ₜ[R] c)).val = S (f a) * f b * f (S c) :=
    fun _ _ _ => rfl
  have hleft : (L (comul.rTensor H (comul (R := R) x))).val = f (S x) := by
    let r := Coalgebra.Repr.arbitrary R x
    rw [← r.eq, map_sum, map_sum, conjMod_val_sum]
    have hterm : ∀ i ∈ r.index,
        (L (comul.rTensor H (r.left i ⊗ₜ[R] r.right i))).val =
          star (counit (R := R) (r.left i)) • f (S (r.right i)) := by
      intro i _
      simp only [LinearMap.rTensor_tmul]
      let r' := Coalgebra.Repr.arbitrary R (r.left i)
      rw [← r'.eq, TensorProduct.sum_tmul, map_sum, conjMod_val_sum]
      have hsub : ∑ j ∈ r'.index, (L ((r'.left j ⊗ₜ[R] r'.right j) ⊗ₜ[R] r.right i)).val =
          (∑ j ∈ r'.index, S (f (r'.left j)) * f (r'.right j)) * f (S (r.right i)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => hL_tmul _ _ _
      rw [hsub]
      have hcom : comul (R := R) (f (r.left i)) =
          ∑ j ∈ r'.index, f (r'.left j) ⊗ₜ[R] f (r'.right j) := by
        rw [hf_comul, ← r'.eq, map_sum]
        refine Finset.sum_congr rfl fun j _ => rfl
      have hmul_S : ∑ j ∈ r'.index, S (f (r'.left j)) * f (r'.right j) =
          algebraMap R H (counit (R := R) (f (r.left i))) := by
        have hma := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (f (r.left i))
        rw [hcom, map_sum, map_sum] at hma
        simpa only [LinearMap.rTensor_tmul, LinearMap.mul'_apply] using hma
      rw [hmul_S, hf_counit, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    calc ∑ i ∈ r.index, (L (comul.rTensor H (r.left i ⊗ₜ[R] r.right i))).val
        = ∑ i ∈ r.index, star (counit (R := R) (r.left i)) • f (S (r.right i)) :=
          Finset.sum_congr rfl hterm
      _ = f (S (∑ i ∈ r.index, counit (R := R) (r.left i) • r.right i)) := by
          simp only [map_sum, map_smul, map_smulₛₗ, starRingEnd_apply]
      _ = f (S x) := by rw [Coalgebra.sum_counit_smul r]
  have hright : (L ((TensorProduct.assoc R H H H).symm (comul.lTensor H (comul (R := R) x)))).val =
      S (f x) := by
    let r := Coalgebra.Repr.arbitrary R x
    rw [← r.eq, map_sum, map_sum, map_sum, conjMod_val_sum]
    have hterm : ∀ i ∈ r.index,
        (L ((TensorProduct.assoc R H H H).symm (comul.lTensor H (r.left i ⊗ₜ[R] r.right i)))).val =
          star (counit (R := R) (r.right i)) • S (f (r.left i)) := by
      intro i _
      simp only [LinearMap.lTensor_tmul]
      let r' := Coalgebra.Repr.arbitrary R (r.right i)
      rw [← r'.eq, TensorProduct.tmul_sum, map_sum, map_sum, conjMod_val_sum]
      have hsub : ∑ j ∈ r'.index, (L ((TensorProduct.assoc R H H H).symm
            (r.left i ⊗ₜ[R] (r'.left j ⊗ₜ[R] r'.right j)))).val =
          S (f (r.left i)) * f (∑ j ∈ r'.index, r'.left j * S (r'.right j)) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.assoc_symm_tmul, hL_tmul, mul_assoc, hf_mul]
      rw [hsub, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit r',
        Algebra.algebraMap_eq_smul_one, map_smulₛₗ, starRingEnd_apply, hf_one,
        mul_smul_comm, mul_one]
    calc ∑ i ∈ r.index,
          (L ((TensorProduct.assoc R H H H).symm (comul.lTensor H (r.left i ⊗ₜ[R] r.right i)))).val
        = ∑ i ∈ r.index, star (counit (R := R) (r.right i)) • S (f (r.left i)) :=
          Finset.sum_congr rfl hterm
      _ = S (f (∑ i ∈ r.index, counit (R := R) (r.right i) • r.left i)) := by
          simp only [map_sum, map_smulₛₗ, starRingEnd_apply, RingHom.id_apply]
      _ = S (f x) := by rw [sum_smul_counit r]
  have hcoassoc : comul.rTensor H (comul (R := R) x) =
      (TensorProduct.assoc R H H H).symm (comul.lTensor H (comul (R := R) x)) := by
    have hc := congrArg (fun g => g x) (Coalgebra.coassoc_symm (R := R) (A := H))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hc.symm
  rw [← hleft, hcoassoc, hright]

end StarAntipodeIdentities

section HalfTwistProperties

variable {R : Type*} {H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

private lemma halfTwistConj_eq_conj_inv [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) (h : H) :
    halfTwistConj R H X h = (X.val : H) * h * ((X.val⁻¹ : Hˣ) : H) := by
  change ((X.val⁻¹ : Hˣ) : H) * h * (X.val : H) = (X.val : H) * h * ((X.val⁻¹ : Hˣ) : H)
  have hc := X.sq_inv_central h
  rw [sq] at hc
  have h1 := congrArg (fun z => (X.val : H) * z * (X.val : H)) hc
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h1
  have h2 : (X.val : H) * h * ((X.val⁻¹ : Hˣ) : H) * ((X.val⁻¹ : Hˣ) : H) * (X.val : H) =
      (X.val : H) * h * ((X.val⁻¹ : Hˣ) : H) := by
    rw [mul_assoc ((X.val : H) * h * ((X.val⁻¹ : Hˣ) : H)), Units.inv_mul, mul_one]
  rw [h2] at h1
  exact h1

private lemma halfTwistConj_involutive [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) (h : H) :
    halfTwistConj R H X (halfTwistConj R H X h) = h := by
  rw [halfTwistConj_eq_conj_inv X (halfTwistConj R H X h)]
  change (X.val : H) * (((X.val⁻¹ : Hˣ) : H) * h * (X.val : H)) * ((X.val⁻¹ : Hˣ) : H) = h
  simp only [← mul_assoc, Units.mul_inv, one_mul]
  rw [mul_assoc, Units.mul_inv, mul_one]

private lemma halfTwistConj_one [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) :
    halfTwistConj R H X 1 = 1 := by
  change ((X.val⁻¹ : Hˣ) : H) * 1 * (X.val : H) = 1
  rw [mul_one, Units.inv_mul]

private lemma halfTwistConj_mul [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) (x y : H) :
    halfTwistConj R H X (x * y) = halfTwistConj R H X x * halfTwistConj R H X y := by
  change ((X.val⁻¹ : Hˣ) : H) * (x * y) * (X.val : H) =
    (((X.val⁻¹ : Hˣ) : H) * x * (X.val : H)) * (((X.val⁻¹ : Hˣ) : H) * y * (X.val : H))
  calc ((X.val⁻¹ : Hˣ) : H) * (x * y) * (X.val : H)
      = ((X.val⁻¹ : Hˣ) : H) * x * (1 * y) * (X.val : H) := by rw [one_mul, ← mul_assoc]
    _ = ((X.val⁻¹ : Hˣ) : H) * x * (((X.val : H) * ((X.val⁻¹ : Hˣ) : H)) * y) * (X.val : H) := by
        rw [Units.mul_inv]
    _ = (((X.val⁻¹ : Hˣ) : H) * x * (X.val : H)) * (((X.val⁻¹ : Hˣ) : H) * y * (X.val : H)) := by
        simp only [mul_assoc]

private lemma comul_halfTwistConj [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) (h : H) :
    comul (R := R) (halfTwistConj R H X h) =
      TensorProduct.map (halfTwistConj R H X) (halfTwistConj R H X)
        (TensorProduct.comm R H H (comul (R := R) h)) := by
  let u : H := (X.val : H)
  let v : H := ((X.val⁻¹ : Hˣ) : H)
  have huv : u * v = 1 := Units.mul_inv X.val
  have hvu : v * u = 1 := Units.inv_mul X.val
  have htu_tv : (u ⊗ₜ[R] u) * (v ⊗ₜ[R] v) = (1 : H ⊗[R] H) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, huv, Algebra.TensorProduct.one_def]
  have hΔu : comul (R := R) u = (u ⊗ₜ[R] u) * (qt.Rmat : H ⊗[R] H) := by
    calc comul (R := R) u = (1 : H ⊗[R] H) * comul (R := R) u := (one_mul _).symm
      _ = ((u ⊗ₜ[R] u) * (v ⊗ₜ[R] v)) * comul (R := R) u := by rw [htu_tv]
      _ = (u ⊗ₜ[R] u) * ((v ⊗ₜ[R] v) * comul (R := R) u) := mul_assoc _ _ _
      _ = (u ⊗ₜ[R] u) * (qt.Rmat : H ⊗[R] H) := by rw [X.r_matrix_eq]
  have hΔv : comul (R := R) v = ((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v) := by
    have hmul : comul (R := R) v * comul (R := R) u = (1 : H ⊗[R] H) := by
      rw [← Bialgebra.comul_mul, hvu, Bialgebra.comul_one]
    calc comul (R := R) v
        = comul (R := R) v * (1 : H ⊗[R] H) := (mul_one _).symm
      _ = comul (R := R) v * ((u ⊗ₜ[R] u) * (v ⊗ₜ[R] v)) := by rw [htu_tv]
      _ = comul (R := R) v * ((u ⊗ₜ[R] u) * ((qt.Rmat : H ⊗[R] H) *
            ((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H)) * (v ⊗ₜ[R] v)) := by
          rw [Units.mul_inv, mul_one]
      _ = (comul (R := R) v * ((u ⊗ₜ[R] u) * (qt.Rmat : H ⊗[R] H))) *
            (((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v)) := by
          simp only [mul_assoc]
      _ = (comul (R := R) v * comul (R := R) u) *
            (((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v)) := by rw [← hΔu]
      _ = ((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v) := by rw [hmul, one_mul]
  have hconj_t : ∀ t : H ⊗[R] H,
      (u ⊗ₜ[R] u) * t * (v ⊗ₜ[R] v) =
        TensorProduct.map (halfTwistConj R H X) (halfTwistConj R H X) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [mul_zero, zero_mul, map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.map_tmul, halfTwistConj_eq_conj_inv X a, halfTwistConj_eq_conj_inv X b]
    | add x y hx hy => rw [mul_add, add_mul, map_add, hx, hy]
  calc comul (R := R) (halfTwistConj R H X h)
      = comul (R := R) (u * h * v) := by rw [halfTwistConj_eq_conj_inv X h]
    _ = comul (R := R) u * comul (R := R) h * comul (R := R) v := by
        rw [Bialgebra.comul_mul, Bialgebra.comul_mul]
    _ = ((u ⊗ₜ[R] u) * (qt.Rmat : H ⊗[R] H)) * comul (R := R) h *
          (((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v)) := by rw [hΔu, hΔv]
    _ = (u ⊗ₜ[R] u) * ((qt.Rmat : H ⊗[R] H) * comul (R := R) h) *
          ((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v) := by simp only [mul_assoc]
    _ = (u ⊗ₜ[R] u) * (TensorProduct.comm R H H (comul (R := R) h) * (qt.Rmat : H ⊗[R] H)) *
          ((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (v ⊗ₜ[R] v) := by rw [qt.intertwine h]
    _ = (u ⊗ₜ[R] u) * TensorProduct.comm R H H (comul (R := R) h) *
          ((qt.Rmat : H ⊗[R] H) * ((qt.Rmat⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H)) * (v ⊗ₜ[R] v) := by
        simp only [mul_assoc]
    _ = (u ⊗ₜ[R] u) * TensorProduct.comm R H H (comul (R := R) h) * (v ⊗ₜ[R] v) := by
        rw [Units.mul_inv, mul_one]
    _ = TensorProduct.map (halfTwistConj R H X) (halfTwistConj R H X)
          (TensorProduct.comm R H H (comul (R := R) h)) := hconj_t _

private lemma counit_halfTwistConj [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) (h : H) :
    counit (R := R) (halfTwistConj R H X h) = counit (R := R) h := by
  have hv : counit (R := R) ((X.val⁻¹ : Hˣ) : H) = 1 := by
    have h1 := Bialgebra.counit_mul (R := R) ((X.val⁻¹ : Hˣ) : H) (X.val : H)
    rw [Units.inv_mul, Bialgebra.counit_one, X.counit_val, mul_one] at h1
    exact h1.symm
  change counit (R := R) (((X.val⁻¹ : Hˣ) : H) * h * (X.val : H)) = counit (R := R) h
  rw [Bialgebra.counit_mul, Bialgebra.counit_mul, hv, X.counit_val, one_mul, mul_one]

private lemma antipode_halfTwistConj_inv [StarRing R] {qt : QuasitriangularStruct R H}
    (X : HalfTwist R H qt) :
    (∀ h : H, antipode R (halfTwistConj R H X (antipode R (halfTwistConj R H X h))) = h) ∧
    (∀ h : H, halfTwistConj R H X (antipode R (halfTwistConj R H X (antipode R h))) = h) :=
  antipode_inv_of_lin_algAut_coalgAntiAut
    (halfTwistConj R H X)
    (halfTwistConj_one X)
    (halfTwistConj_mul X)
    (halfTwistConj_involutive X)
    (comul_halfTwistConj X)
    (counit_halfTwistConj X)

end HalfTwistProperties

section GeneralRelation

variable {R : Type*} {H : Type*} [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]

/-- Build the antilinear Hopf endomorphism `β = C_X ∘ S ∘ s` from a Type I Hopf `*`-structure. -/
private def starToEnd {qt : QuasitriangularStruct R H} (X : HalfTwist R H qt)
    (s : HopfStarStructure R H) : AntilinearHopfEnd R H :=
  let f : H →ₛₗ[starRingEnd R] H := (halfTwistConj R H X).comp ((antipode R).comp s.toFun)
  have hf_one : f 1 = 1 := by
    simp only [f, LinearMap.comp_apply, s.map_one', HopfAlgebra.antipode_one, halfTwistConj_one]
  have hf_mul : ∀ x y : H, f (x * y) = f x * f y := by
    intro x y
    simp only [f, LinearMap.comp_apply, s.map_mul', HopfAlgebra.antipode_mul_antidistrib,
      halfTwistConj_mul]
  have hf_comul : ∀ x : H, comul (R := R) (f x) = tensorMap₂ R H f (comul (R := R) x) := by
    intro x
    simp only [f, LinearMap.comp_apply]
    rw [comul_halfTwistConj, comul_antipode, s.comul_map,
      ← map_comm_apply, comm_involutive, ← tensorMap₂_comp_linear,
      ← tensorMap₂_comp_linear]
  have hf_counit : ∀ x : H, counit (R := R) (f x) = star (counit (R := R) x) := by
    intro x
    simp only [f, LinearMap.comp_apply, counit_halfTwistConj, counit_antipode, s.counit_map]
  { toFun := f
    map_one' := hf_one
    map_mul' := hf_mul
    comul_map := hf_comul
    counit_map := hf_counit
    antipode_comm := antilinear_bialg_antipode_comm f hf_one hf_mul hf_comul hf_counit }

/-- Build a Type I Hopf `*`-structure `s = C_X ∘ S ∘ b` from an `X`-compatible bar involution `b`. -/
private def barToStar {qt : QuasitriangularStruct R H} (X : HalfTwist R H qt)
    (b : CompatibleBar R H qt X) : CompatibleStar R H qt X :=
  let f : H →ₛₗ[starRingEnd R] H := (halfTwistConj R H X).comp ((antipode R).comp b.1.toFun)
  have hCSCS := (antipode_halfTwistConj_inv X).2
  have hSCSC := (antipode_halfTwistConj_inv X).1
  have hinv : ∀ x : H, f (f x) = x := by
    intro x
    simp only [f, LinearMap.comp_apply]
    rw [← b.2, b.1.antipode_comm, hCSCS, b.1.involutive]
  have hone : f 1 = 1 := by
    simp only [f, LinearMap.comp_apply, b.1.map_one', HopfAlgebra.antipode_one, halfTwistConj_one]
  have hmul : ∀ x y : H, f (x * y) = f y * f x := by
    intro x y
    simp only [f, LinearMap.comp_apply, b.1.map_mul', HopfAlgebra.antipode_mul_antidistrib,
      halfTwistConj_mul]
  have hcomul : ∀ x : H, comul (R := R) (f x) = tensorMap₂ R H f (comul (R := R) x) := by
    intro x
    simp only [f, LinearMap.comp_apply]
    rw [comul_halfTwistConj, comul_antipode, b.1.comul_map,
      ← map_comm_apply, comm_involutive, ← tensorMap₂_comp_linear,
      ← tensorMap₂_comp_linear]
  have hcounit : ∀ x : H, counit (R := R) (f x) = star (counit (R := R) x) := by
    intro x
    simp only [f, LinearMap.comp_apply, counit_halfTwistConj, counit_antipode, b.1.counit_map]
  ⟨{ toFun := f
     involutive := hinv
     map_one' := hone
     map_mul' := hmul
     comul_map := hcomul
     counit_map := hcounit },
   fun h => by
     simp only [f, LinearMap.comp_apply]
     rw [hCSCS, ← b.2, hSCSC]⟩

private def starToBar {qt : QuasitriangularStruct R H} (X : HalfTwist R H qt)
    (s : CompatibleStar R H qt X) : CompatibleBar R H qt X :=
  let β := starToEnd X s.1
  have hSstar := antipode_star_involutive s.1
  ⟨{ toAntilinearHopfEnd := β
     involutive := fun h => by
       change halfTwistConj R H X
         (antipode R (s.1.toFun (halfTwistConj R H X (antipode R (s.1.toFun h))))) = h
       rw [s.2, halfTwistConj_involutive, hSstar] },
   fun h => by
     change halfTwistConj R H X (halfTwistConj R H X (antipode R (s.1.toFun h))) =
       halfTwistConj R H X (antipode R (s.1.toFun (halfTwistConj R H X h)))
     rw [s.2]⟩

private lemma involutive_iff_central {qt : QuasitriangularStruct R H} (X : HalfTwist R H qt)
    (s : HopfStarStructure R H) :
    (∀ h : H,
        halfTwistConj R H X
          (antipode R (s.toFun (halfTwistConj R H X (antipode R (s.toFun h))))) = h) ↔
      ∀ z : H,
        ((X.val : H) * antipode R (s.toFun ((X.val⁻¹ : Hˣ) : H))) * z =
          z * ((X.val : H) * antipode R (s.toFun ((X.val⁻¹ : Hˣ) : H))) := by
  let ψ : H → H := fun h => antipode R (s.toFun h)
  have hψ_inv : ∀ h : H, ψ (ψ h) = h := antipode_star_involutive s
  have hψ_one : ψ 1 = 1 := by simp only [ψ, s.map_one', HopfAlgebra.antipode_one]
  have hψ_mul : ∀ x y : H, ψ (x * y) = ψ x * ψ y := by
    intro x y; simp only [ψ, s.map_mul', HopfAlgebra.antipode_mul_antidistrib]
  have hψX_mul : ψ (X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H) = 1 := by
    rw [← hψ_mul, Units.mul_inv, hψ_one]
  have hψX_inv_mul : ψ ((X.val⁻¹ : Hˣ) : H) * ψ (X.val : H) = 1 := by
    rw [← hψ_mul, Units.inv_mul, hψ_one]
  constructor
  · intro hinv z
    have hcomm : ∀ y : H, ψ (halfTwistConj R H X y) = halfTwistConj R H X (ψ y) := by
      intro y
      have h1 := congrArg (halfTwistConj R H X) (hinv (ψ y))
      simpa only [ψ, hψ_inv, halfTwistConj_involutive] using h1
    have h2 := hcomm (ψ z)
    rw [hψ_inv] at h2
    change ψ (((X.val⁻¹ : Hˣ) : H) * ψ z * (X.val : H)) =
      ((X.val⁻¹ : Hˣ) : H) * z * (X.val : H) at h2
    rw [hψ_mul, hψ_mul, hψ_inv] at h2
    have h3 := congrArg (fun w => (X.val : H) * w * ψ ((X.val⁻¹ : Hˣ) : H)) h2
    calc ((X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H)) * z
        = (X.val : H) * (ψ ((X.val⁻¹ : Hˣ) : H) * z *
            (ψ (X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H))) := by
          rw [hψX_mul, mul_one]; simp only [mul_assoc]
      _ = (X.val : H) * (ψ ((X.val⁻¹ : Hˣ) : H) * z * ψ (X.val : H)) *
            ψ ((X.val⁻¹ : Hˣ) : H) := by simp only [mul_assoc]
      _ = (X.val : H) * (((X.val⁻¹ : Hˣ) : H) * z * (X.val : H)) *
            ψ ((X.val⁻¹ : Hˣ) : H) := h3
      _ = ((X.val : H) * ((X.val⁻¹ : Hˣ) : H)) * z *
            ((X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H)) := by simp only [mul_assoc]
      _ = z * ((X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H)) := by rw [Units.mul_inv, one_mul]
  · intro hcent h
    have hcomm_z : ∀ z : H, ψ ((X.val⁻¹ : Hˣ) : H) * z * ψ (X.val : H) =
        ((X.val⁻¹ : Hˣ) : H) * z * (X.val : H) := by
      intro z
      have h1 := congrArg (fun w => ((X.val⁻¹ : Hˣ) : H) * w * ψ (X.val : H)) (hcent z)
      calc ψ ((X.val⁻¹ : Hˣ) : H) * z * ψ (X.val : H)
          = (((X.val⁻¹ : Hˣ) : H) * (X.val : H)) *
              (ψ ((X.val⁻¹ : Hˣ) : H) * z * ψ (X.val : H)) := by rw [Units.inv_mul, one_mul]
        _ = ((X.val⁻¹ : Hˣ) : H) * (((X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H)) * z) *
              ψ (X.val : H) := by simp only [mul_assoc]
        _ = ((X.val⁻¹ : Hˣ) : H) * (z * ((X.val : H) * ψ ((X.val⁻¹ : Hˣ) : H))) *
              ψ (X.val : H) := h1
        _ = ((X.val⁻¹ : Hˣ) : H) * z * (X.val : H) *
              (ψ ((X.val⁻¹ : Hˣ) : H) * ψ (X.val : H)) := by simp only [mul_assoc]
        _ = ((X.val⁻¹ : Hˣ) : H) * z * (X.val : H) := by rw [hψX_inv_mul, mul_one]
    have hstep : ψ (halfTwistConj R H X (ψ h)) = halfTwistConj R H X h := by
      change ψ (((X.val⁻¹ : Hˣ) : H) * ψ h * (X.val : H)) =
        ((X.val⁻¹ : Hˣ) : H) * h * (X.val : H)
      rw [hψ_mul, hψ_mul, hψ_inv]
      exact hcomm_z h
    change halfTwistConj R H X (ψ (halfTwistConj R H X (ψ h))) = h
    rw [hstep, halfTwistConj_involutive]

private def compatEquiv {qt : QuasitriangularStruct R H} (X : HalfTwist R H qt) :
    CompatibleStar R H qt X ≃ CompatibleBar R H qt X where
  toFun := starToBar X
  invFun := barToStar X
  left_inv s := by
    apply Subtype.ext
    cases s with | mk s hs =>
    cases s with | mk f hinv hone hmul hcomul hcounit =>
    simp only [barToStar, starToBar, starToEnd]
    congr 1
    ext h
    simp only [LinearMap.comp_apply]
    exact (antipode_halfTwistConj_inv X).2 (f h)
  right_inv b := by
    apply Subtype.ext
    cases b with | mk b hb =>
    cases b with | mk e hinv =>
    cases e with | mk f hone hmul hcomul hcounit hant =>
    simp only [starToBar, barToStar, starToEnd]
    congr 1
    congr 1
    ext h
    simp only [LinearMap.comp_apply]
    exact (antipode_halfTwistConj_inv X).2 (f h)

private def typeIIToEnd (s₂ : HopfStarStructureTypeII R H) : AntilinearHopfEnd R H :=
  let f : H →ₛₗ[starRingEnd R] H := (antipode R).comp s₂.toFun
  have hf_one : f 1 = 1 := by
    simp only [f, LinearMap.comp_apply, s₂.map_one', HopfAlgebra.antipode_one]
  have hf_mul : ∀ x y : H, f (x * y) = f x * f y := by
    intro x y
    simp only [f, LinearMap.comp_apply, s₂.map_mul', HopfAlgebra.antipode_mul_antidistrib]
  have hf_comul : ∀ x : H, comul (R := R) (f x) = tensorMap₂ R H f (comul (R := R) x) := by
    intro x
    simp only [f, LinearMap.comp_apply]
    rw [comul_antipode, s₂.comul_map, tensorMap₂_comm, comm_involutive, ← tensorMap₂_comp_linear]
  have hf_counit : ∀ x : H, counit (R := R) (f x) = star (counit (R := R) x) := by
    intro x
    simp only [f, LinearMap.comp_apply, counit_antipode, s₂.counit_map]
  { toFun := f
    map_one' := hf_one
    map_mul' := hf_mul
    comul_map := hf_comul
    counit_map := hf_counit
    antipode_comm := antilinear_bialg_antipode_comm f hf_one hf_mul hf_comul hf_counit }

end GeneralRelation

noncomputable section ConcreteWitness

private abbrev R₀ := ℤ√(-1)
private abbrev G₀ := DihedralGroup 4
private abbrev H₀ := MonoidAlgebra R₀ G₀

private lemma comul_single_eq (g : G₀) (c : R₀) :
    comul (R := R₀) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g c ⊗ₜ[R₀] MonoidAlgebra.single g (1 : R₀) := by
  rw [MonoidAlgebra.comul_single]
  have hc : comul (R := R₀) c = (1 : R₀) ⊗ₜ[R₀] c := rfl
  rw [hc, TensorProduct.map_tmul]
  change MonoidAlgebra.single g (1 : R₀) ⊗ₜ[R₀] MonoidAlgebra.single g c =
    MonoidAlgebra.single g c ⊗ₜ[R₀] MonoidAlgebra.single g (1 : R₀)
  have hsmul : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : R₀) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

private lemma monoidAlgebra_cocomm (h : H₀) :
    TensorProduct.comm R₀ H₀ H₀ (comul (R := R₀) h) = comul (R := R₀) h := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c =>
    rw [comul_single_eq, TensorProduct.comm_tmul]
    have hsmul : ∀ (a : R₀), MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : R₀) := by
      intro a; rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul c, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

private def qt₀ : QuasitriangularStruct R₀ H₀ where
  Rmat := 1
  intertwine h := by
    simp only [Units.val_one, one_mul, mul_one, monoidAlgebra_cocomm]

private def s0Elem : G₀ := DihedralGroup.sr 0
private def r1Elem : G₀ := DihedralGroup.r 1

private lemma s0_mul_s0 : s0Elem * s0Elem = 1 := by decide

private def X₀Unit : H₀ˣ where
  val := MonoidAlgebra.single s0Elem (1 : R₀)
  inv := MonoidAlgebra.single s0Elem (1 : R₀)
  val_inv := by
    rw [MonoidAlgebra.single_mul_single, s0_mul_s0, mul_one, MonoidAlgebra.one_def]
  inv_val := by
    rw [MonoidAlgebra.single_mul_single, s0_mul_s0, mul_one, MonoidAlgebra.one_def]

private def X₀ : HalfTwist R₀ H₀ qt₀ where
  val := X₀Unit
  sq_inv_central h := by
    have hsq : ((X₀Unit⁻¹ : H₀ˣ) : H₀) ^ 2 = 1 := by
      rw [sq]
      exact X₀Unit.val_inv
    rw [hsq, one_mul, mul_one]
  r_matrix_eq := by
    change (MonoidAlgebra.single s0Elem (1 : R₀) ⊗ₜ[R₀] MonoidAlgebra.single s0Elem (1 : R₀)) *
        comul (R := R₀) (MonoidAlgebra.single s0Elem (1 : R₀)) = 1
    rw [MonoidAlgebra.comul_single]
    change (MonoidAlgebra.single s0Elem (1 : R₀) ⊗ₜ[R₀] MonoidAlgebra.single s0Elem (1 : R₀)) *
        (MonoidAlgebra.single s0Elem (1 : R₀) ⊗ₜ[R₀] MonoidAlgebra.single s0Elem (1 : R₀)) = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, s0_mul_s0, mul_one,
      ← MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
  counit_val := by
    change counit (R := R₀) (MonoidAlgebra.single s0Elem (1 : R₀)) = 1
    rw [MonoidAlgebra.counit_single]
    rfl

private def groupHopfStarLift (α : G₀ ≃* G₀) : (G₀ →₀ R₀) →ₗ[R₀] ConjMod R₀ H₀ :=
  Finsupp.lsum R₀ fun g : G₀ =>
    { toFun := fun c : R₀ => (⟨MonoidAlgebra.single (α g)⁻¹ (star c)⟩ : ConjMod R₀ H₀)
      map_add' := fun c₁ c₂ => congrArg ConjMod.mk (by rw [star_add, MonoidAlgebra.single_add])
      map_smul' := fun r c => congrArg ConjMod.mk (by
        change MonoidAlgebra.single (α g)⁻¹ (star (r * c)) =
          star r • MonoidAlgebra.single (α g)⁻¹ (star c)
        rw [star_mul, mul_comm (star c), MonoidAlgebra.smul_single, smul_eq_mul]) }

/-- Construct a Type I Hopf `*`-structure on `MonoidAlgebra R₀ G₀` from any involutive group
automorphism `α : G₀ ≃* G₀` via `single g c ↦ single (α g)⁻¹ (star c)`. -/
private def groupHopfStar (α : G₀ ≃* G₀) (hα : ∀ g : G₀, α (α g) = g) :
    HopfStarStructure R₀ H₀ :=
  let f : H₀ →ₛₗ[starRingEnd R₀] H₀ :=
    { toFun := fun h => (groupHopfStarLift α h.coeff).val
      map_add' := fun x y => congrArg ConjMod.val (map_add (groupHopfStarLift α) x.coeff y.coeff)
      map_smul' := fun r x => congrArg ConjMod.val (map_smul (groupHopfStarLift α) r x.coeff) }
  have hf_single : ∀ (g : G₀) (c : R₀), f (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (α g)⁻¹ (star c) := fun g c => by
    change (groupHopfStarLift α (Finsupp.single g c)).val = MonoidAlgebra.single (α g)⁻¹ (star c)
    simp only [groupHopfStarLift, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
  { toFun := f
    involutive := fun h => by
      induction h using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | single g c =>
        rw [hf_single, hf_single, map_inv, hα, inv_inv, star_star]
    map_one' := by
      rw [MonoidAlgebra.one_def, hf_single, map_one, inv_one, star_one]
    map_mul' := fun x y => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp only [zero_mul, map_zero, mul_zero]
      | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, mul_add, hx₁, hx₂]
      | single g₁ c₁ =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp only [mul_zero, map_zero, zero_mul]
        | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, add_mul, hy₁, hy₂]
        | single g₂ c₂ =>
          rw [MonoidAlgebra.single_mul_single, hf_single, hf_single, hf_single,
            MonoidAlgebra.single_mul_single, map_mul, mul_inv_rev, star_mul, mul_comm (star c₂)]
    comul_map := fun h => by
      induction h using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | single g c =>
        rw [hf_single, comul_single_eq, comul_single_eq, tensorMap₂_tmul,
          hf_single, hf_single, star_one]
    counit_map := fun h => by
      induction h using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero, star_zero]
      | add x y hx hy => simp only [map_add, star_add, hx, hy]
      | single g c =>
        rw [hf_single, MonoidAlgebra.counit_single, MonoidAlgebra.counit_single]
        rfl }

private lemma refl_involutive : ∀ g : G₀, (MulEquiv.refl G₀) ((MulEquiv.refl G₀) g) = g :=
  fun _ => rfl

private def conjByR1 : G₀ ≃* G₀ where
  toFun g := r1Elem * g * r1Elem⁻¹
  invFun g := r1Elem⁻¹ * g * r1Elem
  left_inv g := by simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  right_inv g := by simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  map_mul' a b := by simp only [mul_assoc, inv_mul_cancel_left]

private lemma conjByR1_involutive : ∀ g : G₀, conjByR1 (conjByR1 g) = g := by decide

private lemma groupHopfStar_single (α : G₀ ≃* G₀) (hα : ∀ g : G₀, α (α g) = g)
    (g : G₀) (c : R₀) :
    (groupHopfStar α hα).toFun (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (α g)⁻¹ (star c) := by
  change (groupHopfStarLift α (Finsupp.single g c)).val = MonoidAlgebra.single (α g)⁻¹ (star c)
  simp only [groupHopfStarLift, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]

private lemma halfTwistConj_X₀_single (g : G₀) (c : R₀) :
    halfTwistConj R₀ H₀ X₀ (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (s0Elem * g * s0Elem) c := by
  change MonoidAlgebra.single s0Elem (1 : R₀) * MonoidAlgebra.single g c *
      MonoidAlgebra.single s0Elem (1 : R₀) = MonoidAlgebra.single (s0Elem * g * s0Elem) c
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]

private def s₁Compat : CompatibleStar R₀ H₀ qt₀ X₀ :=
  ⟨groupHopfStar (MulEquiv.refl G₀) refl_involutive, fun h => by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g c =>
      rw [groupHopfStar_single, MonoidAlgebra.antipode_single, halfTwistConj_X₀_single,
        halfTwistConj_X₀_single, groupHopfStar_single, MonoidAlgebra.antipode_single]
      simp only [MulEquiv.refl_apply, inv_inv]⟩

private lemma conjByR1_comm_s0 : ∀ g : G₀,
    s0Elem * conjByR1 g * s0Elem = conjByR1 (s0Elem * g * s0Elem) := by decide

private def s₂Compat : CompatibleStar R₀ H₀ qt₀ X₀ :=
  ⟨groupHopfStar conjByR1 conjByR1_involutive, fun h => by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g c =>
      rw [groupHopfStar_single, MonoidAlgebra.antipode_single, halfTwistConj_X₀_single,
        halfTwistConj_X₀_single, groupHopfStar_single, MonoidAlgebra.antipode_single]
      simp only [inv_inv, conjByR1_comm_s0]⟩

private lemma single_ne_single_of_ne {g₁ g₂ : G₀} (hne : g₁ ≠ g₂) :
    MonoidAlgebra.single g₁ (1 : R₀) ≠ MonoidAlgebra.single g₂ (1 : R₀) := by
  intro heq
  exact hne ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : R₀) ≠ 0)).mp heq)

end ConcreteWitness

private theorem main_proof : type_of% @OMA.S_mo_216256.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Naive 2-fold composition forces commutativity.
    intro R H _ _ _ _ qt X s b hcomp x y
    have hmul_eq : ∀ a c : H, s.toFun (a * c) = s.toFun a * s.toFun c := by
      intro a c
      rcases hcomp with h1 | h2
      · rw [h1 (a * c), h1 a, h1 c, b.map_mul', halfTwistConj_mul]
      · rw [h2 (a * c), h2 a, h2 c, halfTwistConj_mul, b.map_mul']
    have hcomm : ∀ a c : H, s.toFun c * s.toFun a = s.toFun a * s.toFun c := fun a c =>
      (s.map_mul' a c).symm.trans (hmul_eq a c)
    have hxy := hcomm (s.toFun y) (s.toFun x)
    simpa only [s.involutive] using hxy
  · -- Part 2: Structural properties of C_X and automatic bijectivity of S.
    intro R H _ _ _ _ qt X
    refine ⟨halfTwistConj_eq_conj_inv X, halfTwistConj_involutive X, halfTwistConj_mul X,
      comul_halfTwistConj X, counit_halfTwistConj X, (antipode_halfTwistConj_inv X).1,
      (antipode_halfTwistConj_inv X).2⟩
  · -- Part 3: Exact general law β = C_X ∘ S ∘ *, centrality criterion, and symmetric bijection.
    intro R H _ _ _ _ qt X
    refine ⟨fun s => ⟨⟨starToEnd X s, fun _ => rfl⟩, involutive_iff_central X s,
      antipode_star_involutive s⟩,
      ⟨compatEquiv X, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · -- Part 4: Contrast with Type II Hopf *-structures.
    intro R H _ _ _ _ qt X s₂
    refine ⟨⟨typeIIToEnd s₂, fun _ => rfl⟩, fun h => ?_⟩
    rw [comul_halfTwistConj, comul_antipode, s₂.comul_map, tensorMap₂_comm, comm_involutive,
      ← tensorMap₂_comp_linear, ← tensorMap₂_comm, ← tensorMap₂_comp_linear]
  · -- Part 5: Concrete non-commutative witness over ℤ√(-1)[DihedralGroup 4].
    let e := compatEquiv X₀
    refine ⟨qt₀, X₀, s₁Compat, s₂Compat, e s₁Compat, e s₂Compat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Non-commutativity of ℤ√(-1)[D_4]
      refine ⟨MonoidAlgebra.single r1Elem (1 : R₀), MonoidAlgebra.single s0Elem (1 : R₀), ?_⟩
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one]
      exact single_ne_single_of_ne (by decide)
    · -- Nontrivial half-twist C_X
      refine ⟨MonoidAlgebra.single r1Elem (1 : R₀), ?_⟩
      rw [halfTwistConj_X₀_single]
      exact single_ne_single_of_ne (by decide)
    · -- b₁ = C_X ∘ S ∘ s₁
      intro h; rfl
    · -- b₂ = C_X ∘ S ∘ s₂
      intro h; rfl
    · -- s₁ ≠ s₂
      refine ⟨MonoidAlgebra.single s0Elem (1 : R₀), ?_⟩
      change (groupHopfStar (MulEquiv.refl G₀) refl_involutive).toFun
          (MonoidAlgebra.single s0Elem (1 : R₀)) ≠
        (groupHopfStar conjByR1 conjByR1_involutive).toFun
          (MonoidAlgebra.single s0Elem (1 : R₀))
      rw [groupHopfStar_single, groupHopfStar_single, star_one]
      exact single_ne_single_of_ne (by decide)
    · -- b₁ ≠ b₂
      refine ⟨MonoidAlgebra.single s0Elem (1 : R₀), ?_⟩
      change halfTwistConj R₀ H₀ X₀ (antipode R₀ ((groupHopfStar (MulEquiv.refl G₀)
          refl_involutive).toFun (MonoidAlgebra.single s0Elem (1 : R₀)))) ≠
        halfTwistConj R₀ H₀ X₀ (antipode R₀ ((groupHopfStar conjByR1
          conjByR1_involutive).toFun (MonoidAlgebra.single s0Elem (1 : R₀))))
      rw [groupHopfStar_single, groupHopfStar_single, star_one,
        MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single,
        HopfAlgebra.antipode_one, halfTwistConj_X₀_single, halfTwistConj_X₀_single]
      exact single_ne_single_of_ne (by decide)
    · -- Nontrivial central obstruction X * S(s₂(X⁻¹)) ≠ 1
      change MonoidAlgebra.single s0Elem (1 : R₀) *
          antipode R₀ ((groupHopfStar conjByR1 conjByR1_involutive).toFun
            (MonoidAlgebra.single s0Elem (1 : R₀))) ≠ 1
      rw [groupHopfStar_single, star_one, MonoidAlgebra.antipode_single,
        HopfAlgebra.antipode_one, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.one_def]
      exact single_ne_single_of_ne (by decide)
    · -- Failure of naive 2-fold composition: s₁ ≠ C_X ∘ b₁
      refine ⟨MonoidAlgebra.single r1Elem (1 : R₀), ?_⟩
      change (groupHopfStar (MulEquiv.refl G₀) refl_involutive).toFun
          (MonoidAlgebra.single r1Elem (1 : R₀)) ≠
        halfTwistConj R₀ H₀ X₀ (halfTwistConj R₀ H₀ X₀ (antipode R₀
          ((groupHopfStar (MulEquiv.refl G₀) refl_involutive).toFun
            (MonoidAlgebra.single r1Elem (1 : R₀)))))
      rw [halfTwistConj_involutive, groupHopfStar_single, star_one,
        MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
      exact single_ne_single_of_ne (by decide)

end OMA.P_mo_216256

theorem OMA.solution : type_of% @OMA.S_mo_216256.main :=
  OMA.P_mo_216256.main_proof
