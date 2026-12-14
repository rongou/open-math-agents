import OMAStatements.S_mo_273196

namespace OMA.P_mo_273196

open OMA.S_mo_273196
open scoped TensorProduct ExteriorAlgebra

/-! ### Section 1: Basic API for `extAd`, `ceDiffTotal`, `ceDiff`, and `d² = 0` -/

section Section1

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
variable [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]

private lemma extAdPair_fst (x : L) (ω : ExteriorAlgebra ℂ L) :
    (extAdPair L x ω).1 = ω := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [extAdPair, CliffordAlgebra.foldr_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, Prod.fst_add, ha, hb]
  | ι_mul a y ha =>
    rw [extAdPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
    change (extAdStep L x y (extAdPair L x a)).1 = ExteriorAlgebra.ι ℂ y * a
    simp only [extAdStep, LinearMap.mk₂_apply, ha]

private lemma extAd_one (x : L) : extAd L x 1 = 0 := by
  rw [extAd, LinearMap.comp_apply, extAdPair, CliffordAlgebra.foldr_one]
  rfl

private lemma extAd_algebraMap (x : L) (r : ℂ) :
    extAd L x (algebraMap ℂ (ExteriorAlgebra ℂ L) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, extAd_one, smul_zero]

private lemma extAd_ι_mul (x y : L) (ω : ExteriorAlgebra ℂ L) :
    extAd L x (ExteriorAlgebra.ι ℂ y * ω) =
      ExteriorAlgebra.ι ℂ ⁅x, y⁆ * ω + ExteriorAlgebra.ι ℂ y * extAd L x ω := by
  rw [extAd, LinearMap.comp_apply, LinearMap.snd_apply, extAdPair,
    CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
  change (extAdStep L x y (extAdPair L x ω)).2 = _
  simp only [extAdStep, LinearMap.mk₂_apply, extAdPair_fst]
  rfl

private lemma extAd_ι (x y : L) :
    extAd L x (ExteriorAlgebra.ι ℂ y) = ExteriorAlgebra.ι ℂ ⁅x, y⁆ := by
  simpa [extAd_one] using extAd_ι_mul x y 1

private lemma extAd_mul (x : L) (a b : ExteriorAlgebra ℂ L) :
    extAd L x (a * b) = extAd L x a * b + a * extAd L x b := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, extAd_one,
      smul_zero, zero_mul, zero_add]
  | add u v hu hv =>
    rw [add_mul, map_add, hu, hv, map_add, add_mul, add_mul]
    abel
  | ι_mul u y hu =>
    change extAd L x ((ExteriorAlgebra.ι ℂ y * u) * b) = _
    rw [mul_assoc, extAd_ι_mul, extAd_ι_mul, hu, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]
    abel

private lemma extAd_add_left (x₁ x₂ : L) (ω : ExteriorAlgebra ℂ L) :
    extAd L (x₁ + x₂) ω = extAd L x₁ ω + extAd L x₂ ω := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => simp [extAd_algebraMap]
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | ι_mul a y ha =>
    change extAd L (x₁ + x₂) (ExteriorAlgebra.ι ℂ y * a) = _
    rw [extAd_ι_mul, extAd_ι_mul, extAd_ι_mul, ha, add_lie, map_add, add_mul, mul_add]
    abel

private lemma extAd_smul_left (c : ℂ) (x : L) (ω : ExteriorAlgebra ℂ L) :
    extAd L (c • x) ω = c • extAd L x ω := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => simp [extAd_algebraMap]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | ι_mul a y ha =>
    change extAd L (c • x) (ExteriorAlgebra.ι ℂ y * a) = _
    rw [extAd_ι_mul, extAd_ι_mul, ha, smul_lie, map_smul, smul_mul_assoc, mul_smul_comm, smul_add]

private lemma extAd_leibniz (x y : L) (ω : ExteriorAlgebra ℂ L) :
    extAd L x (extAd L y ω) = extAd L ⁅x, y⁆ ω + extAd L y (extAd L x ω) := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => simp [extAd_algebraMap]
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | ι_mul a z ha =>
    change extAd L x (extAd L y (ExteriorAlgebra.ι ℂ z * a)) = _
    rw [extAd_ι_mul, map_add, extAd_ι_mul, extAd_ι_mul, extAd_ι_mul, extAd_ι_mul, map_add,
      extAd_ι_mul, extAd_ι_mul, ha, leibniz_lie, map_add, add_mul, mul_add]
    abel

private lemma extAd_ιMulti (x : L) {n : ℕ} (v : Fin n → L) :
    extAd L x (ExteriorAlgebra.ιMulti ℂ n v) =
      ∑ i : Fin n, ExteriorAlgebra.ιMulti ℂ n (Function.update v i ⁅x, v i⁆) := by
  induction n with
  | zero => simp [extAd_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, extAd_ι_mul, ih, Fin.sum_univ_succ]
    congr 1
    · rw [ExteriorAlgebra.ιMulti_succ_apply, Function.update_self]
      congr 2
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ExteriorAlgebra.ιMulti_succ_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      congr 2; ext j
      by_cases hj : j = i
      · subst hj; simp [Matrix.vecTail]
      · simp [Matrix.vecTail, Function.update_of_ne hj,
          Function.update_of_ne (Fin.succ_injective _ |>.ne hj)]

private lemma extAd_mem_exteriorPower (x : L) {n : ℕ} {ω : ExteriorAlgebra ℂ L}
    (hω : ω ∈ ⋀[ℂ]^n L) : extAd L x ω ∈ ⋀[ℂ]^n L := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω ⊢
  induction hω using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    rcases ha with ⟨v, rfl⟩
    rw [extAd_ιMulti]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, rfl⟩

private lemma extAd_eq_extPowerLieAction (x : L) {n : ℕ} (ω : ExtPow L n) :
    (⁅x, ω⁆.val : ExteriorAlgebra ℂ L) = extAd L x ω.val.1 := by
  have hsub : ∀ a : ExteriorAlgebra ℂ L, ∀ ha : a ∈ ⋀[ℂ]^n L,
      (⁅x, ExtPow.mk ⟨a, ha⟩⁆.val : ExteriorAlgebra ℂ L) = extAd L x a := by
    intro a ha
    have ha' : a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ n)) := by
      rwa [ExteriorAlgebra.ιMulti_span_fixedDegree]
    induction ha' using Submodule.span_induction with
    | zero =>
      change (⁅x, (0 : ExtPow L n)⁆.val : ExteriorAlgebra ℂ L) = extAd L x 0
      rw [lie_zero, map_zero]
      rfl
    | add u v hu hv ihu ihv =>
      have hu' : u ∈ ⋀[ℂ]^n L := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hv' : v ∈ ⋀[ℂ]^n L := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hsum : ExtPow.mk ⟨u + v, ha⟩ = ExtPow.mk ⟨u, hu'⟩ + ExtPow.mk ⟨v, hv'⟩ := rfl
      rw [hsum, lie_add]
      change (⁅x, ExtPow.mk ⟨u, hu'⟩⁆.val : ExteriorAlgebra ℂ L) +
          (⁅x, ExtPow.mk ⟨v, hv'⟩⁆.val : ExteriorAlgebra ℂ L) = extAd L x (u + v)
      rw [ihu hu', ihv hv', map_add]
    | smul c u hu ihu =>
      have hu' : u ∈ ⋀[ℂ]^n L := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hsm : ExtPow.mk ⟨c • u, ha⟩ = c • ExtPow.mk ⟨u, hu'⟩ := rfl
      rw [hsm, lie_smul]
      change c • (⁅x, ExtPow.mk ⟨u, hu'⟩⁆.val : ExteriorAlgebra ℂ L) = extAd L x (c • u)
      rw [ihu hu', map_smul]
    | mem u hu =>
      rcases hu with ⟨v, rfl⟩
      have hmk : ExtPow.mk ⟨ExteriorAlgebra.ιMulti ℂ n v, ha⟩ =
          ExtPow.mk (exteriorPower.ιMulti ℂ n v) := rfl
      rw [hmk]
      change (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L L n x)
        (exteriorPower.ιMulti ℂ n v) : ExteriorAlgebra ℂ L) = extAd L x (ExteriorAlgebra.ιMulti ℂ n v)
      simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, extPowerLieActionAlt,
        AlternatingMap.coe_mk, MultilinearMap.coe_mk, AddSubmonoidClass.coe_finsetSum,
        exteriorPower.ιMulti_apply_coe, extAd_ιMulti]
  exact hsub ω.val.1 ω.val.2

private noncomputable def ceDiffPair (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    ExteriorAlgebra ℂ L →ₗ[ℂ]
      (ExteriorAlgebra ℂ L × (M →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] M)) :=
  CliffordAlgebra.foldr (0 : QuadraticForm ℂ L) (ceDiffStep L M)
    (fun x p => by
      have had_mul : extAd L x (ExteriorAlgebra.ι ℂ x * p.1) =
          ExteriorAlgebra.ι ℂ x * extAd L x p.1 := by
        rw [extAd_ι_mul, lie_self, map_zero, zero_mul, zero_add]
      apply Prod.ext
      · change ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ x * p.1) = (0 : ℂ) • p.1
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_smul]
      · ext m
        have hsq : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] M,
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) = 0 := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← mul_assoc,
              ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.zero_tmul]
          | add a b ha hb => simp [map_add, ha, hb]
        change (ExteriorAlgebra.ι ℂ x * p.1) ⊗ₜ[ℂ] ⁅x, m⁆ -
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (p.1 ⊗ₜ[ℂ] ⁅x, m⁆ -
                LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (p.2 m) +
                extAd L x p.1 ⊗ₜ[ℂ] m) +
            extAd L x (ExteriorAlgebra.ι ℂ x * p.1) ⊗ₜ[ℂ] m = ((0 : ℂ) • p.2) m
        simp only [map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
          hsq, had_mul, zero_smul, LinearMap.zero_apply]
        abel)
    ((1, 0) : ExteriorAlgebra ℂ L × (M →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] M))

private lemma ceDiffPair_fst (ω : ExteriorAlgebra ℂ L) :
    (ceDiffPair L M ω).1 = ω := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [ceDiffPair, CliffordAlgebra.foldr_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, Prod.fst_add, ha, hb]
  | ι_mul a y ha =>
    rw [ceDiffPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
    change (ceDiffStep L M y (ceDiffPair L M a)).1 = ExteriorAlgebra.ι ℂ y * a
    simp only [ceDiffStep, LinearMap.mk₂_apply, ha]

private lemma ceDiffTotal_eq_snd (ω : ExteriorAlgebra ℂ L) (m : M) :
    ceDiffTotal L M (ω ⊗ₜ[ℂ] m) = (ceDiffPair L M ω).2 m := rfl

private lemma ceDiffTotal_one_tmul (m : M) :
    ceDiffTotal L M ((1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ] m) = 0 := by
  rw [ceDiffTotal_eq_snd, ceDiffPair, CliffordAlgebra.foldr_one]
  rfl

private lemma ceDiffTotal_algebraMap_tmul (r : ℂ) (m : M) :
    ceDiffTotal L M (algebraMap ℂ (ExteriorAlgebra ℂ L) r ⊗ₜ[ℂ] m) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
    ceDiffTotal_one_tmul, smul_zero]

private lemma ceDiffTotal_ι_mul_tmul (x : L) (ω : ExteriorAlgebra ℂ L) (m : M) :
    ceDiffTotal L M ((ExteriorAlgebra.ι ℂ x * ω) ⊗ₜ[ℂ] m) =
      ω ⊗ₜ[ℂ] ⁅x, m⁆ -
        LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
          (ceDiffTotal L M (ω ⊗ₜ[ℂ] m)) +
        extAd L x ω ⊗ₜ[ℂ] m := by
  rw [ceDiffTotal_eq_snd, ceDiffPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
  change (ceDiffStep L M x (ceDiffPair L M ω)).2 m = _
  simp only [ceDiffStep, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ceDiffPair_fst]
  rfl

private lemma ceDiffTotal_ι_tmul (x : L) (m : M) :
    ceDiffTotal L M (ExteriorAlgebra.ι ℂ x ⊗ₜ[ℂ] m) = (1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ] ⁅x, m⁆ := by
  have := ceDiffTotal_ι_mul_tmul x (1 : ExteriorAlgebra ℂ L) m
  simpa [ceDiffTotal_one_tmul, extAd_one] using this

/-- Left multiplication by `ι x` on the first factor of `ExteriorAlgebra ℂ L ⊗ M`. -/
private noncomputable def ceMulLeft (x : L) :
    (ExteriorAlgebra ℂ L ⊗[ℂ] M) →ₗ[ℂ] (ExteriorAlgebra ℂ L ⊗[ℂ] M) :=
  LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))

/-- Adjoint action `ad_x` on `ExteriorAlgebra ℂ L ⊗ M`: `ω ⊗ m ↦ (ad_x ω) ⊗ m + ω ⊗ ⁅x, m⁆`. -/
private noncomputable def ceAdAction (x : L) :
    (ExteriorAlgebra ℂ L ⊗[ℂ] M) →ₗ[ℂ] (ExteriorAlgebra ℂ L ⊗[ℂ] M) :=
  LinearMap.rTensor M (extAd L x) + LinearMap.lTensor (ExteriorAlgebra ℂ L) (LieModule.toEnd ℂ L M x)

private lemma ceDiffTotal_ceMulLeft (x : L) (t : ExteriorAlgebra ℂ L ⊗[ℂ] M) :
    ceDiffTotal L M (ceMulLeft x t) = ceAdAction x t - ceMulLeft x (ceDiffTotal L M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul ω m =>
    simp only [ceMulLeft, ceAdAction, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
      LinearMap.add_apply, LinearMap.lTensor_tmul, LieModule.toEnd_apply_apply,
      ceDiffTotal_ι_mul_tmul]
    abel
  | add a b ha hb => simp only [map_add, ha, hb]; abel

private lemma ceAdAction_ceMulLeft (x y : L) (t : ExteriorAlgebra ℂ L ⊗[ℂ] M) :
    ceAdAction x (ceMulLeft y t) =
      ceMulLeft ⁅x, y⁆ t + ceMulLeft y (ceAdAction x t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul ω m =>
    simp only [ceAdAction, ceMulLeft, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, LieModule.toEnd_apply_apply,
      map_add, extAd_ι_mul, TensorProduct.add_tmul]
    abel
  | add a b ha hb => simp only [map_add, ha, hb]; abel

private lemma ceDiffTotal_ceAdAction (x : L) (t : ExteriorAlgebra ℂ L ⊗[ℂ] M) :
    ceDiffTotal L M (ceAdAction x t) = ceAdAction x (ceDiffTotal L M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω m =>
    induction ω using CliffordAlgebra.left_induction generalizing m with
    | algebraMap r =>
      simp only [ceAdAction, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LieModule.toEnd_apply_apply, extAd_algebraMap, TensorProduct.zero_tmul, zero_add,
        ceDiffTotal_algebraMap_tmul, map_zero]
    | add a b ha hb =>
      simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | ι_mul a y ha =>
      have h1 : (ExteriorAlgebra.ι ℂ y * a) ⊗ₜ[ℂ] m = ceMulLeft y (a ⊗ₜ[ℂ] m) := rfl
      change ceDiffTotal L M (ceAdAction x ((ExteriorAlgebra.ι ℂ y * a) ⊗ₜ[ℂ] m)) =
        ceAdAction x (ceDiffTotal L M ((ExteriorAlgebra.ι ℂ y * a) ⊗ₜ[ℂ] m))
      rw [h1, ceAdAction_ceMulLeft, map_add, ceDiffTotal_ceMulLeft, ceDiffTotal_ceMulLeft,
        ceDiffTotal_ceMulLeft, ha, map_sub, ceAdAction_ceMulLeft]
      have hleib : ∀ u : ExteriorAlgebra ℂ L ⊗[ℂ] M,
          ceAdAction x (ceAdAction y u) = ceAdAction ⁅x, y⁆ u + ceAdAction y (ceAdAction x u) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
        | tmul η n =>
          simp only [ceAdAction, LinearMap.add_apply, map_add, LinearMap.rTensor_tmul,
            LinearMap.lTensor_tmul, LieModule.toEnd_apply_apply]
          rw [extAd_leibniz, leibniz_lie, TensorProduct.add_tmul, TensorProduct.tmul_add]
          abel
      rw [hleib]
      abel

private lemma ceDiffTotal_comp_self (t : ExteriorAlgebra ℂ L ⊗[ℂ] M) :
    ceDiffTotal L M (ceDiffTotal L M t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul ω m =>
    induction ω using CliffordAlgebra.left_induction generalizing m with
    | algebraMap r => simp [ceDiffTotal_algebraMap_tmul]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_zero]
    | ι_mul a y ha =>
      change ceDiffTotal L M (ceDiffTotal L M (ceMulLeft y (a ⊗ₜ[ℂ] m))) = 0
      rw [ceDiffTotal_ceMulLeft, map_sub, ceDiffTotal_ceAdAction, ceDiffTotal_ceMulLeft, ha,
        map_zero, sub_zero, sub_self]

private lemma one_mem_exteriorPower_zero :
    (1 : ExteriorAlgebra ℂ L) ∈ ⋀[ℂ]^0 L := by
  rw [← ExteriorAlgebra.ιMulti_zero_apply (R := ℂ) (M := L) Fin.elim0]
  exact ExteriorAlgebra.ιMulti_range ℂ 0 ⟨_, rfl⟩

/-- `ceDiffTotal` maps `(⋀^0 L) ⊗ M` to `0` and `(⋀^(n+1) L) ⊗ M` into `(⋀^n L) ⊗ M`. -/
private lemma extProj_comp_subtype {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (ω : ExtPow V n) :
    extProj V n ω.val.1 = ω := by
  apply (ExtPow.linearEquiv V n).injective
  simp only [extProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, AlgHom.toLinearMap_apply]
  rw [ExteriorAlgebra.GradedAlgebra.liftι_eq ℂ V n ω.val]
  exact DirectSum.of_eq_same (β := fun i => ⋀[ℂ]^i V) n ω.val

private lemma extProj_of_ne {V : Type*} [AddCommGroup V] [Module ℂ V] {n k : ℕ} (h : n ≠ k)
    {ω : ExteriorAlgebra ℂ V} (hω : ω ∈ ⋀[ℂ]^k V) : extProj V n ω = 0 := by
  apply (ExtPow.linearEquiv V n).injective
  simp only [extProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, AlgHom.toLinearMap_apply, map_zero]
  rw [ExteriorAlgebra.GradedAlgebra.liftι_eq ℂ V k ⟨ω, hω⟩]
  exact DirectSum.of_eq_of_ne (β := fun i => ⋀[ℂ]^i V) k n ⟨ω, hω⟩ h

private lemma ceDiffTotal_mem_range_incl (n : ℕ) (z : ExtPow L (n + 1) ⊗[ℂ] M) :
    ceDiffTotal L M (ceChainIncl L M (n + 1) z) ∈
      LinearMap.range (ceChainIncl L M n) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul ω m =>
    have hω : ω.val.1 ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (n + 1))) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
      exact ω.val.2
    have hspan : ∀ a : ExteriorAlgebra ℂ L,
        a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (n + 1))) →
        ceDiffTotal L M (a ⊗ₜ[ℂ] m) ∈ LinearMap.range (ceChainIncl L M n) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv =>
        rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c hu
      | mem u hu =>
        rcases hu with ⟨v, rfl⟩
        clear hω ω a
        induction n generalizing m with
        | zero =>
          rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
            ceDiffTotal_ι_tmul]
          refine ⟨ExtPow.mk ⟨1, one_mem_exteriorPower_zero⟩ ⊗ₜ[ℂ] ⁅v 0, m⁆, ?_⟩
          rfl
        | succ k ih =>
          rw [ExteriorAlgebra.ιMulti_succ_apply, ceDiffTotal_ι_mul_tmul]
          have h1 : ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v) ⊗ₜ[ℂ] ⁅v 0, m⁆ ∈
              LinearMap.range (ceChainIncl L M (k + 1)) := by
            refine ⟨ExtPow.mk (exteriorPower.ιMulti ℂ (k + 1) (Matrix.vecTail v)) ⊗ₜ[ℂ] ⁅v 0, m⁆, rfl⟩
          have h2 : extAd L (v 0) (ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v)) ⊗ₜ[ℂ] m ∈
              LinearMap.range (ceChainIncl L M (k + 1)) := by
            have hmem : extAd L (v 0) (ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v)) ∈ ⋀[ℂ]^(k + 1) L :=
              extAd_mem_exteriorPower (v 0) (ExteriorAlgebra.ιMulti_range ℂ (k + 1) ⟨_, rfl⟩)
            exact ⟨ExtPow.mk ⟨_, hmem⟩ ⊗ₜ[ℂ] m, rfl⟩
          have h3 : LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (v 0)))
              (ceDiffTotal L M (ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v) ⊗ₜ[ℂ] m)) ∈
              LinearMap.range (ceChainIncl L M (k + 1)) := by
            obtain ⟨t, ht⟩ := ih m (Matrix.vecTail v)
            rw [← ht]
            clear ht
            induction t using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
            | tmul η n' =>
              simp only [ceChainIncl, LinearMap.rTensor_tmul, LinearMap.comp_apply,
                LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, LinearMap.mulLeft_apply]
              have hmem : ExteriorAlgebra.ι ℂ (v 0) * η.val.1 ∈ ⋀[ℂ]^(k + 1) L := by
                have hι : ExteriorAlgebra.ι ℂ (v 0) ∈ ⋀[ℂ]^1 L := by
                  rw [ExteriorAlgebra.exteriorPower, pow_one]
                  exact LinearMap.mem_range_self _ _
                have := SetLike.mul_mem_graded hι η.val.2
                rwa [add_comm] at this
              exact ⟨ExtPow.mk ⟨_, hmem⟩ ⊗ₜ[ℂ] n', rfl⟩
          exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h3) h2
    exact hspan ω.val.1 hω

omit [LieRingModule L M] [LieModule ℂ L M] in
private lemma ceChainIncl_comp_proj (n : ℕ) (z : ExtPow L n ⊗[ℂ] M) :
    LinearMap.rTensor M (extProj L n) (ceChainIncl L M n z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω m =>
    simp only [ceChainIncl, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
    exact congrArg (· ⊗ₜ[ℂ] m) (extProj_comp_subtype n ω)

private lemma ceChainIncl_ceDiff (n : ℕ) (z : ExtPow L (n + 1) ⊗[ℂ] M) :
    ceChainIncl L M n (ceDiff L M (n + 1) z) =
      ceDiffTotal L M (ceChainIncl L M (n + 1) z) := by
  obtain ⟨w, hw⟩ := ceDiffTotal_mem_range_incl n z
  rw [ceDiff, LinearMap.comp_apply, LinearMap.comp_apply, ← hw, ceChainIncl_comp_proj]

omit [LieRingModule L M] [LieModule ℂ L M] in
private lemma ceChainIncl_injective (n : ℕ) :
    Function.Injective (ceChainIncl L M n) := by
  intro a b hab
  have := congrArg (LinearMap.rTensor M (extProj L n)) hab
  rwa [ceChainIncl_comp_proj, ceChainIncl_comp_proj] at this

private lemma ceDiff_comp_self (n : ℕ) (z : ExtPow L (n + 2) ⊗[ℂ] M) :
    ceDiff L M (n + 1) (ceDiff L M (n + 2) z) = 0 := by
  apply ceChainIncl_injective n
  rw [map_zero, ceChainIncl_ceDiff, ceChainIncl_ceDiff, ceDiffTotal_comp_self]

private lemma ceDiff_zero_apply (z : ExtPow L 0 ⊗[ℂ] M) :
    ceDiff L M 0 z = 0 := rfl

end Section1

/-! ### Section 2: PBW Theorem for Complex Lie Algebras & Exactness of `C_•(L, U(L))` -/

section Section2

open MvPolynomial

/-- Total degree of an exponent vector `s : ι →₀ ℕ`. -/
private def mdeg {ι : Type*} (s : ι →₀ ℕ) : ℕ :=
  s.sum fun _ k => k

private lemma mdeg_zero {ι : Type*} : mdeg (0 : ι →₀ ℕ) = 0 := by
  simp [mdeg]

private lemma mdeg_single {ι : Type*} (i : ι) (k : ℕ) :
    mdeg (Finsupp.single i k) = k := by
  simp [mdeg]

private lemma mdeg_add {ι : Type*} (s t : ι →₀ ℕ) :
    mdeg (s + t) = mdeg s + mdeg t := by
  unfold mdeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma mdeg_eq_zero_iff {ι : Type*} (s : ι →₀ ℕ) :
    mdeg s = 0 ↔ s = 0 := by
  constructor
  · intro h
    ext i
    have hle : s i ≤ mdeg s := by
      unfold mdeg
      by_cases hi : i ∈ s.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · rintro rfl; exact mdeg_zero

private lemma mdeg_pos_iff {ι : Type*} (s : ι →₀ ℕ) :
    0 < mdeg s ↔ s.support.Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, mdeg_eq_zero_iff, Finsupp.support_nonempty_iff]

/-- Polynomials of total degree at most `m`. -/
private def polyFilt {ι : Type*} (m : ℕ) : Submodule ℂ (MvPolynomial ι ℂ) where
  carrier := {f | ∀ s ∈ f.support, mdeg s ≤ m}
  add_mem' {a b} ha hb s hs := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact ha s h
    · exact hb s h
  zero_mem' s hs := by simp at hs
  smul_mem' c {a} ha s hs := ha s (MvPolynomial.support_smul hs)

private lemma mem_polyFilt_iff {ι : Type*} {m : ℕ} {f : MvPolynomial ι ℂ} :
    f ∈ polyFilt m ↔ ∀ s ∈ f.support, mdeg s ≤ m := Iff.rfl

private lemma polyFilt_mono {ι : Type*} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyFilt (ι := ι) m₁ ≤ polyFilt (ι := ι) m₂ :=
  fun _ hf => mem_polyFilt_iff.mpr fun s hs => le_trans (mem_polyFilt_iff.mp hf s hs) h

private lemma monomial_mem_polyFilt {ι : Type*} {s : ι →₀ ℕ} {c : ℂ} {m : ℕ} (h : mdeg s ≤ m) :
    monomial s c ∈ polyFilt m :=
  mem_polyFilt_iff.mpr fun t ht => by
    have : t = s := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
    subst this; exact h

private lemma polyFilt_induction {ι : Type*} {m : ℕ} (P : MvPolynomial ι ℂ → Prop)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : ℂ) a, P a → P (c • a))
    (hmono : ∀ s : ι →₀ ℕ, mdeg s ≤ m → P (monomial s 1))
    {f : MvPolynomial ι ℂ} (hf : f ∈ polyFilt m) : P f := by
  rw [MvPolynomial.as_sum f]
  refine Finset.sum_induction (fun s => monomial s (coeff s f)) P hadd h0 fun s hs => ?_
  have hcm : monomial s (coeff s f) = coeff s f • monomial s 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hcm]
  exact hsmul _ _ (hmono s (mem_polyFilt_iff.mp hf s hs))

/-- Linear map out of `MvPolynomial ι ℂ` specified on basis monomials `monomial s 1`. -/
private noncomputable def mvPolyLinear {ι N : Type*} [AddCommGroup N] [Module ℂ N]
    (g : (ι →₀ ℕ) → N) : MvPolynomial ι ℂ →ₗ[ℂ] N where
  toFun f := ∑ s ∈ f.support, coeff s f • g s
  map_add' f₁ f₂ := by
    classical
    have hsub : (f₁ + f₂).support ⊆ f₁.support ∪ f₂.support := MvPolynomial.support_add
    have hL : ∑ s ∈ (f₁ + f₂).support, coeff s (f₁ + f₂) • g s =
        ∑ s ∈ f₁.support ∪ f₂.support, coeff s (f₁ + f₂) • g s :=
      Finset.sum_subset hsub fun s _ hs => by rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]
    have hR1 : ∑ s ∈ f₁.support, coeff s f₁ • g s =
        ∑ s ∈ f₁.support ∪ f₂.support, coeff s f₁ • g s :=
      Finset.sum_subset Finset.subset_union_left fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]
    have hR2 : ∑ s ∈ f₂.support, coeff s f₂ • g s =
        ∑ s ∈ f₁.support ∪ f₂.support, coeff s f₂ • g s :=
      Finset.sum_subset Finset.subset_union_right fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by rw [coeff_add, add_smul]
  map_smul' c f := by
    classical
    have hsub : (c • f).support ⊆ f.support := MvPolynomial.support_smul
    rw [RingHom.id_apply, Finset.sum_subset hsub (fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [coeff_smul, smul_eq_mul, mul_smul]

private lemma mvPolyLinear_monomial {ι N : Type*} [AddCommGroup N] [Module ℂ N]
    (g : (ι →₀ ℕ) → N) (s : ι →₀ ℕ) (c : ℂ) :
    mvPolyLinear g (monomial s c) = c • g s := by
  classical
  change ∑ t ∈ (monomial s c).support, coeff t (monomial s c) • g t = c • g s
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private lemma mvPolyLinear_monomial_one {ι N : Type*} [AddCommGroup N] [Module ℂ N]
    (g : (ι →₀ ℕ) → N) (s : ι →₀ ℕ) :
    mvPolyLinear g (monomial s 1) = g s := by
  rw [mvPolyLinear_monomial, one_smul]

private lemma mvPoly_linearMap_ext {ι N : Type*} [AddCommGroup N] [Module ℂ N]
    {f g : MvPolynomial ι ℂ →ₗ[ℂ] N}
    (h : ∀ s : ι →₀ ℕ, f (monomial s 1) = g (monomial s 1)) : f = g := by
  apply LinearMap.ext
  intro p
  have hp : p = ∑ s ∈ p.support, monomial s (coeff s p) := MvPolynomial.as_sum p
  rw [hp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcm : monomial s (coeff s p) = coeff s p • monomial s 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hcm, map_smul, map_smul, h s]

/-- Inductive data for Humphreys §17.3 proof of the PBW theorem up to polynomial degree `m`. -/
private structure PbwData {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (m : ℕ) where
  act : L →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ
  deg_le : ∀ x s, mdeg s ≤ m → act x (monomial s 1) ∈ polyFilt (mdeg s + 1)
  lead : ∀ i s, mdeg s ≤ m →
    act (b i) (monomial s 1) - monomial (s + Finsupp.single i 1) 1 ∈ polyFilt (mdeg s)
  ordered : ∀ i s, mdeg s ≤ m → (∀ j ∈ s.support, i ≤ j) →
    act (b i) (monomial s 1) = monomial (s + Finsupp.single i 1) 1
  lie_ok : ∀ x y s, mdeg s + 1 ≤ m →
    act x (act y (monomial s 1)) - act y (act x (monomial s 1)) = act ⁅x, y⁆ (monomial s 1)

private lemma PbwData.deg_le_filt {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    {b : Module.Basis ι ℂ L} {m : ℕ} (D : PbwData b m) {k : ℕ} (hk : k ≤ m)
    (x : L) {f : MvPolynomial ι ℂ} (hf : f ∈ polyFilt k) :
    D.act x f ∈ polyFilt (k + 1) := by
  refine polyFilt_induction (fun p => D.act x p ∈ polyFilt (k + 1))
    (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
    (fun s hs => polyFilt_mono (Nat.add_le_add_right hs 1) (D.deg_le x s (le_trans hs hk))) hf

private lemma PbwData.lie_ok_filt {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    {b : Module.Basis ι ℂ L} {m : ℕ} (D : PbwData b m) {k : ℕ} (hk : k + 1 ≤ m)
    (x y : L) {f : MvPolynomial ι ℂ} (hf : f ∈ polyFilt k) :
    D.act x (D.act y f) - D.act y (D.act x f) = D.act ⁅x, y⁆ f := by
  refine polyFilt_induction (fun p => D.act x (D.act y p) - D.act y (D.act x p) = D.act ⁅x, y⁆ p)
    (by simp)
    (fun a b ha hb => by simp only [map_add]; rw [← ha, ← hb]; abel)
    (fun c a ha => by simp only [map_smul, ← smul_sub, ha])
    (fun s hs => D.lie_ok x y s (le_trans (Nat.add_le_add_right hs 1) hk)) hf

private noncomputable def pbwDataBase {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : PbwData b 0 where
  act := b.constr ℂ fun i =>
    mvPolyLinear fun s => if mdeg s = 0 then monomial (Finsupp.single i 1) 1 else 0
  deg_le := fun x s hs => by
    have hs0 : s = 0 := (mdeg_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [Module.Basis.constr_basis, mvPolyLinear_monomial_one, if_pos mdeg_zero]
    exact monomial_mem_polyFilt (by simp [mdeg_single, mdeg_zero])
  lead := fun i s hs => by
    have hs0 : s = 0 := (mdeg_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    rw [Module.Basis.constr_basis, mvPolyLinear_monomial_one, if_pos mdeg_zero, zero_add, sub_self]
    exact Submodule.zero_mem _
  ordered := fun i s hs _ => by
    have hs0 : s = 0 := (mdeg_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    rw [Module.Basis.constr_basis, mvPolyLinear_monomial_one, if_pos mdeg_zero, zero_add]
  lie_ok := fun _ _ _ hs => by omega

private noncomputable def pbwDataSucc {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) {m : ℕ} (D : PbwData b m) :
    { D' : PbwData b (m + 1) // ∀ x s, mdeg s ≤ m →
        D'.act x (monomial s 1) = D.act x (monomial s 1) } := by
  classical
  -- Step function on basis index `i` and monomial `s`
  let stepOnMono : ι → (ι →₀ ℕ) → MvPolynomial ι ℂ := fun i s =>
    if mdeg s ≤ m then D.act (b i) (monomial s 1)
    else if h : mdeg s = m + 1 then
      have hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
      let j₁ := s.support.min' hne
      let s' := s - Finsupp.single j₁ 1
      if i ≤ j₁ then monomial (s + Finsupp.single i 1) 1
      else
        monomial (s + Finsupp.single i 1) 1 +
          D.act (b j₁) (D.act (b i) (monomial s' 1) - monomial (s' + Finsupp.single i 1) 1) +
          D.act ⁅b i, b j₁⁆ (monomial s' 1)
    else 0
  let act' : L →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
    b.constr ℂ fun i => mvPolyLinear (stepOnMono i)
  have hact'_basis : ∀ i s, act' (b i) (monomial s 1) = stepOnMono i s := by
    intro i s
    simp only [act', Module.Basis.constr_basis, mvPolyLinear_monomial_one]
  have hagree_basis : ∀ i s, mdeg s ≤ m → act' (b i) (monomial s 1) = D.act (b i) (monomial s 1) := by
    intro i s hs
    rw [hact'_basis]
    dsimp only [stepOnMono]
    rw [if_pos hs]
  have hagree : ∀ x s, mdeg s ≤ m → act' x (monomial s 1) = D.act x (monomial s 1) := by
    intro x s hs
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg ((b.repr x i) • ·) (hagree_basis i s hs)
  have hagree_filt : ∀ x f, f ∈ polyFilt m → act' x f = D.act x f := by
    intro x f hf
    refine polyFilt_induction (fun p => act' x p = D.act x p)
      (by simp) (fun u v hu hv => by simp [map_add, hu, hv])
      (fun c u hu => by simp [map_smul, hu]) (fun s hs => hagree x s hs) hf
  have hdecomp : ∀ (s : ι →₀ ℕ) (hs : mdeg s = m + 1),
      let hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
      let j₁ := s.support.min' hne
      let s' := s - Finsupp.single j₁ 1
      s = s' + Finsupp.single j₁ 1 ∧ mdeg s' = m ∧ ∀ j ∈ s'.support, j₁ ≤ j := by
    intro s hs
    have hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
    set j₁ := s.support.min' hne
    set s' := s - Finsupp.single j₁ 1
    have hj₁_mem : j₁ ∈ s.support := Finset.min'_mem s.support hne
    have hj₁_pos : 1 ≤ s j₁ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj₁_mem)
    have hadd : s = s' + Finsupp.single j₁ 1 := by
      ext j
      simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : j = j₁
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have hmdeg' : mdeg s' = m := by
      have := congrArg mdeg hadd
      rw [mdeg_add, mdeg_single] at this
      omega
    have hmin : ∀ j ∈ s'.support, j₁ ≤ j := by
      intro j hj
      have hj_s : j ∈ s.support := by
        rw [Finsupp.mem_support_iff] at hj ⊢
        simp only [s', Finsupp.tsub_apply] at hj
        intro h0; rw [h0, Nat.zero_sub] at hj; exact hj rfl
      exact Finset.min'_le s.support j hj_s
    exact ⟨hadd, hmdeg', hmin⟩
  have hlead' : ∀ i s, mdeg s ≤ m + 1 →
      act' (b i) (monomial s 1) - monomial (s + Finsupp.single i 1) 1 ∈ polyFilt (mdeg s) := by
    intro i s hs
    by_cases hle : mdeg s ≤ m
    · rw [hagree_basis i s hle]; exact D.lead i s hle
    · have heq : mdeg s = m + 1 := by omega
      rw [hact'_basis]
      dsimp only [stepOnMono]
      rw [if_neg hle, dif_pos heq]
      have hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
      have ⟨_, hmdeg', _⟩ := hdecomp s heq
      split_ifs with hij
      · rw [sub_self]; exact Submodule.zero_mem _
      · rw [add_assoc, add_sub_cancel_left]
        refine Submodule.add_mem _ ?_ ?_
        · have hr := D.lead i (s - Finsupp.single (s.support.min' hne) 1) (by omega)
          rw [hmdeg'] at hr
          exact polyFilt_mono (le_of_eq heq.symm) (D.deg_le_filt (le_refl m) (b (s.support.min' hne)) hr)
        · have hdg := D.deg_le ⁅b i, b (s.support.min' hne)⁆ (s - Finsupp.single (s.support.min' hne) 1) (by omega)
          rw [hmdeg'] at hdg
          exact polyFilt_mono (le_of_eq heq.symm) hdg
  have hdeg_le' : ∀ x s, mdeg s ≤ m + 1 → act' x (monomial s 1) ∈ polyFilt (mdeg s + 1) := by
    intro x s hs
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hl := hlead' i s hs
    have hm : monomial (s + Finsupp.single i 1) 1 ∈ polyFilt (mdeg s + 1) :=
      monomial_mem_polyFilt (by rw [mdeg_add, mdeg_single])
    have heq : act' (b i) (monomial s 1) =
        (act' (b i) (monomial s 1) - monomial (s + Finsupp.single i 1) 1) +
          monomial (s + Finsupp.single i 1) 1 := by abel
    rw [heq]
    exact Submodule.add_mem _ (polyFilt_mono (Nat.le_succ _) hl) hm
  have hordered' : ∀ i s, mdeg s ≤ m + 1 → (∀ j ∈ s.support, i ≤ j) →
      act' (b i) (monomial s 1) = monomial (s + Finsupp.single i 1) 1 := by
    intro i s hs hmin
    by_cases hle : mdeg s ≤ m
    · rw [hagree_basis i s hle]; exact D.ordered i s hle hmin
    · have heq : mdeg s = m + 1 := by omega
      rw [hact'_basis]
      dsimp only [stepOnMono]
      rw [if_neg hle, dif_pos heq]
      have hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
      have hij : i ≤ s.support.min' hne := hmin _ (Finset.min'_mem _ hne)
      rw [if_pos hij]
  -- Fundamental step relation: for `j₁ < i`, `mdeg s' = m`, `j₁ ≤ s'`,
  -- `act' (b i) (monomial (s' + single j₁ 1) 1) = act' (b j₁) (act' (b i) (monomial s' 1)) + act' ⁅b i, b j₁⁆ (monomial s' 1)`
  have hrel_case1 : ∀ (i c : ι) (s' : ι →₀ ℕ), mdeg s' = m → (∀ j ∈ s'.support, c ≤ j) → c < i →
      act' (b i) (monomial (s' + Finsupp.single c 1) 1) =
        act' (b c) (act' (b i) (monomial s' 1)) + act' ⁅b i, b c⁆ (monomial s' 1) := by
    intro i c s' hm hmin hci
    set s := s' + Finsupp.single c 1
    have hs_deg : mdeg s = m + 1 := by rw [mdeg_add, mdeg_single, hm]
    have hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
    have hc_mem : c ∈ s.support := by
      rw [Finsupp.mem_support_iff]; simp [s]
    have hc_min : s.support.min' hne = c := by
      apply le_antisymm (Finset.min'_le _ _ hc_mem)
      refine Finset.le_min' _ _ _ fun j hj => ?_
      by_cases hjc : j = c
      · exact le_of_eq hjc.symm
      · have hj' : j ∈ s'.support := by
          rw [Finsupp.mem_support_iff] at hj ⊢
          simp only [s, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hjc), add_zero] at hj
          exact hj
        exact hmin j hj'
    have hs'_eq : s - Finsupp.single c 1 = s' := by
      ext j; simp only [s, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot_le : ¬ i ≤ c := not_le_of_gt hci
    have hact_s : act' (b i) (monomial s 1) =
        monomial (s + Finsupp.single i 1) 1 +
          D.act (b c) (D.act (b i) (monomial s' 1) - monomial (s' + Finsupp.single i 1) 1) +
          D.act ⁅b i, b c⁆ (monomial s' 1) := by
      rw [hact'_basis]
      dsimp only [stepOnMono]
      rw [if_neg (show ¬ mdeg s ≤ m by omega), dif_pos hs_deg, hc_min, hs'_eq, if_neg hnot_le]
    rw [hact_s, hagree (b i) s' (le_of_eq hm), hagree ⁅b i, b c⁆ s' (le_of_eq hm)]
    congr 1
    set r := D.act (b i) (monomial s' 1) - monomial (s' + Finsupp.single i 1) 1
    have hr : r ∈ polyFilt m := by
      have := D.lead i s' (le_of_eq hm); rwa [hm] at this
    have hdecomp_i : D.act (b i) (monomial s' 1) = monomial (s' + Finsupp.single i 1) 1 + r := by
      simp [r]
    rw [hdecomp_i, map_add, hagree_filt (b c) r hr]
    congr 1
    have hc_le_si : ∀ j ∈ (s' + Finsupp.single i 1).support, c ≤ j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact le_of_lt hci
      · have hj' : j ∈ s'.support := by
          rw [Finsupp.mem_support_iff] at hj ⊢
          simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hji), add_zero] at hj
          exact hj
        exact hmin j hj'
    rw [hordered' c (s' + Finsupp.single i 1) (by rw [mdeg_add, mdeg_single, hm]) hc_le_si]
    congr 1; simp only [s]; abel
  -- Now prove `lie_ok` on all monomials `s` with `mdeg s ≤ m`!
  have hlie_case1_all : ∀ (x : L) (c : ι) (s' : ι →₀ ℕ), mdeg s' = m →
      (∀ j ∈ s'.support, c ≤ j) →
      act' x (act' (b c) (monomial s' 1)) - act' (b c) (act' x (monomial s' 1)) =
        act' ⁅x, b c⁆ (monomial s' 1) := by
    intro x c s' hm hmin
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
      sum_lie, smul_lie, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]
    congr 1
    rw [hordered' c s' (by omega) hmin]
    rcases lt_trichotomy i c with hic | rfl | hci
    · have hi_le : ∀ j ∈ (s' + Finsupp.single c 1).support, i ≤ j := by
        intro j hj
        by_cases hjc : j = c
        · subst hjc; exact le_of_lt hic
        · have hj' : j ∈ s'.support := by
            rw [Finsupp.mem_support_iff] at hj ⊢
            simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hjc), add_zero] at hj
            exact hj
          exact le_trans (le_of_lt hic) (hmin j hj')
      have hi_le' : ∀ j ∈ s'.support, i ≤ j := fun j hj => le_trans (le_of_lt hic) (hmin j hj)
      rw [hordered' i (s' + Finsupp.single c 1) (by rw [mdeg_add, mdeg_single, hm]) hi_le,
        hordered' i s' (by omega) hi_le', hrel_case1 c i s' hm hi_le' hic,
        hordered' c s' (by omega) hmin,
        hordered' i (s' + Finsupp.single c 1) (by rw [mdeg_add, mdeg_single, hm]) hi_le,
        show s' + Finsupp.single c 1 + Finsupp.single i 1 =
          s' + Finsupp.single i 1 + Finsupp.single c 1 by abel,
        ← lie_skew (b c) (b i), map_neg, LinearMap.neg_apply]
      abel
    · rw [lie_self, map_zero, LinearMap.zero_apply, hordered' i s' (by omega) hmin, sub_self]
    · rw [hrel_case1 i c s' hm hmin hci]; abel
  have hlie_on_m : ∀ (x y : L) (s : ι →₀ ℕ), mdeg s = m →
      act' x (act' y (monomial s 1)) - act' y (act' x (monomial s 1)) =
        act' ⁅x, y⁆ (monomial s 1) := by
    intro x y s hm
    rw [← b.linearCombination_repr x, ← b.linearCombination_repr y,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    have h1 : act' (∑ i ∈ (b.repr x).support, b.repr x i • b i)
        (act' (∑ k ∈ (b.repr y).support, b.repr y k • b k) (monomial s 1)) =
        ∑ i ∈ (b.repr x).support, ∑ k ∈ (b.repr y).support,
          (b.repr x i * b.repr y k) • act' (b i) (act' (b k) (monomial s 1)) := by
      simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    have h2 : act' (∑ k ∈ (b.repr y).support, b.repr y k • b k)
        (act' (∑ i ∈ (b.repr x).support, b.repr x i • b i) (monomial s 1)) =
        ∑ i ∈ (b.repr x).support, ∑ k ∈ (b.repr y).support,
          (b.repr x i * b.repr y k) • act' (b k) (act' (b i) (monomial s 1)) := by
      simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, Finset.smul_sum, smul_smul]
    have h3 : act' ⁅∑ i ∈ (b.repr x).support, b.repr x i • b i,
        ∑ k ∈ (b.repr y).support, b.repr y k • b k⁆ (monomial s 1) =
        ∑ i ∈ (b.repr x).support, ∑ k ∈ (b.repr y).support,
          (b.repr x i * b.repr y k) • act' ⁅b i, b k⁆ (monomial s 1) := by
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, LinearMap.sum_apply,
        LinearMap.smul_apply, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [h1, h2, h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub]
    congr 1
    -- Now prove for basis elements `b i, b k` on monomial `s` of degree `m`
    by_cases hm0 : m = 0
    · have hs0 : s = 0 := (mdeg_eq_zero_iff s).mp (by omega)
      subst hs0
      exact hlie_case1_all (b i) k 0 hm (by simp)
    · have hne : s.support.Nonempty := (mdeg_pos_iff s).mp (by omega)
      set c := s.support.min' hne
      have hc_min : ∀ j ∈ s.support, c ≤ j := fun j hj => Finset.min'_le _ j hj
      by_cases hkc : k ≤ c
      · exact hlie_case1_all (b i) k s hm (fun j hj => le_trans hkc (hc_min j hj))
      · by_cases hic : i ≤ c
        · have h := hlie_case1_all (b k) i s hm (fun j hj => le_trans hic (hc_min j hj))
          rw [← lie_skew (b k) (b i), map_neg, LinearMap.neg_apply] at h
          have hneg := congrArg Neg.neg h
          simpa [neg_sub, neg_neg] using hneg
        · -- Both `c < i` and `c < k`! Write `s = s' + single c 1` with `mdeg s' = m - 1`!
          have hci : c < i := lt_of_not_ge hic
          have hck : c < k := lt_of_not_ge hkc
          set s' := s - Finsupp.single c 1
          have hc_pos : 1 ≤ s c :=
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne))
          have hs_eq : s = s' + Finsupp.single c 1 := by
            ext j; simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : j = c
            · subst hj; simp; omega
            · simp [Ne.symm hj]
          have hm' : mdeg s' = m - 1 := by
            have := congrArg mdeg hs_eq; rw [mdeg_add, mdeg_single] at this; omega
          have hc_min' : ∀ j ∈ s'.support, c ≤ j := by
            intro j hj
            have hj_s : j ∈ s.support := by
              rw [Finsupp.mem_support_iff] at hj ⊢
              simp only [s', Finsupp.tsub_apply] at hj
              intro h0; rw [h0, Nat.zero_sub] at hj; exact hj rfl
            exact hc_min j hj_s
          -- Write `monomial s 1 = act' (b c) (monomial s' 1)`
          have hms : monomial s 1 = act' (b c) (monomial s' 1) := by
            rw [hordered' c s' (by omega) hc_min', ← hs_eq]
          -- Helper: for ANY `z ∈ L`, `act' z (act' (b c) (monomial s' 1)) = act' (b c) (act' z (monomial s' 1)) + act' ⁅z, b c⁆ (monomial s' 1)` (since `mdeg s' + 1 = m`!)
          have hcomm_c : ∀ z : L,
              act' z (monomial s 1) =
                act' (b c) (act' z (monomial s' 1)) + act' ⁅z, b c⁆ (monomial s' 1) := by
            intro z
            rw [hms, hagree (b c) s' (by omega), hagree z s' (by omega), hagree ⁅z, b c⁆ s' (by omega),
              hagree_filt z _ (D.deg_le (b c) s' (by omega) |> polyFilt_mono (by omega)),
              hagree_filt (b c) _ (D.deg_le z s' (by omega) |> polyFilt_mono (by omega))]
            have := D.lie_ok z (b c) s' (by omega)
            rw [← this]; abel
          -- Helper: for `u = act' (b k) (monomial s' 1) ∈ polyFilt m`, `act' (b i) (act' (b c) u) = act' (b c) (act' (b i) u) + act' ⁅b i, b c⁆ u`!
          have hcomm_ic : ∀ a : ι, c < a → ∀ f : MvPolynomial ι ℂ, f ∈ polyFilt m →
              (∀ t ∈ f.support, mdeg t = m → ∀ j ∈ t.support, c ≤ j) →
              act' (b a) (act' (b c) f) - act' (b c) (act' (b a) f) = act' ⁅b a, b c⁆ f := by
            intro a hca f hf htop
            rw [MvPolynomial.as_sum f]
            simp only [map_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hcm : monomial t (coeff t f) = coeff t f • monomial t 1 := by
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [hcm, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
            congr 1
            have ht_le : mdeg t ≤ m := hf t ht
            by_cases ht_eq : mdeg t = m
            · exact hlie_case1_all (b a) c t ht_eq (htop t ht ht_eq)
            · have ht_lt : mdeg t + 1 ≤ m := by omega
              rw [hagree (b c) t (by omega), hagree (b a) t (by omega),
                hagree ⁅b a, b c⁆ t (by omega),
                hagree_filt (b a) _ (polyFilt_mono ht_lt (D.deg_le (b c) t (by omega))),
                hagree_filt (b c) _ (polyFilt_mono ht_lt (D.deg_le (b a) t (by omega)))]
              exact D.lie_ok (b a) (b c) t ht_lt
          -- Verify top-degree support condition for `act' (b a) (monomial s' 1)` (for `c < a`):
          have htop_act : ∀ a : ι, c < a →
              (act' (b a) (monomial s' 1) ∈ polyFilt m) ∧
              (∀ t ∈ (act' (b a) (monomial s' 1)).support, mdeg t = m → ∀ j ∈ t.support, c ≤ j) := by
            intro a hca
            refine ⟨by have := hdeg_le' (b a) s' (by omega); rwa [hm', show m - 1 + 1 = m by omega] at this, ?_⟩
            intro t ht htm j hj
            have hlead_a := hlead' a s' (by omega)
            rw [hm'] at hlead_a
            have ht_eq : t = s' + Finsupp.single a 1 := by
              by_contra hne_t
              have hcoeff : coeff t (act' (b a) (monomial s' 1) - monomial (s' + Finsupp.single a 1) 1) =
                  coeff t (act' (b a) (monomial s' 1)) := by
                rw [coeff_sub, coeff_monomial, if_neg (Ne.symm hne_t), sub_zero]
              have hmem_r : t ∈ (act' (b a) (monomial s' 1) - monomial (s' + Finsupp.single a 1) 1).support := by
                rw [MvPolynomial.mem_support_iff, hcoeff]
                exact MvPolynomial.mem_support_iff.mp ht
              have := hlead_a t hmem_r
              omega
            rw [ht_eq] at hj
            by_cases hja : j = a
            · subst hja; exact le_of_lt hca
            · have hj' : j ∈ s'.support := by
                rw [Finsupp.mem_support_iff] at hj ⊢
                simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hja), add_zero] at hj
                exact hj
              exact hc_min' j hj'
          have h1 := hcomm_c (b k)
          have h2 := hcomm_c (b i)
          have h3 := hcomm_c ⁅b i, b k⁆
          have ⟨hfk, htk⟩ := htop_act k hck
          have ⟨hfi, hti⟩ := htop_act i hci
          have h4 := hcomm_ic i hci (act' (b k) (monomial s' 1)) hfk htk
          have h5 := hcomm_ic k hck (act' (b i) (monomial s' 1)) hfi hti
          -- Also `D.lie_ok` on `s'` (degree `m - 1`, so `mdeg s' + 1 = m`!) for ALL pairs `(z₁, z₂)`!
          have hlie_s' : ∀ z₁ z₂ : L,
              act' z₁ (act' z₂ (monomial s' 1)) - act' z₂ (act' z₁ (monomial s' 1)) =
                act' ⁅z₁, z₂⁆ (monomial s' 1) := by
            intro z₁ z₂
            rw [hagree z₂ s' (by omega), hagree z₁ s' (by omega), hagree ⁅z₁, z₂⁆ s' (by omega),
              hagree_filt z₁ _ (polyFilt_mono (by omega) (D.deg_le z₂ s' (by omega))),
              hagree_filt z₂ _ (polyFilt_mono (by omega) (D.deg_le z₁ s' (by omega)))]
            exact D.lie_ok z₁ z₂ s' (by omega)
          have hjac : ⁅⁅b i, b k⁆, b c⁆ + ⁅⁅b k, b c⁆, b i⁆ + ⁅⁅b c, b i⁆, b k⁆ = 0 := by
            have h0 := lie_jacobi (b i) (b k) (b c)
            have h1' : ⁅⁅b i, b k⁆, b c⁆ = -⁅b c, ⁅b i, b k⁆⁆ := (lie_skew _ _).symm
            have h2' : ⁅⁅b k, b c⁆, b i⁆ = -⁅b i, ⁅b k, b c⁆⁆ := (lie_skew _ _).symm
            have h3' : ⁅⁅b c, b i⁆, b k⁆ = -⁅b k, ⁅b c, b i⁆⁆ := (lie_skew _ _).symm
            rw [h1', h2', h3']
            have hneg := congrArg Neg.neg h0
            simp only [neg_add, neg_zero] at hneg
            rw [← hneg]; abel
          have hjac_act : act' ⁅⁅b i, b k⁆, b c⁆ (monomial s' 1) +
              act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) +
              act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1) = 0 := by
            rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, hjac,
              map_zero, LinearMap.zero_apply]
          have h6 := hlie_s' (b i) (b k)
          have h7 := hlie_s' ⁅b k, b c⁆ (b i)
          have h8 : act' ⁅b i, b c⁆ (act' (b k) (monomial s' 1)) -
              act' (b k) (act' ⁅b i, b c⁆ (monomial s' 1)) =
              -act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1) := by
            have h8' := hlie_s' ⁅b i, b c⁆ (b k)
            have hsk : ⁅b c, b i⁆ = -⁅b i, b c⁆ := (lie_skew (b c) (b i)).symm
            rw [hsk, neg_lie, map_neg, LinearMap.neg_apply, neg_neg]
            exact h8'
          rw [h1, h2, h3, map_add, map_add]
          have h4' : act' (b i) (act' (b c) (act' (b k) (monomial s' 1))) =
              act' (b c) (act' (b i) (act' (b k) (monomial s' 1))) +
                act' ⁅b i, b c⁆ (act' (b k) (monomial s' 1)) := by rw [← h4]; abel
          have h5' : act' (b k) (act' (b c) (act' (b i) (monomial s' 1))) =
              act' (b c) (act' (b k) (act' (b i) (monomial s' 1))) +
                act' ⁅b k, b c⁆ (act' (b i) (monomial s' 1)) := by rw [← h5]; abel
          rw [h4', h5']
          have hbc : act' (b c) (act' (b i) (act' (b k) (monomial s' 1))) -
              act' (b c) (act' (b k) (act' (b i) (monomial s' 1))) =
              act' (b c) (act' ⁅b i, b k⁆ (monomial s' 1)) := by
            rw [← map_sub, h6]
          have hrem : (act' (b i) (act' ⁅b k, b c⁆ (monomial s' 1)) -
                act' ⁅b k, b c⁆ (act' (b i) (monomial s' 1))) +
              (act' ⁅b i, b c⁆ (act' (b k) (monomial s' 1)) -
                act' (b k) (act' ⁅b i, b c⁆ (monomial s' 1))) =
              act' ⁅⁅b i, b k⁆, b c⁆ (monomial s' 1) := by
            have ha : act' (b i) (act' ⁅b k, b c⁆ (monomial s' 1)) -
                act' ⁅b k, b c⁆ (act' (b i) (monomial s' 1)) =
                -act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) := by rw [← h7]; abel
            rw [ha, h8]
            have := congrArg (fun z => z - act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) -
              act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1)) hjac_act
            have hL : act' ⁅⁅b i, b k⁆, b c⁆ (monomial s' 1) +
                act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) +
                act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1) -
                act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) -
                act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1) =
                act' ⁅⁅b i, b k⁆, b c⁆ (monomial s' 1) := by abel
            have hR : (0 : MvPolynomial ι ℂ) - act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) -
                act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1) =
                -act' ⁅⁅b k, b c⁆, b i⁆ (monomial s' 1) +
                  -act' ⁅⁅b c, b i⁆, b k⁆ (monomial s' 1) := by abel
            rw [hL, hR] at this
            exact this.symm
          have hcombine :
              (act' (b c) (act' (b i) (act' (b k) (monomial s' 1))) +
                act' ⁅b i, b c⁆ (act' (b k) (monomial s' 1)) +
                act' (b i) (act' ⁅b k, b c⁆ (monomial s' 1))) -
              (act' (b c) (act' (b k) (act' (b i) (monomial s' 1))) +
                act' ⁅b k, b c⁆ (act' (b i) (monomial s' 1)) +
                act' (b k) (act' ⁅b i, b c⁆ (monomial s' 1))) =
              (act' (b c) (act' (b i) (act' (b k) (monomial s' 1))) -
                act' (b c) (act' (b k) (act' (b i) (monomial s' 1)))) +
              ((act' (b i) (act' ⁅b k, b c⁆ (monomial s' 1)) -
                act' ⁅b k, b c⁆ (act' (b i) (monomial s' 1))) +
              (act' ⁅b i, b c⁆ (act' (b k) (monomial s' 1)) -
                act' (b k) (act' ⁅b i, b c⁆ (monomial s' 1)))) := by abel
          rw [hcombine, hbc, hrem]
  refine ⟨{ act := act', deg_le := hdeg_le', lead := hlead', ordered := hordered', lie_ok := ?_ },
    hagree⟩
  intro x y s hs
  by_cases hlt : mdeg s + 1 ≤ m
  · rw [hagree y s (by omega), hagree x s (by omega), hagree ⁅x, y⁆ s (by omega),
      hagree_filt x _ (polyFilt_mono hlt (D.deg_le y s (by omega))),
      hagree_filt y _ (polyFilt_mono hlt (D.deg_le x s (by omega)))]
    exact D.lie_ok x y s hlt
  · exact hlie_on_m x y s (by omega)

/-- The sequence `pbwData b m` built by induction on `m`. -/
private noncomputable def pbwData {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : (m : ℕ) → PbwData b m
  | 0 => pbwDataBase b
  | m + 1 => (pbwDataSucc b (pbwData b m)).1

private lemma pbwData_agree {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : L) (s : ι →₀ ℕ) (hs : mdeg s ≤ m₁) :
    (pbwData b m₂).act x (monomial s 1) = (pbwData b m₁).act x (monomial s 1) := by
  induction h with
  | refl => rfl
  | @step k hle ih =>
    change (pbwDataSucc b (pbwData b k)).1.act x (monomial s 1) = _
    rw [(pbwDataSucc b (pbwData b k)).2 x s (le_trans hs hle), ih]

/-- Global PBW Lie algebra representation `L →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial ι ℂ)`. -/
private noncomputable def pbwActLinear {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : L →ₗ[ℂ] Module.End ℂ (MvPolynomial ι ℂ) where
  toFun x := mvPolyLinear fun s => (pbwData b (mdeg s)).act x (monomial s 1)
  map_add' x y := by
    apply mvPoly_linearMap_ext
    intro s
    simp [mvPolyLinear_monomial_one, map_add]
  map_smul' c x := by
    apply mvPoly_linearMap_ext
    intro s
    simp [mvPolyLinear_monomial_one, map_smul]

private lemma pbwActLinear_eq {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (x : L) {m : ℕ} {f : MvPolynomial ι ℂ} (hf : f ∈ polyFilt m) :
    pbwActLinear b x f = (pbwData b m).act x f := by
  refine polyFilt_induction (fun p => pbwActLinear b x p = (pbwData b m).act x p)
    (by simp) (fun a c ha hc => by simp [map_add, ha, hc])
    (fun c a ha => by simp [map_smul, ha])
    (fun s hs => by
      dsimp only [pbwActLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mvPolyLinear_monomial_one, pbwData_agree b hs x s (le_refl _)]) hf

private noncomputable def pbwEvalAlgHom {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ (MvPolynomial ι ℂ) :=
  letI : LieRing (Module.End ℂ (MvPolynomial ι ℂ)) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ (MvPolynomial ι ℂ)) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { pbwActLinear b with
      map_lie' := fun {x y} => by
        apply mvPoly_linearMap_ext
        intro s
        set m := mdeg s + 1
        have hs : monomial s 1 ∈ polyFilt (mdeg s) := monomial_mem_polyFilt (le_refl _)
        have h1 : pbwActLinear b y (monomial s 1) ∈ polyFilt m := by
          rw [pbwActLinear_eq b y hs]; exact (pbwData b (mdeg s)).deg_le y s (le_refl _)
        have h2 : pbwActLinear b x (monomial s 1) ∈ polyFilt m := by
          rw [pbwActLinear_eq b x hs]; exact (pbwData b (mdeg s)).deg_le x s (le_refl _)
        change pbwActLinear b ⁅x, y⁆ (monomial s 1) =
          pbwActLinear b x (pbwActLinear b y (monomial s 1)) -
            pbwActLinear b y (pbwActLinear b x (monomial s 1))
        rw [pbwActLinear_eq b ⁅x, y⁆ (polyFilt_mono (Nat.le_succ _) hs),
          pbwActLinear_eq b x h1, pbwActLinear_eq b y h2,
          pbwActLinear_eq b y (polyFilt_mono (Nat.le_succ _) hs),
          pbwActLinear_eq b x (polyFilt_mono (Nat.le_succ _) hs)]
        exact ((pbwData b m).lie_ok x y s (le_refl m)).symm }

/-- The PBW evaluation map `U(L) →ₗ[ℂ] MvPolynomial ι ℂ`, sending `u ↦ (pbwEvalAlgHom b u) 1`. -/
private noncomputable def pbwEval {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] MvPolynomial ι ℂ where
  toFun u := pbwEvalAlgHom b u 1
  map_add' u v := by simp
  map_smul' c u := by simp

private lemma pbwEval_one {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : pbwEval b 1 = 1 := by
  simp [pbwEval]

private lemma pbwEval_ι_mul {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (x : L) (u : UniversalEnvelopingAlgebra ℂ L) :
    pbwEval b (UniversalEnvelopingAlgebra.ι ℂ x * u) = pbwActLinear b x (pbwEval b u) := by
  change (pbwEvalAlgHom b (UniversalEnvelopingAlgebra.ι ℂ x * u)) 1 = _
  rw [map_mul, Module.End.mul_apply]
  have hι : pbwEvalAlgHom b (UniversalEnvelopingAlgebra.ι ℂ x) = pbwActLinear b x := by
    let : LieRing (Module.End ℂ (MvPolynomial ι ℂ)) := LieRing.ofAssociativeRing
    let : LieAlgebra ℂ (Module.End ℂ (MvPolynomial ι ℂ)) := LieAlgebra.ofAssociativeAlgebra
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x
  rw [hι]
  rfl

/-- Degree filtration `U_≤m(L)` on `UniversalEnvelopingAlgebra ℂ L`. -/
private noncomputable def ueaFilt (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    ℕ → Submodule ℂ (UniversalEnvelopingAlgebra ℂ L)
  | 0 => Submodule.span ℂ {1}
  | m + 1 =>
      ueaFilt L m ⊔
        Submodule.span ℂ {w | ∃ (x : L) (u : UniversalEnvelopingAlgebra ℂ L),
          u ∈ ueaFilt L m ∧ w = UniversalEnvelopingAlgebra.ι ℂ x * u}

private lemma ueaFilt_mono (L : Type*) [LieRing L] [LieAlgebra ℂ L] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ueaFilt L m₁ ≤ ueaFilt L m₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih le_sup_left

private lemma ueaFilt_mul {L : Type*} [LieRing L] [LieAlgebra ℂ L] {m₁ m₂ : ℕ}
    {u v : UniversalEnvelopingAlgebra ℂ L} (hu : u ∈ ueaFilt L m₁) (hv : v ∈ ueaFilt L m₂) :
    u * v ∈ ueaFilt L (m₁ + m₂) := by
  induction m₁ generalizing u with
  | zero =>
    induction hu using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases Set.mem_singleton_iff.mp ha with rfl
      simpa using hv
  | succ k ih =>
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    clear hu
    rw [add_mul]
    refine Submodule.add_mem _ (ueaFilt_mono L (by omega) (ih hu₁)) ?_
    induction hu₂ using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases ha with ⟨x, w, hw, rfl⟩
      rw [mul_assoc, show k + 1 + m₂ = (k + m₂) + 1 by omega]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, w * v, ih hw, rfl⟩)

private lemma mem_ueaFilt_exists {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (u : UniversalEnvelopingAlgebra ℂ L) : ∃ m : ℕ, u ∈ ueaFilt L m := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    { carrier := {w | ∃ m, w ∈ ueaFilt L m}
      mul_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨m₁ + m₂, ueaFilt_mul h₁ h₂⟩
      one_mem' := ⟨0, Submodule.subset_span rfl⟩
      add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ =>
        ⟨max m₁ m₂, Submodule.add_mem _ (ueaFilt_mono L (le_max_left _ _) h₁)
          (ueaFilt_mono L (le_max_right _ _) h₂)⟩
      zero_mem' := ⟨0, Submodule.zero_mem _⟩
      algebraMap_mem' := fun c =>
        ⟨0, by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩ }
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
    let : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L) := LieAlgebra.ofAssociativeAlgebra
    let : LieRing S := LieRing.ofAssociativeRing
    let : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
    let f : L →ₗ⁅ℂ⁆ S :=
      { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x,
          ⟨1, Submodule.mem_sup_right (Submodule.subset_span
            ⟨x, 1, Submodule.subset_span rfl, by simp⟩)⟩⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x)
        map_lie' := fun {x y} => Subtype.ext ((UniversalEnvelopingAlgebra.ι ℂ (L := L)).map_lie x y) }
    have hid : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ f) = AlgHom.id ℂ _ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change S.val (UniversalEnvelopingAlgebra.lift ℂ f (UniversalEnvelopingAlgebra.ι ℂ x)) = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    have hw' : w = S.val (UniversalEnvelopingAlgebra.lift ℂ f w) :=
      (AlgHom.congr_fun hid w).symm
    rw [hw']
    exact (UniversalEnvelopingAlgebra.lift ℂ f w).2
  have huS : u ∈ S := by rw [htop]; trivial
  exact huS

private lemma pbwEval_mem_polyFilt {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) {m : ℕ} {u : UniversalEnvelopingAlgebra ℂ L} (hu : u ∈ ueaFilt L m) :
    pbwEval b u ∈ polyFilt m := by
  induction m generalizing u with
  | zero =>
    induction hu using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases Set.mem_singleton_iff.mp ha with rfl
      rw [pbwEval_one]
      exact monomial_mem_polyFilt (le_refl 0)
  | succ k ih =>
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    clear hu
    rw [map_add]
    refine Submodule.add_mem _ (polyFilt_mono (Nat.le_succ k) (ih hu₁)) ?_
    induction hu₂ using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases ha with ⟨x, w, hw, rfl⟩
      rw [pbwEval_ι_mul, pbwActLinear_eq b x (ih hw)]
      exact (pbwData b k).deg_le_filt (le_refl k) x (ih hw)

/-- Ordered monomial in `UniversalEnvelopingAlgebra ℂ L` associated to a sorted list of basis indices. -/
private noncomputable def ueaListProd {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    (b : Module.Basis ι ℂ L) (l : List ι) : UniversalEnvelopingAlgebra ℂ L :=
  (l.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod

private lemma ueaListProd_mem_filt {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    (b : Module.Basis ι ℂ L) (l : List ι) : ueaListProd b l ∈ ueaFilt L l.length := by
  induction l with
  | nil => exact Submodule.subset_span rfl
  | cons i t ih =>
    simp only [ueaListProd, List.map_cons, List.prod_cons, List.length_cons]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨b i, ueaListProd b t, ih, rfl⟩)

private lemma pbwEval_ueaListProd_sorted {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (l : List ι) (hl : l.Pairwise (· ≤ ·)) :
    pbwEval b (ueaListProd b l) = monomial (l.map (fun i => Finsupp.single i 1)).sum 1 := by
  induction l with
  | nil => simp [ueaListProd, pbwEval_one]
  | cons i t ih =>
    rw [List.pairwise_cons] at hl
    change pbwEval b (UniversalEnvelopingAlgebra.ι ℂ (b i) * ueaListProd b t) =
      monomial (Finsupp.single i 1 + (t.map fun j => Finsupp.single j 1).sum) 1
    rw [pbwEval_ι_mul, ih hl.2]
    set s := (t.map (fun j => Finsupp.single j 1)).sum
    have hs_min : ∀ j ∈ s.support, i ≤ j := by
      intro j hj
      have hj_t : j ∈ t := by
        clear hl ih
        induction t with
        | nil => simp [s] at hj
        | cons a r ihr =>
          simp only [s, List.map_cons, List.sum_cons] at hj
          rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
          · rw [List.mem_cons]; left; exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
          · rw [List.mem_cons]; right; exact ihr h
      exact hl.1 j hj_t
    rw [pbwActLinear_eq b (b i) (monomial_mem_polyFilt (le_refl (mdeg s))),
      (pbwData b (mdeg s)).ordered i s (le_refl _) hs_min, add_comm]

/-- Canonical sorted list of indices representing an exponent vector `s : ι →₀ ℕ`. -/
private noncomputable def expToSortedList {ι : Type*} [LinearOrder ι] (s : ι →₀ ℕ) : List ι :=
  ((s.support.sort (· ≤ ·)).map fun i => List.replicate (s i) i).flatten

private lemma expToSortedList_pairwise {ι : Type*} [LinearOrder ι] (s : ι →₀ ℕ) :
    (expToSortedList s).Pairwise (· ≤ ·) := by
  unfold expToSortedList
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    exact List.pairwise_replicate.mpr (Or.inr (le_refl i))
  · refine List.Pairwise.map _ (fun a b hab => ?_) (Finset.pairwise_sort s.support (· ≤ ·))
    intro x hx y hy
    rw [List.mem_replicate] at hx hy
    rw [hx.2, hy.2]
    exact hab

private lemma expToSortedList_sum {ι : Type*} [LinearOrder ι] (s : ι →₀ ℕ) :
    ((expToSortedList s).map fun i => Finsupp.single i 1).sum = s := by
  ext j
  have hsum : ∀ (L : List ι), ((L.map fun i => Finsupp.single i 1).sum) j = L.count j := by
    intro L
    induction L with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons,
        Finsupp.single_apply, beq_iff_eq]
      split_ifs with h
      · subst h; simp [add_comm]
      · simp
  rw [hsum]
  unfold expToSortedList
  rw [List.count_flatten, List.map_map]
  have hcnt : (List.map (List.count j ∘ fun i => List.replicate (s i) i)
      (s.support.sort (· ≤ ·))).sum =
      ∑ i ∈ s.support, if j = i then s i else 0 := by
    have hperm : (s.support.sort (· ≤ ·)).Perm s.support.toList :=
      Finset.sort_perm_toList s.support (· ≤ ·)
    have hfn : List.map (List.count j ∘ fun i => List.replicate (s i) i) (s.support.sort (· ≤ ·)) =
        List.map (fun i => if j = i then s i else 0) (s.support.sort (· ≤ ·)) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hfn, (hperm.map _).sum_eq]
    change (Multiset.map (fun i => if j = i then s i else 0) (s.support.toList : Multiset ι)).sum = _
    rw [Finset.coe_toList]
    rfl
  rw [hcnt, Finset.sum_ite_eq]
  by_cases hj : j ∈ s.support
  · rw [if_pos hj]
  · rw [if_neg hj, (Finsupp.notMem_support_iff.mp hj).symm]

private lemma expToSortedList_length {ι : Type*} [LinearOrder ι] (s : ι →₀ ℕ) :
    (expToSortedList s).length = mdeg s := by
  have := congrArg mdeg (expToSortedList_sum s)
  have hlen : ∀ (L : List ι), mdeg ((L.map fun i => Finsupp.single i 1).sum) = L.length := by
    intro L
    induction L with
    | nil => simp [mdeg_zero]
    | cons a r ih => simp [mdeg_add, mdeg_single, ih, add_comm]
  rw [hlen] at this
  exact this

private def invCount {ι : Type*} [LinearOrder ι] : List ι → ℕ
  | [] => 0
  | a :: t => (t.filter (· < a)).length + invCount t

/-- Every `u ∈ ueaFilt L m` is a linear combination of sorted monomials `ueaListProd b (expToSortedList s)` with `mdeg s ≤ m`. -/
private lemma ueaFilt_eq_span_sorted {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (m : ℕ) :
    ueaFilt L m =
      Submodule.span ℂ {w | ∃ s : ι →₀ ℕ, mdeg s ≤ m ∧ w = ueaListProd b (expToSortedList s)} := by
  let S (k : ℕ) : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    Submodule.span ℂ {w | ∃ s : ι →₀ ℕ, mdeg s ≤ k ∧ w = ueaListProd b (expToSortedList s)}
  have hS_le : ∀ k, S k ≤ ueaFilt L k := by
    intro k
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact ueaFilt_mono L (by rw [expToSortedList_length]; exact hs) (ueaListProd_mem_filt b _)
  suffices hle : ∀ k, ueaFilt L k ≤ S k from le_antisymm (hle m) (hS_le m)
  intro k
  induction k with
  | zero =>
    rw [ueaFilt, Submodule.span_le]
    rintro _ rfl
    refine Submodule.subset_span ⟨0, le_refl 0, ?_⟩
    simp [expToSortedList, ueaListProd]
  | succ k ih =>
    have hS_mono : S k ≤ S (k + 1) :=
      Submodule.span_mono fun _ ⟨s, hs, hw⟩ => ⟨s, Nat.le_succ_of_le hs, hw⟩
    -- Prove that for any list `l` of length `≤ k + 1`, `ueaListProd b l ∈ S (k + 1)`
    -- by strong induction on inversion count of `l`!
    have hinv_zero : ∀ l : List ι, invCount l = 0 → l.Pairwise (· ≤ ·) := by
      intro l
      induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons a t iht =>
        intro h0
        simp only [invCount, Nat.add_eq_zero_iff] at h0
        rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, iht h0.2⟩
        by_contra hlt
        have hlt' : y < a := lt_of_not_ge hlt
        have hmem : y ∈ t.filter (· < a) := List.mem_filter.mpr ⟨hy, decide_eq_true hlt'⟩
        have hpos : 0 < (t.filter (· < a)).length := List.length_pos_of_mem hmem
        omega
    have hsorted_eq : ∀ l : List ι, l.Pairwise (· ≤ ·) →
        l = expToSortedList (l.map fun i => Finsupp.single i 1).sum := by
      intro l hl
      have hperm : l.Perm (expToSortedList (l.map fun i => Finsupp.single i 1).sum) := by
        rw [List.perm_iff_count]
        intro j
        have hcnt : ∀ (L : List ι), L.count j = ((L.map fun i => Finsupp.single i 1).sum) j := by
          intro L
          induction L with
          | nil => simp
          | cons a r ihr =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ← ihr, List.count_cons,
              Finsupp.single_apply, beq_iff_eq]
            split_ifs with h
            · subst h; simp [add_comm]
            · simp
        rw [hcnt l, hcnt (expToSortedList _), expToSortedList_sum]
      exact hperm.eq_of_pairwise' hl (expToSortedList_pairwise _)
    have hlist_mem : ∀ N : ℕ, ∀ l : List ι, l.length ≤ k + 1 → invCount l ≤ N →
        ueaListProd b l ∈ S (k + 1) := by
      intro N
      induction N with
      | zero =>
        intro l hl hinv
        have hp := hinv_zero l (Nat.eq_zero_of_le_zero hinv)
        rw [hsorted_eq l hp]
        refine Submodule.subset_span ⟨(l.map fun i => Finsupp.single i 1).sum, ?_, rfl⟩
        rw [← expToSortedList_length, ← hsorted_eq l hp]
        exact hl
      | succ N ihN =>
        intro l hl hinv
        by_cases hp : l.Pairwise (· ≤ ·)
        · rw [hsorted_eq l hp]
          refine Submodule.subset_span ⟨(l.map fun i => Finsupp.single i 1).sum, ?_, rfl⟩
          rw [← expToSortedList_length, ← hsorted_eq l hp]
          exact hl
        · -- Find an adjacent inversion `l = p ++ [x, y] ++ q` with `y < x`!
          have hadj : ∀ r : List ι, ¬ r.Pairwise (· ≤ ·) →
              ∃ p q : List ι, ∃ x y : ι, y < x ∧ r = p ++ x :: y :: q := by
            intro r
            induction r with
            | nil => intro h; exact absurd List.Pairwise.nil h
            | cons a t ihr =>
              intro hnot
              cases t with
              | nil => exact absurd (List.pairwise_singleton _ _) hnot
              | cons c u =>
                by_cases hac : c < a
                · exact ⟨[], u, a, c, hac, rfl⟩
                · have hle_ac : a ≤ c := le_of_not_gt hac
                  have hnot_cu : ¬ (c :: u).Pairwise (· ≤ ·) := by
                    intro hcu
                    apply hnot
                    rw [List.pairwise_cons] at hcu ⊢
                    exact ⟨fun z hz => by
                      rcases List.mem_cons.mp hz with rfl | hzu
                      · exact hle_ac
                      · exact le_trans hle_ac (hcu.1 z hzu),
                      List.pairwise_cons.mpr hcu⟩
                  obtain ⟨p, q, x, y, hyx, heq⟩ := ihr hnot_cu
                  exact ⟨a :: p, q, x, y, hyx, by simp [heq]⟩
          obtain ⟨p, q, x, y, hyx, rfl⟩ := hadj l hp
          -- Swapping `x, y` lowers `invCount` by 1!
          have hinv_swap : invCount (p ++ y :: x :: q) + 1 = invCount (p ++ x :: y :: q) := by
            clear hl hinv hp
            induction p with
            | nil =>
              simp only [List.nil_append, invCount, List.filter_cons]
              have hxy : ¬ x < y := not_lt_of_gt hyx
              simp only [decide_eq_true hyx, decide_eq_false hxy, ↓reduceIte, Bool.false_eq_true,
                List.length_cons]
              omega
            | cons a r ihr =>
              simp only [List.cons_append, invCount]
              have hlen : ((r ++ y :: x :: q).filter (· < a)).length =
                  ((r ++ x :: y :: q).filter (· < a)).length := by
                have hperm : (r ++ y :: x :: q).Perm (r ++ x :: y :: q) :=
                  List.Perm.append_left r (List.Perm.swap x y q)
                exact (hperm.filter _).length_eq
              omega
          -- Difference of products `ι(b x) * ι(b y) - ι(b y) * ι(b x) = ι ⁅b x, b y⁆` lies in `ueaFilt L k ≤ S k ≤ S (k+1)`!
          have hcomm_diff : ueaListProd b (p ++ x :: y :: q) - ueaListProd b (p ++ y :: x :: q) ∈
              ueaFilt L k := by
            simp only [ueaListProd, List.map_append, List.map_cons, List.prod_append,
              List.prod_cons]
            have hfactor :
                (p.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod *
                  (UniversalEnvelopingAlgebra.ι ℂ (b x) *
                    (UniversalEnvelopingAlgebra.ι ℂ (b y) *
                      (q.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod)) -
                (p.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod *
                  (UniversalEnvelopingAlgebra.ι ℂ (b y) *
                    (UniversalEnvelopingAlgebra.ι ℂ (b x) *
                      (q.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod)) =
                (p.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod *
                  (UniversalEnvelopingAlgebra.ι ℂ ⁅b x, b y⁆ *
                    (q.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod) := by
              have hbr : UniversalEnvelopingAlgebra.ι ℂ (b x) * UniversalEnvelopingAlgebra.ι ℂ (b y) -
                  UniversalEnvelopingAlgebra.ι ℂ (b y) * UniversalEnvelopingAlgebra.ι ℂ (b x) =
                  UniversalEnvelopingAlgebra.ι ℂ ⁅b x, b y⁆ := by
                let : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
                let : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L) := LieAlgebra.ofAssociativeAlgebra
                exact ((UniversalEnvelopingAlgebra.ι ℂ (L := L)).map_lie (b x) (b y)).symm
              calc
                _ = (p.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod *
                      ((UniversalEnvelopingAlgebra.ι ℂ (b x) * UniversalEnvelopingAlgebra.ι ℂ (b y) -
                        UniversalEnvelopingAlgebra.ι ℂ (b y) * UniversalEnvelopingAlgebra.ι ℂ (b x)) *
                        (q.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod) := by
                    noncomm_ring
                _ = _ := by rw [hbr]
            rw [hfactor]
            have hp_mem : ueaListProd b p ∈ ueaFilt L p.length := ueaListProd_mem_filt b p
            have hq_mem : ueaListProd b q ∈ ueaFilt L q.length := ueaListProd_mem_filt b q
            have hbr_mem : UniversalEnvelopingAlgebra.ι ℂ ⁅b x, b y⁆ * ueaListProd b q ∈
                ueaFilt L (q.length + 1) :=
              Submodule.mem_sup_right (Submodule.subset_span ⟨⁅b x, b y⁆, ueaListProd b q, hq_mem, rfl⟩)
            have hprod := ueaFilt_mul hp_mem hbr_mem
            have hlen_le : p.length + (q.length + 1) ≤ k := by
              simp only [List.length_append, List.length_cons] at hl; omega
            exact ueaFilt_mono L hlen_le hprod
          have hswap_mem : ueaListProd b (p ++ y :: x :: q) ∈ S (k + 1) :=
            ihN (p ++ y :: x :: q) (by simp only [List.length_append, List.length_cons] at hl ⊢; omega)
              (by omega)
          have hdiff_mem : ueaListProd b (p ++ x :: y :: q) - ueaListProd b (p ++ y :: x :: q) ∈ S (k + 1) :=
            hS_mono (ih hcomm_diff)
          have heq : ueaListProd b (p ++ x :: y :: q) =
              (ueaListProd b (p ++ x :: y :: q) - ueaListProd b (p ++ y :: x :: q)) +
                ueaListProd b (p ++ y :: x :: q) := by abel
          rw [heq]
          exact Submodule.add_mem _ hdiff_mem hswap_mem
    -- Now conclude `ueaFilt L (k + 1) ≤ S (k + 1)`
    refine sup_le (le_trans ih hS_mono) ?_
    rw [Submodule.span_le]
    rintro _ ⟨x, u, hu, rfl⟩
    have huS : u ∈ S k := ih hu
    clear hu
    induction huS using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [mul_add]; exact Submodule.add_mem _ ha hc
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases ha with ⟨s, hs, rfl⟩
      rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hcons : UniversalEnvelopingAlgebra.ι ℂ (b i) * ueaListProd b (expToSortedList s) =
          ueaListProd b (i :: expToSortedList s) := rfl
      rw [hcons]
      exact hlist_mem (invCount (i :: expToSortedList s)) (i :: expToSortedList s)
        (by simp [expToSortedList_length]; omega) (le_refl _)

/-- **PBW Theorem**: `pbwEval b : U(L) →ₗ[ℂ] MvPolynomial ι ℂ` is a filtered linear equivalence. -/
private lemma pbwEval_bijective {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : Function.Bijective (pbwEval b) := by
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨m, hm⟩ := mem_ueaFilt_exists u
    rw [ueaFilt_eq_span_sorted b m] at hm
    -- Write `u` as a finite linear combination of `ueaListProd b (expToSortedList s)`
    have hlin : ∀ v ∈ Submodule.span ℂ
        {w | ∃ s : ι →₀ ℕ, mdeg s ≤ m ∧ w = ueaListProd b (expToSortedList s)},
        pbwEval b v = 0 → v = 0 := by
      intro v hv hv0
      have hcomb : ∀ (t : Finset (ι →₀ ℕ)) (coeffFun : (ι →₀ ℕ) → ℂ),
          pbwEval b (∑ s ∈ t, coeffFun s • ueaListProd b (expToSortedList s)) = 0 →
          ∀ s ∈ t, coeffFun s = 0 := by
        intro t cf h0 s hs
        rw [map_sum] at h0
        have hev := congrArg (MvPolynomial.coeff s) h0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hev
        simp only [map_smul, pbwEval_ueaListProd_sorted b _ (expToSortedList_pairwise _),
          expToSortedList_sum, MvPolynomial.coeff_smul, smul_eq_mul, coeff_monomial,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hs, ↓reduceIte] at hev
        exact hev
      -- Rewrite `v` as a finite sum over `s : ι →₀ ℕ`
      have hv_sum : ∃ t : Finset (ι →₀ ℕ), ∃ cf : (ι →₀ ℕ) → ℂ,
          v = ∑ s ∈ t, cf s • ueaListProd b (expToSortedList s) := by
        clear hv0
        have hsub : {w : UniversalEnvelopingAlgebra ℂ L |
              ∃ s : ι →₀ ℕ, mdeg s ≤ m ∧ w = ueaListProd b (expToSortedList s)} ⊆
            Set.range (fun s : ι →₀ ℕ => ueaListProd b (expToSortedList s)) := by
          rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
        have hv' : v ∈ Submodule.span ℂ
            (Set.range fun s : ι →₀ ℕ => ueaListProd b (expToSortedList s)) :=
          Submodule.span_mono hsub hv
        clear hv hsub
        induction hv' using Submodule.span_induction with
        | zero => exact ⟨∅, 0, by simp⟩
        | add a d _ _ ha hd =>
          classical
          rcases ha with ⟨t₁, f₁, rfl⟩
          rcases hd with ⟨t₂, f₂, rfl⟩
          refine ⟨t₁ ∪ t₂, fun s => (if s ∈ t₁ then f₁ s else 0) + (if s ∈ t₂ then f₂ s else 0), ?_⟩
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
          congr 1
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
        | smul r a _ ha =>
          rcases ha with ⟨t, f, rfl⟩
          exact ⟨t, fun s => r * f s, by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [mul_smul]⟩
        | mem a ha =>
          rcases ha with ⟨s, rfl⟩
          exact ⟨{s}, fun _ => 1, by simp⟩
      rcases hv_sum with ⟨t, cf, rfl⟩
      exact Finset.sum_eq_zero fun s hs => by rw [hcomb t cf hv0 s hs, zero_smul]
    exact hlin u hm hu
  · -- Surjective
    intro f
    rw [MvPolynomial.as_sum f]
    refine ⟨∑ s ∈ f.support, coeff s f • ueaListProd b (expToSortedList s), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, pbwEval_ueaListProd_sorted b _ (expToSortedList_pairwise s), expToSortedList_sum,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private noncomputable def pbwEquiv {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) : UniversalEnvelopingAlgebra ℂ L ≃ₗ[ℂ] MvPolynomial ι ℂ :=
  LinearEquiv.ofBijective (pbwEval b) (pbwEval_bijective b)

private lemma pbwEquiv_mem_iff {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (m : ℕ) (u : UniversalEnvelopingAlgebra ℂ L) :
    u ∈ ueaFilt L m ↔ pbwEquiv b u ∈ polyFilt m := by
  constructor
  · exact pbwEval_mem_polyFilt b
  · intro hf
    set f := pbwEquiv b u
    have hu : u = ∑ s ∈ f.support, coeff s f • ueaListProd b (expToSortedList s) := by
      apply (pbwEquiv b).injective
      rw [map_sum]
      conv_lhs => rw [show pbwEquiv b u = f from rfl, MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
      change _ = coeff s f • pbwEval b (ueaListProd b (expToSortedList s))
      rw [pbwEval_ueaListProd_sorted b _ (expToSortedList_pairwise s), expToSortedList_sum,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hu]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have hm : mdeg s ≤ m := mem_polyFilt_iff.mp hf s hs
    exact ueaFilt_mono L (by rw [expToSortedList_length]; exact hm) (ueaListProd_mem_filt b _)

private lemma universalEnveloping_ι_injective {L : Type*} [LieRing L] [LieAlgebra ℂ L] :
    Function.Injective (UniversalEnvelopingAlgebra.ι ℂ (L := L)) := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex ℂ L
  let b := Module.Basis.ofVectorSpace ℂ L
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : pbwEval b (UniversalEnvelopingAlgebra.ι ℂ x * 1) = 0 := by
    rw [hx, zero_mul, map_zero]
  rw [pbwEval_ι_mul, pbwEval_one] at h1
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum] at h1 ⊢
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h1
  have hzero : ∀ i ∈ (b.repr x).support, b.repr x i = 0 := by
    intro i _
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h1
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
    have hterm : ∀ j, pbwActLinear b (b j) 1 = monomial (Finsupp.single j 1) 1 := by
      intro j
      have h0 : (1 : MvPolynomial ι ℂ) = monomial 0 1 := rfl
      rw [h0, pbwActLinear_eq b (b j) (monomial_mem_polyFilt (le_refl 0)),
        (pbwData b 0).ordered j 0 (le_refl 0) (by simp), zero_add]
    simp only [hterm, coeff_monomial, mul_ite, mul_one, mul_zero] at hcoeff
    have hsingle : ∀ j, Finsupp.single j 1 = Finsupp.single i 1 ↔ j = i := fun j =>
      ⟨fun h => by
        have := congrArg (fun f : ι →₀ ℕ => f j) h
        by_contra hne
        simp only [Finsupp.single_apply, if_neg (Ne.symm hne)] at this
        exact one_ne_zero this,
       fun h => h ▸ rfl⟩
    simp only [hsingle, Finset.sum_ite_eq'] at hcoeff
    split_ifs at hcoeff with hi
    · exact hcoeff
    · exact Finsupp.notMem_support_iff.mp hi
  exact Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]

/-- Left regular `LieModule ℂ L` structure on `UniversalEnvelopingAlgebra ℂ L`: `⁅x, u⁆ = ι x * u`. -/
private noncomputable instance instLieRingModuleUEA (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    LieRingModule L (UniversalEnvelopingAlgebra ℂ L) where
  bracket x u := UniversalEnvelopingAlgebra.ι ℂ x * u
  add_lie x y u := by simp [map_add, add_mul]
  lie_add x u v := by simp [mul_add]
  leibniz_lie x y u := by
    change UniversalEnvelopingAlgebra.ι ℂ x * (UniversalEnvelopingAlgebra.ι ℂ y * u) =
      UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ * u +
        UniversalEnvelopingAlgebra.ι ℂ y * (UniversalEnvelopingAlgebra.ι ℂ x * u)
    have hbr : UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ =
        UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
          UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x := by
      let : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
      let : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L) := LieAlgebra.ofAssociativeAlgebra
      exact (UniversalEnvelopingAlgebra.ι ℂ (L := L)).map_lie x y
    rw [hbr]
    noncomm_ring

private noncomputable instance instLieModuleUEA (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    LieModule ℂ L (UniversalEnvelopingAlgebra ℂ L) where
  smul_lie c x u := by
    change UniversalEnvelopingAlgebra.ι ℂ (c • x) * u = c • (UniversalEnvelopingAlgebra.ι ℂ x * u)
    simp [map_smul]
  lie_smul c x u := by
    change UniversalEnvelopingAlgebra.ι ℂ x * (c • u) = c • (UniversalEnvelopingAlgebra.ι ℂ x * u)
    simp

set_option maxHeartbeats 800000 in
/-- **Exactness of the Chevalley-Eilenberg resolution `C_•(L, U(L))`** in all degrees `p ≥ 1`,
proved using a chosen ordered basis `b` of `L`. -/
private lemma ceDiff_uea_exact_of_basis {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [LinearOrder ι]
    (b : Module.Basis ι ℂ L) (p : ℕ)
    (z : ExtPow L (p + 1) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (hz : ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 1) z = 0) :
    z ∈ LinearMap.range (ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 2)) := by
  classical
  let e : UniversalEnvelopingAlgebra ℂ L ≃ₗ[ℂ] MvPolynomial ι ℂ := pbwEquiv b
  let dNext : (ExtPow L (p + 2) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) →ₗ[ℂ]
      (ExtPow L (p + 1) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :=
    ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 2)
  -- Work in `ExteriorAlgebra ℂ L ⊗ MvPolynomial ι ℂ` via `e`!
  -- Define total filtration `F_N` on `ExteriorAlgebra ℂ L ⊗ MvPolynomial ι ℂ`:
  let filtN (k N : ℕ) : Submodule ℂ (ExtPow L k ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :=
    if h : k ≤ N then
      LinearMap.range (LinearMap.lTensor (ExtPow L k) (ueaFilt L (N - k)).subtype)
    else ⊥
  -- Every `w : ExtPow L k ⊗ U(L)` belongs to `filtN k N` for some `N`.
  have hmem_filt : ∀ (k : ℕ) (w : ExtPow L k ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L),
      ∃ N, w ∈ filtN k N := by
    intro k w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨k, Submodule.zero_mem _⟩
    | add a c ha hc =>
      rcases ha with ⟨N₁, h₁⟩
      rcases hc with ⟨N₂, h₂⟩
      refine ⟨max N₁ N₂, ?_⟩
      have hmono : ∀ {A B}, A ≤ B → filtN k A ≤ filtN k B := by
        intro A B hAB
        simp only [filtN]
        split_ifs with h1 h2
        · rintro _ ⟨t, rfl⟩
          have hsub : ueaFilt L (A - k) ≤ ueaFilt L (B - k) := ueaFilt_mono L (by omega)
          exact ⟨LinearMap.lTensor (ExtPow L k) (Submodule.inclusion hsub) t, by
            rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl⟩
        · omega
        · exact bot_le
        · exact le_refl ⊥
      exact Submodule.add_mem _ (hmono (le_max_left _ _) h₁) (hmono (le_max_right _ _) h₂)
    | tmul ω u =>
      obtain ⟨m, hm⟩ := mem_ueaFilt_exists u
      refine ⟨k + m, ?_⟩
      simp only [filtN, Nat.le_add_right, ↓reduceDIte]
      have hsub : k + m - k = m := Nat.add_sub_cancel_left k m
      exact ⟨ω ⊗ₜ[ℂ] ⟨u, hsub.symm ▸ hm⟩, rfl⟩
  -- Koszul Euler homotopy `hK : ExteriorAlgebra ℂ L ⊗ U(L) → ExteriorAlgebra ℂ L ⊗ U(L)`
  -- sending `ω ⊗ u ↦ ∑ i ∈ (e u).vars, (ι (b i) * ω) ⊗ e.symm (pderiv i (e u))`!
  let hK_poly : MvPolynomial ι ℂ →ₗ[ℂ] (ExteriorAlgebra ℂ L →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ) :=
    { toFun := fun f =>
        ∑ i ∈ f.vars,
          (LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b i)))).comp
            (TensorProduct.mk ℂ (ExteriorAlgebra ℂ L) (MvPolynomial ι ℂ) |>.flip (pderiv i f))
      map_add' := fun f g => by
        apply LinearMap.ext
        intro ω
        simp only [LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
          LinearMap.mulLeft_apply, LinearMap.add_apply]
        have hsub : (f + g).vars ⊆ f.vars ∪ g.vars := MvPolynomial.vars_add_subset f g
        have hzero : ∀ (h : MvPolynomial ι ℂ) (i : ι), i ∉ h.vars → pderiv i h = 0 := fun h i hi =>
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hi
        have hL : ∑ i ∈ (f + g).vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i (f + g) =
            ∑ i ∈ f.vars ∪ g.vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i (f + g) :=
          Finset.sum_subset hsub fun i _ hi => by rw [hzero _ i hi, TensorProduct.tmul_zero]
        have hR1 : ∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i f =
            ∑ i ∈ f.vars ∪ g.vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i f :=
          Finset.sum_subset Finset.subset_union_left fun i _ hi => by
            rw [hzero _ i hi, TensorProduct.tmul_zero]
        have hR2 : ∑ i ∈ g.vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i g =
            ∑ i ∈ f.vars ∪ g.vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i g :=
          Finset.sum_subset Finset.subset_union_right fun i _ hi => by
            rw [hzero _ i hi, TensorProduct.tmul_zero]
        rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro ω
        simp only [LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
          LinearMap.mulLeft_apply, LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]
        have hsub : (c • f).vars ⊆ f.vars := by
          intro i hi
          rw [MvPolynomial.mem_vars_iff_mem_support] at hi ⊢
          rcases hi with ⟨s, hs, his⟩
          exact ⟨s, MvPolynomial.support_smul hs, his⟩
        rw [Finset.sum_subset hsub (fun i _ hi => by
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, TensorProduct.tmul_zero])]
        refine Finset.sum_congr rfl fun i _ => by rw [Derivation.map_smul, TensorProduct.tmul_smul] }
  let hK_total : (ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ) →ₗ[ℂ]
      (ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ) :=
    TensorProduct.lift hK_poly.flip
  have hK_total_tmul : ∀ ω f, hK_total (ω ⊗ₜ[ℂ] f) =
      ∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω) ⊗ₜ[ℂ] pderiv i f := by
    intro ω f
    simp [hK_total, hK_poly]
  -- Transfer `hK` to `ExtPow L k ⊗ U(L) → ExtPow L (k + 1) ⊗ U(L)`
  let hK (k : ℕ) : (ExtPow L k ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) →ₗ[ℂ]
      (ExtPow L (k + 1) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :=
    (LinearMap.rTensor _ (extProj L (k + 1))).comp <|
      (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.symm.toLinearMap).comp <|
        hK_total.comp <|
          (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap).comp (ceChainIncl L _ k)
  -- Key property of `hK`: it maps `ω ⊗ u` into `ExtPow L (k+1) ⊗ U(L)` faithfully!
  have hK_incl : ∀ (k : ℕ) (w : ExtPow L k ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L),
      (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
        (ceChainIncl L _ (k + 1) (hK k w)) =
      hK_total ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap) (ceChainIncl L _ k w)) := by
    intro k w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul ω u =>
      simp only [hK, LinearMap.comp_apply, ceChainIncl, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
        hK_total_tmul, map_sum, LinearEquiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : ExteriorAlgebra.ι ℂ (b i) * ω.val.1 ∈ ⋀[ℂ]^(k + 1) L := by
        have hι : ExteriorAlgebra.ι ℂ (b i) ∈ ⋀[ℂ]^1 L := by
          rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
        have := SetLike.mul_mem_graded hι ω.val.2
        rwa [add_comm] at this
      have hpr : extProj L (k + 1) (ExteriorAlgebra.ι ℂ (b i) * ω.val.1) = ExtPow.mk ⟨_, hmem⟩ :=
        extProj_comp_subtype (k + 1) (ExtPow.mk ⟨_, hmem⟩)
      change (extProj L (k + 1) (ExteriorAlgebra.ι ℂ (b i) * ω.val.1)).val.1 ⊗ₜ[ℂ] pderiv i (e u) =
        (ExteriorAlgebra.ι ℂ (b i) * ω.val.1) ⊗ₜ[ℂ] pderiv i (e u)
      rw [hpr]
  -- Key filtration lemma: for `ω ∈ ⋀^k L` and `s : ι →₀ ℕ` with `k + mdeg s ≤ N`:
  -- `ceDiffTotal (hK_total (ω ⊗ s)) + hK_total (ceDiffTotal (ω ⊗ s)) - (k + mdeg s) • (ω ⊗ s)`
  -- lies in `⋀^k L ⊗ polyFilt (N - 1 - k)` (i.e. `filtN k (N - 1)` after applying `e.symm`)!
  -- Let's prove this directly in `ExteriorAlgebra ℂ L ⊗ MvPolynomial ι ℂ` for the transferred differential
  -- `dP := (id ⊗ e) ∘ ceDiffTotal ∘ (id ⊗ e.symm)`!
  let dP : (ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ) →ₗ[ℂ]
      (ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ) :=
    (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap).comp <|
      (ceDiffTotal L (UniversalEnvelopingAlgebra ℂ L)).comp
        (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.symm.toLinearMap)
  have hdP_one : ∀ f, dP ((1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ] f) = 0 := by
    intro f; simp [dP, ceDiffTotal_one_tmul]
  have hdP_ι_mul : ∀ (x : L) (ω : ExteriorAlgebra ℂ L) (f : MvPolynomial ι ℂ),
      dP ((ExteriorAlgebra.ι ℂ x * ω) ⊗ₜ[ℂ] f) =
        ω ⊗ₜ[ℂ] pbwActLinear b x f -
          LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
            (dP (ω ⊗ₜ[ℂ] f)) +
          extAd L x ω ⊗ₜ[ℂ] f := by
    intro x ω f
    simp only [dP, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      ceDiffTotal_ι_mul_tmul, map_add, map_sub, LinearEquiv.apply_symm_apply]
    have hact : e ⁅x, e.symm f⁆ = pbwActLinear b x f := by
      change pbwEval b (UniversalEnvelopingAlgebra.ι ℂ x * e.symm f) = pbwActLinear b x f
      rw [pbwEval_ι_mul]
      exact congrArg (pbwActLinear b x) (e.apply_symm_apply f)
    have hcomm : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L,
        LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap
          (LinearMap.rTensor _ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) =
        LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
          (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a u => simp
      | add a c ha hc => simp [map_add, ha, hc]
    rw [hact, hcomm]
  -- Define `polyFiltTen k q` inside `ExteriorAlgebra ℂ L ⊗ MvPolynomial ι ℂ`:
  -- span of `ω ⊗ f` with `ω ∈ ⋀^k L` and `f ∈ polyFilt q`.
  let polyFiltTen (k q : ℕ) : Submodule ℂ (ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ) :=
    Submodule.span ℂ {t | ∃ (ω : ExteriorAlgebra ℂ L) (f : MvPolynomial ι ℂ),
      ω ∈ ⋀[ℂ]^k L ∧ f ∈ polyFilt q ∧ t = ω ⊗ₜ[ℂ] f}
  have hmem_polyFiltTen : ∀ {k q} {ω f}, ω ∈ ⋀[ℂ]^k L → f ∈ polyFilt q →
      ω ⊗ₜ[ℂ] f ∈ polyFiltTen k q :=
    fun hω hf => Submodule.subset_span ⟨_, _, hω, hf, rfl⟩
  have hpolyFiltTen_mono : ∀ {k q₁ q₂}, q₁ ≤ q₂ → polyFiltTen k q₁ ≤ polyFiltTen k q₂ :=
    fun h => Submodule.span_mono fun _ ⟨ω, f, hω, hf, ht⟩ => ⟨ω, f, hω, polyFilt_mono h hf, ht⟩
  have hmul_polyFiltTen : ∀ {k q} (x : L) {t}, t ∈ polyFiltTen k q →
      LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t ∈
        polyFiltTen (k + 1) q := by
    intro k q x t ht
    induction ht using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases ha with ⟨ω, f, hω, hf, rfl⟩
      simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
      have hι : ExteriorAlgebra.ι ℂ x ∈ ⋀[ℂ]^1 L := by
        rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
      have hmem : ExteriorAlgebra.ι ℂ x * ω ∈ ⋀[ℂ]^(k + 1) L := by
        have := SetLike.mul_mem_graded hι hω; rwa [add_comm] at this
      exact hmem_polyFiltTen hmem hf
  -- `pderiv i` lowers degree by 1: if `f ∈ polyFilt (q + 1)` then `pderiv i f ∈ polyFilt q` (and `0` if `q = 0`).
  have hpderiv_filt : ∀ (i : ι) (q : ℕ) (f : MvPolynomial ι ℂ),
      f ∈ polyFilt q → pderiv i f ∈ polyFilt (q - 1) := by
    intro i q f hf
    refine polyFilt_induction (fun p => pderiv i p ∈ polyFilt (q - 1))
      (by simp) (fun a c ha hc => by rw [map_add]; exact Submodule.add_mem _ ha hc)
      (fun c a ha => by rw [Derivation.map_smul]; exact Submodule.smul_mem _ c ha)
      (fun s hs => by
        rw [MvPolynomial.pderiv_monomial]
        by_cases hsi : s i = 0
        · simp [hsi]
        · refine monomial_mem_polyFilt ?_
          have hadd : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := by
            ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : j = i
            · subst hj; simp; omega
            · simp [Ne.symm hj]
          have hm := congrArg mdeg hadd
          rw [mdeg_add, mdeg_single] at hm
          omega) hf
  have hpderiv_zero : ∀ (i : ι) (f : MvPolynomial ι ℂ), f ∈ polyFilt 0 → pderiv i f = 0 := by
    intro i f hf
    refine polyFilt_induction (fun p => pderiv i p = 0)
      (by simp) (fun a c ha hc => by simp [map_add, ha, hc])
      (fun c a ha => by rw [Derivation.map_smul, ha, smul_zero])
      (fun s hs => by
        have hs0 : s = 0 := (mdeg_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero hs)
        subst hs0; simp) hf
  have hhK_filt : ∀ {k q} {t}, t ∈ polyFiltTen k (q + 1) → hK_total t ∈ polyFiltTen (k + 1) q := by
    intro k q t ht
    induction ht using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      rcases ha with ⟨ω, f, hω, hf, rfl⟩
      rw [hK_total_tmul]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hι : ExteriorAlgebra.ι ℂ (b i) ∈ ⋀[ℂ]^1 L := by
        rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
      have hmem : ExteriorAlgebra.ι ℂ (b i) * ω ∈ ⋀[ℂ]^(k + 1) L := by
        have := SetLike.mul_mem_graded hι hω; rwa [add_comm] at this
      exact hmem_polyFiltTen hmem (hpderiv_filt i (q + 1) f hf)
  have hhK_zero : ∀ {k} {t}, t ∈ polyFiltTen k 0 → hK_total t = 0 := by
    intro k t ht
    induction ht using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [map_add, ha, hc, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
    | mem a ha =>
      rcases ha with ⟨ω, f, _, hf, rfl⟩
      rw [hK_total_tmul]
      exact Finset.sum_eq_zero fun i _ => by rw [hpderiv_zero i f hf, TensorProduct.tmul_zero]
  -- `dP` maps `polyFiltTen (k + 1) q` into `polyFiltTen k (q + 1)`
  have hdP_filt : ∀ (k q : ℕ) {t}, t ∈ polyFiltTen (k + 1) q →
      dP t ∈ polyFiltTen k (q + 1) := by
    intro k
    induction k with
    | zero =>
      intro q t ht
      induction ht using Submodule.span_induction with
      | zero => simp
      | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      | mem a ha =>
        rcases ha with ⟨ω, f, hω, hf, rfl⟩
        rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω
        induction hω using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu hv
        | smul c u _ hu => rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c hu
        | mem u hu =>
          rcases hu with ⟨v, rfl⟩
          rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
          have := hdP_ι_mul (v 0) 1 f
          rw [mul_one, hdP_one, map_zero, sub_zero, extAd_one, TensorProduct.zero_tmul, add_zero] at this
          rw [this]
          refine hmem_polyFiltTen one_mem_exteriorPower_zero ?_
          rw [pbwActLinear_eq b (v 0) hf]
          exact (pbwData b q).deg_le_filt (le_refl q) (v 0) hf
    | succ k ih =>
      intro q t ht
      induction ht using Submodule.span_induction with
      | zero => simp
      | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      | mem a ha =>
        rcases ha with ⟨ω, f, hω, hf, rfl⟩
        rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω
        induction hω using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu hv
        | smul c u _ hu => rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c hu
        | mem u hu =>
          rcases hu with ⟨v, rfl⟩
          rw [ExteriorAlgebra.ιMulti_succ_apply, hdP_ι_mul]
          have htail : ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v) ∈ ⋀[ℂ]^(k + 1) L :=
            ExteriorAlgebra.ιMulti_range ℂ (k + 1) ⟨_, rfl⟩
          refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
          · refine hmem_polyFiltTen htail ?_
            rw [pbwActLinear_eq b (v 0) hf]
            exact (pbwData b q).deg_le_filt (le_refl q) (v 0) hf
          · exact hmul_polyFiltTen (v 0) (ih q (hmem_polyFiltTen htail hf))
          · exact hmem_polyFiltTen (extAd_mem_exteriorPower (v 0) htail) (polyFilt_mono (Nat.le_succ q) hf)
  -- Key Koszul Euler homotopy identity modulo lower filtration `polyFiltTen k (q - 1)`:
  -- For any `k : ℕ`, `v : Fin k → L`, and `s : ι →₀ ℕ`:
  -- `dP (hK_total (ιMulti k v ⊗ monomial s 1)) + hK_total (dP (ιMulti k v ⊗ monomial s 1)) - (k + mdeg s : ℂ) • (ιMulti k v ⊗ monomial s 1)`
  -- lies in `polyFiltTen k (mdeg s - 1)` (and is `0` when `mdeg s = 0` and `k ≥ 1`, wait: when `mdeg s = 0` we still need `dP (hK (ιMulti k v ⊗ 1)) + hK (dP (ιMulti k v ⊗ 1)) = k • (ιMulti k v ⊗ 1)` EXACTLY!)!
  -- Let's prove: for ALL `k : ℕ`, `v : Fin k → L`, `s : ι →₀ ℕ`,
  -- writing `err := dP (hK_total (ω ⊗ s)) + hK_total (dP (ω ⊗ s)) - (k + mdeg s : ℂ) • (ω ⊗ s)`:
  -- (a) if `mdeg s = 0`, then `err = 0`!
  -- (b) if `mdeg s = q + 1`, then `err ∈ polyFiltTen k q`!
  have hkoszul : ∀ (k : ℕ) (v : Fin k → L) (s : ι →₀ ℕ),
      let ω := ExteriorAlgebra.ιMulti ℂ k v
      let f : MvPolynomial ι ℂ := monomial s 1
      let err := dP (hK_total (ω ⊗ₜ[ℂ] f)) + hK_total (dP (ω ⊗ₜ[ℂ] f)) -
        ((k + mdeg s : ℕ) : ℂ) • (ω ⊗ₜ[ℂ] f)
      (mdeg s = 0 → err = 0) ∧ (∀ q, mdeg s = q + 1 → err ∈ polyFiltTen k q) := by
    intro k
    induction k with
    | zero =>
      intro v s
      have hω1 : ExteriorAlgebra.ιMulti ℂ 0 v = 1 := ExteriorAlgebra.ιMulti_zero_apply v
      simp only [hω1, hdP_one, map_zero, add_zero, zero_add]
      constructor
      · intro hs0
        have hs : s = 0 := (mdeg_eq_zero_iff s).mp hs0
        subst hs
        simp [hK_total_tmul, mdeg_zero]
      · intro q hsq
        rw [hK_total_tmul, map_sum]
        have heuler : (∑ i ∈ (monomial s (1 : ℂ)).vars,
            X i * pderiv i (monomial s (1 : ℂ))) = ((mdeg s : ℕ) : ℂ) • monomial s 1 := by
          have hvars : (monomial s (1 : ℂ)).vars = s.support := MvPolynomial.vars_monomial one_ne_zero
          rw [hvars]
          simp only [MvPolynomial.X_mul_pderiv_monomial]
          rw [← Finset.sum_smul, Nat.cast_smul_eq_nsmul]
          rfl
        have hsum_eq :
            (∑ i ∈ (monomial s (1 : ℂ)).vars,
              dP ((ExteriorAlgebra.ι ℂ (b i) * 1) ⊗ₜ[ℂ] pderiv i (monomial s 1))) -
              ((mdeg s : ℕ) : ℂ) • ((1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ] monomial s 1) =
            ∑ i ∈ (monomial s (1 : ℂ)).vars,
              (1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ]
                (pbwActLinear b (b i) (pderiv i (monomial s 1)) - X i * pderiv i (monomial s 1)) := by
          rw [← TensorProduct.tmul_smul, ← heuler, TensorProduct.tmul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdP_ι_mul, hdP_one, map_zero, sub_zero, extAd_one, TensorProduct.zero_tmul, add_zero,
            TensorProduct.tmul_sub]
        rw [hsum_eq]
        refine Submodule.sum_mem _ fun i _ => hmem_polyFiltTen one_mem_exteriorPower_zero ?_
        have hp_mem : pderiv i (monomial s 1) ∈ polyFilt q := by
          have := hpderiv_filt i (q + 1) (monomial s 1) (monomial_mem_polyFilt (le_of_eq hsq))
          simpa using this
        rw [pbwActLinear_eq b (b i) hp_mem]
        -- `pbwData.lead` says `act (b i) g - X i * g ∈ polyFilt q` for `g ∈ polyFilt q`!
        refine polyFilt_induction
          (fun g => (pbwData b q).act (b i) g - X i * g ∈ polyFilt q)
          (by simp) (fun u w hu hw => by rw [map_add, mul_add, add_sub_add_comm]; exact Submodule.add_mem _ hu hw)
          (fun c u hu => by rw [map_smul, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ c hu)
          (fun t ht => by
            have hxt : X i * monomial t (1 : ℂ) = monomial (t + Finsupp.single i 1) 1 := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, add_comm]
            rw [hxt]
            exact polyFilt_mono ht ((pbwData b q).lead i t ht)) hp_mem
    | succ k ih =>
      intro v s
      set x := v 0
      set ω' := ExteriorAlgebra.ιMulti ℂ k (Matrix.vecTail v)
      have hω : ExteriorAlgebra.ιMulti ℂ (k + 1) v = ExteriorAlgebra.ι ℂ x * ω' :=
        ExteriorAlgebra.ιMulti_succ_apply v
      have hω'_mem : ω' ∈ ⋀[ℂ]^k L := ExteriorAlgebra.ιMulti_range ℂ k ⟨_, rfl⟩
      have hω_mem : ExteriorAlgebra.ι ℂ x * ω' ∈ ⋀[ℂ]^(k + 1) L := by
        rw [← hω]; exact ExteriorAlgebra.ιMulti_range ℂ (k + 1) ⟨_, rfl⟩
      -- Helper: `pbwActLinear b x (monomial s 1) = (∑ j, repr x j • X j) * monomial s 1 + r_x` with `r_x ∈ polyFilt (mdeg s)`!
      set f : MvPolynomial ι ℂ := monomial s 1
      let linX : L →ₗ[ℂ] MvPolynomial ι ℂ := b.constr ℂ fun j => X j
      have hlead_x : ∀ (g : MvPolynomial ι ℂ) (d : ℕ), g ∈ polyFilt d →
          pbwActLinear b x g - linX x * g ∈ polyFilt d := by
        intro g d hg
        rw [pbwActLinear_eq b x hg, ← b.linearCombination_repr x, Finsupp.linearCombination_apply,
          Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
          smul_mul_assoc, ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [← smul_sub]
        refine Submodule.smul_mem _ _ ?_
        rw [Module.Basis.constr_basis]
        refine polyFilt_induction
          (fun p => (pbwData b d).act (b j) p - X j * p ∈ polyFilt d)
          (by simp) (fun u w hu hw => by rw [map_add, mul_add, add_sub_add_comm]; exact Submodule.add_mem _ hu hw)
          (fun c u hu => by rw [map_smul, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ c hu)
          (fun t ht => by
            have hxt : X j * monomial t (1 : ℂ) = monomial (t + Finsupp.single j 1) 1 := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, add_comm]
            rw [hxt]
            exact polyFilt_mono ht ((pbwData b d).lead j t ht)) hg
      -- Helper: `hK_total (ω' ⊗ (linX x * f)) = (ι x * ω') ⊗ f + (mulLeft (ι x) ⊗ id) ...`
      -- WAIT: `pderiv i (linX x * f) = (b.repr x i) * f + linX x * pderiv i f`!
      have hpderiv_linX : ∀ i : ι, pderiv i (linX x * f) =
          b.repr x i • f + linX x * pderiv i f := by
        intro i
        rw [MvPolynomial.pderiv_mul]
        have hpx : pderiv i (linX x) = C (b.repr x i) := by
          conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
          rw [map_sum, map_sum]
          simp only [linX, map_smul, Derivation.map_smul, Module.Basis.constr_basis,
            MvPolynomial.pderiv_X]
          rw [Finset.sum_eq_single i]
          · simp only [Pi.single_eq_same, ← Algebra.algebraMap_eq_smul_one]; rfl
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; simp [Finsupp.notMem_support_iff.mp hi]
        rw [hpx, MvPolynomial.C_mul', add_comm]
      have hhK_linX :
          hK_total (ω' ⊗ₜ[ℂ] (linX x * f)) =
            (ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f +
              ∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] (linX x * pderiv i f) := by
        let S : Finset ι := (linX x * f).vars ∪ (b.repr x).support ∪ f.vars
        have hS1 : (linX x * f).vars ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
        have hS2 : (b.repr x).support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
        have hS3 : f.vars ⊆ S := Finset.subset_union_right
        have hzero : ∀ (h : MvPolynomial ι ℂ) (i : ι), i ∉ h.vars → pderiv i h = 0 := fun h i hi =>
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hi
        rw [hK_total_tmul, Finset.sum_subset hS1
          (fun i _ hi => by rw [hzero _ i hi, TensorProduct.tmul_zero])]
        simp only [hpderiv_linX, TensorProduct.tmul_add, Finset.sum_add_distrib]
        congr 1
        · have hx_sum : ExteriorAlgebra.ι ℂ x =
              ∑ i ∈ (b.repr x).support, b.repr x i • ExteriorAlgebra.ι ℂ (b i) := by
            conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
          rw [hx_sum, Finset.sum_mul, TensorProduct.sum_tmul, Finset.sum_subset hS2
            (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul, zero_mul, TensorProduct.zero_tmul])]
          refine Finset.sum_congr rfl fun i _ => by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_mul_assoc]
        · rw [Finset.sum_subset hS3
            (fun i _ hi => by rw [hzero _ i hi, mul_zero, TensorProduct.tmul_zero])]
      -- Compute `dP (hK_total ((ι x * ω') ⊗ f)) + hK_total (dP ((ι x * ω') ⊗ f))`!
      -- Notice `ι (b i) * (ι x * ω') = - (ι x * (ι (b i) * ω'))`!
      have hK_swap :
          hK_total ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f) =
            -LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (hK_total (ω' ⊗ₜ[ℂ] f)) := by
        rw [hK_total_tmul, hK_total_tmul, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← TensorProduct.neg_tmul]
        congr 1
        have hsw := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (b i) x
        have : ExteriorAlgebra.ι ℂ (b i) * ExteriorAlgebra.ι ℂ x =
            -(ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ (b i)) := eq_neg_of_add_eq_zero_left hsw
        rw [← mul_assoc, this, neg_mul, mul_assoc]
      have hdP_hK :
          dP (hK_total ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f)) =
            LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (dP (hK_total (ω' ⊗ₜ[ℂ] f))) -
            (∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] pbwActLinear b x (pderiv i f)) -
            (∑ i ∈ f.vars, extAd L x (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] pderiv i f) := by
        rw [hK_swap, map_neg, hK_total_tmul, map_sum, map_sum, ← Finset.sum_neg_distrib]
        simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, hdP_ι_mul, map_sum,
          map_add, map_sub, neg_add, neg_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]
        abel
      have hhK_dP_mul : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ,
          hK_total (LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) =
            -LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (hK_total t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => simp only [map_add, ha, hc, neg_add]
        | tmul η g =>
          simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, hK_total_tmul, map_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← TensorProduct.neg_tmul]
          congr 1
          have hsw := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (b i) x
          have : ExteriorAlgebra.ι ℂ (b i) * ExteriorAlgebra.ι ℂ x =
              -(ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ (b i)) := eq_neg_of_add_eq_zero_left hsw
          rw [← mul_assoc, this, neg_mul, mul_assoc]
      have hhK_dP :
          hK_total (dP ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f)) =
            hK_total (ω' ⊗ₜ[ℂ] pbwActLinear b x f) +
            LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (hK_total (dP (ω' ⊗ₜ[ℂ] f))) +
            hK_total (extAd L x ω' ⊗ₜ[ℂ] f) := by
        rw [hdP_ι_mul, map_add, map_sub, hhK_dP_mul, sub_neg_eq_add]
      -- Combine `hdP_hK + hhK_dP`:
      have hdecomp_total :
          dP (hK_total ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f)) +
            hK_total (dP ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f)) -
            (((k + 1) + mdeg s : ℕ) : ℂ) • ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f) =
          LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
            (dP (hK_total (ω' ⊗ₜ[ℂ] f)) + hK_total (dP (ω' ⊗ₜ[ℂ] f)) -
              ((k + mdeg s : ℕ) : ℂ) • (ω' ⊗ₜ[ℂ] f)) +
          hK_total (ω' ⊗ₜ[ℂ] (pbwActLinear b x f - linX x * f)) -
          (∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ]
            (pbwActLinear b x (pderiv i f) - linX x * pderiv i f)) -
          (∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ ⁅x, b i⁆ * ω') ⊗ₜ[ℂ] pderiv i f) := by
        rw [hdP_hK, hhK_dP]
        have hlin_sub : hK_total (ω' ⊗ₜ[ℂ] pbwActLinear b x f) =
            hK_total (ω' ⊗ₜ[ℂ] (linX x * f)) +
              hK_total (ω' ⊗ₜ[ℂ] (pbwActLinear b x f - linX x * f)) := by
          rw [← map_add, ← TensorProduct.tmul_add, add_sub_cancel]
        rw [hlin_sub, hhK_linX]
        have hcast : (((k + 1) + mdeg s : ℕ) : ℂ) • ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f) =
            ((ExteriorAlgebra.ι ℂ x * ω') ⊗ₜ[ℂ] f) +
            LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (((k + mdeg s : ℕ) : ℂ) • (ω' ⊗ₜ[ℂ] f)) := by
          rw [map_smul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
          conv_rhs => lhs; rw [← one_smul ℂ (((ExteriorAlgebra.ι ℂ) x * ω') ⊗ₜ[ℂ] f)]
          rw [← add_smul]
          congr 1; push_cast; ring
        rw [hcast, map_sub, map_add]
        have had_sum :
            (∑ i ∈ f.vars, extAd L x (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] pderiv i f) -
              hK_total (extAd L x ω' ⊗ₜ[ℂ] f) =
            ∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ ⁅x, b i⁆ * ω') ⊗ₜ[ℂ] pderiv i f := by
          rw [hK_total_tmul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [extAd_ι_mul, TensorProduct.add_tmul, add_sub_cancel_right]
        have hsub_pderiv :
            (∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] (linX x * pderiv i f)) -
            (∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] pbwActLinear b x (pderiv i f)) =
            -(∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ]
              (pbwActLinear b x (pderiv i f) - linX x * pderiv i f)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [TensorProduct.tmul_sub, neg_sub]
        -- Combine by `abel` using `had_sum` and `hsub_pderiv`
        calc
          _ = LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
                (dP (hK_total (ω' ⊗ₜ[ℂ] f))) +
              LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
                (hK_total (dP (ω' ⊗ₜ[ℂ] f))) -
              LinearMap.rTensor (MvPolynomial ι ℂ) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
                (((k + mdeg s : ℕ) : ℂ) • (ω' ⊗ₜ[ℂ] f)) +
              hK_total (ω' ⊗ₜ[ℂ] (pbwActLinear b x f - linX x * f)) +
              ((∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] (linX x * pderiv i f)) -
                ∑ i ∈ f.vars, (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] pbwActLinear b x (pderiv i f)) -
              ((∑ i ∈ f.vars, extAd L x (ExteriorAlgebra.ι ℂ (b i) * ω') ⊗ₜ[ℂ] pderiv i f) -
                hK_total (extAd L x ω' ⊗ₜ[ℂ] f)) := by abel
          _ = _ := by rw [hsub_pderiv, had_sum]; abel
      rw [hω]
      dsimp only
      rw [hdecomp_total]
      constructor
      · intro hs0
        have hs_eq : s = 0 := (mdeg_eq_zero_iff s).mp hs0
        have hf0 : f ∈ polyFilt 0 := monomial_mem_polyFilt (le_of_eq hs0)
        have hih0 : dP (hK_total (ω' ⊗ₜ[ℂ] f)) + hK_total (dP (ω' ⊗ₜ[ℂ] f)) -
            ((k + mdeg s : ℕ) : ℂ) • (ω' ⊗ₜ[ℂ] f) = 0 := (ih (Matrix.vecTail v) s).1 hs0
        have hvars0 : f.vars = ∅ := by simp [f, hs_eq]
        have hrem0 : hK_total (ω' ⊗ₜ[ℂ] (pbwActLinear b x f - linX x * f)) = 0 :=
          hhK_zero (hmem_polyFiltTen hω'_mem (hlead_x f 0 hf0))
        rw [hih0, map_zero, hrem0, hvars0]
        simp
      · intro q hsq
        have hihq := (ih (Matrix.vecTail v) s).2 q hsq
        refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact hmul_polyFiltTen x hihq
        · exact hhK_filt (hmem_polyFiltTen hω'_mem (hlead_x f (q + 1) (monomial_mem_polyFilt (le_of_eq hsq))))
        · refine Submodule.sum_mem _ fun i _ => ?_
          have hι : ExteriorAlgebra.ι ℂ (b i) ∈ ⋀[ℂ]^1 L := by
            rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
          have hmem : ExteriorAlgebra.ι ℂ (b i) * ω' ∈ ⋀[ℂ]^(k + 1) L := by
            have := SetLike.mul_mem_graded hι hω'_mem; rwa [add_comm] at this
          have hpd : pderiv i f ∈ polyFilt q := by
            simpa using hpderiv_filt i (q + 1) f (monomial_mem_polyFilt (le_of_eq hsq))
          exact hmem_polyFiltTen hmem (hlead_x (pderiv i f) q hpd)
        · refine Submodule.sum_mem _ fun i _ => ?_
          have hι : ExteriorAlgebra.ι ℂ ⁅x, b i⁆ ∈ ⋀[ℂ]^1 L := by
            rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
          have hmem : ExteriorAlgebra.ι ℂ ⁅x, b i⁆ * ω' ∈ ⋀[ℂ]^(k + 1) L := by
            have := SetLike.mul_mem_graded hι hω'_mem; rwa [add_comm] at this
          have hpd : pderiv i f ∈ polyFilt q := by
            simpa using hpderiv_filt i (q + 1) f (monomial_mem_polyFilt (le_of_eq hsq))
          exact hmem_polyFiltTen hmem hpd
  have he_inv : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L,
      (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.symm.toLinearMap)
        ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap) t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a u => simp
    | add a c ha hc => simp [map_add, ha, hc]
  -- Bridge `polyFiltTen k q` back to `filtN k (k + q)` via `e.symm`!
  have hbridge : ∀ (k q : ℕ) (w : ExtPow L k ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L),
      (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap) (ceChainIncl L _ k w) ∈
        polyFiltTen k q → w ∈ filtN k (k + q) := by
    intro k q w hw
    have hproj : w = (LinearMap.rTensor _ (extProj L k))
        ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.symm.toLinearMap)
          ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap) (ceChainIncl L _ k w))) := by
      rw [he_inv, ceChainIncl_comp_proj]
    rw [hproj]
    have hspan : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] MvPolynomial ι ℂ, t ∈ polyFiltTen k q →
        (LinearMap.rTensor _ (extProj L k))
          ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.symm.toLinearMap) t) ∈ filtN k (k + q) := by
      intro t ht
      induction ht using Submodule.span_induction with
      | zero => simp
      | add a c _ _ ha hc => simp only [map_add]; exact Submodule.add_mem _ ha hc
      | smul c a _ ha => simp only [map_smul]; exact Submodule.smul_mem _ c ha
      | mem a ha =>
        rcases ha with ⟨ω, f, hω, hf, rfl⟩
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          filtN, Nat.le_add_right, ↓reduceDIte]
        have hu : e.symm f ∈ ueaFilt L q := by
          rw [pbwEquiv_mem_iff b q (e.symm f)]
          simpa [e] using hf
        have hsub : k + q - k = q := Nat.add_sub_cancel_left k q
        exact ⟨extProj L k ω ⊗ₜ[ℂ] ⟨e.symm f, hsub.symm ▸ hu⟩, rfl⟩
    exact hspan _ hw
  -- Now prove exactness for all `w ∈ filtN (p + 1) N` with `ceDiff (p + 1) w = 0` by induction on `N`!
  have hind : ∀ N : ℕ, ∀ w : ExtPow L (p + 1) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L,
      w ∈ filtN (p + 1) N → ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 1) w = 0 →
      w ∈ LinearMap.range dNext := by
    intro N
    induction N with
    | zero =>
      intro w hw _
      have h0 : filtN (p + 1) 0 = ⊥ := dif_neg (Nat.not_succ_le_zero p)
      rw [h0, Submodule.mem_bot] at hw
      rw [hw]; exact Submodule.zero_mem _
    | succ N ih =>
      intro w hw hdw
      by_cases hpN : p + 1 ≤ N + 1
      · -- Set `c := ((N + 1 : ℕ) : ℂ)⁻¹ • hK (p + 1) w`. Then `w - dNext c ∈ filtN (p + 1) N`!
        let c := ((N + 1 : ℕ) : ℂ)⁻¹ • hK (p + 1) w
        have hdiff_filt : w - dNext c ∈ filtN (p + 1) N := by
          -- First compute `(id ⊗ e) (ceChainIncl (p + 1) (dNext (hK (p + 1) w) - (N + 1) • w))`
          have hdw_total :
              dP ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1) w)) = 0 := by
            simp only [dP, LinearMap.comp_apply]
            rw [he_inv, ← ceChainIncl_ceDiff, hdw, map_zero, map_zero]
          have hdhk :
              (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1) (dNext (hK (p + 1) w))) =
              dP (hK_total ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1) w))) := by
            change (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1) (ceDiff L _ (p + 2) (hK (p + 1) w))) = _
            rw [ceChainIncl_ceDiff, ← hK_incl]
            simp only [dP, LinearMap.comp_apply]
            rw [he_inv]
          -- Show `dP (hK_total z_e) + hK_total (dP z_e) - (N + 1) • z_e` lands in `filtN (p + 1) N`!
          have hN_ne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
          have hw_decomp : w - dNext c =
              (-((N + 1 : ℕ) : ℂ)⁻¹) • (dNext (hK (p + 1) w) - ((N + 1 : ℕ) : ℂ) • w) := by
            simp only [c, map_smul, neg_smul, smul_sub, smul_smul, neg_mul,
              inv_mul_cancel₀ hN_ne, one_smul]
            abel
          rw [hw_decomp]
          refine Submodule.smul_mem _ _ ?_
          -- Now prove `dNext (hK (p + 1) w) - (N + 1) • w ∈ filtN (p + 1) N`!
          simp only [filtN, hpN, ↓reduceDIte] at hw
          rcases hw with ⟨t, rfl⟩
          have hcore : ∀ (t' : ExtPow L (p + 1) ⊗[ℂ] ueaFilt L (N + 1 - (p + 1))),
              let w' := LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t'
              let z_e := (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap) (ceChainIncl L _ (p + 1) w')
              (p + 1 = N + 1 → dP (hK_total z_e) + hK_total (dP z_e) - ((N + 1 : ℕ) : ℂ) • z_e = 0) ∧
              (∀ q, N = p + 1 + q →
                dP (hK_total z_e) + hK_total (dP z_e) - ((N + 1 : ℕ) : ℂ) • z_e ∈ polyFiltTen (p + 1) q) := by
            intro t'
            induction t' using TensorProduct.induction_on with
            | zero =>
              refine ⟨fun _ => by simp, fun q _ => by simp⟩
            | add a₁ a₂ h₁ h₂ =>
              refine ⟨fun heq => by
                simp only [map_add, smul_add]
                have := congrArg₂ (· + ·) (h₁.1 heq) (h₂.1 heq)
                rw [add_zero] at this
                rw [← this]; abel,
               fun q hq => by
                simp only [map_add, smul_add]
                have := Submodule.add_mem _ (h₁.2 q hq) (h₂.2 q hq)
                convert this using 1; abel⟩
            | tmul ω u =>
              have hω : ω.val.1 ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (p + 1))) := by
                rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.val.2
              have hf : e u.1 ∈ polyFilt (N + 1 - (p + 1)) := pbwEval_mem_polyFilt b u.2
              have hspan_all : ∀ (a : ExteriorAlgebra ℂ L),
                  a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (p + 1))) →
                  ∀ (g : MvPolynomial ι ℂ), g ∈ polyFilt (N + 1 - (p + 1)) →
                  (p + 1 = N + 1 → dP (hK_total (a ⊗ₜ[ℂ] g)) + hK_total (dP (a ⊗ₜ[ℂ] g)) -
                    ((N + 1 : ℕ) : ℂ) • (a ⊗ₜ[ℂ] g) = 0) ∧
                  (∀ q, N = p + 1 + q → dP (hK_total (a ⊗ₜ[ℂ] g)) + hK_total (dP (a ⊗ₜ[ℂ] g)) -
                    ((N + 1 : ℕ) : ℂ) • (a ⊗ₜ[ℂ] g) ∈ polyFiltTen (p + 1) q) := by
                intro a ha
                induction ha using Submodule.span_induction with
                | zero => intro g _; exact ⟨fun _ => by simp, fun _ _ => by simp⟩
                | add a₁ a₂ _ _ h₁ h₂ =>
                  intro g hg
                  refine ⟨fun heq => by
                    simp only [TensorProduct.add_tmul, map_add, smul_add]
                    have := congrArg₂ (· + ·) ((h₁ g hg).1 heq) ((h₂ g hg).1 heq)
                    rw [add_zero] at this; rw [← this]; abel,
                   fun q hq => by
                    simp only [TensorProduct.add_tmul, map_add, smul_add]
                    have := Submodule.add_mem _ ((h₁ g hg).2 q hq) ((h₂ g hg).2 q hq)
                    convert this using 1; abel⟩
                | smul r a₁ _ h₁ =>
                  intro g hg
                  refine ⟨fun heq => by
                    simp only [← TensorProduct.smul_tmul', map_smul, smul_comm ((N + 1 : ℕ) : ℂ) r,
                      ← smul_add, ← smul_sub, (h₁ g hg).1 heq, smul_zero],
                   fun q hq => by
                    simp only [← TensorProduct.smul_tmul', map_smul, smul_comm ((N + 1 : ℕ) : ℂ) r,
                      ← smul_add, ← smul_sub]
                    exact Submodule.smul_mem _ r ((h₁ g hg).2 q hq)⟩
                | mem a₁ ha₁ =>
                  rcases ha₁ with ⟨v, rfl⟩
                  intro g hg
                  refine polyFilt_induction
                    (fun g => (p + 1 = N + 1 → dP (hK_total (ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] g)) +
                        hK_total (dP (ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] g)) -
                        ((N + 1 : ℕ) : ℂ) • (ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] g) = 0) ∧
                      (∀ q, N = p + 1 + q → dP (hK_total (ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] g)) +
                        hK_total (dP (ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] g)) -
                        ((N + 1 : ℕ) : ℂ) • (ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] g) ∈ polyFiltTen (p + 1) q))
                    ⟨fun _ => by simp, fun _ _ => by simp⟩
                    (fun g₁ g₂ h₁ h₂ => ⟨fun heq => by
                      simp only [TensorProduct.tmul_add, map_add, smul_add]
                      have := congrArg₂ (· + ·) (h₁.1 heq) (h₂.1 heq)
                      rw [add_zero] at this; rw [← this]; abel,
                     fun q hq => by
                      simp only [TensorProduct.tmul_add, map_add, smul_add]
                      have := Submodule.add_mem _ (h₁.2 q hq) (h₂.2 q hq)
                      convert this using 1; abel⟩)
                    (fun r g₁ h₁ => ⟨fun heq => by
                      simp only [TensorProduct.tmul_smul, map_smul, smul_comm ((N + 1 : ℕ) : ℂ) r,
                        ← smul_add, ← smul_sub, h₁.1 heq, smul_zero],
                     fun q hq => by
                      simp only [TensorProduct.tmul_smul, map_smul, smul_comm ((N + 1 : ℕ) : ℂ) r,
                        ← smul_add, ← smul_sub]
                      exact Submodule.smul_mem _ r (h₁.2 q hq)⟩)
                    (fun s hs => by
                      have hk := hkoszul (p + 1) v s
                      constructor
                      · intro heq
                        have hs0 : mdeg s = 0 := by omega
                        have hEqN : p + 1 + mdeg s = N + 1 := by omega
                        rw [← hEqN]; exact hk.1 hs0
                      · intro q hq
                        by_cases htop : mdeg s = q + 1
                        · have hEqN : p + 1 + mdeg s = N + 1 := by omega
                          rw [← hEqN]; exact hk.2 q htop
                        · have hle_q : mdeg s ≤ q := by omega
                          have hω_m : ExteriorAlgebra.ιMulti ℂ (p + 1) v ∈ ⋀[ℂ]^(p + 1) L :=
                            ExteriorAlgebra.ιMulti_range ℂ (p + 1) ⟨_, rfl⟩
                          have hm_mem : ExteriorAlgebra.ιMulti ℂ (p + 1) v ⊗ₜ[ℂ] monomial s 1 ∈
                              polyFiltTen (p + 1) q :=
                            hmem_polyFiltTen hω_m (monomial_mem_polyFilt hle_q)
                          refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.smul_mem _ _ hm_mem)
                          · by_cases hs0 : mdeg s = 0
                            · rw [hhK_zero (hmem_polyFiltTen hω_m (monomial_mem_polyFilt (le_of_eq hs0))),
                                map_zero]
                              exact Submodule.zero_mem _
                            · obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hs0
                              exact hpolyFiltTen_mono (by omega)
                                (hdP_filt (p + 1) q' (hhK_filt (hmem_polyFiltTen hω_m (monomial_mem_polyFilt (le_of_eq hq')))))
                          · exact hhK_filt (hdP_filt p q hm_mem)) hg
              exact hspan_all ω.val.1 hω (e u.1) hf
          have hcore_t := hcore t
          have hsum_eq :
              (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1)
                  (dNext (hK (p + 1) (LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t)) -
                    ((N + 1 : ℕ) : ℂ) •
                      LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t)) =
              dP (hK_total ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1)
                  (LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t)))) +
              hK_total (dP ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                (ceChainIncl L _ (p + 1)
                  (LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t)))) -
              ((N + 1 : ℕ) : ℂ) •
                ((LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap)
                  (ceChainIncl L _ (p + 1)
                    (LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t))) := by
            rw [map_sub, map_sub, map_smul, map_smul, hdhk, hdw_total, map_zero, add_zero]
          by_cases hEq : p + 1 = N + 1
          · have h0 := hcore_t.1 hEq
            rw [← hsum_eq] at h0
            have hinj_e : Function.Injective (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.toLinearMap) := by
              intro a₁ a₂ ha
              have := congrArg (LinearMap.lTensor (ExteriorAlgebra ℂ L) e.symm.toLinearMap) ha
              rwa [he_inv, he_inv] at this
            have h0' : dNext (hK (p + 1) (LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t)) -
                ((N + 1 : ℕ) : ℂ) •
                  LinearMap.lTensor (ExtPow L (p + 1)) (ueaFilt L (N + 1 - (p + 1))).subtype t = 0 :=
              ceChainIncl_injective (p + 1) (hinj_e (by rw [map_zero, map_zero]; exact h0))
            rw [h0']; exact Submodule.zero_mem _
          · have hq_ex : N = p + 1 + (N - (p + 1)) := by omega
            have hmem := hcore_t.2 (N - (p + 1)) hq_ex
            rw [← hsum_eq] at hmem
            have hb := hbridge (p + 1) (N - (p + 1)) _ hmem
            rwa [← hq_ex] at hb
        have hdiff_cyc : ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 1) (w - dNext c) = 0 := by
          rw [map_sub, hdw, ceDiff_comp_self, sub_zero]
        obtain ⟨u, hu⟩ := ih _ hdiff_filt hdiff_cyc
        refine ⟨u + c, ?_⟩
        rw [map_add, hu, sub_add_cancel]
      · simp only [filtN, hpN, ↓reduceDIte, Submodule.mem_bot] at hw
        rw [hw]; exact Submodule.zero_mem _
  obtain ⟨N, hN⟩ := hmem_filt (p + 1) z
  exact hind N z hN hz

private lemma ceDiff_uea_exact (L : Type*) [LieRing L] [LieAlgebra ℂ L] (p : ℕ)
    (z : ExtPow L (p + 1) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (hz : ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 1) z = 0) :
    z ∈ LinearMap.range (ceDiff L (UniversalEnvelopingAlgebra ℂ L) (p + 2)) := by
  classical
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ L) := linearOrderOfSTO WellOrderingRel
  exact ceDiff_uea_exact_of_basis (Module.Basis.ofVectorSpace ℂ L) p z hz

end Section2

/-! ### Section 3: Part 1 — Free Lie Algebra Homology Reduction (Homological Dimension 1) -/

section Section3

/-- Canonical `ℂ`-linear equivalence `ExtPow M 0 ≃ₗ[ℂ] ℂ`. -/
private noncomputable def ext0Equiv (M : Type*) [AddCommGroup M] [Module ℂ M] :
    ExtPow M 0 ≃ₗ[ℂ] ℂ :=
  let toC : ExteriorAlgebra ℂ M →ₗ[ℂ] ℂ :=
    (ExteriorAlgebra.lift ℂ ⟨(0 : M →ₗ[ℂ] ℂ), fun _ => by simp⟩).toLinearMap
  { toFun := fun ω => toC ω.val.1
    map_add' := fun a b => map_add toC a.val.1 b.val.1
    map_smul' := fun c a => map_smul toC c a.val.1
    invFun := fun r => r • ExtPow.mk ⟨1, by
      rw [← ExteriorAlgebra.ιMulti_zero_apply (R := ℂ) (M := M) Fin.elim0]
      exact ExteriorAlgebra.ιMulti_range ℂ 0 ⟨_, rfl⟩⟩
    left_inv := fun ω => by
      apply (ExtPow.linearEquiv M 0).injective
      apply Subtype.ext
      have hω : ω.val.1 ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := M) 0)) := by
        rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.val.2
      have hspan : ∀ a : ExteriorAlgebra ℂ M,
          a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := M) 0)) →
          (toC a) • (1 : ExteriorAlgebra ℂ M) = a := by
        intro a ha
        induction ha using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => rw [map_add, add_smul, hu, hv]
        | smul c u _ hu => rw [map_smul, smul_eq_mul, mul_smul, hu]
        | mem u hu =>
          rcases hu with ⟨v, rfl⟩
          rw [ExteriorAlgebra.ιMulti_zero_apply]
          change (ExteriorAlgebra.lift ℂ ⟨(0 : M →ₗ[ℂ] ℂ), _⟩ 1) • (1 : ExteriorAlgebra ℂ M) = 1
          rw [map_one, one_smul]
      exact hspan ω.val.1 hω
    right_inv := fun r => by
      change ExteriorAlgebra.lift ℂ ⟨(0 : M →ₗ[ℂ] ℂ), _⟩ (r • (1 : ExteriorAlgebra ℂ M)) = r
      rw [map_smul, map_one, smul_eq_mul, mul_one] }

private lemma ext0Equiv_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    (h1 : (1 : ExteriorAlgebra ℂ M) ∈ ⋀[ℂ]^0 M) :
    ext0Equiv M (ExtPow.mk ⟨1, h1⟩) = 1 := by
  change ExteriorAlgebra.lift ℂ ⟨(0 : M →ₗ[ℂ] ℂ), _⟩ 1 = 1
  exact map_one _

private lemma ext0Equiv_symm_apply {M : Type*} [AddCommGroup M] [Module ℂ M] (r : ℂ) :
    ((ext0Equiv M).symm r).val.1 = r • (1 : ExteriorAlgebra ℂ M) := rfl

/-- Canonical `ℂ`-linear equivalence `ExtPow M 1 ≃ₗ[ℂ] M` via `TrivSqZeroExt ℂ M`. -/
private noncomputable def ext1Equiv (M : Type*) [AddCommGroup M] [Module ℂ M] :
    ExtPow M 1 ≃ₗ[ℂ] M :=
  letI : Module ℂᵐᵒᵖ M :=
    { smul := fun r m => MulOpposite.unop r • m
      one_smul := fun m => one_smul ℂ m
      mul_smul := fun r s m => by
        show MulOpposite.unop (r * s) • m = MulOpposite.unop r • MulOpposite.unop s • m
        rw [MulOpposite.unop_mul, mul_comm, mul_smul]
      smul_zero := fun r => smul_zero (MulOpposite.unop r)
      smul_add := fun r x y => smul_add (MulOpposite.unop r) x y
      add_smul := fun r s x => add_smul (MulOpposite.unop r) (MulOpposite.unop s) x
      zero_smul := fun x => zero_smul ℂ x }
  letI : IsCentralScalar ℂ M := ⟨fun _ _ => rfl⟩
  let toM : ExteriorAlgebra ℂ M →ₗ[ℂ] M :=
    (TrivSqZeroExt.sndHom ℂ M).comp
      (ExteriorAlgebra.lift ℂ
        ⟨TrivSqZeroExt.inrHom ℂ M, fun m => by
          simp [TrivSqZeroExt.inr_mul_inr]⟩).toLinearMap
  { toFun := fun ω => toM ω.val.1
    map_add' := fun a b => map_add toM a.val.1 b.val.1
    map_smul' := fun c a => map_smul toM c a.val.1
    invFun := fun m => ExtPow.mk ⟨ExteriorAlgebra.ι ℂ m, by
      rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _⟩
    left_inv := fun ω => by
      apply (ExtPow.linearEquiv M 1).injective
      apply Subtype.ext
      have hω : ω.val.1 ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := M) 1)) := by
        rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.val.2
      have hspan : ∀ a : ExteriorAlgebra ℂ M,
          a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := M) 1)) →
          ExteriorAlgebra.ι ℂ (toM a) = a := by
        intro a ha
        induction ha using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
        | smul c u _ hu => rw [map_smul, map_smul, hu]
        | mem u hu =>
          rcases hu with ⟨v, rfl⟩
          rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
          change ExteriorAlgebra.ι ℂ (TrivSqZeroExt.snd (ExteriorAlgebra.lift ℂ _ (ExteriorAlgebra.ι ℂ (v 0)))) = _
          rw [ExteriorAlgebra.lift_ι_apply]
          simp
      exact hspan ω.val.1 hω
    right_inv := fun m => by
      change TrivSqZeroExt.snd (ExteriorAlgebra.lift ℂ _ (ExteriorAlgebra.ι ℂ m)) = m
      rw [ExteriorAlgebra.lift_ι_apply]
      simp }

private lemma ext1Equiv_symm_val {M : Type*} [AddCommGroup M] [Module ℂ M] (m : M) :
    ((ext1Equiv M).symm m).val.1 = ExteriorAlgebra.ι ℂ m := rfl

private lemma ext1Equiv_mk_ι {M : Type*} [AddCommGroup M] [Module ℂ M] (m : M)
    (hm : ExteriorAlgebra.ι ℂ m ∈ ⋀[ℂ]^1 M) :
    ext1Equiv M (ExtPow.mk ⟨ExteriorAlgebra.ι ℂ m, hm⟩) = m := by
  have heq : ExtPow.mk ⟨ExteriorAlgebra.ι ℂ m, hm⟩ = (ext1Equiv M).symm m := rfl
  rw [heq, LinearEquiv.apply_symm_apply]

/-- For a finite type `X` and `ℂ`-module `N`, canonical equiv `((X → ℂ) ⊗[ℂ] N) ≃ₗ[ℂ] (X → N)`. -/
private noncomputable def piTensorEquiv (X N : Type*) [Fintype X] [AddCommGroup N] [Module ℂ N] :
    ((X → ℂ) ⊗[ℂ] N) ≃ₗ[ℂ] (X → N) := by
  classical
  let toF : ((X → ℂ) ⊗[ℂ] N) →ₗ[ℂ] (X → N) :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun n x => c x • n
            map_add' := fun a b => by ext x; simp [smul_add]
            map_smul' := fun r a => by ext x; change c x • (r • a) = r • (c x • a); rw [smul_comm] }
        map_add' := fun c₁ c₂ => by ext n x; simp [add_smul]
        map_smul' := fun r c => by ext n x; simp [mul_smul] }
  let fromF : (X → N) →ₗ[ℂ] ((X → ℂ) ⊗[ℂ] N) :=
    { toFun := fun f => ∑ x : X, (Pi.single x (1 : ℂ)) ⊗ₜ[ℂ] f x
      map_add' := fun f g => by
        simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply] }
  exact {
    toFun := toF
    map_add' := map_add toF
    map_smul' := map_smul toF
    invFun := fromF
    left_inv := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | tmul c n =>
        change ∑ x : X, (Pi.single x (1 : ℂ)) ⊗ₜ[ℂ] (c x • n) = c ⊗ₜ[ℂ] n
        have hc : c = ∑ x : X, c x • Pi.single x (1 : ℂ) := by
          ext y; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hc]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    right_inv := fun f => by
      ext y
      change (toF (∑ x : X, (Pi.single x (1 : ℂ)) ⊗ₜ[ℂ] f x)) y = f y
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single y]
      · simp [toF]
      · intro x _ hxy; simp [toF, Pi.single_eq_of_ne (Ne.symm hxy)]
      · intro hy; exact absurd (Finset.mem_univ y) hy }

private lemma piTensorEquiv_tmul {X N : Type*} [Fintype X] [AddCommGroup N] [Module ℂ N]
    (c : X → ℂ) (n : N) (x : X) :
    piTensorEquiv X N (c ⊗ₜ[ℂ] n) x = c x • n := rfl

private lemma piTensorEquiv_symm_apply {X N : Type*} [Fintype X] [AddCommGroup N] [Module ℂ N]
    [DecidableEq X] (f : X → N) :
    (piTensorEquiv X N).symm f = ∑ x : X, (Pi.single x (1 : ℂ)) ⊗ₜ[ℂ] f x := by
  apply (piTensorEquiv X N).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp [piTensorEquiv_tmul]
  · intro x _ hxy; simp [piTensorEquiv_tmul, Pi.single_eq_of_ne (Ne.symm hxy)]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Algebra representation `U(L) →ₐ[ℂ] Module.End ℂ M` of any `LieModule ℂ L M`. -/
private noncomputable def ueaActM (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ M :=
  letI : LieRing (Module.End ℂ M) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ M) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { (LieModule.toEnd ℂ L M).toLinearMap with
      map_lie' := fun {x y} => by
        apply LinearMap.ext; intro m
        change ⁅⁅x, y⁆, m⁆ = ⁅x, ⁅y, m⁆⁆ - ⁅y, ⁅x, m⁆⁆
        rw [leibniz_lie]; abel }

private lemma ueaActM_ι {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (x : L) (m : M) :
    ueaActM L M (UniversalEnvelopingAlgebra.ι ℂ x) m = ⁅x, m⁆ := by
  have h : ueaActM L M (UniversalEnvelopingAlgebra.ι ℂ x) = LieModule.toEnd ℂ L M x := by
    let : LieRing (Module.End ℂ M) := LieRing.ofAssociativeRing
    let : LieAlgebra ℂ (Module.End ℂ M) := LieAlgebra.ofAssociativeAlgebra
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x
  rw [h]; rfl

private lemma ueaActM_self {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (u v : UniversalEnvelopingAlgebra ℂ L) :
    ueaActM L (UniversalEnvelopingAlgebra ℂ L) u v = u * v := by
  have h : ueaActM L (UniversalEnvelopingAlgebra ℂ L) =
      Algebra.lmul ℂ (UniversalEnvelopingAlgebra ℂ L) := by
    let : LieRing (Module.End ℂ (UniversalEnvelopingAlgebra ℂ L)) := LieRing.ofAssociativeRing
    let : LieAlgebra ℂ (Module.End ℂ (UniversalEnvelopingAlgebra ℂ L)) :=
      LieAlgebra.ofAssociativeAlgebra
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext; intro x
    apply LinearMap.ext; intro w
    exact ueaActM_ι x w
  rw [h]; rfl

/-- Evaluation map `u ↦ ueaActM L M u m` for fixed `m : M`. -/
private noncomputable def evalUea (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (m : M) :
    UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] M where
  toFun u := ueaActM L M u m
  map_add' u v := by simp
  map_smul' c u := by simp

/-- Specialization of a generator map `φ : A →ₗ[ℂ] B ⊗[ℂ] U(L)` to any `LieModule ℂ L M`:
`(A ⊗[ℂ] M) →ₗ[ℂ] (B ⊗[ℂ] M)`, sending `a ⊗ m ↦ (id_B ⊗ evalUea L M m) (φ a)`. -/
private noncomputable def specializeM {L A B : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (φ : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :
    (A ⊗[ℂ] M) →ₗ[ℂ] (B ⊗[ℂ] M) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun m => LinearMap.lTensor B (evalUea L M m) (φ a)
          map_add' := fun m₁ m₂ => by
            induction φ a using TensorProduct.induction_on with
            | zero => simp
            | tmul b u => simp [evalUea, TensorProduct.tmul_add]
            | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]; abel
          map_smul' := fun c m => by
            induction φ a using TensorProduct.induction_on with
            | zero => simp
            | tmul b u => simp [evalUea, TensorProduct.tmul_smul]
            | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add] }
      map_add' := fun a₁ a₂ => by apply LinearMap.ext; intro m; simp [map_add]
      map_smul' := fun c a => by apply LinearMap.ext; intro m; simp [map_smul] }

private lemma specializeM_tmul {L A B M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (φ : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) (a : A) (m : M) :
    specializeM M φ (a ⊗ₜ[ℂ] m) = LinearMap.lTensor B (evalUea L M m) (φ a) := rfl

private noncomputable def idGen (L A : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] : A →ₗ[ℂ] A ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L where
  toFun a := a ⊗ₜ[ℂ] 1
  map_add' a b := TensorProduct.add_tmul a b 1
  map_smul' c a := (TensorProduct.smul_tmul' c a 1).symm

private noncomputable def compU {L A B C : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (ψ : B →ₗ[ℂ] C ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (φ : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :
    A →ₗ[ℂ] C ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  (specializeM (UniversalEnvelopingAlgebra ℂ L) ψ).comp φ

private lemma specializeM_idGen {L A M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    specializeM M (idGen L A) = LinearMap.id := by
  apply TensorProduct.ext'; intro a m
  simp [specializeM_tmul, idGen, evalUea]

private lemma specializeM_zero {L A B M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    specializeM M (0 : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) = 0 := by
  apply TensorProduct.ext'; intro a m
  simp [specializeM_tmul]

private lemma specializeM_add {L A B M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (φ₁ φ₂ : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :
    specializeM M (φ₁ + φ₂) = specializeM M φ₁ + specializeM M φ₂ := by
  apply TensorProduct.ext'; intro a m
  simp [specializeM_tmul, map_add]

private lemma specializeM_sub {L A B M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (φ₁ φ₂ : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :
    specializeM M (φ₁ - φ₂) = specializeM M φ₁ - specializeM M φ₂ := by
  apply TensorProduct.ext'; intro a m
  simp [specializeM_tmul, map_sub]

private lemma specializeM_comp {L A B C M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (ψ : B →ₗ[ℂ] C ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (φ : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :
    specializeM M (compU ψ φ) = (specializeM M ψ).comp (specializeM M φ) := by
  apply TensorProduct.ext'; intro a m
  simp only [specializeM_tmul, compU, LinearMap.comp_apply]
  induction φ a using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul b u =>
    simp only [specializeM_tmul, LinearMap.lTensor_tmul, evalUea, LinearMap.coe_mk, AddHom.coe_mk]
    induction ψ b using TensorProduct.induction_on with
    | zero => simp
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c v =>
      simp only [LinearMap.lTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        ueaActM_self, map_mul, Module.End.mul_apply]

/-- Generator of the Chevalley-Eilenberg differential `ceDiff L _ (n + 1)` with exact codomain `ExtPow L n ⊗ U(L)`. -/
private noncomputable def ceDiffGen (L : Type*) [LieRing L] [LieAlgebra ℂ L] (n : ℕ) :
    ExtPow L (n + 1) →ₗ[ℂ] ExtPow L n ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  (ceDiff L (UniversalEnvelopingAlgebra ℂ L) (n + 1)).comp (idGen L (ExtPow L (n + 1)))

private lemma specializeM_ceDiffGen {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (n : ℕ) :
    specializeM M (ceDiffGen L n) =
      (ceDiff L M (n + 1) : (ExtPow L (n + 1) ⊗[ℂ] M) →ₗ[ℂ] (ExtPow L n ⊗[ℂ] M)) := by
  have htot : ∀ (ω : ExteriorAlgebra ℂ L) (m : M),
      LinearMap.lTensor (ExteriorAlgebra ℂ L) (evalUea L M m)
        (ceDiffTotal L (UniversalEnvelopingAlgebra ℂ L) (ω ⊗ₜ[ℂ] 1)) =
      ceDiffTotal L M (ω ⊗ₜ[ℂ] m) := by
    intro ω m
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp [ceDiffTotal_algebraMap_tmul]
    | add a b ha hb =>
      simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | ι_mul a x ha =>
      change LinearMap.lTensor (ExteriorAlgebra ℂ L) (evalUea L M m)
          (ceDiffTotal L (UniversalEnvelopingAlgebra ℂ L) ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] 1)) =
        ceDiffTotal L M ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] m)
      rw [ceDiffTotal_ι_mul_tmul, ceDiffTotal_ι_mul_tmul, map_add, map_sub]
      have hcomm : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L,
          LinearMap.lTensor (ExteriorAlgebra ℂ L) (evalUea L M m)
            (LinearMap.rTensor _ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) =
          LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
            (LinearMap.lTensor (ExteriorAlgebra ℂ L) (evalUea L M m) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul η u => simp
        | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hcomm, ha]
      simp only [LinearMap.lTensor_tmul, evalUea, LinearMap.coe_mk, AddHom.coe_mk, map_one,
        Module.End.one_apply]
      have hbr : ueaActM L M ⁅x, (1 : UniversalEnvelopingAlgebra ℂ L)⁆ m = ⁅x, m⁆ := by
        change ueaActM L M (UniversalEnvelopingAlgebra.ι ℂ x * 1) m = ⁅x, m⁆
        rw [mul_one, ueaActM_ι]
      rw [hbr]
  apply TensorProduct.ext'; intro ω m
  simp only [specializeM_tmul, ceDiffGen, idGen, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ceDiff]
  have hcomm_proj : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L,
      LinearMap.lTensor (ExtPow L n) (evalUea L M m)
        (LinearMap.rTensor _ (extProj L n) t) =
      LinearMap.rTensor M (extProj L n)
        (LinearMap.lTensor (ExteriorAlgebra ℂ L) (evalUea L M m) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul η u => simp
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hcomm_proj, ceChainIncl, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, htot]
  rfl

/-- Linear map out of `MonoidAlgebra ℂ G` specified on basis elements `MonoidAlgebra.single g 1`. -/
private noncomputable def monoidAlgLinear {G N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : G → N) : MonoidAlgebra ℂ G →ₗ[ℂ] N :=
  (Finsupp.linearCombination ℂ f).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private lemma compU_assoc {L A B C D : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (h : C →ₗ[ℂ] D ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (g : B →ₗ[ℂ] C ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (f : A →ₗ[ℂ] B ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :
    compU h (compU g f) = compU (compU h g) f := by
  apply LinearMap.ext; intro a
  change specializeM (UniversalEnvelopingAlgebra ℂ L) h
      (specializeM (UniversalEnvelopingAlgebra ℂ L) g (f a)) =
    specializeM (UniversalEnvelopingAlgebra ℂ L) (compU h g) (f a)
  rw [specializeM_comp]; rfl

private lemma monoidAlgLinear_single {G N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : G → N) (g : G) (c : ℂ) :
    monoidAlgLinear f (MonoidAlgebra.single g c) = c • f g := by
  change Finsupp.linearCombination ℂ f (Finsupp.single g c) = c • f g
  exact Finsupp.linearCombination_single ℂ c g

private lemma monoidAlgLinear_ext {G N : Type*} [AddCommGroup N] [Module ℂ N]
    {φ₁ φ₂ : MonoidAlgebra ℂ G →ₗ[ℂ] N}
    (h : ∀ g : G, φ₁ (MonoidAlgebra.single g 1) = φ₂ (MonoidAlgebra.single g 1)) : φ₁ = φ₂ := by
  have heq : φ₁.comp (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap =
      φ₂.comp (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    exact h g
  apply LinearMap.ext; intro a
  have := LinearMap.congr_fun heq (MonoidAlgebra.coeffLinearEquiv ℂ a)
  simpa using this

/-- The free-Lie resolution splitting on `U(FreeLieAlgebra ℂ X) ≃ₐ FreeAlgebra ℂ X ≃ₐ ℂ[FreeMonoid X]`:
for every `u ∈ U`, `u = algebraMap (eps u) + ∑ x, ι (of x) * uTail u x`, and
`uTail (∑ x, ι (of x) * f x) = f`. -/
private noncomputable def freeLieUEAEquiv (X : Type*) :
    UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X) ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid X) :=
  (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℂ X).trans
    FreeAlgebra.equivMonoidAlgebraFreeMonoid

private lemma freeLieUEAEquiv_ι_of (X : Type*) (x : X) :
    freeLieUEAEquiv X (UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x)) =
      MonoidAlgebra.single (FreeMonoid.of x) 1 := by
  let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
  simp only [freeLieUEAEquiv, AlgEquiv.trans_apply,
    FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra_apply]
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (UniversalEnvelopingAlgebra.lift ℂ (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ))
      (UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x))) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, FreeLieAlgebra.lift_of_apply]
  change FreeAlgebra.lift ℂ (fun y => MonoidAlgebra.of ℂ (FreeMonoid X) (FreeMonoid.of y))
    (FreeAlgebra.ι ℂ x) = _
  rw [FreeAlgebra.lift_ι_apply]
  rfl

private noncomputable def freeLieEps (X : Type*) :
    UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X) →ₐ[ℂ] ℂ :=
  (FreeAlgebra.lift ℂ (0 : X → ℂ)).comp
    (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℂ X).toAlgHom

private lemma freeLieEps_ι (X : Type*) (y : FreeLieAlgebra ℂ X) :
    freeLieEps X (UniversalEnvelopingAlgebra.ι ℂ y) = 0 := by
  let : LieRing ℂ := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  let : LieRing (UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)) :=
    LieAlgebra.ofAssociativeAlgebra
  let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
  let φ : FreeLieAlgebra ℂ X →ₗ⁅ℂ⁆ ℂ :=
    (freeLieEps X : UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X) →ₗ⁅ℂ⁆ ℂ).comp
      (UniversalEnvelopingAlgebra.ι ℂ)
  have hzero : φ = 0 := by
    apply FreeLieAlgebra.hom_ext; intro x
    change FreeAlgebra.lift ℂ (0 : X → ℂ)
      (UniversalEnvelopingAlgebra.lift ℂ (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ))
        (UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x))) = 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, FreeLieAlgebra.lift_of_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  exact LieHom.congr_fun hzero y

private noncomputable def monoidTail (X : Type*) :
    MonoidAlgebra ℂ (FreeMonoid X) →ₗ[ℂ] (X → MonoidAlgebra ℂ (FreeMonoid X)) := by
  classical
  exact monoidAlgLinear fun w =>
    match FreeMonoid.toList w with
    | [] => 0
    | x :: t => Pi.single x (MonoidAlgebra.single (FreeMonoid.ofList t) 1)

private noncomputable def freeLieTail (X : Type*) :
    UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X) →ₗ[ℂ]
      (X → UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)) where
  toFun u x := (freeLieUEAEquiv X).symm (monoidTail X (freeLieUEAEquiv X u) x)
  map_add' u v := by ext x; simp [map_add]
  map_smul' c u := by ext x; simp [map_smul]

private lemma freeLieTail_decomp (X : Type*) [Fintype X]
    (u : UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)) :
    u = algebraMap ℂ _ (freeLieEps X u) +
      ∑ x : X, UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x) * freeLieTail X u x := by
  classical
  apply (freeLieUEAEquiv X).injective
  rw [map_add, map_sum]
  set a := freeLieUEAEquiv X u
  have hu : u = (freeLieUEAEquiv X).symm a := ((freeLieUEAEquiv X).symm_apply_apply u).symm
  rw [hu]
  simp only [map_mul, freeLieUEAEquiv_ι_of]
  have heps : ∀ w : FreeMonoid X,
      freeLieEps X ((freeLieUEAEquiv X).symm (MonoidAlgebra.single w 1)) =
        if FreeMonoid.toList w = [] then 1 else 0 := by
    intro w
    have hl : ∀ l : List X,
        freeLieEps X ((freeLieUEAEquiv X).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) =
          if l = [] then 1 else 0 := by
      intro l
      induction l with
      | nil =>
        have h1 : MonoidAlgebra.single (FreeMonoid.ofList ([] : List X)) (1 : ℂ) = 1 := rfl
        rw [h1, map_one, map_one, if_pos rfl]
      | cons x t _ =>
        have hm : MonoidAlgebra.single (FreeMonoid.ofList (x :: t)) (1 : ℂ) =
            MonoidAlgebra.single (FreeMonoid.of x) 1 *
              MonoidAlgebra.single (FreeMonoid.ofList t) 1 := by
          rw [MonoidAlgebra.single_mul_single, mul_one]; rfl
        rw [hm, map_mul, map_mul]
        have hx0 : freeLieEps X ((freeLieUEAEquiv X).symm (MonoidAlgebra.single (FreeMonoid.of x) 1)) = 0 := by
          rw [← freeLieUEAEquiv_ι_of, AlgEquiv.symm_apply_apply]
          exact freeLieEps_ι X (FreeLieAlgebra.of ℂ x)
        rw [hx0, zero_mul, if_neg (List.cons_ne_nil x t)]
    simpa using hl (FreeMonoid.toList w)
  -- Check linear identity on basis elements `a = MonoidAlgebra.single w 1`!
  let lhs : MonoidAlgebra ℂ (FreeMonoid X) →ₗ[ℂ] MonoidAlgebra ℂ (FreeMonoid X) := LinearMap.id
  let rhs : MonoidAlgebra ℂ (FreeMonoid X) →ₗ[ℂ] MonoidAlgebra ℂ (FreeMonoid X) :=
    { toFun := fun b =>
        freeLieUEAEquiv X (algebraMap ℂ _ (freeLieEps X ((freeLieUEAEquiv X).symm b))) +
          ∑ x : X, MonoidAlgebra.single (FreeMonoid.of x) 1 *
            freeLieUEAEquiv X (freeLieTail X ((freeLieUEAEquiv X).symm b) x)
      map_add' := fun b₁ b₂ => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel
      map_smul' := fun c b => by
        simp only [map_smul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum, RingHom.id_apply,
          smul_add, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul] }
  suffices h : lhs = rhs from LinearMap.congr_fun h a
  apply monoidAlgLinear_ext
  intro w
  change MonoidAlgebra.single w 1 =
    freeLieUEAEquiv X (algebraMap ℂ _ (freeLieEps X ((freeLieUEAEquiv X).symm (MonoidAlgebra.single w 1)))) +
      ∑ x : X, MonoidAlgebra.single (FreeMonoid.of x) 1 *
        freeLieUEAEquiv X (freeLieTail X ((freeLieUEAEquiv X).symm (MonoidAlgebra.single w 1)) x)
  rw [heps w]
  have htail : ∀ x : X,
      freeLieUEAEquiv X (freeLieTail X ((freeLieUEAEquiv X).symm (MonoidAlgebra.single w 1)) x) =
        monoidTail X (MonoidAlgebra.single w 1) x := by
    intro x
    simp only [freeLieTail, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply]
  simp_rw [htail]
  have hmt : monoidTail X (MonoidAlgebra.single w 1) =
      match FreeMonoid.toList w with
      | [] => 0
      | y :: t => Pi.single y (MonoidAlgebra.single (FreeMonoid.ofList t) 1) := by
    change monoidAlgLinear _ (MonoidAlgebra.single w 1) = _
    rw [monoidAlgLinear_single, one_smul]
  rw [hmt]
  cases hl : FreeMonoid.toList w with
  | nil =>
    have hw1 : w = 1 := by
      have := congrArg FreeMonoid.ofList hl; simpa using this
    subst hw1
    simp [MonoidAlgebra.one_def, Algebra.algebraMap_eq_smul_one]
  | cons y t =>
    simp only [List.cons_ne_nil, ↓reduceIte, map_zero, zero_add]
    rw [Finset.sum_eq_single y]
    · simp only [Pi.single_eq_same, MonoidAlgebra.single_mul_single, mul_one]
      have hw : w = FreeMonoid.of y * FreeMonoid.ofList t := by
        have := congrArg FreeMonoid.ofList hl; simpa using this
      rw [hw]
    · intro x _ hxy; simp [Pi.single_eq_of_ne hxy]
    · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma freeLieTail_dQ1 (X : Type*) [Fintype X]
    (f : X → UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)) :
    freeLieTail X (∑ x : X, UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x) * f x) = f := by
  classical
  have hmul : ∀ (x y : X) (b : MonoidAlgebra ℂ (FreeMonoid X)),
      monoidTail X (MonoidAlgebra.single (FreeMonoid.of x) 1 * b) y =
        if y = x then b else 0 := by
    intro x y
    let lhs : MonoidAlgebra ℂ (FreeMonoid X) →ₗ[ℂ] MonoidAlgebra ℂ (FreeMonoid X) :=
      (LinearMap.proj y).comp
        ((monoidTail X).comp (LinearMap.mulLeft ℂ (MonoidAlgebra.single (FreeMonoid.of x) 1)))
    have hstep : ∀ w : FreeMonoid X,
        lhs (MonoidAlgebra.single w 1) =
          if y = x then MonoidAlgebra.single w 1 else 0 := by
      intro w
      dsimp only [lhs, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply]
      have hprod : MonoidAlgebra.single (FreeMonoid.of x) (1 : ℂ) * MonoidAlgebra.single w 1 =
          MonoidAlgebra.single (FreeMonoid.of x * w) 1 := by
        rw [MonoidAlgebra.single_mul_single, mul_one]
      rw [hprod]
      have hmt : monoidTail X (MonoidAlgebra.single (FreeMonoid.of x * w) 1) =
          Pi.single x (MonoidAlgebra.single w 1) := by
        unfold monoidTail
        rw [monoidAlgLinear_single, one_smul]
        have htl : FreeMonoid.toList (FreeMonoid.of x * w) = x :: FreeMonoid.toList w := rfl
        rw [htl]
        simp
      rw [hmt]
      split_ifs with hyx
      · subst hyx; simp
      · simp [Pi.single_eq_of_ne hyx]
    by_cases hyx : y = x
    · have heq : lhs = LinearMap.id := monoidAlgLinear_ext fun w => by simpa [hyx] using hstep w
      intro b; rw [if_pos hyx]; exact LinearMap.congr_fun heq b
    · have heq : lhs = 0 := monoidAlgLinear_ext fun w => by simpa [hyx] using hstep w
      intro b; rw [if_neg hyx]; exact LinearMap.congr_fun heq b
  ext y
  apply (freeLieUEAEquiv X).injective
  simp only [freeLieTail, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply, map_sum,
    map_mul, freeLieUEAEquiv_ι_of, Finset.sum_apply, hmul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Generator map `dQ1Gen : (X → ℂ) →ₗ[ℂ] ℂ ⊗[ℂ] U(L(V))`. -/
private noncomputable def freeLieDQ1Gen (X : Type*) [Fintype X] :
    (X → ℂ) →ₗ[ℂ] ℂ ⊗[ℂ] UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X) where
  toFun c := (1 : ℂ) ⊗ₜ[ℂ] ∑ x : X, c x • UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, TensorProduct.tmul_add]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      TensorProduct.tmul_smul, RingHom.id_apply]

private lemma specializeM_freeLieDQ1Gen {X : Type*} [Fintype X]
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M] (f : X → M) :
    TensorProduct.lid ℂ M (specializeM M (freeLieDQ1Gen X) ((piTensorEquiv X M).symm f)) =
      freeLieActionMap X M f := by
  classical
  rw [piTensorEquiv_symm_apply, map_sum, map_sum]
  change ∑ x : X, TensorProduct.lid ℂ M (specializeM M (freeLieDQ1Gen X) (Pi.single x (1 : ℂ) ⊗ₜ[ℂ] f x)) =
    ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [specializeM_tmul, freeLieDQ1Gen, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.lTensor_tmul, evalUea, TensorProduct.lid_tmul, one_smul]
  rw [Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same, one_smul]
    exact ueaActM_ι (FreeLieAlgebra.of ℂ x) (f x)
  · intro y _ hyx; simp [Pi.single_eq_of_ne hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Construction of the right-`U(L)`-linear chain homotopy equivalence between `C_•(L(V), U)` and
the 2-term resolution `0 → (X → U) → U → ℂ → 0`, packaged as generator maps so `specializeM M`
transfers it simultaneously to every `LieModule ℂ (FreeLieAlgebra ℂ X) M`! -/
private structure FreeLieResData (X : Type*) [Fintype X] where
  f0Gen : ℂ →ₗ[ℂ] ExtPow (FreeLieAlgebra ℂ X) 0 ⊗[ℂ] UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)
  g0Gen : ExtPow (FreeLieAlgebra ℂ X) 0 →ₗ[ℂ] ℂ ⊗[ℂ] UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)
  f1Gen : (X → ℂ) →ₗ[ℂ] ExtPow (FreeLieAlgebra ℂ X) 1 ⊗[ℂ] UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)
  g1Gen : ExtPow (FreeLieAlgebra ℂ X) 1 →ₗ[ℂ] (X → ℂ) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)
  sGen : (p : ℕ) → ExtPow (FreeLieAlgebra ℂ X) (p + 1) →ₗ[ℂ]
    ExtPow (FreeLieAlgebra ℂ X) (p + 2) ⊗[ℂ] UniversalEnvelopingAlgebra ℂ (FreeLieAlgebra ℂ X)
  hg0_apply : ∀ ω, g0Gen ω = ext0Equiv (FreeLieAlgebra ℂ X) ω ⊗ₜ[ℂ] 1
  hf1_apply : ∀ c, f1Gen c =
    (∑ x : X, c x • (ext1Equiv (FreeLieAlgebra ℂ X)).symm (FreeLieAlgebra.of ℂ x)) ⊗ₜ[ℂ] 1
  hg0_f0 : compU g0Gen f0Gen = idGen (FreeLieAlgebra ℂ X) ℂ
  hf0_g0 : compU f0Gen g0Gen = idGen (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) 0)
  hf_d1 : compU (ceDiffGen (FreeLieAlgebra ℂ X) 0) f1Gen = compU f0Gen (freeLieDQ1Gen X)
  hg_d1 : compU (freeLieDQ1Gen X) g1Gen = compU g0Gen (ceDiffGen (FreeLieAlgebra ℂ X) 0)
  hg1_f1 : compU g1Gen f1Gen = idGen (FreeLieAlgebra ℂ X) (X → ℂ)
  hg1_d2 : compU g1Gen (ceDiffGen (FreeLieAlgebra ℂ X) 1) = 0
  hs1 : compU (ceDiffGen (FreeLieAlgebra ℂ X) 1) (sGen 0) =
      idGen (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) 1) - compU f1Gen g1Gen
  hs_succ : ∀ p : ℕ,
      compU (ceDiffGen (FreeLieAlgebra ℂ X) (p + 2)) (sGen (p + 1)) +
        compU (sGen p) (ceDiffGen (FreeLieAlgebra ℂ X) (p + 1)) =
      idGen (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) (p + 2))

set_option maxHeartbeats 400000 in
private noncomputable def buildFreeLieResData (X : Type*) [Fintype X] : FreeLieResData X := by
  classical
  let L := FreeLieAlgebra ℂ X
  let U := UniversalEnvelopingAlgebra ℂ L
  letI : LieRing U := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ U := LieAlgebra.ofAssociativeAlgebra
  let f0Gen : ℂ →ₗ[ℂ] ExtPow L 0 ⊗[ℂ] U :=
    { toFun := fun r => (ext0Equiv L).symm r ⊗ₜ[ℂ] 1
      map_add' := fun a b => by rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun c a => by rw [map_smul, ← TensorProduct.smul_tmul']; rfl }
  let g0Gen : ExtPow L 0 →ₗ[ℂ] ℂ ⊗[ℂ] U :=
    { toFun := fun ω => ext0Equiv L ω ⊗ₜ[ℂ] 1
      map_add' := fun a b => by rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun c a => by rw [map_smul, ← TensorProduct.smul_tmul']; rfl }
  let f1Base : (X → ℂ) →ₗ[ℂ] ExtPow L 1 :=
    { toFun := fun c => ∑ x : X, c x • (ext1Equiv L).symm (FreeLieAlgebra.of ℂ x)
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  let f1Gen : (X → ℂ) →ₗ[ℂ] ExtPow L 1 ⊗[ℂ] U := (idGen L (ExtPow L 1)).comp f1Base
  let g1Gen : ExtPow L 1 →ₗ[ℂ] (X → ℂ) ⊗[ℂ] U :=
    (piTensorEquiv X U).symm.toLinearMap.comp <|
      (freeLieTail X).comp <|
        ((UniversalEnvelopingAlgebra.ι ℂ (L := L)).toLinearMap).comp (ext1Equiv L).toLinearMap
  have hg0_f0 : compU g0Gen f0Gen = idGen L ℂ := by
    apply LinearMap.ext; intro r
    simp [compU, f0Gen, g0Gen, specializeM_tmul, idGen, evalUea]
  have hf0_g0 : compU f0Gen g0Gen = idGen L (ExtPow L 0) := by
    apply LinearMap.ext; intro ω
    simp [compU, f0Gen, g0Gen, specializeM_tmul, idGen, evalUea]
  have hce1_apply : ∀ y : L,
      ceDiffGen L 0 ((ext1Equiv L).symm y) =
        (ext0Equiv L).symm 1 ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.ι ℂ y := by
    intro y
    change (LinearMap.rTensor U (extProj L 0))
      (ceDiffTotal L U (ExteriorAlgebra.ι ℂ y ⊗ₜ[ℂ] 1)) = _
    rw [ceDiffTotal_ι_tmul]
    simp only [LinearMap.rTensor_tmul]
    have hbr : ⁅y, (1 : U)⁆ = UniversalEnvelopingAlgebra.ι ℂ y := by
      change UniversalEnvelopingAlgebra.ι ℂ y * 1 = _; rw [mul_one]
    rw [hbr]
    congr 1
    have h1 : ((ext0Equiv L).symm 1).val.1 = 1 := by rw [ext0Equiv_symm_apply, one_smul]
    rw [← h1]
    exact extProj_comp_subtype 0 ((ext0Equiv L).symm 1)
  have hf_d1 : compU (ceDiffGen L 0) f1Gen = compU f0Gen (freeLieDQ1Gen X) := by
    apply LinearMap.ext; intro c
    change specializeM U (ceDiffGen L 0) (f1Base c ⊗ₜ[ℂ] 1) =
      specializeM U f0Gen ((1 : ℂ) ⊗ₜ[ℂ]
        ∑ x : X, c x • UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x))
    rw [specializeM_tmul, specializeM_tmul]
    have hL : LinearMap.lTensor (ExtPow L 0) (evalUea L U 1) (ceDiffGen L 0 (f1Base c)) =
        ceDiffGen L 0 (f1Base c) := by
      have hid : evalUea L U 1 = LinearMap.id := by
        apply LinearMap.ext; intro u
        exact (ueaActM_self (L := L) u 1).trans (mul_one u)
      rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
    rw [hL]
    have hR : LinearMap.lTensor (ExtPow L 0)
          (evalUea L U (∑ x : X, c x • UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x)))
          (f0Gen 1) =
        (ext0Equiv L).symm 1 ⊗ₜ[ℂ]
          (∑ x : X, c x • UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x)) := by
      change (ext0Equiv L).symm 1 ⊗ₜ[ℂ]
        (ueaActM L (UniversalEnvelopingAlgebra ℂ L) 1
          (∑ x : X, c x • UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x))) = _
      rw [ueaActM_self, one_mul]
    rw [hR]
    change ceDiffGen L 0 (∑ x : X, c x • (ext1Equiv L).symm (FreeLieAlgebra.of ℂ x)) = _
    rw [map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, hce1_apply, TensorProduct.tmul_smul]
  have hg_d1 : compU (freeLieDQ1Gen X) g1Gen = compU g0Gen (ceDiffGen L 0) := by
    apply LinearMap.ext; intro ω
    have hω : ω = (ext1Equiv L).symm (ext1Equiv L ω) := ((ext1Equiv L).symm_apply_apply ω).symm
    conv_lhs => rw [hω]
    conv_rhs => rw [hω]
    set y := ext1Equiv L ω
    simp only [compU, LinearMap.comp_apply, g1Gen, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, hce1_apply, LieHom.coe_toLinearMap]
    have hR : specializeM U g0Gen ((ext0Equiv L).symm 1 ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.ι ℂ y) =
        (1 : ℂ) ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.ι ℂ y := by
      simp [g0Gen, specializeM_tmul, evalUea]
    rw [hR]
    apply (TensorProduct.lid ℂ U).injective
    rw [specializeM_freeLieDQ1Gen U (freeLieTail X (UniversalEnvelopingAlgebra.ι ℂ y)),
      TensorProduct.lid_tmul, one_smul]
    have hdec := freeLieTail_decomp X (UniversalEnvelopingAlgebra.ι ℂ y)
    rw [freeLieEps_ι, map_zero, zero_add] at hdec
    exact hdec.symm
  have hg1_f1 : compU g1Gen f1Gen = idGen L (X → ℂ) := by
    apply LinearMap.ext; intro c
    apply (piTensorEquiv X U).injective
    change piTensorEquiv X U (specializeM U g1Gen (f1Base c ⊗ₜ[ℂ] 1)) =
      piTensorEquiv X U (c ⊗ₜ[ℂ] 1)
    rw [specializeM_tmul]
    have hid : evalUea L U 1 = LinearMap.id := by
      apply LinearMap.ext; intro u
      exact (ueaActM_self (L := L) u 1).trans (mul_one u)
    rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
    simp only [g1Gen, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LieHom.coe_toLinearMap]
    have hval : (UniversalEnvelopingAlgebra.ι ℂ (L := L)) (ext1Equiv L (f1Base c)) =
        ∑ x : X, UniversalEnvelopingAlgebra.ι ℂ (FreeLieAlgebra.of ℂ x) * (c x • (1 : U)) := by
      change (UniversalEnvelopingAlgebra.ι ℂ (L := L))
        (ext1Equiv L (∑ x : X, c x • (ext1Equiv L).symm (FreeLieAlgebra.of ℂ x))) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, mul_smul_comm, mul_one]
    rw [hval, freeLieTail_dQ1]
    ext y
    simp [piTensorEquiv_tmul]
  have hdQ1_inj : Function.Injective (specializeM U (freeLieDQ1Gen X)) := by
    intro a b hab
    apply (piTensorEquiv X U).injective
    have ha := specializeM_freeLieDQ1Gen U (piTensorEquiv X U a)
    have hb := specializeM_freeLieDQ1Gen U (piTensorEquiv X U b)
    rw [LinearEquiv.symm_apply_apply] at ha hb
    have hact : freeLieActionMap X U (piTensorEquiv X U a) =
        freeLieActionMap X U (piTensorEquiv X U b) := by
      rw [← ha, ← hb, hab]
    have hta := freeLieTail_dQ1 X (piTensorEquiv X U a)
    have htb := freeLieTail_dQ1 X (piTensorEquiv X U b)
    change freeLieTail X (freeLieActionMap X U (piTensorEquiv X U a)) = _ at hta
    change freeLieTail X (freeLieActionMap X U (piTensorEquiv X U b)) = _ at htb
    rw [← hta, hact, htb]
  have hg1_d2 : compU g1Gen (ceDiffGen L 1) = 0 := by
    apply LinearMap.ext; intro ω
    apply hdQ1_inj
    rw [LinearMap.zero_apply, map_zero]
    change compU (freeLieDQ1Gen X) (compU g1Gen (ceDiffGen L 1)) ω = 0
    rw [compU_assoc, hg_d1, ← compU_assoc]
    have h0 : compU (ceDiffGen L 0) (ceDiffGen L 1) = 0 := by
      apply LinearMap.ext; intro η
      change specializeM U (ceDiffGen L 0) (ceDiff L U 2 (η ⊗ₜ[ℂ] 1)) = 0
      rw [specializeM_ceDiffGen, ceDiff_comp_self]
    rw [h0]
    simp [compU]
  -- Build `sGen 0 : ExtPow L 1 →ₗ[ℂ] ExtPow L 2 ⊗ U`
  have hs0_exists : ∃ s0 : ExtPow L 1 →ₗ[ℂ] ExtPow L 2 ⊗[ℂ] U,
      compU (ceDiffGen L 1) s0 = idGen L (ExtPow L 1) - compU f1Gen g1Gen := by
    let b1 := Module.Basis.ofVectorSpace ℂ (ExtPow L 1)
    have hker : ∀ i, ceDiff L U 1 ((idGen L (ExtPow L 1) - compU f1Gen g1Gen) (b1 i)) = 0 := by
      intro i
      rw [← specializeM_ceDiffGen (M := U) 0]
      change compU (ceDiffGen L 0) (idGen L (ExtPow L 1) - compU f1Gen g1Gen) (b1 i) = 0
      have hsub : compU (ceDiffGen L 0) (idGen L (ExtPow L 1) - compU f1Gen g1Gen) = 0 := by
        apply LinearMap.ext; intro η
        simp only [compU, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
        have h1 : specializeM U (ceDiffGen L 0) (idGen L (ExtPow L 1) η) = ceDiffGen L 0 η := by
          rw [specializeM_ceDiffGen]; rfl
        have h2 : specializeM U (ceDiffGen L 0) (specializeM U f1Gen (g1Gen η)) = ceDiffGen L 0 η := by
          rw [← LinearMap.comp_apply, ← specializeM_comp, hf_d1, specializeM_comp,
            LinearMap.comp_apply]
          change specializeM U f0Gen (compU (freeLieDQ1Gen X) g1Gen η) = _
          rw [hg_d1]
          change specializeM U f0Gen (specializeM U g0Gen (ceDiffGen L 0 η)) = _
          rw [← LinearMap.comp_apply, ← specializeM_comp, hf0_g0, specializeM_idGen,
            LinearMap.id_apply]
        rw [h1, h2, sub_self]
      rw [hsub]; rfl
    have hex : ∀ i, ∃ w : ExtPow L 2 ⊗[ℂ] U,
        ceDiff L U 2 w = (idGen L (ExtPow L 1) - compU f1Gen g1Gen) (b1 i) :=
      fun i => ceDiff_uea_exact L 0 _ (hker i)
    choose w hw using hex
    refine ⟨b1.constr ℂ w, ?_⟩
    apply b1.ext; intro i
    change specializeM U (ceDiffGen L 1) (b1.constr ℂ w (b1 i)) = _
    rw [Module.Basis.constr_basis, specializeM_ceDiffGen, hw i]
  have hs0_spec := Classical.choose_spec hs0_exists
  let s0 : ExtPow L 1 →ₗ[ℂ] ExtPow L 2 ⊗[ℂ] U := Classical.choose hs0_exists
  have hd_sq : ∀ k : ℕ, compU (ceDiffGen L k) (ceDiffGen L (k + 1)) = 0 := by
    intro k
    apply LinearMap.ext; intro η
    change specializeM U (ceDiffGen L k) (ceDiff L U (k + 2) (η ⊗ₜ[ℂ] 1)) = 0
    rw [specializeM_ceDiffGen, ceDiff_comp_self]
  have hstep : ∀ (p : ℕ) (sPrev : ExtPow L (p + 1) →ₗ[ℂ] ExtPow L (p + 2) ⊗[ℂ] U),
      compU (ceDiffGen L (p + 1)) (idGen L (ExtPow L (p + 2)) - compU sPrev (ceDiffGen L (p + 1))) = 0 →
      ∃ sNext : ExtPow L (p + 2) →ₗ[ℂ] ExtPow L (p + 3) ⊗[ℂ] U,
        compU (ceDiffGen L (p + 2)) sNext + compU sPrev (ceDiffGen L (p + 1)) =
          idGen L (ExtPow L (p + 2)) := by
    intro p sPrev hker_all
    let bp := Module.Basis.ofVectorSpace ℂ (ExtPow L (p + 2))
    have hker : ∀ i, ceDiff L U (p + 2)
        ((idGen L (ExtPow L (p + 2)) - compU sPrev (ceDiffGen L (p + 1))) (bp i)) = 0 := by
      intro i
      rw [← specializeM_ceDiffGen (M := U) (p + 1)]
      exact LinearMap.congr_fun hker_all (bp i)
    have hex : ∀ i, ∃ w : ExtPow L (p + 3) ⊗[ℂ] U,
        ceDiff L U (p + 3) w =
          (idGen L (ExtPow L (p + 2)) - compU sPrev (ceDiffGen L (p + 1))) (bp i) :=
      fun i => ceDiff_uea_exact L (p + 1) _ (hker i)
    choose w hw using hex
    refine ⟨bp.constr ℂ w, ?_⟩
    apply bp.ext; intro i
    simp only [LinearMap.add_apply]
    change specializeM U (ceDiffGen L (p + 2)) (bp.constr ℂ w (bp i)) +
      compU sPrev (ceDiffGen L (p + 1)) (bp i) = idGen L (ExtPow L (p + 2)) (bp i)
    rw [Module.Basis.constr_basis, specializeM_ceDiffGen, hw i]
    simp only [LinearMap.sub_apply, sub_add_cancel]
  have hs0_inv : compU (ceDiffGen L 1) (idGen L (ExtPow L 2) - compU s0 (ceDiffGen L 1)) = 0 := by
    apply LinearMap.ext; intro η
    change specializeM U (ceDiffGen L 1) (idGen L (ExtPow L 2) η - compU s0 (ceDiffGen L 1) η) = 0
    rw [map_sub]
    have h1 : specializeM U (ceDiffGen L 1) (idGen L (ExtPow L 2) η) = ceDiffGen L 1 η := by
      rw [specializeM_ceDiffGen]; rfl
    have h2 : specializeM U (ceDiffGen L 1) (compU s0 (ceDiffGen L 1) η) = ceDiffGen L 1 η := by
      change compU (ceDiffGen L 1) (compU s0 (ceDiffGen L 1)) η = _
      rw [compU_assoc, hs0_spec]
      change specializeM U (idGen L (ExtPow L 1) - compU f1Gen g1Gen) (ceDiffGen L 1 η) = _
      rw [specializeM_sub, LinearMap.sub_apply, specializeM_idGen, LinearMap.id_apply,
        specializeM_comp, LinearMap.comp_apply]
      change ceDiffGen L 1 η - specializeM U f1Gen (compU g1Gen (ceDiffGen L 1) η) = _
      rw [hg1_d2, LinearMap.zero_apply, map_zero, sub_zero]
    rw [h1, h2, sub_self]
  let SType (p : ℕ) :=
    { s : ExtPow L (p + 1) →ₗ[ℂ] ExtPow L (p + 2) ⊗[ℂ] U //
      compU (ceDiffGen L (p + 1)) (idGen L (ExtPow L (p + 2)) - compU s (ceDiffGen L (p + 1))) = 0 }
  let buildS : (p : ℕ) → SType p := Nat.rec
    ⟨s0, hs0_inv⟩
    (fun p prev =>
      let hex := hstep p prev.1 prev.2
      let sNext := Classical.choose hex
      have hsNext : compU (ceDiffGen L (p + 2)) sNext + compU prev.1 (ceDiffGen L (p + 1)) =
          idGen L (ExtPow L (p + 2)) := Classical.choose_spec hex
      ⟨sNext, by
        apply LinearMap.ext; intro η
        change specializeM U (ceDiffGen L (p + 2))
          (idGen L (ExtPow L (p + 3)) η - compU sNext (ceDiffGen L (p + 2)) η) = 0
        rw [map_sub]
        have h1 : specializeM U (ceDiffGen L (p + 2)) (idGen L (ExtPow L (p + 3)) η) =
            ceDiffGen L (p + 2) η := by rw [specializeM_ceDiffGen]; rfl
        have h2 : specializeM U (ceDiffGen L (p + 2)) (compU sNext (ceDiffGen L (p + 2)) η) =
            ceDiffGen L (p + 2) η := by
          change compU (ceDiffGen L (p + 2)) (compU sNext (ceDiffGen L (p + 2))) η = _
          rw [compU_assoc]
          have hsub : compU (ceDiffGen L (p + 2)) sNext =
              idGen L (ExtPow L (p + 2)) - compU prev.1 (ceDiffGen L (p + 1)) :=
            eq_sub_of_add_eq hsNext
          rw [hsub]
          change specializeM U (idGen L (ExtPow L (p + 2)) - compU prev.1 (ceDiffGen L (p + 1)))
            (ceDiffGen L (p + 2) η) = _
          rw [specializeM_sub, LinearMap.sub_apply, specializeM_idGen, LinearMap.id_apply,
            specializeM_comp, LinearMap.comp_apply]
          change ceDiffGen L (p + 2) η -
            specializeM U prev.1 (compU (ceDiffGen L (p + 1)) (ceDiffGen L (p + 2)) η) = _
          rw [hd_sq (p + 1), LinearMap.zero_apply, map_zero, sub_zero]
        rw [h1, h2, sub_self]⟩)
  exact {
    f0Gen := f0Gen
    g0Gen := g0Gen
    f1Gen := f1Gen
    g1Gen := g1Gen
    sGen := fun p => (buildS p).1
    hg0_apply := fun _ => rfl
    hf1_apply := fun _ => rfl
    hg0_f0 := hg0_f0
    hf0_g0 := hf0_g0
    hf_d1 := hf_d1
    hg_d1 := hg_d1
    hg1_f1 := hg1_f1
    hg1_d2 := hg1_d2
    hs1 := hs0_spec
    hs_succ := fun p => Classical.choose_spec (hstep p (buildS p).1 (buildS p).2) }

/-- Explicit `ℂ`-linear equivalence `H_0(L(V), M) ≃ₗ[ℂ] M ⧸ range (freeLieActionMap X M)`. -/
private noncomputable def freeLieH0Equiv (X : Type*) [Fintype X] (M : Type*)
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M] :
    LieHomology (FreeLieAlgebra ℂ X) M 0 ≃ₗ[ℂ]
      (M ⧸ LinearMap.range (freeLieActionMap X M)) := by
  let R := buildFreeLieResData X
  let L := FreeLieAlgebra ℂ X
  let e0 : (ExtPow L 0 ⊗[ℂ] M) ≃ₗ[ℂ] M :=
    (TensorProduct.congr (ext0Equiv L) (LinearEquiv.refl ℂ M)).trans (TensorProduct.lid ℂ M)
  have he0_eq : e0.toLinearMap = (TensorProduct.lid ℂ M).toLinearMap.comp (specializeM M R.g0Gen) := by
    apply TensorProduct.ext'; intro ω m
    change ext0Equiv L ω • m = TensorProduct.lid ℂ M (specializeM M R.g0Gen (ω ⊗ₜ[ℂ] m))
    have hspec : specializeM M R.g0Gen (ω ⊗ₜ[ℂ] m) = (ext0Equiv L ω) ⊗ₜ[ℂ] m := by
      rw [specializeM_tmul, R.hg0_apply ω, LinearMap.lTensor_tmul]
      simp [evalUea]; rfl
    rw [hspec, TensorProduct.lid_tmul]
  have hker0 : LinearMap.ker (ceDiff L M 0) = ⊤ := LinearMap.ker_zero
  -- Map `φ : ker (ceDiff L M 0) → M ⧸ range α`, sending `z ↦ mk (e0 z.1)`
  let φ : LinearMap.ker (ceDiff L M 0) →ₗ[ℂ] (M ⧸ LinearMap.range (freeLieActionMap X M)) :=
    (Submodule.mkQ (LinearMap.range (freeLieActionMap X M))).comp
      (e0.toLinearMap.comp (LinearMap.ker (ceDiff L M 0)).subtype)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨e0.symm m, by rw [hker0]; trivial⟩, ?_⟩
    simp [φ]
  have hrange : Submodule.map e0.toLinearMap (LinearMap.range (ceDiff L M 1)) =
      LinearMap.range (freeLieActionMap X M) := by
    ext m
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨piTensorEquiv X M (specializeM M R.g1Gen z), ?_⟩
      rw [← specializeM_freeLieDQ1Gen M, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply,
        ← specializeM_comp, R.hg_d1, specializeM_comp, LinearMap.comp_apply,
        specializeM_ceDiffGen]
      exact (LinearMap.congr_fun he0_eq (ceDiff L M 1 z)).symm
    · rintro ⟨f, rfl⟩
      refine ⟨ceDiff L M 1 (specializeM M R.f1Gen ((piTensorEquiv X M).symm f)), ⟨_, rfl⟩, ?_⟩
      rw [he0_eq, LinearMap.comp_apply, ← specializeM_ceDiffGen (M := M) 0,
        ← LinearMap.comp_apply (f := specializeM M R.g0Gen), ← specializeM_comp,
        ← LinearMap.comp_apply (f := specializeM M (compU R.g0Gen (ceDiffGen L 0))),
        ← specializeM_comp]
      have hcomp : compU (compU R.g0Gen (ceDiffGen L 0)) R.f1Gen = freeLieDQ1Gen X := by
        rw [← compU_assoc, R.hf_d1, compU_assoc, R.hg0_f0]
        apply LinearMap.ext; intro c
        change specializeM (UniversalEnvelopingAlgebra ℂ L) (idGen L ℂ) (freeLieDQ1Gen X c) = _
        rw [specializeM_idGen, LinearMap.id_apply]
      rw [hcomp]
      exact specializeM_freeLieDQ1Gen M f
  have hker_φ : LinearMap.ker φ =
      (LinearMap.range (ceDiff L M 1)).comap (LinearMap.ker (ceDiff L M 0)).subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    rw [← hrange, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, heq⟩
      have := e0.injective heq
      rwa [← this]
    · intro hz1
      exact ⟨z, hz1, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans (φ.quotKerEquivOfSurjective hsurj)

private lemma freeLieH0Equiv_mk {X : Type*} [Fintype X] {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M]
    (m : M) (hm : (ext0Equiv (FreeLieAlgebra ℂ X)).symm 1 ⊗ₜ[ℂ] m ∈
      LinearMap.ker (ceDiff (FreeLieAlgebra ℂ X) M 0)) :
    freeLieH0Equiv X M (Submodule.Quotient.mk ⟨(ext0Equiv (FreeLieAlgebra ℂ X)).symm 1 ⊗ₜ[ℂ] m, hm⟩) =
      Submodule.Quotient.mk m := by
  change Submodule.Quotient.mk ((ext0Equiv (FreeLieAlgebra ℂ X) ((ext0Equiv (FreeLieAlgebra ℂ X)).symm 1)) • m) =
    Submodule.Quotient.mk m
  rw [LinearEquiv.apply_symm_apply, one_smul]

/-- Explicit `ℂ`-linear equivalence `H_1(L(V), M) ≃ₗ[ℂ] ker (freeLieActionMap X M)`. -/
private noncomputable def freeLieH1Equiv (X : Type*) [Fintype X] (M : Type*)
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M] :
    LieHomology (FreeLieAlgebra ℂ X) M 1 ≃ₗ[ℂ] LinearMap.ker (freeLieActionMap X M) := by
  let R := buildFreeLieResData X
  let L := FreeLieAlgebra ℂ X
  let φ : LinearMap.ker (ceDiff L M 1) →ₗ[ℂ] LinearMap.ker (freeLieActionMap X M) :=
    { toFun := fun z =>
        ⟨piTensorEquiv X M (specializeM M R.g1Gen z.1), by
          rw [LinearMap.mem_ker, ← specializeM_freeLieDQ1Gen M, LinearEquiv.symm_apply_apply,
            ← LinearMap.comp_apply, ← specializeM_comp, R.hg_d1, specializeM_comp,
            LinearMap.comp_apply, specializeM_ceDiffGen, LinearMap.mem_ker.mp z.2,
            map_zero, map_zero]⟩
      map_add' := fun a b => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c a => by apply Subtype.ext; simp [map_smul] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨f, hf⟩
    have hz1 : ceDiff L M 1 (specializeM M R.f1Gen ((piTensorEquiv X M).symm f)) = 0 := by
      rw [← specializeM_ceDiffGen, ← LinearMap.comp_apply, ← specializeM_comp, R.hf_d1,
        specializeM_comp, LinearMap.comp_apply]
      have hd0 : specializeM M (freeLieDQ1Gen X) ((piTensorEquiv X M).symm f) = 0 := by
        apply (TensorProduct.lid ℂ M).injective
        rw [map_zero, specializeM_freeLieDQ1Gen M f]
        exact LinearMap.mem_ker.mp hf
      rw [hd0, map_zero]
    refine ⟨⟨specializeM M R.f1Gen ((piTensorEquiv X M).symm f), hz1⟩, ?_⟩
    apply Subtype.ext
    change piTensorEquiv X M (specializeM M R.g1Gen (specializeM M R.f1Gen ((piTensorEquiv X M).symm f))) = f
    rw [← LinearMap.comp_apply, ← specializeM_comp, R.hg1_f1, specializeM_idGen,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hker_φ : LinearMap.ker φ =
      (LinearMap.range (ceDiff L M 2)).comap (LinearMap.ker (ceDiff L M 1)).subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · intro hφ
      have hg0 : specializeM M R.g1Gen z = 0 := by
        apply (piTensorEquiv X M).injective
        rw [map_zero]
        exact congrArg Subtype.val hφ
      refine ⟨specializeM M (R.sGen 0) z, ?_⟩
      rw [← specializeM_ceDiffGen, ← LinearMap.comp_apply, ← specializeM_comp, R.hs1,
        specializeM_sub, LinearMap.sub_apply, specializeM_idGen, LinearMap.id_apply,
        specializeM_comp, LinearMap.comp_apply, hg0, map_zero, sub_zero]
    · rintro ⟨w, rfl⟩
      apply Subtype.ext
      change piTensorEquiv X M (specializeM M R.g1Gen (ceDiff L M 2 w)) = 0
      rw [← specializeM_ceDiffGen, ← LinearMap.comp_apply, ← specializeM_comp, R.hg1_d2,
        specializeM_zero, LinearMap.zero_apply, map_zero]
  exact (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Vanishing of `H_p(L(V), M)` for all `p ≥ 2`. -/
private lemma freeLieH_subsingleton (X : Type*) [Fintype X] (M : Type*)
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M]
    (p : ℕ) (hp : 2 ≤ p) :
    Subsingleton (LieHomology (FreeLieAlgebra ℂ X) M p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  let R := buildFreeLieResData X
  let L := FreeLieAlgebra ℂ X
  refine Subsingleton.intro fun a b => ?_
  obtain ⟨⟨za, hza⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨zb, hzb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hzero : ∀ (z : ExtPow L (k + 2) ⊗[ℂ] M) (hz : ceDiff L M (k + 2) z = 0),
      (Submodule.Quotient.mk ⟨z, hz⟩ : LieHomology L M (k + 2)) = 0 := by
    intro z hz
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range]
    refine ⟨specializeM (L := L) M (R.sGen (k + 1)) z, ?_⟩
    have hsum := R.hs_succ k
    have hsp := congrArg (fun φ => specializeM (L := L) M φ z) hsum
    rw [specializeM_add, LinearMap.add_apply, specializeM_comp, LinearMap.comp_apply,
      specializeM_comp, LinearMap.comp_apply, specializeM_ceDiffGen, specializeM_ceDiffGen,
      specializeM_idGen, LinearMap.id_apply, hz, map_zero, add_zero] at hsp
    exact hsp
  rw [hzero za hza, hzero zb hzb]

end Section3

/-! ### Section 4: Part 2 — Exact Chain-Level Splitting for `𝔤 = E(U) ⊗ L(V)` -/

section Section4

/-- Algebra map `ExteriorAlgebra ℂ M₁ →ₐ[ℂ] ExteriorAlgebra ℂ M₂` induced by a linear map `f`. -/
private noncomputable def extAlgMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) :
    ExteriorAlgebra ℂ M₁ →ₐ[ℂ] ExteriorAlgebra ℂ M₂ :=
  ExteriorAlgebra.lift ℂ ⟨(ExteriorAlgebra.ι ℂ).comp f, fun m => ExteriorAlgebra.ι_sq_zero (f m)⟩

private lemma extAlgMap_ι {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) (m : M₁) :
    extAlgMap f (ExteriorAlgebra.ι ℂ m) = ExteriorAlgebra.ι ℂ (f m) := by
  simp [extAlgMap]

private lemma extAlgMap_id {M : Type*} [AddCommGroup M] [Module ℂ M] :
    extAlgMap (LinearMap.id : M →ₗ[ℂ] M) = AlgHom.id ℂ (ExteriorAlgebra ℂ M) := by
  apply ExteriorAlgebra.hom_ext; apply LinearMap.ext; intro m; simp [extAlgMap]

private lemma extAlgMap_comp {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    (g : M₂ →ₗ[ℂ] M₃) (f : M₁ →ₗ[ℂ] M₂) :
    extAlgMap (g.comp f) = (extAlgMap g).comp (extAlgMap f) := by
  apply ExteriorAlgebra.hom_ext; apply LinearMap.ext; intro m; simp [extAlgMap]

private lemma extAlgMap_ιMulti {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) {n : ℕ} (v : Fin n → M₁) :
    extAlgMap f (ExteriorAlgebra.ιMulti ℂ n v) = ExteriorAlgebra.ιMulti ℂ n (f ∘ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
      extAlgMap_ι, ih]
    rfl

private lemma extAlgMap_mem_exteriorPower {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) {n : ℕ} {ω : ExteriorAlgebra ℂ M₁}
    (hω : ω ∈ ⋀[ℂ]^n M₁) : extAlgMap f ω ∈ ⋀[ℂ]^n M₂ := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω ⊢
  induction hω using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    rcases ha with ⟨v, rfl⟩
    rw [extAlgMap_ιMulti]
    exact Submodule.subset_span ⟨f ∘ v, rfl⟩

/-- Induced linear map `ExtPow M₁ n →ₗ[ℂ] ExtPow M₂ n`. -/
private noncomputable def extPowMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) (n : ℕ) :
    ExtPow M₁ n →ₗ[ℂ] ExtPow M₂ n where
  toFun ω := ExtPow.mk ⟨extAlgMap f ω.val.1, extAlgMap_mem_exteriorPower f ω.val.2⟩
  map_add' a b := by
    apply (ExtPow.linearEquiv M₂ n).injective; apply Subtype.ext; exact map_add _ _ _
  map_smul' c a := by
    apply (ExtPow.linearEquiv M₂ n).injective; apply Subtype.ext; exact map_smul _ _ _

private lemma extPowMap_comp_proj {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) (n : ℕ) (ω : ExteriorAlgebra ℂ M₁) :
    extPowMap f n (extProj M₁ n ω) = extProj M₂ n (extAlgMap f ω) := by
  have hspan : ∀ k (η : ExteriorAlgebra ℂ M₁), η ∈ ⋀[ℂ]^k M₁ →
      extPowMap f n (extProj M₁ n η) = extProj M₂ n (extAlgMap f η) := by
    intro k η hη
    by_cases hnk : n = k
    · subst hnk
      have hp1 : extProj M₁ n η = ExtPow.mk ⟨η, hη⟩ := extProj_comp_subtype n (ExtPow.mk ⟨η, hη⟩)
      have hmem2 : extAlgMap f η ∈ ⋀[ℂ]^n M₂ := extAlgMap_mem_exteriorPower f hη
      have hp2 : extProj M₂ n (extAlgMap f η) = ExtPow.mk ⟨extAlgMap f η, hmem2⟩ :=
        extProj_comp_subtype n (ExtPow.mk ⟨extAlgMap f η, hmem2⟩)
      rw [hp1, hp2]; rfl
    · rw [extProj_of_ne hnk hη, map_zero,
        extProj_of_ne hnk (extAlgMap_mem_exteriorPower f hη)]
  have hdecomp : ∀ z : ExteriorAlgebra ℂ M₁,
      z ∈ Submodule.span ℂ {u | ∃ k, u ∈ ⋀[ℂ]^k M₁} := by
    intro z
    induction z using CliffordAlgebra.left_induction with
    | algebraMap r =>
      exact Submodule.subset_span ⟨0, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (by
          rw [← ExteriorAlgebra.ιMulti_zero_apply (R := ℂ) (M := M₁) Fin.elim0]
          exact ExteriorAlgebra.ιMulti_range ℂ 0 ⟨_, rfl⟩)⟩
    | add u v hu hv => exact Submodule.add_mem _ hu hv
    | ι_mul u y hu =>
      induction hu using Submodule.span_induction with
      | zero => simp
      | add u₁ u₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c u₁ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
      | mem u₁ hu₁ =>
        rcases hu₁ with ⟨k, hk⟩
        refine Submodule.subset_span ⟨k + 1, ?_⟩
        have hι : ExteriorAlgebra.ι ℂ y ∈ ⋀[ℂ]^1 M₁ := by
          rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
        have := SetLike.mul_mem_graded hι hk
        rwa [add_comm] at this
  have hmem := hdecomp ω
  induction hmem using Submodule.span_induction with
  | zero => simp
  | add u₁ u₂ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c u₁ _ h₁ => simp only [map_smul, h₁]
  | mem u₁ hu₁ => rcases hu₁ with ⟨k, hk⟩; exact hspan k u₁ hk

/-- Induced `ℂ`-linear equivalence `LieHomology L₁ ℂ n ≃ₗ[ℂ] LieHomology L₂ ℂ n` from a Lie algebra
equivalence `e : L₁ ≃ₗ⁅ℂ⁆ L₂`. -/
private noncomputable def lieHomologyEquivOfLieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (n : ℕ) :
    LieHomology L₁ ℂ n ≃ₗ[ℂ] LieHomology L₂ ℂ n := by
  have hextAd : ∀ (x : L₁) (ω : ExteriorAlgebra ℂ L₁),
      extAlgMap e.toLinearMap (extAd L₁ x ω) = extAd L₂ (e x) (extAlgMap e.toLinearMap ω) := by
    intro x ω
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap r => simp [extAd_algebraMap]
    | add a b ha hb => simp only [map_add, ha, hb]
    | ι_mul a y ha =>
      change extAlgMap e.toLinearMap (extAd L₁ x (ExteriorAlgebra.ι ℂ y * a)) =
        extAd L₂ (e x) (extAlgMap e.toLinearMap (ExteriorAlgebra.ι ℂ y * a))
      rw [extAd_ι_mul, map_add, map_mul, map_mul, extAlgMap_ι, extAlgMap_ι, map_mul, extAlgMap_ι,
        extAd_ι_mul, ha]
      have hbr : e.toLinearMap ⁅x, y⁆ = ⁅e x, e y⁆ := e.map_lie x y
      rw [hbr]; rfl
  have hdiffTot : ∀ (t : ExteriorAlgebra ℂ L₁ ⊗[ℂ] ℂ),
      LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap (ceDiffTotal L₁ ℂ t) =
        ceDiffTotal L₂ ℂ (LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω r =>
      induction ω using CliffordAlgebra.left_induction generalizing r with
      | algebraMap c =>
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ceDiffTotal_algebraMap_tmul,
          map_zero, AlgHom.commutes]
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | ι_mul a x ha =>
        change LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap
            (ceDiffTotal L₁ ℂ ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] r)) =
          ceDiffTotal L₂ ℂ
            (LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] r))
        rw [ceDiffTotal_ι_mul_tmul]
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul, extAlgMap_ι]
        rw [ceDiffTotal_ι_mul_tmul, map_add, map_sub]
        have hbr1 : ⁅x, r⁆ = (0 : ℂ) := rfl
        have hbr2 : ⁅e.toLinearMap x, r⁆ = (0 : ℂ) := rfl
        have hcomm : ∀ u : ExteriorAlgebra ℂ L₁ ⊗[ℂ] ℂ,
            LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap
              (LinearMap.rTensor ℂ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) u) =
            LinearMap.rTensor ℂ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (e.toLinearMap x)))
              (LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap u) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul η c =>
            simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
              map_mul, extAlgMap_ι]
        rw [hbr1, hbr2, hcomm, ha r]
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hextAd]
        rfl
  let ePow (k : ℕ) : ExtPow L₁ k ≃ₗ[ℂ] ExtPow L₂ k :=
    { toFun := extPowMap e.toLinearMap k
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := extPowMap e.symm.toLinearMap k
      left_inv := fun ω => by
        apply (ExtPow.linearEquiv L₁ k).injective; apply Subtype.ext
        change extAlgMap e.symm.toLinearMap (extAlgMap e.toLinearMap ω.val.1) = ω.val.1
        rw [← AlgHom.comp_apply, ← extAlgMap_comp]
        have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro x; exact e.symm_apply_apply x
        rw [hid, extAlgMap_id]; rfl
      right_inv := fun ω => by
        apply (ExtPow.linearEquiv L₂ k).injective; apply Subtype.ext
        change extAlgMap e.toLinearMap (extAlgMap e.symm.toLinearMap ω.val.1) = ω.val.1
        rw [← AlgHom.comp_apply, ← extAlgMap_comp]
        have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro x; exact e.apply_symm_apply x
        rw [hid, extAlgMap_id]; rfl }
  let eChain (k : ℕ) : (ExtPow L₁ k ⊗[ℂ] ℂ) ≃ₗ[ℂ] (ExtPow L₂ k ⊗[ℂ] ℂ) :=
    TensorProduct.congr (ePow k) (LinearEquiv.refl ℂ ℂ)
  have hdiff : ∀ (k : ℕ) (z : ExtPow L₁ k ⊗[ℂ] ℂ),
      eChain (k - 1) (ceDiff L₁ ℂ k z) = ceDiff L₂ ℂ k (eChain k z) := by
    intro k z
    cases k with
    | zero => simp [ceDiff]
    | succ m =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul ω r =>
        change (LinearMap.rTensor ℂ (extPowMap e.toLinearMap m))
            ((LinearMap.rTensor ℂ (extProj L₁ m)) (ceDiffTotal L₁ ℂ (ω.val.1 ⊗ₜ[ℂ] r))) =
          (LinearMap.rTensor ℂ (extProj L₂ m))
            (ceDiffTotal L₂ ℂ ((extAlgMap e.toLinearMap ω.val.1) ⊗ₜ[ℂ] r))
        have hcomp : ∀ u : ExteriorAlgebra ℂ L₁ ⊗[ℂ] ℂ,
            LinearMap.rTensor ℂ (extPowMap e.toLinearMap m) (LinearMap.rTensor ℂ (extProj L₁ m) u) =
            LinearMap.rTensor ℂ (extProj L₂ m)
              (LinearMap.rTensor ℂ (extAlgMap e.toLinearMap).toLinearMap u) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul η c =>
            simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, extPowMap_comp_proj]
        rw [hcomp, hdiffTot]; rfl
  let eKer : LinearMap.ker (ceDiff L₁ ℂ n) ≃ₗ[ℂ] LinearMap.ker (ceDiff L₂ ℂ n) :=
    { toFun := fun z => ⟨eChain n z.1, by rw [LinearMap.mem_ker, ← hdiff, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun a b => by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun c a => by apply Subtype.ext; exact map_smul _ _ _
      invFun := fun z => ⟨(eChain n).symm z.1, by
        apply (eChain (n - 1)).injective
        rw [map_zero, hdiff, LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp z.2⟩
      left_inv := fun z => by apply Subtype.ext; exact (eChain n).symm_apply_apply z.1
      right_inv := fun z => by apply Subtype.ext; exact (eChain n).apply_symm_apply z.1 }
  let φ : LinearMap.ker (ceDiff L₁ ℂ n) →ₗ[ℂ] LieHomology L₂ ℂ n :=
    (Submodule.mkQ _).comp eKer.toLinearMap
  have hsurj : Function.Surjective φ :=
    (Submodule.Quotient.mk_surjective _).comp eKer.surjective
  have hker_φ : LinearMap.ker φ =
      (LinearMap.range (ceDiff L₁ ℂ (n + 1))).comap (LinearMap.ker (ceDiff L₁ ℂ n)).subtype := by
    ext ⟨z, hz⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨(eChain (n + 1)).symm w, ?_⟩
      apply (eChain n).injective
      have hd : eChain n (ceDiff L₁ ℂ (n + 1) ((eChain (n + 1)).symm w)) =
          ceDiff L₂ ℂ (n + 1) (eChain (n + 1) ((eChain (n + 1)).symm w)) :=
        hdiff (n + 1) ((eChain (n + 1)).symm w)
      rw [hd, LinearEquiv.apply_symm_apply]
      exact hw
    · rintro ⟨w, hw⟩
      refine ⟨eChain (n + 1) w, ?_⟩
      rw [← hdiff (n + 1) w, hw]; rfl
  exact (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Semidirect product `L ⋉ I` where `I` is an abelian ideal with `L`-module action. -/
private structure SemiProd (L I : Type*) where
  fst : L
  snd : I

section SemiProdInst

variable {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
variable [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]

private instance instAddCommGroupSemiProd : AddCommGroup (SemiProd L I) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  add_assoc a b c := by
    show SemiProd.mk ((a.fst + b.fst) + c.fst) ((a.snd + b.snd) + c.snd) =
      SemiProd.mk (a.fst + (b.fst + c.fst)) (a.snd + (b.snd + c.snd))
    rw [add_assoc, add_assoc]
  zero_add a := by
    show SemiProd.mk (0 + a.fst) (0 + a.snd) = a
    cases a; simp
  add_zero a := by
    show SemiProd.mk (a.fst + 0) (a.snd + 0) = a
    cases a; simp
  nsmul_zero a := by
    show SemiProd.mk ((0 : ℕ) • a.fst) ((0 : ℕ) • a.snd) = SemiProd.mk 0 0
    simp
  nsmul_succ n a := by
    show SemiProd.mk ((n + 1) • a.fst) ((n + 1) • a.snd) =
      SemiProd.mk (n • a.fst + a.fst) (n • a.snd + a.snd)
    rw [succ_nsmul, succ_nsmul]
  add_comm a b := by
    show SemiProd.mk (a.fst + b.fst) (a.snd + b.snd) = SemiProd.mk (b.fst + a.fst) (b.snd + a.snd)
    rw [add_comm a.fst, add_comm a.snd]
  sub_eq_add_neg a b := by
    show SemiProd.mk (a.fst - b.fst) (a.snd - b.snd) = SemiProd.mk (a.fst + -b.fst) (a.snd + -b.snd)
    rw [sub_eq_add_neg, sub_eq_add_neg]
  zsmul_zero' a := by
    show SemiProd.mk ((0 : ℤ) • a.fst) ((0 : ℤ) • a.snd) = SemiProd.mk 0 0
    simp
  zsmul_succ' n a := by
    show SemiProd.mk (((n.succ : ℕ) : ℤ) • a.fst) (((n.succ : ℕ) : ℤ) • a.snd) =
      SemiProd.mk (((n : ℕ) : ℤ) • a.fst + a.fst) (((n : ℕ) : ℤ) • a.snd + a.snd)
    simp [add_smul]
  zsmul_neg' n a := by
    show SemiProd.mk (Int.negSucc n • a.fst) (Int.negSucc n • a.snd) =
      SemiProd.mk (-(((n.succ : ℕ) : ℤ) • a.fst)) (-(((n.succ : ℕ) : ℤ) • a.snd))
    rw [negSucc_zsmul, negSucc_zsmul, natCast_zsmul, natCast_zsmul]
  neg_add_cancel a := by
    show SemiProd.mk (-a.fst + a.fst) (-a.snd + a.snd) = SemiProd.mk 0 0
    simp

private instance instModuleSemiProd : Module ℂ (SemiProd L I) where
  smul c a := ⟨c • a.fst, c • a.snd⟩
  one_smul a := by
    show SemiProd.mk ((1 : ℂ) • a.fst) ((1 : ℂ) • a.snd) = a
    cases a; simp
  mul_smul c d a := by
    show SemiProd.mk ((c * d) • a.fst) ((c * d) • a.snd) =
      SemiProd.mk (c • (d • a.fst)) (c • (d • a.snd))
    rw [mul_smul, mul_smul]
  smul_zero c := by
    show SemiProd.mk (c • (0 : L)) (c • (0 : I)) = SemiProd.mk 0 0
    simp
  smul_add c a b := by
    show SemiProd.mk (c • (a.fst + b.fst)) (c • (a.snd + b.snd)) =
      SemiProd.mk (c • a.fst + c • b.fst) (c • a.snd + c • b.snd)
    rw [smul_add, smul_add]
  add_smul c d a := by
    show SemiProd.mk ((c + d) • a.fst) ((c + d) • a.snd) =
      SemiProd.mk (c • a.fst + d • a.fst) (c • a.snd + d • a.snd)
    rw [add_smul, add_smul]
  zero_smul a := by
    show SemiProd.mk ((0 : ℂ) • a.fst) ((0 : ℂ) • a.snd) = SemiProd.mk 0 0
    simp

private instance instLieRingSemiProd : LieRing (SemiProd L I) where
  bracket a b := ⟨⁅a.fst, b.fst⁆, ⁅a.fst, b.snd⁆ - ⁅b.fst, a.snd⁆⟩
  add_lie a b c := by
    show SemiProd.mk ⁅a.fst + b.fst, c.fst⁆ (⁅a.fst + b.fst, c.snd⁆ - ⁅c.fst, a.snd + b.snd⁆) =
      SemiProd.mk (⁅a.fst, c.fst⁆ + ⁅b.fst, c.fst⁆)
        ((⁅a.fst, c.snd⁆ - ⁅c.fst, a.snd⁆) + (⁅b.fst, c.snd⁆ - ⁅c.fst, b.snd⁆))
    congr 1
    · exact add_lie _ _ _
    · rw [add_lie, lie_add]; abel
  lie_add a b c := by
    show SemiProd.mk ⁅a.fst, b.fst + c.fst⁆ (⁅a.fst, b.snd + c.snd⁆ - ⁅b.fst + c.fst, a.snd⁆) =
      SemiProd.mk (⁅a.fst, b.fst⁆ + ⁅a.fst, c.fst⁆)
        ((⁅a.fst, b.snd⁆ - ⁅b.fst, a.snd⁆) + (⁅a.fst, c.snd⁆ - ⁅c.fst, a.snd⁆))
    congr 1
    · exact lie_add _ _ _
    · rw [lie_add, add_lie]; abel
  lie_self a := by
    show SemiProd.mk ⁅a.fst, a.fst⁆ (⁅a.fst, a.snd⁆ - ⁅a.fst, a.snd⁆) = ⟨0, 0⟩
    simp
  leibniz_lie a b c := by
    show SemiProd.mk ⁅a.fst, ⁅b.fst, c.fst⁆⁆
        (⁅a.fst, ⁅b.fst, c.snd⁆ - ⁅c.fst, b.snd⁆⁆ - ⁅⁅b.fst, c.fst⁆, a.snd⁆) =
      SemiProd.mk (⁅⁅a.fst, b.fst⁆, c.fst⁆ + ⁅b.fst, ⁅a.fst, c.fst⁆⁆)
        ((⁅⁅a.fst, b.fst⁆, c.snd⁆ - ⁅c.fst, ⁅a.fst, b.snd⁆ - ⁅b.fst, a.snd⁆⁆) +
         (⁅b.fst, ⁅a.fst, c.snd⁆ - ⁅c.fst, a.snd⁆⁆ - ⁅⁅a.fst, c.fst⁆, b.snd⁆))
    congr 1
    · exact leibniz_lie _ _ _
    · rw [lie_sub, lie_sub, lie_sub, leibniz_lie a.fst b.fst c.snd, leibniz_lie a.fst c.fst b.snd,
        leibniz_lie b.fst c.fst a.snd]
      abel

private instance instLieAlgebraSemiProd : LieAlgebra ℂ (SemiProd L I) where
  lie_smul c a b := by
    show SemiProd.mk ⁅a.fst, c • b.fst⁆ (⁅a.fst, c • b.snd⁆ - ⁅c • b.fst, a.snd⁆) =
      SemiProd.mk (c • ⁅a.fst, b.fst⁆) (c • (⁅a.fst, b.snd⁆ - ⁅b.fst, a.snd⁆))
    congr 1
    · exact lie_smul c _ _
    · rw [lie_smul, smul_lie, smul_sub]

private def semiInl (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] :
    L →ₗ[ℂ] SemiProd L I where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by show SemiProd.mk _ 0 = SemiProd.mk _ (0 + 0); simp
  map_smul' _ _ := by show SemiProd.mk _ 0 = SemiProd.mk _ (_ • 0); simp

private def semiInr (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] :
    I →ₗ[ℂ] SemiProd L I where
  toFun a := ⟨0, a⟩
  map_add' _ _ := by show SemiProd.mk 0 _ = SemiProd.mk (0 + 0) _; simp
  map_smul' _ _ := by show SemiProd.mk 0 _ = SemiProd.mk (_ • 0) _; simp

end SemiProdInst

/-- Lie algebra isomorphism `SqZeroFreeLie U X ≃ₗ⁅ℂ⁆ SemiProd (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X)`. -/
private noncomputable def sqZeroLieEquiv (U X : Type*) [AddCommGroup U] [Module ℂ U]
    [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U] :
    SqZeroFreeLie U X ≃ₗ⁅ℂ⁆ SemiProd (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) := by
  let L := FreeLieAlgebra ℂ X
  let toS : SqZeroFreeLie U X →ₗ[ℂ] SemiProd L (U ⊗[ℂ] L) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun y => ⟨TrivSqZeroExt.fst z • y, TrivSqZeroExt.snd z ⊗ₜ[ℂ] y⟩
            map_add' := fun y₁ y₂ => by
              show SemiProd.mk _ _ = SemiProd.mk _ _
              simp [smul_add, TensorProduct.tmul_add]
            map_smul' := fun c y => by
              show SemiProd.mk (TrivSqZeroExt.fst z • (c • y)) (TrivSqZeroExt.snd z ⊗ₜ[ℂ] (c • y)) =
                SemiProd.mk (c • (TrivSqZeroExt.fst z • y)) (c • (TrivSqZeroExt.snd z ⊗ₜ[ℂ] y))
              congr 1
              · exact smul_comm _ _ _
              · exact TensorProduct.tmul_smul (R := ℂ) c (TrivSqZeroExt.snd z) y }
        map_add' := fun z₁ z₂ => by
          apply LinearMap.ext; intro y
          show SemiProd.mk _ _ = SemiProd.mk _ _
          simp [add_smul, TensorProduct.add_tmul]
        map_smul' := fun c z => by
          apply LinearMap.ext; intro y
          show SemiProd.mk _ _ = SemiProd.mk _ _
          simp [mul_smul, TensorProduct.smul_tmul'] }
  let fromS : SemiProd L (U ⊗[ℂ] L) →ₗ[ℂ] SqZeroFreeLie U X :=
    { toFun := fun s =>
        TrivSqZeroExt.inl (1 : ℂ) ⊗ₜ[ℂ] s.fst +
          LinearMap.rTensor L (TrivSqZeroExt.inrHom ℂ U) s.snd
      map_add' := fun a b => by
        change TrivSqZeroExt.inl (1 : ℂ) ⊗ₜ[ℂ] (a.fst + b.fst) +
            LinearMap.rTensor L (TrivSqZeroExt.inrHom ℂ U) (a.snd + b.snd) = _
        rw [TensorProduct.tmul_add, map_add]; abel
      map_smul' := fun c a => by
        change TrivSqZeroExt.inl (1 : ℂ) ⊗ₜ[ℂ] (c • a.fst) +
            LinearMap.rTensor L (TrivSqZeroExt.inrHom ℂ U) (c • a.snd) = _
        rw [TensorProduct.tmul_smul, map_smul, smul_add]; rfl }
  exact {
    toFun := toS
    map_add' := map_add toS
    map_smul' := map_smul toS
    invFun := fromS
    left_inv := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | tmul z y =>
        change TrivSqZeroExt.inl (1 : ℂ) ⊗ₜ[ℂ] (TrivSqZeroExt.fst z • y) +
            (TrivSqZeroExt.inr (TrivSqZeroExt.snd z)) ⊗ₜ[ℂ] y = z ⊗ₜ[ℂ] y
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
        congr 1
        have hz : z = TrivSqZeroExt.inl (TrivSqZeroExt.fst z) +
            TrivSqZeroExt.inr (TrivSqZeroExt.snd z) := (TrivSqZeroExt.inl_fst_add_inr_snd_eq z).symm
        conv_rhs => rw [hz]
        congr 1
        rw [← TrivSqZeroExt.inl_smul, smul_eq_mul, mul_one]
    right_inv := fun s => by
      cases s with | mk y t =>
      change toS (TrivSqZeroExt.inl (1 : ℂ) ⊗ₜ[ℂ] y +
          LinearMap.rTensor L (TrivSqZeroExt.inrHom ℂ U) t) = ⟨y, t⟩
      rw [map_add]
      have h1 : toS (TrivSqZeroExt.inl (1 : ℂ) ⊗ₜ[ℂ] y) = ⟨y, 0⟩ := by
        simp [toS]
      have h2 : toS (LinearMap.rTensor L (TrivSqZeroExt.inrHom ℂ U) t) = ⟨0, t⟩ := by
        induction t using TensorProduct.induction_on with
        | zero => simp; rfl
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb]
          show SemiProd.mk (0 + 0) (a + b) = SemiProd.mk 0 (a + b); simp
        | tmul u w =>
          simp [toS]
      rw [h1, h2]
      show SemiProd.mk (y + 0) (0 + t) = SemiProd.mk y t
      simp
    map_lie' := fun {a b} => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a₁ a₂ h₁ h₂ => simp only [add_lie, map_add, h₁, h₂]
      | tmul z₁ y₁ =>
        induction b using TensorProduct.induction_on with
        | zero => simp
        | add b₁ b₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂]
        | tmul z₂ y₂ =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul]
          change SemiProd.mk (TrivSqZeroExt.fst (z₁ * z₂) • ⁅y₁, y₂⁆)
              (TrivSqZeroExt.snd (z₁ * z₂) ⊗ₜ[ℂ] ⁅y₁, y₂⁆) =
            SemiProd.mk ⁅TrivSqZeroExt.fst z₁ • y₁, TrivSqZeroExt.fst z₂ • y₂⁆
              (⁅TrivSqZeroExt.fst z₁ • y₁, TrivSqZeroExt.snd z₂ ⊗ₜ[ℂ] y₂⁆ -
                ⁅TrivSqZeroExt.fst z₂ • y₂, TrivSqZeroExt.snd z₁ ⊗ₜ[ℂ] y₁⁆)
          congr 1
          · simp only [TrivSqZeroExt.fst_mul, smul_lie, lie_smul, mul_smul]
            exact smul_comm _ _ _
          · rw [TrivSqZeroExt.snd_mul, TensorProduct.add_tmul]
            have hbr1 : ⁅TrivSqZeroExt.fst z₁ • y₁, TrivSqZeroExt.snd z₂ ⊗ₜ[ℂ] y₂⁆ =
                (TrivSqZeroExt.fst z₁ • TrivSqZeroExt.snd z₂) ⊗ₜ[ℂ] ⁅y₁, y₂⁆ := by
              rw [smul_lie]; change TrivSqZeroExt.fst z₁ • (TrivSqZeroExt.snd z₂ ⊗ₜ[ℂ] ⁅y₁, y₂⁆) = _
              rw [TensorProduct.smul_tmul']
            have hbr2 : ⁅TrivSqZeroExt.fst z₂ • y₂, TrivSqZeroExt.snd z₁ ⊗ₜ[ℂ] y₁⁆ =
                -((TrivSqZeroExt.fst z₂ • TrivSqZeroExt.snd z₁) ⊗ₜ[ℂ] ⁅y₁, y₂⁆) := by
              rw [smul_lie]; change TrivSqZeroExt.fst z₂ • (TrivSqZeroExt.snd z₁ ⊗ₜ[ℂ] ⁅y₂, y₁⁆) = _
              have hsk : ⁅y₂, y₁⁆ = -⁅y₁, y₂⁆ := by rw [← lie_skew y₂ y₁]
              rw [hsk, TensorProduct.tmul_neg, smul_neg, TensorProduct.smul_tmul']
            have hsmul : MulOpposite.op (TrivSqZeroExt.fst z₂) • TrivSqZeroExt.snd z₁ =
                TrivSqZeroExt.fst z₂ • TrivSqZeroExt.snd z₁ := op_smul_eq_smul _ _
            rw [hbr1, hbr2, sub_neg_eq_add, hsmul] }

/-- Grading parity involution `ω ↦ (-1)^deg(ω) ω` on `ExteriorAlgebra ℂ M`. -/
private noncomputable def extParity (M : Type*) [AddCommGroup M] [Module ℂ M] :
    ExteriorAlgebra ℂ M →ₐ[ℂ] ExteriorAlgebra ℂ M :=
  ExteriorAlgebra.lift ℂ ⟨-(ExteriorAlgebra.ι ℂ), fun m => by simp⟩

private lemma extParity_ι {M : Type*} [AddCommGroup M] [Module ℂ M] (m : M) :
    extParity M (ExteriorAlgebra.ι ℂ m) = -(ExteriorAlgebra.ι ℂ m) := by
  simp [extParity]

private lemma extParity_comp_self {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : ExteriorAlgebra ℂ M) : extParity M (extParity M ω) = ω := by
  have h : (extParity M).comp (extParity M) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext; apply LinearMap.ext; intro m
    simp [extParity_ι]
  exact AlgHom.congr_fun h ω

/-- Exterior algebra splitting `ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I ≃ₗ[ℂ] ExteriorAlgebra ℂ (SemiProd L I)`. -/
private noncomputable def extProdMul (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] :
    (ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I) →ₗ[ℂ] ExteriorAlgebra ℂ (SemiProd L I) :=
  TensorProduct.lift
    { toFun := fun ω =>
        (LinearMap.mulLeft ℂ (extAlgMap (semiInl L I) ω)).comp (extAlgMap (semiInr L I)).toLinearMap
      map_add' := fun a b => by apply LinearMap.ext; intro η; simp [map_add, add_mul]
      map_smul' := fun c a => by apply LinearMap.ext; intro η; simp [map_smul] }

private lemma extProdMul_tmul {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (ω : ExteriorAlgebra ℂ L) (η : ExteriorAlgebra ℂ I) :
    extProdMul L I (ω ⊗ₜ[ℂ] η) = extAlgMap (semiInl L I) ω * extAlgMap (semiInr L I) η := rfl

private noncomputable def extProdSplitStep (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] :
    SemiProd L I →ₗ[ℂ]
      (ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I) →ₗ[ℂ]
        (ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I) where
  toFun s :=
    LinearMap.rTensor (ExteriorAlgebra ℂ I) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ s.fst)) +
      TensorProduct.map (extParity L).toLinearMap (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ s.snd))
  map_add' s₁ s₂ := by
    apply TensorProduct.ext'; intro ω η
    change (ExteriorAlgebra.ι ℂ (s₁.fst + s₂.fst) * ω) ⊗ₜ[ℂ] η +
        extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ (s₁.snd + s₂.snd) * η) =
      ((ExteriorAlgebra.ι ℂ s₁.fst * ω) ⊗ₜ[ℂ] η + extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s₁.snd * η)) +
      ((ExteriorAlgebra.ι ℂ s₂.fst * ω) ⊗ₜ[ℂ] η + extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s₂.snd * η))
    simp only [map_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  map_smul' c s := by
    apply TensorProduct.ext'; intro ω η
    change (ExteriorAlgebra.ι ℂ (c • s.fst) * ω) ⊗ₜ[ℂ] η +
        extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ (c • s.snd) * η) =
      c • ((ExteriorAlgebra.ι ℂ s.fst * ω) ⊗ₜ[ℂ] η + extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s.snd * η))
    simp only [map_smul, smul_mul_assoc, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

private noncomputable def extProdSplit (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] :
    ExteriorAlgebra ℂ (SemiProd L I) →ₗ[ℂ] (ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I) :=
  CliffordAlgebra.foldr (0 : QuadraticForm ℂ (SemiProd L I)) (extProdSplitStep L I)
    (fun s t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        have hz : (0 : QuadraticForm ℂ (SemiProd L I)) s = 0 := rfl
        simp only [map_add, ha, hb, hz, zero_smul, add_zero]
      | tmul ω η =>
        change extProdSplitStep L I s ((ExteriorAlgebra.ι ℂ s.fst * ω) ⊗ₜ[ℂ] η +
            extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s.snd * η)) = (0 : ℂ) • (ω ⊗ₜ[ℂ] η)
        rw [map_add]
        change ((ExteriorAlgebra.ι ℂ s.fst * (ExteriorAlgebra.ι ℂ s.fst * ω)) ⊗ₜ[ℂ] η +
            extParity L (ExteriorAlgebra.ι ℂ s.fst * ω) ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s.snd * η)) +
          ((ExteriorAlgebra.ι ℂ s.fst * extParity L ω) ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s.snd * η) +
            extParity L (extParity L ω) ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s.snd * (ExteriorAlgebra.ι ℂ s.snd * η))) = _
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.zero_tmul, zero_add,
          ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.tmul_zero, add_zero,
          map_mul, extParity_ι, neg_mul, TensorProduct.neg_tmul, neg_add_cancel, zero_smul])
    ((1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ I))

private noncomputable def extProdEquiv (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] :
    (ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I) ≃ₗ[ℂ] ExteriorAlgebra ℂ (SemiProd L I) where
  toFun := extProdMul L I
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := extProdSplit L I
  left_inv t := by
    have hinr : ∀ η : ExteriorAlgebra ℂ I,
        extProdSplit L I (extAlgMap (semiInr L I) η) = (1 : ExteriorAlgebra ℂ L) ⊗ₜ[ℂ] η := by
      intro η
      induction η using CliffordAlgebra.left_induction with
      | algebraMap r =>
        rw [AlgHom.commutes, extProdSplit, CliffordAlgebra.foldr_algebraMap,
          Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
      | ι_mul a y ha =>
        change extProdSplit L I (extAlgMap (semiInr L I) (ExteriorAlgebra.ι ℂ y * a)) = _
        rw [map_mul, extAlgMap_ι, extProdSplit, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
        change extProdSplitStep L I (semiInr L I y) (extProdSplit L I (extAlgMap (semiInr L I) a)) = _
        rw [ha]
        change (ExteriorAlgebra.ι ℂ (0 : L) * 1) ⊗ₜ[ℂ] a +
            extParity L 1 ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ y * a) = _
        simp
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω η =>
      rw [extProdMul_tmul]
      induction ω using CliffordAlgebra.left_induction with
      | algebraMap r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
          hinr, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
      | add a b ha hb =>
        rw [map_add, add_mul, map_add, ha, hb, TensorProduct.add_tmul]
      | ι_mul a x ha =>
        change extProdSplit L I (extAlgMap (semiInl L I) (ExteriorAlgebra.ι ℂ x * a) *
            extAlgMap (semiInr L I) η) = _
        rw [map_mul (extAlgMap (semiInl L I)), extAlgMap_ι, mul_assoc, extProdSplit,
          CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
        change extProdSplitStep L I (semiInl L I x)
            (extProdSplit L I (extAlgMap (semiInl L I) a * extAlgMap (semiInr L I) η)) = _
        rw [ha]
        change (ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] η +
            extParity L a ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ (0 : I) * η) = _
        simp
  right_inv z := by
    have hswap : ∀ (a : I) (ω : ExteriorAlgebra ℂ L),
        ExteriorAlgebra.ι ℂ (semiInr L I a) * extAlgMap (semiInl L I) ω =
          extAlgMap (semiInl L I) (extParity L ω) * ExteriorAlgebra.ι ℂ (semiInr L I a) := by
      intro a ω
      induction ω using CliffordAlgebra.left_induction with
      | algebraMap r =>
        rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
          mul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul]
      | add u v hu hv =>
        simp only [map_add, mul_add, add_mul, hu, hv]
      | ι_mul u x hu =>
        change ExteriorAlgebra.ι ℂ (semiInr L I a) *
            extAlgMap (semiInl L I) (ExteriorAlgebra.ι ℂ x * u) = _
        rw [map_mul, extAlgMap_ι, map_mul, extParity_ι, map_mul, map_neg, extAlgMap_ι]
        have hanti := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (semiInr L I a) (semiInl L I x)
        have hcomm : ExteriorAlgebra.ι ℂ (semiInr L I a) * ExteriorAlgebra.ι ℂ (semiInl L I x) =
            -(ExteriorAlgebra.ι ℂ (semiInl L I x) * ExteriorAlgebra.ι ℂ (semiInr L I a)) :=
          eq_neg_of_add_eq_zero_left hanti
        rw [← mul_assoc, hcomm, neg_mul, mul_assoc, hu, ← mul_assoc, neg_mul, neg_mul]
    have hstep : ∀ (s : SemiProd L I) (t : ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I),
        extProdMul L I (extProdSplitStep L I s t) = ExteriorAlgebra.ι ℂ s * extProdMul L I t := by
      intro s t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, mul_add]
      | tmul ω η =>
        change extProdMul L I ((ExteriorAlgebra.ι ℂ s.fst * ω) ⊗ₜ[ℂ] η +
            extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ s.snd * η)) =
          ExteriorAlgebra.ι ℂ s * (extAlgMap (semiInl L I) ω * extAlgMap (semiInr L I) η)
        rw [map_add, extProdMul_tmul, extProdMul_tmul, map_mul, extAlgMap_ι, map_mul, extAlgMap_ι,
          ← mul_assoc (extAlgMap (semiInl L I) (extParity L ω)), ← hswap s.snd ω,
          mul_assoc, mul_assoc, ← add_mul, ← map_add]
        have hs : semiInl L I s.fst + semiInr L I s.snd = s := by
          cases s with | mk a b =>
          show SemiProd.mk (a + 0) (0 + b) = SemiProd.mk a b
          simp
        rw [hs]
    induction z using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [extProdSplit, CliffordAlgebra.foldr_algebraMap, map_smul, extProdMul_tmul,
        map_one, map_one, mul_one, Algebra.algebraMap_eq_smul_one]
    | add a b ha hb => simp only [map_add, ha, hb]
    | ι_mul a s ha =>
      change extProdMul L I (extProdSplit L I (ExteriorAlgebra.ι ℂ s * a)) = _
      rw [extProdSplit, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
      change extProdMul L I (extProdSplitStep L I s (extProdSplit L I a)) = _
      rw [hstep, ha]

/-- Action of `x : L` on `ExteriorAlgebra ℂ I` induced by `extAd (SemiProd L I) (semiInl L I x)` agrees
with `instLieModuleExtPow L I q` on `ExtPow I q`. -/
private lemma extAd_semiInl_inr {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (x : L) (q : ℕ) (η : ExtPow I q) :
    extAd (SemiProd L I) (semiInl L I x) (extAlgMap (semiInr L I) η.val.1) =
      extAlgMap (semiInr L I) ⁅x, η⁆.val.1 := by
  have hsub : ∀ a : ExteriorAlgebra ℂ I, ∀ ha : a ∈ ⋀[ℂ]^q I,
      extAd (SemiProd L I) (semiInl L I x) (extAlgMap (semiInr L I) a) =
        extAlgMap (semiInr L I) ⁅x, ExtPow.mk ⟨a, ha⟩⁆.val.1 := by
    intro a ha
    have ha' : a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := I) q)) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ha
    induction ha' using Submodule.span_induction with
    | zero =>
      change extAd _ _ (extAlgMap _ 0) = extAlgMap _ (⁅x, (0 : ExtPow I q)⁆.val : ExteriorAlgebra ℂ I)
      rw [map_zero, map_zero, lie_zero]
      change 0 = extAlgMap _ 0
      rw [map_zero]
    | add u v hu hv ihu ihv =>
      have hu' : u ∈ ⋀[ℂ]^q I := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hv' : v ∈ ⋀[ℂ]^q I := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hsum : ExtPow.mk ⟨u + v, ha⟩ = ExtPow.mk ⟨u, hu'⟩ + ExtPow.mk ⟨v, hv'⟩ := rfl
      rw [hsum, lie_add]
      change extAd _ _ (extAlgMap _ (u + v)) =
        extAlgMap _ (⁅x, ExtPow.mk ⟨u, hu'⟩⁆.val.1 + ⁅x, ExtPow.mk ⟨v, hv'⟩⁆.val.1)
      rw [map_add, map_add, map_add, ihu hu', ihv hv']
    | smul c u hu ihu =>
      have hu' : u ∈ ⋀[ℂ]^q I := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hsm : ExtPow.mk ⟨c • u, ha⟩ = c • ExtPow.mk ⟨u, hu'⟩ := rfl
      rw [hsm, lie_smul]
      change extAd _ _ (extAlgMap _ (c • u)) = extAlgMap _ (c • ⁅x, ExtPow.mk ⟨u, hu'⟩⁆.val.1)
      rw [map_smul, map_smul, map_smul, ihu hu']
    | mem u hu =>
      rcases hu with ⟨v, rfl⟩
      rw [extAlgMap_ιMulti, extAd_ιMulti]
      have hval : (⁅x, ExtPow.mk ⟨ExteriorAlgebra.ιMulti ℂ q v, ha⟩⁆.val : ExteriorAlgebra ℂ I) =
          ∑ i : Fin q, ExteriorAlgebra.ιMulti ℂ q (Function.update v i ⁅x, v i⁆) := by
        have hmk : ExtPow.mk ⟨ExteriorAlgebra.ιMulti ℂ q v, ha⟩ =
            ExtPow.mk (exteriorPower.ιMulti ℂ q v) := rfl
        rw [hmk]
        change (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L I q x)
          (exteriorPower.ιMulti ℂ q v) : ExteriorAlgebra ℂ I) = _
        simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, extPowerLieActionAlt,
          AlternatingMap.coe_mk, MultilinearMap.coe_mk, AddSubmonoidClass.coe_finsetSum,
          exteriorPower.ιMulti_apply_coe]
      rw [hval, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [extAlgMap_ιMulti]
      congr 1; ext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, Function.comp_apply]
        show SemiProd.mk ⁅x, (0 : L)⁆ (⁅x, v j⁆ - ⁅(0 : L), (0 : I)⁆) = SemiProd.mk 0 ⁅x, v j⁆
        simp
      · simp [Function.update_of_ne hj]
  exact hsub η.val.1 η.val.2

private lemma extAd_semiInl_inl {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (x : L) (ω : ExteriorAlgebra ℂ L) :
    extAd (SemiProd L I) (semiInl L I x) (extAlgMap (semiInl L I) ω) =
      extAlgMap (semiInl L I) (extAd L x ω) := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => simp [extAd_algebraMap]
  | add a b ha hb => simp only [map_add, ha, hb]
  | ι_mul a y ha =>
    change extAd _ _ (extAlgMap (semiInl L I) (ExteriorAlgebra.ι ℂ y * a)) =
      extAlgMap (semiInl L I) (extAd L x (ExteriorAlgebra.ι ℂ y * a))
    rw [map_mul, extAlgMap_ι, extAd_ι_mul, extAd_ι_mul, map_add, map_mul, map_mul, extAlgMap_ι,
      extAlgMap_ι, ha]
    have hbr : ⁅semiInl L I x, semiInl L I y⁆ = semiInl L I ⁅x, y⁆ := by
      show SemiProd.mk ⁅x, y⁆ (⁅x, (0 : I)⁆ - ⁅y, (0 : I)⁆) = SemiProd.mk ⁅x, y⁆ 0
      simp
    rw [hbr]

/-- Key chain-complex identity: `ceDiffTotal (SemiProd L I) ℂ` on `(inl ω * inr η) ⊗ 1` matches
`ceDiffTotal L (ExtPow I q)` on `ω ⊗ η`! -/
private lemma ceDiffTotal_semiProd_tmul {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (q : ℕ) (ω : ExteriorAlgebra ℂ L) (η : ExtPow I q) :
    ceDiffTotal (SemiProd L I) ℂ ((extProdMul L I (ω ⊗ₜ[ℂ] η.val.1)) ⊗ₜ[ℂ] (1 : ℂ)) =
      LinearMap.rTensor ℂ (extProdMul L I)
        (((LinearMap.lTensor (ExteriorAlgebra ℂ L)
            ((⋀[ℂ]^q I).subtype.comp (ExtPow.linearEquiv I q).toLinearMap))
          (ceDiffTotal L (ExtPow I q) (ω ⊗ₜ[ℂ] η))) ⊗ₜ[ℂ] (1 : ℂ)) := by
  -- First, `ceDiffTotal (SemiProd L I) ℂ ((extAlgMap (semiInr L I) a) ⊗ₜ 1) = 0` for all `a`!
  have hzero_inr : ∀ a : ExteriorAlgebra ℂ I,
      ceDiffTotal (SemiProd L I) ℂ (extAlgMap (semiInr L I) a ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
    have had0 : ∀ (y : I) (b : ExteriorAlgebra ℂ I),
        extAd (SemiProd L I) (semiInr L I y) (extAlgMap (semiInr L I) b) = 0 := by
      intro y b
      induction b using CliffordAlgebra.left_induction with
      | algebraMap r => simp [extAd_algebraMap]
      | add u v hu hv => simp only [map_add, hu, hv, add_zero]
      | ι_mul u z hu =>
        change extAd _ _ (extAlgMap (semiInr L I) (ExteriorAlgebra.ι ℂ z * u)) = 0
        rw [map_mul, extAlgMap_ι, extAd_ι_mul, hu, mul_zero, add_zero]
        have hbr : ⁅semiInr L I y, semiInr L I z⁆ = 0 := by
          show SemiProd.mk ⁅(0 : L), (0 : L)⁆ (⁅(0 : L), z⁆ - ⁅(0 : L), y⁆) = ⟨0, 0⟩; simp
        rw [hbr, map_zero, zero_mul]
    intro a
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [AlgHom.commutes, ceDiffTotal_algebraMap_tmul]
    | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv, add_zero]
    | ι_mul u y hu =>
      change ceDiffTotal (SemiProd L I) ℂ
        ((extAlgMap (semiInr L I) (ExteriorAlgebra.ι ℂ y * u)) ⊗ₜ[ℂ] (1 : ℂ)) = 0
      rw [map_mul, extAlgMap_ι, ceDiffTotal_ι_mul_tmul, hu, map_zero, sub_zero, had0,
        TensorProduct.zero_tmul, add_zero]
      have hbr : ⁅semiInr L I y, (1 : ℂ)⁆ = 0 := rfl
      rw [hbr, TensorProduct.tmul_zero]
  -- Helper: `rTensor ℂ (extProdMul L I) ((lTensor _ incl (ceMulLeft x t)) ⊗ₜ 1)` commutes with `ceMulLeft (semiInl x)`!
  let inclQ : ExtPow I q →ₗ[ℂ] ExteriorAlgebra ℂ I :=
    (⋀[ℂ]^q I).subtype.comp (ExtPow.linearEquiv I q).toLinearMap
  let Φ : (ExteriorAlgebra ℂ L ⊗[ℂ] ExtPow I q) →ₗ[ℂ] (ExteriorAlgebra ℂ (SemiProd L I) ⊗[ℂ] ℂ) :=
    (TensorProduct.rid ℂ (ExteriorAlgebra ℂ (SemiProd L I))).symm.toLinearMap.comp <|
      (extProdMul L I).comp (LinearMap.lTensor (ExteriorAlgebra ℂ L) inclQ)
  have hΦ_tmul : ∀ a b, Φ (a ⊗ₜ[ℂ] b) = (extProdMul L I (a ⊗ₜ[ℂ] b.val.1)) ⊗ₜ[ℂ] (1 : ℂ) := fun _ _ => rfl
  have hΦ_mul : ∀ (x : L) (t : ExteriorAlgebra ℂ L ⊗[ℂ] ExtPow I q),
      Φ (LinearMap.rTensor (ExtPow I q) (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) =
      LinearMap.rTensor ℂ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (semiInl L I x))) (Φ t) := by
    intro x t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, hΦ_tmul, extProdMul_tmul,
        map_mul, extAlgMap_ι, mul_assoc]
  suffices h : ceDiffTotal (SemiProd L I) ℂ (Φ (ω ⊗ₜ[ℂ] η)) = Φ (ceDiffTotal L (ExtPow I q) (ω ⊗ₜ[ℂ] η)) from h
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [hΦ_tmul, ceDiffTotal_algebraMap_tmul, map_zero, extProdMul_tmul, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← TensorProduct.smul_tmul',
      map_smul, hzero_inr, smul_zero]
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | ι_mul a x ha =>
    change ceDiffTotal (SemiProd L I) ℂ (Φ ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] η)) =
      Φ (ceDiffTotal L (ExtPow I q) ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] η))
    rw [hΦ_tmul, extProdMul_tmul, map_mul, extAlgMap_ι, mul_assoc, ceDiffTotal_ι_mul_tmul]
    have hbr0 : ⁅semiInl L I x, (1 : ℂ)⁆ = 0 := rfl
    rw [hbr0, TensorProduct.tmul_zero, zero_sub, extAd_mul, extAd_semiInl_inl, extAd_semiInl_inr,
      TensorProduct.add_tmul]
    change -(LinearMap.rTensor ℂ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (semiInl L I x)))
        (ceDiffTotal (SemiProd L I) ℂ (Φ (a ⊗ₜ[ℂ] η)))) +
      (Φ (extAd L x a ⊗ₜ[ℂ] η) + Φ (a ⊗ₜ[ℂ] ⁅x, η⁆)) = _
    rw [ha, ← hΦ_mul, ceDiffTotal_ι_mul_tmul, map_add, map_sub]
    abel

private noncomputable def extPowCast {V : Type*} [AddCommGroup V] [Module ℂ V] {m₁ m₂ : ℕ}
    (h : m₁ = m₂) : ExtPow V m₁ ≃ₗ[ℂ] ExtPow V m₂ := by
  subst h; exact LinearEquiv.refl ℂ _

private noncomputable def lieHomologyCast {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] {m₁ m₂ : ℕ}
    (h : m₁ = m₂) : LieHomology L M m₁ ≃ₗ[ℂ] LieHomology L M m₂ := by
  subst h; exact LinearEquiv.refl ℂ _

private noncomputable def semiProdToProd (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (k : ℕ) :
    (ExtPow (SemiProd L I) k ⊗[ℂ] ℂ) →ₗ[ℂ]
      (∀ q : Fin (k + 1), ExtPow L (k - q.1) ⊗[ℂ] ExtPow I q.1) where
  toFun z q :=
    (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
      (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ (SemiProd L I))
        (ceChainIncl (SemiProd L I) ℂ k z)))
  map_add' a b := by
    ext q
    change (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
        (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ (SemiProd L I))
          (ceChainIncl (SemiProd L I) ℂ k (a + b)))) = _ + _
    simp only [map_add]
  map_smul' c a := by
    ext q
    change (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
        (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ (SemiProd L I))
          (ceChainIncl (SemiProd L I) ℂ k (c • a)))) = c • _
    simp only [map_smul]

private noncomputable def semiProdFromProdComp (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (k : ℕ) (q : Fin (k + 1)) :
    (ExtPow L (k - q.1) ⊗[ℂ] ExtPow I q.1) →ₗ[ℂ] (ExtPow (SemiProd L I) k ⊗[ℂ] ℂ) :=
  (TensorProduct.rid ℂ (ExtPow (SemiProd L I) k)).symm.toLinearMap.comp <|
    (extProj (SemiProd L I) k).comp <|
      (extProdMul L I).comp <|
        TensorProduct.map
          ((⋀[ℂ]^(k - q.1) L).subtype.comp (ExtPow.linearEquiv L (k - q.1)).toLinearMap)
          ((⋀[ℂ]^q.1 I).subtype.comp (ExtPow.linearEquiv I q.1).toLinearMap)

private noncomputable def semiProdFromProd (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (k : ℕ) :
    (∀ q : Fin (k + 1), ExtPow L (k - q.1) ⊗[ℂ] ExtPow I q.1) →ₗ[ℂ]
      (ExtPow (SemiProd L I) k ⊗[ℂ] ℂ) where
  toFun f := ∑ q : Fin (k + 1), semiProdFromProdComp L I k q (f q)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => map_add (semiProdFromProdComp L I k q) (f q) (g q)
  map_smul' c f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul (semiProdFromProdComp L I k q) c (f q)

private lemma semiProd_mul_mem {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    {p q : ℕ} {ω : ExteriorAlgebra ℂ L} {η : ExteriorAlgebra ℂ I}
    (hω : ω ∈ ⋀[ℂ]^p L) (hη : η ∈ ⋀[ℂ]^q I) :
    extProdMul L I (ω ⊗ₜ[ℂ] η) ∈ ⋀[ℂ]^(p + q) (SemiProd L I) := by
  rw [extProdMul_tmul]
  exact SetLike.mul_mem_graded (extAlgMap_mem_exteriorPower (semiInl L I) hω)
    (extAlgMap_mem_exteriorPower (semiInr L I) hη)

private lemma semiProdFromIncl {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (k : ℕ) (q : Fin (k + 1)) (ω : ExtPow L (k - q.1)) (η : ExtPow I q.1) :
    ceChainIncl (SemiProd L I) ℂ k (semiProdFromProdComp L I k q (ω ⊗ₜ[ℂ] η)) =
      (extProdMul L I (ω.val.1 ⊗ₜ[ℂ] η.val.1)) ⊗ₜ[ℂ] (1 : ℂ) := by
  have hmem : extProdMul L I (ω.val.1 ⊗ₜ[ℂ] η.val.1) ∈ ⋀[ℂ]^k (SemiProd L I) := by
    have h := semiProd_mul_mem ω.val.2 η.val.2
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ q.2)] at h
  have hpr : extProj (SemiProd L I) k (extProdMul L I (ω.val.1 ⊗ₜ[ℂ] η.val.1)) = ExtPow.mk ⟨_, hmem⟩ :=
    extProj_comp_subtype k (ExtPow.mk ⟨_, hmem⟩)
  change (extProj (SemiProd L I) k (extProdMul L I (ω.val.1 ⊗ₜ[ℂ] η.val.1))).val.1 ⊗ₜ[ℂ] (1 : ℂ) = _
  rw [hpr]

private lemma semiProdToFrom {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (k : ℕ)
    (f : ∀ q : Fin (k + 1), ExtPow L (k - q.1) ⊗[ℂ] ExtPow I q.1) :
    semiProdToProd L I k (semiProdFromProd L I k f) = f := by
  ext q
  change (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
      (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ (SemiProd L I))
        (ceChainIncl (SemiProd L I) ℂ k (∑ q' : Fin (k + 1), semiProdFromProdComp L I k q' (f q'))))) = f q
  rw [map_sum, map_sum, map_sum, map_sum]
  rw [Finset.sum_eq_single q]
  · induction f q using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω η =>
      rw [semiProdFromIncl, TensorProduct.rid_tmul, one_smul]
      have hinv : extProdSplit L I (extProdMul L I (ω.val.1 ⊗ₜ[ℂ] η.val.1)) =
          ω.val.1 ⊗ₜ[ℂ] η.val.1 := (extProdEquiv L I).left_inv (ω.val.1 ⊗ₜ[ℂ] η.val.1)
      rw [hinv, TensorProduct.map_tmul, extProj_comp_subtype, extProj_comp_subtype]
  · intro q' _ hq'
    induction f q' using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul ω η =>
      rw [semiProdFromIncl, TensorProduct.rid_tmul, one_smul]
      have hinv : extProdSplit L I (extProdMul L I (ω.val.1 ⊗ₜ[ℂ] η.val.1)) =
          ω.val.1 ⊗ₜ[ℂ] η.val.1 := (extProdEquiv L I).left_inv (ω.val.1 ⊗ₜ[ℂ] η.val.1)
      rw [hinv, TensorProduct.map_tmul,
        extProj_of_ne (by intro h; exact hq' (Fin.ext h.symm)) η.val.2,
        TensorProduct.tmul_zero]
  · intro hq; exact absurd (Finset.mem_univ q) hq

private lemma semiProdSplitMem {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (k : ℕ) (u : ExteriorAlgebra ℂ (SemiProd L I)) (hu : u ∈ ⋀[ℂ]^k (SemiProd L I)) :
    extProdSplit L I u =
      ∑ q : Fin (k + 1),
        (TensorProduct.map
          ((⋀[ℂ]^(k - q.1) L).subtype.comp (ExtPow.linearEquiv L (k - q.1)).toLinearMap)
          ((⋀[ℂ]^q.1 I).subtype.comp (ExtPow.linearEquiv I q.1).toLinearMap))
          ((TensorProduct.map (extProj L (k - q.1)) (extProj I q.1)) (extProdSplit L I u)) := by
  let S := SemiProd L I
  have hspan : u ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := S) k)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact hu
  clear hu
  let T : Submodule ℂ (ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I) :=
    Submodule.span ℂ {t | ∃ (q : Fin (k + 1)) (ω : ExteriorAlgebra ℂ L) (η : ExteriorAlgebra ℂ I),
      ω ∈ ⋀[ℂ]^(k - q.1) L ∧ η ∈ ⋀[ℂ]^q.1 I ∧ t = ω ⊗ₜ[ℂ] η}
  have hT_id : ∀ t ∈ T, t = ∑ q : Fin (k + 1),
      (TensorProduct.map
        ((⋀[ℂ]^(k - q.1) L).subtype.comp (ExtPow.linearEquiv L (k - q.1)).toLinearMap)
        ((⋀[ℂ]^q.1 I).subtype.comp (ExtPow.linearEquiv I q.1).toLinearMap))
        ((TensorProduct.map (extProj L (k - q.1)) (extProj I q.1)) t) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, Finset.sum_add_distrib]; rw [← ha, ← hb]
    | smul c a _ ha =>
      simp only [map_smul, ← Finset.smul_sum]; rw [← ha]
    | mem a ha =>
      rcases ha with ⟨q₀, ω, η, hω, hη, rfl⟩
      rw [Finset.sum_eq_single q₀]
      · simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Submodule.coe_subtype]
        have hp1 : (extProj L (k - q₀.1) ω).val.1 = ω := by
          rw [extProj_comp_subtype (k - q₀.1) (ExtPow.mk ⟨ω, hω⟩)]
        have hp2 : (extProj I q₀.1 η).val.1 = η := by
          rw [extProj_comp_subtype q₀.1 (ExtPow.mk ⟨η, hη⟩)]
        change ω ⊗ₜ[ℂ] η = (extProj L (k - q₀.1) ω).val.1 ⊗ₜ[ℂ] (extProj I q₀.1 η).val.1
        rw [hp1, hp2]
      · intro q' _ hq'
        simp only [TensorProduct.map_tmul,
          extProj_of_ne (by intro h; exact hq' (Fin.ext h)) hη,
          TensorProduct.tmul_zero, map_zero]
      · intro hq; exact absurd (Finset.mem_univ q₀) hq
  have hmemT : ∀ (m : ℕ) (v : Fin m → S),
      extProdSplit L I (ExteriorAlgebra.ιMulti ℂ m v) ∈
        Submodule.span ℂ {t | ∃ (q : Fin (m + 1)) (ω : ExteriorAlgebra ℂ L) (η : ExteriorAlgebra ℂ I),
          ω ∈ ⋀[ℂ]^(m - q.1) L ∧ η ∈ ⋀[ℂ]^q.1 I ∧ t = ω ⊗ₜ[ℂ] η} := by
    intro m
    induction m with
    | zero =>
      intro v
      rw [ExteriorAlgebra.ιMulti_zero_apply, extProdSplit, CliffordAlgebra.foldr_one]
      refine Submodule.subset_span ⟨0, 1, 1, one_mem_exteriorPower_zero, ?_, rfl⟩
      rw [← ExteriorAlgebra.ιMulti_zero_apply (R := ℂ) (M := I) Fin.elim0]
      exact ExteriorAlgebra.ιMulti_range ℂ 0 ⟨_, rfl⟩
    | succ m ih =>
      intro v
      rw [ExteriorAlgebra.ιMulti_succ_apply, extProdSplit, CliffordAlgebra.foldr_mul,
        CliffordAlgebra.foldr_ι]
      change extProdSplitStep L I (v 0) (extProdSplit L I (ExteriorAlgebra.ιMulti ℂ m (Matrix.vecTail v))) ∈ _
      have hstep_mem : ∀ prev : ExteriorAlgebra ℂ L ⊗[ℂ] ExteriorAlgebra ℂ I,
          prev ∈ Submodule.span ℂ {t | ∃ (q : Fin (m + 1)) (ω : ExteriorAlgebra ℂ L) (η : ExteriorAlgebra ℂ I),
            ω ∈ ⋀[ℂ]^(m - q.1) L ∧ η ∈ ⋀[ℂ]^q.1 I ∧ t = ω ⊗ₜ[ℂ] η} →
          extProdSplitStep L I (v 0) prev ∈
            Submodule.span ℂ {t | ∃ (q : Fin (m + 1 + 1)) (ω : ExteriorAlgebra ℂ L) (η : ExteriorAlgebra ℂ I),
              ω ∈ ⋀[ℂ]^(m + 1 - q.1) L ∧ η ∈ ⋀[ℂ]^q.1 I ∧ t = ω ⊗ₜ[ℂ] η} := by
        intro prev hprev
        induction hprev using Submodule.span_induction with
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
        | mem a ha =>
          rcases ha with ⟨q, ω, η, hω, hη, rfl⟩
          change (ExteriorAlgebra.ι ℂ (v 0).fst * ω) ⊗ₜ[ℂ] η +
              extParity L ω ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ (v 0).snd * η) ∈ _
          refine Submodule.add_mem _ ?_ ?_
          · refine Submodule.subset_span ⟨q.castSucc, ExteriorAlgebra.ι ℂ (v 0).fst * ω, η, ?_, hη, rfl⟩
            have hι : ExteriorAlgebra.ι ℂ (v 0).fst ∈ ⋀[ℂ]^1 L := by
              rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
            have hm := SetLike.mul_mem_graded hι hω
            have hsub : 1 + (m - q.1) = m + 1 - q.1 := by omega
            rwa [hsub] at hm
          · refine Submodule.subset_span ⟨q.succ, extParity L ω, ExteriorAlgebra.ι ℂ (v 0).snd * η, ?_, ?_, rfl⟩
            · have hpar : extParity L ω ∈ ⋀[ℂ]^(m - q.1) L := by
                have hpeq : extParity L = extAlgMap (-LinearMap.id : L →ₗ[ℂ] L) := by
                  apply ExteriorAlgebra.hom_ext; apply LinearMap.ext; intro x; simp [extParity, extAlgMap]
                rw [hpeq]; exact extAlgMap_mem_exteriorPower _ hω
              simpa [Nat.succ_sub_succ_eq_sub] using hpar
            · have hι : ExteriorAlgebra.ι ℂ (v 0).snd ∈ ⋀[ℂ]^1 I := by
                rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
              have hm := SetLike.mul_mem_graded hι hη
              rwa [add_comm] at hm
      exact hstep_mem _ (ih (Matrix.vecTail v))
  have huT : extProdSplit L I u ∈ T := by
    induction hspan using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha => rcases ha with ⟨v, rfl⟩; exact hmemT k v
  exact hT_id _ huT

private lemma semiProdFromTo {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (k : ℕ)
    (z : ExtPow (SemiProd L I) k ⊗[ℂ] ℂ) :
    semiProdFromProd L I k (semiProdToProd L I k z) = z := by
  let S := SemiProd L I
  apply ceChainIncl_injective k
  apply (TensorProduct.rid ℂ (ExteriorAlgebra ℂ S)).injective
  apply (extProdEquiv L I).symm.injective
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω r =>
    change extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ S)
        (ceChainIncl S ℂ k (∑ q : Fin (k + 1), semiProdFromProdComp L I k q (semiProdToProd L I k (ω ⊗ₜ[ℂ] r) q)))) =
      extProdSplit L I (r • ω.val.1)
    rw [map_sum, map_sum, map_sum]
    have hterm : ∀ q : Fin (k + 1),
        extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ S)
          (ceChainIncl S ℂ k (semiProdFromProdComp L I k q (semiProdToProd L I k (ω ⊗ₜ[ℂ] r) q)))) =
        (TensorProduct.map
          ((⋀[ℂ]^(k - q.1) L).subtype.comp (ExtPow.linearEquiv L (k - q.1)).toLinearMap)
          ((⋀[ℂ]^q.1 I).subtype.comp (ExtPow.linearEquiv I q.1).toLinearMap))
          (semiProdToProd L I k (ω ⊗ₜ[ℂ] r) q) := by
      intro q
      induction semiProdToProd L I k (ω ⊗ₜ[ℂ] r) q using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul α β =>
        rw [semiProdFromIncl, TensorProduct.rid_tmul, one_smul]
        exact (extProdEquiv L I).left_inv (α.val.1 ⊗ₜ[ℂ] β.val.1)
    simp_rw [hterm]
    have hsm : r • ω.val.1 ∈ ⋀[ℂ]^k S := Submodule.smul_mem _ r ω.val.2
    exact (semiProdSplitMem k (r • ω.val.1) hsm).symm

private lemma semiProdDiffComp {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I]
    (k : ℕ) (f : ∀ q : Fin (k + 2), ExtPow L ((k + 1) - q.1) ⊗[ℂ] ExtPow I q.1)
    (q : Fin (k + 1)) :
    semiProdToProd L I k (ceDiff (SemiProd L I) ℂ (k + 1) (semiProdFromProd L I (k + 1) f)) q =
      ceDiff L (ExtPow I q.1) (k - q.1 + 1)
        (LinearMap.rTensor (ExtPow I q.1)
          (extPowCast (Nat.succ_sub (Nat.le_of_lt_succ q.2))).toLinearMap (f q.castSucc)) := by
  let S := SemiProd L I
  change (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
      (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ S)
        (ceChainIncl S ℂ k (ceDiff S ℂ (k + 1) (∑ q' : Fin (k + 2), semiProdFromProdComp L I (k + 1) q' (f q')))))) = _
  rw [ceChainIncl_ceDiff, map_sum, map_sum, map_sum, map_sum, map_sum]
  have hq_eq : ∀ t : ExtPow L ((k + 1) - q.castSucc.1) ⊗[ℂ] ExtPow I q.castSucc.1,
      (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
        (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ S)
          (ceDiffTotal S ℂ (ceChainIncl S ℂ (k + 1) (semiProdFromProdComp L I (k + 1) q.castSucc t))))) =
      ceDiff L (ExtPow I q.1) (k - q.1 + 1)
        (LinearMap.rTensor (ExtPow I q.1)
          (extPowCast (Nat.succ_sub (Nat.le_of_lt_succ q.2))).toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω η =>
      rw [semiProdFromIncl, ceDiffTotal_semiProd_tmul]
      simp only [LinearMap.rTensor_tmul, TensorProduct.rid_tmul, one_smul]
      change (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
          ((extProdEquiv L I).symm ((extProdEquiv L I)
            ((LinearMap.lTensor (ExteriorAlgebra ℂ L)
              ((⋀[ℂ]^q.castSucc.1 I).subtype.comp (ExtPow.linearEquiv I q.castSucc.1).toLinearMap))
              (ceDiffTotal L (ExtPow I q.castSucc.1) (ω.val.1 ⊗ₜ[ℂ] η))))) = _
      rw [(extProdEquiv L I).symm_apply_apply]
      have hcomp_proj : ∀ u : ExteriorAlgebra ℂ L ⊗[ℂ] ExtPow I q.1,
          (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
            ((LinearMap.lTensor (ExteriorAlgebra ℂ L)
              ((⋀[ℂ]^q.1 I).subtype.comp (ExtPow.linearEquiv I q.1).toLinearMap)) u) =
          LinearMap.rTensor (ExtPow I q.1) (extProj L (k - q.1)) u := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul α β =>
          change extProj L (k - q.1) α ⊗ₜ[ℂ] extProj I q.1 β.val.1 =
            extProj L (k - q.1) α ⊗ₜ[ℂ] β
          rw [extProj_comp_subtype]
      change (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
          ((LinearMap.lTensor (ExteriorAlgebra ℂ L)
            ((⋀[ℂ]^q.1 I).subtype.comp (ExtPow.linearEquiv I q.1).toLinearMap))
            (ceDiffTotal L (ExtPow I q.1) (ω.val.1 ⊗ₜ[ℂ] η))) = _
      rw [hcomp_proj]
      have hsub_pos : (k + 1) - q.1 = (k - q.1) + 1 := Nat.succ_sub (Nat.le_of_lt_succ q.2)
      have hval : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (α : ExtPow L m₁), (extPowCast hm α).val.1 = α.val.1 := by
        rintro _ _ rfl _; rfl
      change LinearMap.rTensor (ExtPow I q.1) (extProj L (k - q.1))
          (ceDiffTotal L (ExtPow I q.1) (ω.val.1 ⊗ₜ[ℂ] η)) =
        LinearMap.rTensor (ExtPow I q.1) (extProj L (k - q.1))
          (ceDiffTotal L (ExtPow I q.1) ((extPowCast hsub_pos ω).val.1 ⊗ₜ[ℂ] η))
      rw [hval hsub_pos ω]
  have hq_ne : ∀ (q' : Fin (k + 2)), q' ≠ q.castSucc →
      ∀ t : ExtPow L ((k + 1) - q'.1) ⊗[ℂ] ExtPow I q'.1,
      (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
        (extProdSplit L I (TensorProduct.rid ℂ (ExteriorAlgebra ℂ S)
          (ceDiffTotal S ℂ (ceChainIncl S ℂ (k + 1) (semiProdFromProdComp L I (k + 1) q' t))))) = 0 := by
    intro q' hqq t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul ω η =>
      rw [semiProdFromIncl, ceDiffTotal_semiProd_tmul]
      simp only [LinearMap.rTensor_tmul, TensorProduct.rid_tmul, one_smul]
      have hinv : extProdSplit L I (extProdMul L I
          ((LinearMap.lTensor (ExteriorAlgebra ℂ L)
            ((⋀[ℂ]^q'.1 I).subtype.comp (ExtPow.linearEquiv I q'.1).toLinearMap))
            (ceDiffTotal L (ExtPow I q'.1) (ω.val.1 ⊗ₜ[ℂ] η)))) =
          (LinearMap.lTensor (ExteriorAlgebra ℂ L)
            ((⋀[ℂ]^q'.1 I).subtype.comp (ExtPow.linearEquiv I q'.1).toLinearMap))
            (ceDiffTotal L (ExtPow I q'.1) (ω.val.1 ⊗ₜ[ℂ] η)) :=
        (extProdEquiv L I).left_inv _
      rw [hinv]
      have hcomp_zero : ∀ u : ExteriorAlgebra ℂ L ⊗[ℂ] ExtPow I q'.1,
          (TensorProduct.map (extProj L (k - q.1)) (extProj I q.1))
            ((LinearMap.lTensor (ExteriorAlgebra ℂ L)
              ((⋀[ℂ]^q'.1 I).subtype.comp (ExtPow.linearEquiv I q'.1).toLinearMap)) u) = 0 := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | tmul α β =>
          change extProj L (k - q.1) α ⊗ₜ[ℂ] extProj I q.1 β.val.1 = 0
          have hne : q.1 ≠ q'.1 := fun h => hqq (Fin.ext h.symm)
          rw [extProj_of_ne hne β.val.2, TensorProduct.tmul_zero]
      exact hcomp_zero _
  rw [Finset.sum_eq_single q.castSucc]
  · exact hq_eq (f q.castSucc)
  · intro q' _ hne; exact hq_ne q' hne (f q')
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma semiProdKerIff {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (n : ℕ)
    (z : ExtPow (SemiProd L I) n ⊗[ℂ] ℂ) :
    ceDiff (SemiProd L I) ℂ n z = 0 ↔
      ∀ q : Fin (n + 1), ceDiff L (ExtPow I q.1) (n - q.1) (semiProdToProd L I n z q) = 0 := by
  have hcast_zero : ∀ {q0 p₁ p₂ : ℕ} (h : p₁ = p₂) (u : ExtPow L p₁ ⊗[ℂ] ExtPow I q0),
      ceDiff L (ExtPow I q0) p₁ u = 0 ↔
        ceDiff L (ExtPow I q0) p₂ (LinearMap.rTensor (ExtPow I q0) (extPowCast h).toLinearMap u) = 0 := by
    rintro _ _ _ rfl u; simp [extPowCast]
  cases n with
  | zero =>
    simp only [ceDiff, LinearMap.zero_apply, true_iff]
    intro q; fin_cases q; rfl
  | succ m =>
    constructor
    · intro hz q
      have hcomp := semiProdDiffComp m (semiProdToProd L I (m + 1) z)
      rw [semiProdFromTo (m + 1) z, hz, map_zero] at hcomp
      by_cases hlast : q = Fin.last (m + 1)
      · subst hlast
        exact (hcast_zero (Nat.sub_self (m + 1)) (semiProdToProd L I (m + 1) z (Fin.last (m + 1)))).mpr rfl
      · have hlt : q.1 < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ q.2) fun h => hlast (Fin.ext h)
        let q0 : Fin (m + 1) := ⟨q.1, hlt⟩
        have hqeq : q = q0.castSucc := Fin.ext rfl
        rw [hqeq]
        exact (hcast_zero (Nat.succ_sub (Nat.le_of_lt_succ q0.2)) _).mpr (hcomp q0).symm
    · intro hq
      have hinj : Function.Injective (semiProdToProd L I m) :=
        Function.LeftInverse.injective (semiProdFromTo m)
      apply hinj
      rw [map_zero]
      ext q0
      change semiProdToProd L I m (ceDiff (SemiProd L I) ℂ (m + 1) z) q0 = 0
      rw [← semiProdFromTo (m + 1) z, semiProdDiffComp m (semiProdToProd L I (m + 1) z) q0]
      exact (hcast_zero (Nat.succ_sub (Nat.le_of_lt_succ q0.2)) _).mp (hq q0.castSucc)

private noncomputable def quotEquivOfSurjKer {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] {P : Submodule ℂ M}
    (φ : M →ₗ[ℂ] N) (hsurj : Function.Surjective φ) (hker : LinearMap.ker φ = P)
    (hcancel : ∀ u v : N, u + v = v → u = 0) :
    (M ⧸ P) ≃ₗ[ℂ] N :=
  let f : (M ⧸ P) →ₗ[ℂ] N :=
    { toFun := Quotient.lift φ (fun a b hab => by
        have hmem : a - b ∈ P := (Submodule.Quotient.eq (p := P)).mp (Quotient.sound hab)
        rw [← hker, LinearMap.mem_ker] at hmem
        have h0 : φ b + φ (a - b) = φ a := by rw [← map_add, add_sub_cancel]
        rw [hmem, add_zero] at h0; exact h0.symm)
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective P x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective P y
        rw [← Submodule.Quotient.mk_add]
        exact map_add φ a b
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective P x
        rw [← Submodule.Quotient.mk_smul]
        exact map_smul φ c a }
  LinearEquiv.ofBijective f
    ⟨fun x y hxy => by
       obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective P x
       obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective P y
       change φ a = φ b at hxy
       rw [Submodule.Quotient.eq, ← hker, LinearMap.mem_ker]
       apply hcancel (φ (a - b)) (φ b)
       rw [← map_add, sub_add_cancel, hxy],
     fun y => by
       obtain ⟨a, rfl⟩ := hsurj y
       exact ⟨Submodule.Quotient.mk a, rfl⟩⟩

private def piFin1Equiv {F : Fin 1 → Type*} [∀ q, AddCommMonoid (F q)] [∀ q, Module ℂ (F q)] :
    (∀ q : Fin 1, F q) ≃ₗ[ℂ] F 0 where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a q := (Fin.eq_zero q).symm ▸ a
  left_inv f := by ext q; rcases Fin.eq_zero q with rfl; rfl
  right_inv _ := rfl

private def piFinTwoTopEquiv {n : ℕ} {F : Fin (n + 2) → Type*}
    [∀ q, AddCommMonoid (F q)] [∀ q, Module ℂ (F q)]
    (hsub : ∀ q : Fin (n + 2), q.1 < n → Subsingleton (F q)) :
    (∀ q : Fin (n + 2), F q) ≃ₗ[ℂ] F (Fin.last (n + 1)) × F ⟨n, by omega⟩ where
  toFun f := (f (Fin.last (n + 1)), f ⟨n, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p q :=
    if h1 : q = Fin.last (n + 1) then h1 ▸ p.1
    else if h2 : q = ⟨n, by omega⟩ then h2 ▸ p.2
    else 0
  left_inv f := by
    ext q
    by_cases h1 : q = Fin.last (n + 1)
    · subst h1; simp
    · by_cases h2 : q = ⟨n, by omega⟩
      · subst h2; simp [h1]
      · simp only [dif_neg h1, dif_neg h2]
        have hlt : q.1 < n := by
          have hne1 : q.1 ≠ n + 1 := fun h => h1 (Fin.ext h)
          have hne2 : q.1 ≠ n := fun h => h2 (Fin.ext h)
          omega
        exact (hsub q hlt).elim _ _
  right_inv p := by
    have hne : (⟨n, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h => by
      have := congrArg Fin.val h; simp at this
    apply Prod.ext
    · simp
    · simp [hne]

set_option maxHeartbeats 400000 in
/-- Graded chain-level product equivalence for `SemiProd L I`:
`LieHomology (SemiProd L I) ℂ n ≃ₗ[ℂ] ∀ q : Fin (n + 1), LieHomology L (ExtPow I q.1) (n - q.1)`. -/
private noncomputable def lieHomologySemiProdEquiv (L I : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup I] [Module ℂ I] [LieRingModule L I] [LieModule ℂ L I] (n : ℕ) :
    LieHomology (SemiProd L I) ℂ n ≃ₗ[ℂ]
      (∀ q : Fin (n + 1), LieHomology L (ExtPow I q.1) (n - q.1)) := by
  let φ : LinearMap.ker (ceDiff (SemiProd L I) ℂ n) →ₗ[ℂ]
      (∀ q : Fin (n + 1), LieHomology L (ExtPow I q.1) (n - q.1)) :=
    { toFun := fun z q => Submodule.Quotient.mk ⟨semiProdToProd L I n z.1 q, (semiProdKerIff n z.1).mp z.2 q⟩
      map_add' := fun a b => by
        ext q
        change (Submodule.Quotient.mk ⟨semiProdToProd L I n (a.1 + b.1) q,
            (semiProdKerIff n (a.1 + b.1)).mp (a + b).2 q⟩ :
            LieHomology L (ExtPow I q.1) (n - q.1)) =
          Submodule.Quotient.mk ⟨semiProdToProd L I n a.1 q, (semiProdKerIff n a.1).mp a.2 q⟩ +
          Submodule.Quotient.mk ⟨semiProdToProd L I n b.1 q, (semiProdKerIff n b.1).mp b.2 q⟩
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        exact congrFun (map_add (semiProdToProd L I n) a.1 b.1) q
      map_smul' := fun c a => by
        ext q
        change (Submodule.Quotient.mk ⟨semiProdToProd L I n (c • a.1) q,
            (semiProdKerIff n (c • a.1)).mp (c • a).2 q⟩ :
            LieHomology L (ExtPow I q.1) (n - q.1)) =
          c • Submodule.Quotient.mk ⟨semiProdToProd L I n a.1 q, (semiProdKerIff n a.1).mp a.2 q⟩
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        exact congrFun (map_smul (semiProdToProd L I n) c a.1) q }
  have hsurj : Function.Surjective φ := by
    intro g
    have hex : ∀ q : Fin (n + 1), ∃ z : LinearMap.ker (ceDiff L (ExtPow I q.1) (n - q.1)),
        Submodule.Quotient.mk z = g q := fun q => Submodule.Quotient.mk_surjective _ (g q)
    choose z hz using hex
    let f : ∀ q : Fin (n + 1), ExtPow L (n - q.1) ⊗[ℂ] ExtPow I q.1 := fun q => (z q).1
    have hker : ceDiff (SemiProd L I) ℂ n (semiProdFromProd L I n f) = 0 :=
      (semiProdKerIff n (semiProdFromProd L I n f)).mpr fun q => by
        rw [semiProdToFrom n f]; exact (z q).2
    refine ⟨⟨semiProdFromProd L I n f, hker⟩, ?_⟩
    ext q
    change Submodule.Quotient.mk ⟨semiProdToProd L I n (semiProdFromProd L I n f) q, _⟩ = g q
    have heq : (⟨semiProdToProd L I n (semiProdFromProd L I n f) q,
        (semiProdKerIff n (semiProdFromProd L I n f)).mp hker q⟩ :
        LinearMap.ker (ceDiff L (ExtPow I q.1) (n - q.1))) = z q := by
      apply Subtype.ext; exact congrFun (semiProdToFrom n f) q
    rw [heq, hz q]
  have hker_φ : LinearMap.ker φ =
      (LinearMap.range (ceDiff (SemiProd L I) ℂ (n + 1))).comap
        (LinearMap.ker (ceDiff (SemiProd L I) ℂ n)).subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · intro hφ
      have hex : ∀ q : Fin (n + 1),
          ∃ w : ExtPow L (n - q.1 + 1) ⊗[ℂ] ExtPow I q.1,
            ceDiff L (ExtPow I q.1) (n - q.1 + 1) w = semiProdToProd L I n z q := by
        intro q
        have hq0 := congrFun hφ q
        change (Submodule.Quotient.mk ⟨semiProdToProd L I n z q, (semiProdKerIff n z).mp hz q⟩ :
            LieHomology L (ExtPow I q.1) (n - q.1)) = 0 at hq0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range] at hq0
        exact hq0
      choose w hw using hex
      let f : ∀ q' : Fin (n + 2), ExtPow L ((n + 1) - q'.1) ⊗[ℂ] ExtPow I q'.1 := fun q' =>
        if h : q'.1 < n + 1 then
          LinearMap.rTensor (ExtPow I q'.1)
            (extPowCast (Nat.succ_sub (Nat.le_of_lt_succ h)).symm).toLinearMap (w ⟨q'.1, h⟩)
        else 0
      refine ⟨semiProdFromProd L I (n + 1) f, ?_⟩
      have hinj : Function.Injective (semiProdToProd L I n) :=
        Function.LeftInverse.injective (semiProdFromTo n)
      apply hinj
      ext q
      change semiProdToProd L I n (ceDiff (SemiProd L I) ℂ (n + 1) (semiProdFromProd L I (n + 1) f)) q =
        semiProdToProd L I n z q
      rw [semiProdDiffComp n f q]
      have hfq : f q.castSucc =
          LinearMap.rTensor (ExtPow I q.1)
            (extPowCast (Nat.succ_sub (Nat.le_of_lt_succ q.2)).symm).toLinearMap (w q) := by
        dsimp only [f]
        rw [dif_pos (show q.castSucc.1 < n + 1 from q.2)]
        rfl
      rw [hfq]
      have hinv_cast : ∀ {p₁ p₂ : ℕ} (h : p₁ = p₂) (u : ExtPow L p₂ ⊗[ℂ] ExtPow I q.1),
          LinearMap.rTensor (ExtPow I q.1) (extPowCast h).toLinearMap
            (LinearMap.rTensor (ExtPow I q.1) (extPowCast h.symm).toLinearMap u) = u := by
        rintro _ _ rfl u; simp [extPowCast]
      rw [hinv_cast (Nat.succ_sub (Nat.le_of_lt_succ q.2)) (w q), hw q]
    · rintro ⟨w, rfl⟩
      ext q
      change (Submodule.Quotient.mk ⟨semiProdToProd L I n (ceDiff (SemiProd L I) ℂ (n + 1) w) q, _⟩ :
          LieHomology L (ExtPow I q.1) (n - q.1)) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      have hcomp := semiProdDiffComp n (semiProdToProd L I (n + 1) w) q
      rw [semiProdFromTo (n + 1) w] at hcomp
      exact ⟨_, hcomp.symm⟩
  exact quotEquivOfSurjKer φ hsurj hker_φ (fun u v h => by
    ext q; exact add_right_cancel ((congrFun h q).trans (zero_add (v q)).symm))

set_option maxHeartbeats 800000 in
/-- **Part 2a**: `H_0(SqZeroFreeLie U X, ℂ) ≃ₗ[ℂ] ℂ`. -/
private noncomputable def sqZeroH0Equiv (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U] (X : Type*) [Fintype X] :
    LieHomology (SqZeroFreeLie U X) ℂ 0 ≃ₗ[ℂ] ℂ := by
  have htriv : freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0) = 0 := by
    apply LinearMap.ext; intro f
    change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆ = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    apply (ExtPow.linearEquiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0).injective
    change exteriorPower.alternatingMapLinearEquiv
        (extPowerLieActionAlt (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0 (FreeLieAlgebra.of ℂ x))
        (f x).val = 0
    have h0 : extPowerLieActionAlt (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0
        (FreeLieAlgebra.of ℂ x) = 0 := by
      apply AlternatingMap.ext; intro v; simp [extPowerLieActionAlt]
    rw [h0, map_zero]; rfl
  exact ((((lieHomologyEquivOfLieEquiv (sqZeroLieEquiv U X) 0).trans
    (lieHomologySemiProdEquiv (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0)).trans
    (piFin1Equiv (F := fun q : Fin 1 =>
      LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q.1) (0 - q.1)))).trans
    (freeLieH0Equiv X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0))).trans
    ((Submodule.quotEquivOfEqBot _ (by rw [htriv, LinearMap.range_zero])).trans
      (ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)))

set_option maxHeartbeats 800000 in
/-- **Part 2b**: `H_{n+1}(SqZeroFreeLie U X, ℂ) ≃ₗ[ℂ] H_0(L(V), ⋀^{n+1}(U⊗L)) × H_1(L(V), ⋀^n(U⊗L))`. -/
private noncomputable def sqZeroHSuccEquiv (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U] (X : Type*) [Fintype X] (n : ℕ) :
    LieHomology (SqZeroFreeLie U X) ℂ (n + 1) ≃ₗ[ℂ]
      LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) (n + 1)) 0 ×
      LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) n) 1 := by
  have hsub : ∀ q : Fin (n + 2), q.1 < n →
      Subsingleton (LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q.1) (n + 1 - q.1)) :=
    fun q hq => freeLieH_subsingleton X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q.1) (n + 1 - q.1) (by omega)
  exact (((lieHomologyEquivOfLieEquiv (sqZeroLieEquiv U X) (n + 1)).trans
    (lieHomologySemiProdEquiv (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) (n + 1))).trans
    (piFinTwoTopEquiv (F := fun q : Fin (n + 2) =>
      LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q.1) (n + 1 - q.1)) hsub)).trans
    (LinearEquiv.prodCongr
      (lieHomologyCast (Nat.sub_self (n + 1)))
      (lieHomologyCast (by simp)))

end Section4

/-! ### Section 5: Part 3 — Explicit Low-Degree Homology (`H_1(𝔤, ℂ)`, `H_0(L, L)`, `H_0(L, ⋀² L)`) -/

section Section5

/-- Induction principle for `FreeLieAlgebra ℂ X`: any `LieSubalgebra` containing all generators is `⊤`. -/
private lemma freeLie_lieSubalgebra_eq_top {X : Type*}
    (S : LieSubalgebra ℂ (FreeLieAlgebra ℂ X))
    (hof : ∀ x : X, FreeLieAlgebra.of ℂ x ∈ S) : S = ⊤ := by
  have hcomp : S.incl.comp (FreeLieAlgebra.lift ℂ (fun x => (⟨FreeLieAlgebra.of ℂ x, hof x⟩ : S))) =
      LieHom.id := by
    apply FreeLieAlgebra.hom_ext; intro x
    simp [FreeLieAlgebra.lift_of_apply]
  rw [eq_top_iff]; intro y _
  have hy := congrArg (fun f : FreeLieAlgebra ℂ X →ₗ⁅ℂ⁆ FreeLieAlgebra ℂ X => f y) hcomp
  change (FreeLieAlgebra.lift ℂ (fun x => (⟨FreeLieAlgebra.of ℂ x, hof x⟩ : S)) y).1 = y at hy
  rw [← hy]
  exact (FreeLieAlgebra.lift ℂ (fun x => (⟨FreeLieAlgebra.of ℂ x, hof x⟩ : S)) y).2

/-- For every `L(V)`-module `M`, every bracket `⁅y, m⁆` (`y : FreeLieAlgebra ℂ X`, `m : M`) lies
in `LinearMap.range (freeLieActionMap X M)`. -/
private lemma lie_mem_range_freeLieActionMap {X M : Type*} [Fintype X]
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M]
    (y : FreeLieAlgebra ℂ X) (m : M) :
    ⁅y, m⁆ ∈ LinearMap.range (freeLieActionMap X M) := by
  classical
  let S : LieSubalgebra ℂ (FreeLieAlgebra ℂ X) :=
    { carrier := {z | ∀ n : M, ⁅z, n⁆ ∈ LinearMap.range (freeLieActionMap X M)}
      add_mem' := fun {a b} ha hb n => by
        rw [add_lie]; exact Submodule.add_mem _ (ha n) (hb n)
      zero_mem' := fun n => by rw [zero_lie]; exact Submodule.zero_mem _
      smul_mem' := fun c {a} ha n => by
        rw [smul_lie]; exact Submodule.smul_mem _ c (ha n)
      lie_mem' := fun {a b} ha hb n => by
        have h : ⁅⁅a, b⁆, n⁆ = ⁅a, ⁅b, n⁆⁆ - ⁅b, ⁅a, n⁆⁆ := by
          rw [leibniz_lie]; abel
        rw [h]
        exact Submodule.sub_mem _ (ha ⁅b, n⁆) (hb ⁅a, n⁆) }
  have hS : S = ⊤ := freeLie_lieSubalgebra_eq_top S fun x n => by
    refine ⟨Pi.single x n, ?_⟩
    change ∑ z : X, ⁅FreeLieAlgebra.of ℂ z, Pi.single x n z⁆ = ⁅FreeLieAlgebra.of ℂ x, n⁆
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx; simp [Pi.single_eq_of_ne hzx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hy : y ∈ S := by rw [hS]; trivial
  exact hy m

/-- Abelian `LieRing` / `LieAlgebra ℂ` wrapper on `X → ℂ` (zero bracket). -/
private structure AbelianPi (X : Type*) where
  val : X → ℂ

private instance instAddCommGroupAbelianPi (X : Type*) : AddCommGroup (AbelianPi X) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := by show AbelianPi.mk ((a.val + b.val) + c.val) = AbelianPi.mk (a.val + (b.val + c.val)); rw [add_assoc]
  zero_add a := by cases a; show AbelianPi.mk (0 + _) = _; simp
  add_zero a := by cases a; show AbelianPi.mk (_ + 0) = _; simp
  nsmul_zero a := by show AbelianPi.mk ((0 : ℕ) • a.val) = AbelianPi.mk 0; simp
  nsmul_succ n a := by show AbelianPi.mk ((n + 1) • a.val) = AbelianPi.mk (n • a.val + a.val); rw [succ_nsmul]
  add_comm a b := by show AbelianPi.mk (a.val + b.val) = AbelianPi.mk (b.val + a.val); rw [add_comm]
  sub_eq_add_neg a b := by show AbelianPi.mk (a.val - b.val) = AbelianPi.mk (a.val + -b.val); rw [sub_eq_add_neg]
  zsmul_zero' a := by show AbelianPi.mk ((0 : ℤ) • a.val) = AbelianPi.mk 0; simp
  zsmul_succ' n a := by show AbelianPi.mk (((n.succ : ℕ) : ℤ) • a.val) = AbelianPi.mk (((n : ℕ) : ℤ) • a.val + a.val); simp [add_smul]
  zsmul_neg' n a := by show AbelianPi.mk (Int.negSucc n • a.val) = AbelianPi.mk (-(((n.succ : ℕ) : ℤ) • a.val)); rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by show AbelianPi.mk (-a.val + a.val) = AbelianPi.mk 0; simp

private instance instModuleAbelianPi (X : Type*) : Module ℂ (AbelianPi X) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by cases a; show AbelianPi.mk ((1 : ℂ) • _) = _; simp
  mul_smul c d a := by show AbelianPi.mk ((c * d) • a.val) = AbelianPi.mk (c • (d • a.val)); rw [mul_smul]
  smul_zero c := by show AbelianPi.mk (c • (0 : X → ℂ)) = AbelianPi.mk 0; simp
  smul_add c a b := by show AbelianPi.mk (c • (a.val + b.val)) = AbelianPi.mk (c • a.val + c • b.val); rw [smul_add]
  add_smul c d a := by show AbelianPi.mk ((c + d) • a.val) = AbelianPi.mk (c • a.val + d • a.val); rw [add_smul]
  zero_smul a := by show AbelianPi.mk ((0 : ℂ) • a.val) = AbelianPi.mk 0; simp

private instance instLieRingAbelianPi (X : Type*) : LieRing (AbelianPi X) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

private instance instLieAlgebraAbelianPi (X : Type*) : LieAlgebra ℂ (AbelianPi X) where
  lie_smul c _ _ := by show AbelianPi.mk 0 = AbelianPi.mk (c • 0); simp

private def abelianPiEquiv (X : Type*) : AbelianPi X ≃ₗ[ℂ] (X → ℂ) where
  toFun a := a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Trivial `FreeLieAlgebra ℂ X`-module structure on `AbelianPi X`. -/
private instance instLieRingModuleAbelianPi (X : Type*) :
    LieRingModule (FreeLieAlgebra ℂ X) (AbelianPi X) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie _ _ _ := by simp

private instance instLieModuleAbelianPi (X : Type*) :
    LieModule ℂ (FreeLieAlgebra ℂ X) (AbelianPi X) where
  smul_lie c _ _ := by show AbelianPi.mk 0 = AbelianPi.mk (c • 0); simp
  lie_smul c _ _ := by show AbelianPi.mk 0 = AbelianPi.mk (c • 0); simp

/-- Abelianization `FreeLieAlgebra ℂ X →ₗ[ℂ] (X → ℂ)` sending `of x` to `Pi.single x 1` and
vanishing on all brackets. -/
private noncomputable def freeLieAb (X : Type*) : FreeLieAlgebra ℂ X →ₗ[ℂ] (X → ℂ) := by
  classical
  exact (abelianPiEquiv X).toLinearMap.comp
    (FreeLieAlgebra.lift ℂ (fun x : X => (⟨Pi.single x (1 : ℂ)⟩ : AbelianPi X))).toLinearMap

/-- Abelianization as a `LieModuleHom` from `FreeLieAlgebra ℂ X` to `AbelianPi X`. -/
private noncomputable def freeLieAbModHom (X : Type*) :
    FreeLieAlgebra ℂ X →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ AbelianPi X := by
  classical
  let f := FreeLieAlgebra.lift ℂ (fun x : X => (⟨Pi.single x (1 : ℂ)⟩ : AbelianPi X))
  exact { f.toLinearMap with
    map_lie' := fun {a b} => by
      change f ⁅a, b⁆ = 0
      rw [f.map_lie]; rfl }

private lemma freeLieAb_of (X : Type*) [DecidableEq X] (x : X) :
    freeLieAb X (FreeLieAlgebra.of ℂ x) = Pi.single x (1 : ℂ) := by
  unfold freeLieAb
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap,
    FreeLieAlgebra.lift_of_apply]
  ext z; simp [abelianPiEquiv, Pi.single_apply]

private lemma freeLieAb_lie (X : Type*) (a b : FreeLieAlgebra ℂ X) :
    freeLieAb X ⁅a, b⁆ = 0 := by
  classical
  change (FreeLieAlgebra.lift ℂ (fun z : X => (⟨Pi.single z (1 : ℂ)⟩ : AbelianPi X)) ⁅a, b⁆).val = 0
  rw [LieHom.map_lie]; rfl

/-- Canonical linear section `(X → ℂ) →ₗ[ℂ] FreeLieAlgebra ℂ X`, `c ↦ ∑ x, c x • of x`. -/
private noncomputable def freeLieAbSec (X : Type*) [Fintype X] :
    (X → ℂ) →ₗ[ℂ] FreeLieAlgebra ℂ X where
  toFun c := ∑ x : X, c x • FreeLieAlgebra.of ℂ x
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma freeLieAb_comp_sec (X : Type*) [Fintype X] (c : X → ℂ) :
    freeLieAb X (freeLieAbSec X c) = c := by
  classical
  change freeLieAb X (∑ x : X, c x • FreeLieAlgebra.of ℂ x) = c
  rw [map_sum]
  ext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp [freeLieAb_of]
  · intro x _ hxy; simp [freeLieAb_of, Pi.single_eq_of_ne (Ne.symm hxy)]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma sub_freeLieAbSec_mem_range (X : Type*) [Fintype X] (y : FreeLieAlgebra ℂ X) :
    y - freeLieAbSec X (freeLieAb X y) ∈ LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X)) := by
  classical
  let S : LieSubalgebra ℂ (FreeLieAlgebra ℂ X) :=
    { carrier := {z | z - freeLieAbSec X (freeLieAb X z) ∈
        LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X))}
      add_mem' := fun {a b} ha hb => by
        show (a + b) - freeLieAbSec X (freeLieAb X (a + b)) ∈
          LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X))
        have h : (a + b) - freeLieAbSec X (freeLieAb X (a + b)) =
            (a - freeLieAbSec X (freeLieAb X a)) + (b - freeLieAbSec X (freeLieAb X b)) := by
          simp only [map_add]; abel
        rw [h]; exact Submodule.add_mem _ ha hb
      zero_mem' := by
        show (0 : FreeLieAlgebra ℂ X) - freeLieAbSec X (freeLieAb X 0) ∈
          LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X))
        simp
      smul_mem' := fun c {a} ha => by
        show c • a - freeLieAbSec X (freeLieAb X (c • a)) ∈
          LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X))
        have h : c • a - freeLieAbSec X (freeLieAb X (c • a)) =
            c • (a - freeLieAbSec X (freeLieAb X a)) := by
          simp only [map_smul, smul_sub]
        rw [h]; exact Submodule.smul_mem _ c ha
      lie_mem' := fun {a b} _ _ => by
        show ⁅a, b⁆ - freeLieAbSec X (freeLieAb X ⁅a, b⁆) ∈
          LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X))
        rw [freeLieAb_lie, map_zero, sub_zero]
        exact lie_mem_range_freeLieActionMap a b }
  have hS : S = ⊤ := freeLie_lieSubalgebra_eq_top S fun x => by
    show FreeLieAlgebra.of ℂ x - freeLieAbSec X (freeLieAb X (FreeLieAlgebra.of ℂ x)) ∈
      LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X))
    have hsec : freeLieAbSec X (freeLieAb X (FreeLieAlgebra.of ℂ x)) = FreeLieAlgebra.of ℂ x := by
      rw [freeLieAb_of]
      change ∑ z : X, Pi.single (M := fun _ => ℂ) x (1 : ℂ) z • FreeLieAlgebra.of ℂ z = _
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Pi.single_eq_of_ne hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hsec, sub_self]
    exact Submodule.zero_mem _
  have hy : y ∈ S := by rw [hS]; trivial
  exact hy

private lemma ker_freeLieAb (X : Type*) [Fintype X] :
    LinearMap.ker (freeLieAb X) = LinearMap.range (freeLieActionMap X (FreeLieAlgebra ℂ X)) := by
  ext y
  constructor
  · intro hy
    have h := sub_freeLieAbSec_mem_range X y
    rw [LinearMap.mem_ker.mp hy, map_zero, sub_zero] at h
    exact h
  · rintro ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    change freeLieAb X (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun x _ => freeLieAb_lie X _ _

/-- **Part 3b**: `H_0(FreeLieAlgebra ℂ X, FreeLieAlgebra ℂ X) ≃ₗ[ℂ] (X → ℂ)`. -/
private noncomputable def freeLieAdH0Equiv (X : Type*) [Fintype X] :
    LieHomology (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) 0 ≃ₗ[ℂ] (X → ℂ) :=
  (freeLieH0Equiv X (FreeLieAlgebra ℂ X)).trans <|
    (Submodule.quotEquivOfEq _ _ (ker_freeLieAb X).symm).trans <|
      (freeLieAb X).quotKerEquivOfSurjective fun c => ⟨freeLieAbSec X c, freeLieAb_comp_sec X c⟩

/-- `ext1Equiv M : ExtPow M 1 ≃ₗ[ℂ] M` is `L`-equivariant for any `LieModule ℂ L M`. -/
private lemma ext1Equiv_lie {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (y : L) (ω : ExtPow M 1) :
    ext1Equiv M ⁅y, ω⁆ = ⁅y, ext1Equiv M ω⁆ := by
  have hω : ω = (ext1Equiv M).symm (ext1Equiv M ω) := ((ext1Equiv M).symm_apply_apply ω).symm
  conv_lhs => rw [hω]
  set m := ext1Equiv M ω
  have hact : ⁅y, (ext1Equiv M).symm m⁆ = (ext1Equiv M).symm ⁅y, m⁆ := by
    apply (ExtPow.linearEquiv M 1).injective
    have hm : ((ext1Equiv M).symm m).val = exteriorPower.ιMulti ℂ 1 ![m] := by
      apply Subtype.ext
      change ExteriorAlgebra.ι ℂ m = ExteriorAlgebra.ιMulti ℂ 1 ![m]
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl
    have hm2 : ((ext1Equiv M).symm ⁅y, m⁆).val = exteriorPower.ιMulti ℂ 1 ![⁅y, m⁆] := by
      apply Subtype.ext
      change ExteriorAlgebra.ι ℂ ⁅y, m⁆ = ExteriorAlgebra.ιMulti ℂ 1 ![⁅y, m⁆]
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl
    change exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M 1 y)
        ((ext1Equiv M).symm m).val = ((ext1Equiv M).symm ⁅y, m⁆).val
    rw [hm, hm2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [extPowerLieActionAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      Fin.sum_univ_one]
    congr 1; ext i; fin_cases i; simp
  rw [hact, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
/-- **Part 3a**: `H_1(SqZeroFreeLie U X, ℂ) ≃ₗ[ℂ] (X → ℂ) × (U ⊗[ℂ] (X → ℂ))`. -/
private noncomputable def sqZeroH1Equiv (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U] (X : Type*) [Fintype X] :
    LieHomology (SqZeroFreeLie U X) ℂ 1 ≃ₗ[ℂ] (X → ℂ) × (U ⊗[ℂ] (X → ℂ)) := by
  -- Factor 1: `H_1(L, ExtPow I 0) ≃ₗ[ℂ] (X → ℂ)`
  have htriv : freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0) = 0 := by
    apply LinearMap.ext; intro f
    change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆ = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    apply (ExtPow.linearEquiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0).injective
    change exteriorPower.alternatingMapLinearEquiv
        (extPowerLieActionAlt (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0 (FreeLieAlgebra.of ℂ x))
        (f x).val = 0
    have h0 : extPowerLieActionAlt (FreeLieAlgebra ℂ X) (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0
        (FreeLieAlgebra.of ℂ x) = 0 := by
      apply AlternatingMap.ext; intro v; simp [extPowerLieActionAlt]
    rw [h0, map_zero]; rfl
  let eFactor1 : LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0) 1 ≃ₗ[ℂ] (X → ℂ) :=
    (freeLieH1Equiv X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 0)).trans <|
      { toFun := fun f x => ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) (f.1 x)
        map_add' := fun a b => by ext x; exact map_add (ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)) (a.1 x) (b.1 x)
        map_smul' := fun c a => by ext x; exact map_smul (ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)) c (a.1 x)
        invFun := fun g => ⟨fun x => (ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).symm (g x),
          by rw [LinearMap.mem_ker, htriv]; rfl⟩
        left_inv := fun f => by
          apply Subtype.ext; ext x; exact (ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).symm_apply_apply (f.1 x)
        right_inv := fun g => by ext x; exact (ext0Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).apply_symm_apply (g x) }
  -- Factor 2: `H_0(L, ExtPow I 1) ≃ₗ[ℂ] U ⊗[ℂ] (X → ℂ)`
  let ψ : ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 1 →ₗ[ℂ] (U ⊗[ℂ] (X → ℂ)) :=
    (LinearMap.lTensor U (freeLieAb X)).comp (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).toLinearMap
  let ψSec : (U ⊗[ℂ] (X → ℂ)) →ₗ[ℂ] ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 1 :=
    (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).symm.toLinearMap.comp (LinearMap.lTensor U (freeLieAbSec X))
  have hψ_sec : ∀ t : U ⊗[ℂ] (X → ℂ), ψ (ψSec t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul u c =>
      simp only [ψ, ψSec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, freeLieAb_comp_sec]
  have hker_ψ : LinearMap.ker ψ = LinearMap.range (freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 1)) := by
    ext ω
    constructor
    · intro hω
      have hsub : ∀ t : U ⊗[ℂ] FreeLieAlgebra ℂ X,
          (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).symm
              (t - LinearMap.lTensor U (freeLieAbSec X) (LinearMap.lTensor U (freeLieAb X) t)) ∈
            LinearMap.range (freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 1)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          have h : (a + b) - LinearMap.lTensor U (freeLieAbSec X) (LinearMap.lTensor U (freeLieAb X) (a + b)) =
              (a - LinearMap.lTensor U (freeLieAbSec X) (LinearMap.lTensor U (freeLieAb X) a)) +
              (b - LinearMap.lTensor U (freeLieAbSec X) (LinearMap.lTensor U (freeLieAb X) b)) := by
            simp only [map_add]; abel
          rw [h, map_add]; exact Submodule.add_mem _ ha hb
        | tmul u y =>
          simp only [LinearMap.lTensor_tmul, ← TensorProduct.tmul_sub]
          obtain ⟨f, hf⟩ := sub_freeLieAbSec_mem_range X y
          rw [← hf]
          refine ⟨fun x => (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).symm (u ⊗ₜ[ℂ] f x), ?_⟩
          apply (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).injective
          rw [LinearEquiv.apply_symm_apply]
          change ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)
              (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X)).symm (u ⊗ₜ[ℂ] f x)⁆) =
            u ⊗ₜ[ℂ] (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆)
          rw [map_sum, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ext1Equiv_lie, LinearEquiv.apply_symm_apply]; rfl
      have h1 := hsub (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) ω)
      have h0 : LinearMap.lTensor U (freeLieAb X) (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) ω) = 0 :=
        LinearMap.mem_ker.mp hω
      rw [h0, map_zero, sub_zero, LinearEquiv.symm_apply_apply] at h1
      exact h1
    · rintro ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      change LinearMap.lTensor U (freeLieAb X)
          (ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆)) = 0
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ext1Equiv_lie]
      induction ext1Equiv (U ⊗[ℂ] FreeLieAlgebra ℂ X) (f x) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [lie_add, map_add, ha, hb, add_zero]
      | tmul u y =>
        change u ⊗ₜ[ℂ] freeLieAb X ⁅FreeLieAlgebra.of ℂ x, y⁆ = 0
        rw [freeLieAb_lie, TensorProduct.tmul_zero]
  let eFactor2 : LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 1) 0 ≃ₗ[ℂ]
      (U ⊗[ℂ] (X → ℂ)) :=
    (freeLieH0Equiv X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) 1)).trans <|
      (Submodule.quotEquivOfEq _ _ hker_ψ.symm).trans <|
        ψ.quotKerEquivOfSurjective fun t => ⟨ψSec t, hψ_sec t⟩
  exact ((sqZeroHSuccEquiv U X 0).trans (LinearEquiv.prodCongr eFactor2 eFactor1)).trans
    (LinearEquiv.prodComm ℂ _ _)

/-- Helper: `ExtPow.mk (exteriorPower.ιMulti ℂ 2 ![a, b])` as an element of `ExtPow M 2`. -/
private noncomputable def ext2Pair {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) : ExtPow M 2 :=
  ExtPow.mk (exteriorPower.ιMulti ℂ 2 ![a, b])

private lemma ext2Pair_val {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) :
    (ext2Pair a b).val.1 = ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b := by
  change ExteriorAlgebra.ιMulti ℂ 2 ![a, b] = ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

private lemma ext2Pair_swap {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) :
    ext2Pair b a = -(ext2Pair a b) := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair b a).val.1 = -(ext2Pair a b).val.1
  rw [ext2Pair_val, ext2Pair_val]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) b a)

private lemma ext2Pair_add_left {M : Type*} [AddCommGroup M] [Module ℂ M] (a₁ a₂ b : M) :
    ext2Pair (a₁ + a₂) b = ext2Pair a₁ b + ext2Pair a₂ b := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair (a₁ + a₂) b).val.1 = (ext2Pair a₁ b).val.1 + (ext2Pair a₂ b).val.1
  rw [ext2Pair_val, ext2Pair_val, ext2Pair_val, map_add, add_mul]

private lemma ext2Pair_add_right {M : Type*} [AddCommGroup M] [Module ℂ M] (a b₁ b₂ : M) :
    ext2Pair a (b₁ + b₂) = ext2Pair a b₁ + ext2Pair a b₂ := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair a (b₁ + b₂)).val.1 = (ext2Pair a b₁).val.1 + (ext2Pair a b₂).val.1
  rw [ext2Pair_val, ext2Pair_val, ext2Pair_val, map_add, mul_add]

private lemma ext2Pair_sub_left {M : Type*} [AddCommGroup M] [Module ℂ M] (a₁ a₂ b : M) :
    ext2Pair (a₁ - a₂) b = ext2Pair a₁ b - ext2Pair a₂ b := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair (a₁ - a₂) b).val.1 = (ext2Pair a₁ b).val.1 - (ext2Pair a₂ b).val.1
  rw [ext2Pair_val, ext2Pair_val, ext2Pair_val, map_sub, sub_mul]

private lemma ext2Pair_sub_right {M : Type*} [AddCommGroup M] [Module ℂ M] (a b₁ b₂ : M) :
    ext2Pair a (b₁ - b₂) = ext2Pair a b₁ - ext2Pair a b₂ := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair a (b₁ - b₂)).val.1 = (ext2Pair a b₁).val.1 - (ext2Pair a b₂).val.1
  rw [ext2Pair_val, ext2Pair_val, ext2Pair_val, map_sub, mul_sub]

private lemma ext2Pair_neg_left {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) :
    ext2Pair (-a) b = -(ext2Pair a b) := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair (-a) b).val.1 = -(ext2Pair a b).val.1
  rw [ext2Pair_val, ext2Pair_val, map_neg, neg_mul]

private lemma ext2Pair_neg_right {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) :
    ext2Pair a (-b) = -(ext2Pair a b) := by
  apply (ExtPow.linearEquiv M 2).injective; apply Subtype.ext
  change (ext2Pair a (-b)).val.1 = -(ext2Pair a b).val.1
  rw [ext2Pair_val, ext2Pair_val, map_neg, mul_neg]

private lemma lie_ext2Pair {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (x : L) (a b : M) :
    ⁅x, ext2Pair a b⁆ = ext2Pair ⁅x, a⁆ b + ext2Pair a ⁅x, b⁆ := by
  apply (ExtPow.linearEquiv M 2).injective
  change exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M 2 x)
      (exteriorPower.ιMulti ℂ 2 ![a, b]) =
    exteriorPower.ιMulti ℂ 2 ![⁅x, a⁆, b] + exteriorPower.ιMulti ℂ 2 ![a, ⁅x, b⁆]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp only [extPowerLieActionAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Fin.sum_univ_two]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1; ext i; fin_cases i <;> simp
  · congr 1; ext i; fin_cases i <;> simp

private lemma extPowMap_ext2Pair {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) (a b : M₁) :
    extPowMap f 2 (ext2Pair a b) = ext2Pair (f a) (f b) := by
  apply (ExtPow.linearEquiv M₂ 2).injective; apply Subtype.ext
  change extAlgMap f (ext2Pair a b).val.1 = (ext2Pair (f a) (f b)).val.1
  rw [ext2Pair_val, ext2Pair_val, map_mul, extAlgMap_ι, extAlgMap_ι]

/-- Spanning induction on `ExtPow M 2` using `ext2Pair a b`. -/
private lemma extPow2_induction {M : Type*} [AddCommGroup M] [Module ℂ M]
    {P : Submodule ℂ (ExtPow M 2)} (hpair : ∀ a b : M, ext2Pair a b ∈ P) :
    ∀ ω : ExtPow M 2, ω ∈ P := by
  intro ω
  have hmem : ω.val.1 ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := M) 2)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.val.2
  have hrec : ∀ a : ExteriorAlgebra ℂ M,
      a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := M) 2)) →
      extProj M 2 a ∈ P := by
    intro a ha
    induction ha using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
    | mem u hu =>
      rcases hu with ⟨v, rfl⟩
      have hv : ExteriorAlgebra.ιMulti ℂ 2 v = (ext2Pair (v 0) (v 1)).val.1 := by
        rw [ext2Pair_val, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
          ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl
      rw [hv, extProj_comp_subtype]
      exact hpair (v 0) (v 1)
  have h := hrec ω.val.1 hmem
  rwa [extProj_comp_subtype] at h

/-- **Part 3c**: `H_0(FreeLieAlgebra ℂ X, ExtPow (FreeLieAlgebra ℂ X) 2) ≃ₗ[ℂ] ExtPow (X → ℂ) 2`. -/
private noncomputable def freeLieWedge2H0Equiv (X : Type*) [Fintype X] :
    LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) 2) 0 ≃ₗ[ℂ] ExtPow (X → ℂ) 2 := by
  let L := FreeLieAlgebra ℂ X
  let ψ : ExtPow L 2 →ₗ[ℂ] ExtPow (X → ℂ) 2 := extPowMap (freeLieAb X) 2
  let ψSec : ExtPow (X → ℂ) 2 →ₗ[ℂ] ExtPow L 2 := extPowMap (freeLieAbSec X) 2
  have hψ_sec : ∀ η : ExtPow (X → ℂ) 2, ψ (ψSec η) = η := by
    intro η
    apply (ExtPow.linearEquiv (X → ℂ) 2).injective; apply Subtype.ext
    change extAlgMap (freeLieAb X) (extAlgMap (freeLieAbSec X) η.val.1) = η.val.1
    rw [← AlgHom.comp_apply, ← extAlgMap_comp]
    have hid : (freeLieAb X).comp (freeLieAbSec X) = LinearMap.id := by
      apply LinearMap.ext; exact freeLieAb_comp_sec X
    rw [hid, extAlgMap_id]; rfl
  have hbr_mem : ∀ u v z : L,
      ext2Pair ⁅u, v⁆ z ∈ LinearMap.range (freeLieActionMap X (ExtPow L 2)) := by
    intro u v z
    have h2 : (2 : ℂ) • ext2Pair ⁅u, v⁆ z =
        ⁅u, ext2Pair v z⁆ - ⁅v, ext2Pair u z⁆ - ⁅z, ext2Pair u v⁆ := by
      rw [lie_ext2Pair, lie_ext2Pair, lie_ext2Pair]
      have hvu : ext2Pair ⁅v, u⁆ z = -(ext2Pair ⁅u, v⁆ z) := by
        rw [← lie_skew v u, ext2Pair_neg_left]
      have hzu : ext2Pair ⁅z, u⁆ v = ext2Pair v ⁅u, z⁆ := by
        rw [← lie_skew z u, ext2Pair_neg_left, ext2Pair_swap, neg_neg]
      have hzv : ext2Pair u ⁅z, v⁆ = -(ext2Pair u ⁅v, z⁆) := by
        rw [← lie_skew z v, ext2Pair_neg_right]
      rw [hvu, hzu, hzv, two_smul]
      abel
    have hmem2 : (2 : ℂ) • ext2Pair ⁅u, v⁆ z ∈ LinearMap.range (freeLieActionMap X (ExtPow L 2)) := by
      rw [h2]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (lie_mem_range_freeLieActionMap u _) (lie_mem_range_freeLieActionMap v _))
        (lie_mem_range_freeLieActionMap z _)
    have hinv := Submodule.smul_mem _ (2 : ℂ)⁻¹ hmem2
    rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hinv
  have hker_left : ∀ r z : L, r ∈ LinearMap.ker (freeLieAb X) →
      ext2Pair r z ∈ LinearMap.range (freeLieActionMap X (ExtPow L 2)) := by
    intro r z hr
    rw [ker_freeLieAb X] at hr
    rcases hr with ⟨f, rfl⟩
    change ext2Pair (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆) z ∈ _
    have hsum : ∀ s : Finset X,
        ext2Pair (∑ x ∈ s, ⁅FreeLieAlgebra.of ℂ x, f x⁆) z ∈
          LinearMap.range (freeLieActionMap X (ExtPow L 2)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ext2Pair (0 : L) z = 0 := by
          apply (ExtPow.linearEquiv L 2).injective; apply Subtype.ext
          change (ext2Pair (0 : L) z).val.1 = 0
          rw [ext2Pair_val, map_zero, zero_mul]
        rw [Finset.sum_empty, h0]; exact Submodule.zero_mem _
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ext2Pair_add_left]
        exact Submodule.add_mem _ (hbr_mem _ _ _) ih
    exact hsum Finset.univ
  have hker_ψ : LinearMap.ker ψ = LinearMap.range (freeLieActionMap X (ExtPow L 2)) := by
    ext ω
    constructor
    · intro hω
      let P : Submodule ℂ (ExtPow L 2) :=
        (LinearMap.range (freeLieActionMap X (ExtPow L 2))).comap
          (LinearMap.id - ψSec.comp ψ)
      have hP : ∀ η : ExtPow L 2, η ∈ P := extPow2_induction fun a b => by
        change ext2Pair a b - ψSec (ψ (ext2Pair a b)) ∈ LinearMap.range (freeLieActionMap X (ExtPow L 2))
        rw [extPowMap_ext2Pair, extPowMap_ext2Pair]
        set a₀ := freeLieAbSec X (freeLieAb X a)
        set b₀ := freeLieAbSec X (freeLieAb X b)
        have hsplit : ext2Pair a b - ext2Pair a₀ b₀ =
            ext2Pair (a - a₀) b - ext2Pair (b - b₀) a₀ := by
          rw [ext2Pair_sub_left, ext2Pair_sub_left, ext2Pair_swap b a₀, ext2Pair_swap b₀ a₀]
          abel
        rw [hsplit]
        have ha_ker : a - a₀ ∈ LinearMap.ker (freeLieAb X) := by
          rw [LinearMap.mem_ker, map_sub, freeLieAb_comp_sec, sub_self]
        have hb_ker : b - b₀ ∈ LinearMap.ker (freeLieAb X) := by
          rw [LinearMap.mem_ker, map_sub, freeLieAb_comp_sec, sub_self]
        exact Submodule.sub_mem _ (hker_left _ _ ha_ker) (hker_left _ _ hb_ker)
      have h := hP ω
      change ω - ψSec (ψ ω) ∈ LinearMap.range (freeLieActionMap X (ExtPow L 2)) at h
      rw [LinearMap.mem_ker.mp hω, map_zero, sub_zero] at h
      exact h
    · rintro ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      change ψ (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      let Q : Submodule ℂ (ExtPow L 2) :=
        LinearMap.ker (ψ.comp (LieModule.toEnd ℂ L (ExtPow L 2) (FreeLieAlgebra.of ℂ x)))
      have hQ : ∀ η : ExtPow L 2, η ∈ Q := extPow2_induction fun a b => by
        change ψ ⁅FreeLieAlgebra.of ℂ x, ext2Pair a b⁆ = 0
        rw [lie_ext2Pair, map_add, extPowMap_ext2Pair, extPowMap_ext2Pair,
          freeLieAb_lie, freeLieAb_lie]
        apply (ExtPow.linearEquiv (X → ℂ) 2).injective; apply Subtype.ext
        change (ext2Pair (0 : X → ℂ) (freeLieAb X b)).val.1 +
          (ext2Pair (freeLieAb X a) (0 : X → ℂ)).val.1 = 0
        rw [ext2Pair_val, ext2Pair_val, map_zero, zero_mul, mul_zero, add_zero]
      exact hQ (f x)
  exact (freeLieH0Equiv X (ExtPow L 2)).trans <|
    (Submodule.quotEquivOfEq _ _ hker_ψ.symm).trans <|
      ψ.quotKerEquivOfSurjective fun η => ⟨ψSec η, hψ_sec η⟩

end Section5

/-! ### Section 6: Part 4 — Period-2 Shift Isomorphism for `dim U = 1` -/

section Section6

section SnakeFreeLie

variable {X : Type*} [Fintype X]

/-- Induced map on `H_0` coinvariants `M₁ ⧸ range α₁ →ₗ[ℂ] M₂ ⧸ range α₂`. -/
private noncomputable def freeLieH0Map {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (FreeLieAlgebra ℂ X) M₁] [LieModule ℂ (FreeLieAlgebra ℂ X) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (FreeLieAlgebra ℂ X) M₂] [LieModule ℂ (FreeLieAlgebra ℂ X) M₂]
    (f : M₁ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₂) :
    (M₁ ⧸ LinearMap.range (freeLieActionMap X M₁)) →ₗ[ℂ]
      (M₂ ⧸ LinearMap.range (freeLieActionMap X M₂)) :=
  Submodule.mapQ _ _ f.toLinearMap <| by
    rintro m ⟨g, rfl⟩
    refine ⟨fun x => f (g x), ?_⟩
    change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f (g x)⁆ = f (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, g x⁆)
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (f.map_lie _ _).symm

/-- Induced map on `H_1` invariants `ker α₁ →ₗ[ℂ] ker α₂`. -/
private noncomputable def freeLieH1Map {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (FreeLieAlgebra ℂ X) M₁] [LieModule ℂ (FreeLieAlgebra ℂ X) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (FreeLieAlgebra ℂ X) M₂] [LieModule ℂ (FreeLieAlgebra ℂ X) M₂]
    (f : M₁ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₂) :
    LinearMap.ker (freeLieActionMap X M₁) →ₗ[ℂ] LinearMap.ker (freeLieActionMap X M₂) where
  toFun g := ⟨fun x => f (g.1 x), by
    rw [LinearMap.mem_ker]
    change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f (g.1 x)⁆ = 0
    have h : ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f (g.1 x)⁆ =
        f (freeLieActionMap X M₁ g.1) := by
      change _ = f (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, g.1 x⁆)
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => (f.map_lie _ _).symm
    rw [h, LinearMap.mem_ker.mp g.2, map_zero]⟩
  map_add' a b := by apply Subtype.ext; ext x; exact map_add f (a.1 x) (b.1 x)
  map_smul' c a := by apply Subtype.ext; ext x; exact map_smul f c (a.1 x)

private lemma freeLieH0Map_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (FreeLieAlgebra ℂ X) M₁] [LieModule ℂ (FreeLieAlgebra ℂ X) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (FreeLieAlgebra ℂ X) M₂] [LieModule ℂ (FreeLieAlgebra ℂ X) M₂]
    [AddCommGroup M₃] [Module ℂ M₃] [LieRingModule (FreeLieAlgebra ℂ X) M₃] [LieModule ℂ (FreeLieAlgebra ℂ X) M₃]
    (g : M₂ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₃) (f : M₁ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₂) :
    (freeLieH0Map g).comp (freeLieH0Map f) = freeLieH0Map (g.comp f) := by
  apply Submodule.linearMap_qext; apply LinearMap.ext; intro m; rfl

private lemma freeLieH1Map_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (FreeLieAlgebra ℂ X) M₁] [LieModule ℂ (FreeLieAlgebra ℂ X) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (FreeLieAlgebra ℂ X) M₂] [LieModule ℂ (FreeLieAlgebra ℂ X) M₂]
    [AddCommGroup M₃] [Module ℂ M₃] [LieRingModule (FreeLieAlgebra ℂ X) M₃] [LieModule ℂ (FreeLieAlgebra ℂ X) M₃]
    (g : M₂ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₃) (f : M₁ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₂) :
    (freeLieH1Map g).comp (freeLieH1Map f) = freeLieH1Map (g.comp f) := by
  apply LinearMap.ext; intro u; apply Subtype.ext; ext x; rfl

private lemma freeLieH0Map_surjective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (FreeLieAlgebra ℂ X) M₁] [LieModule ℂ (FreeLieAlgebra ℂ X) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (FreeLieAlgebra ℂ X) M₂] [LieModule ℂ (FreeLieAlgebra ℂ X) M₂]
    (f : M₁ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₂) (hf : Function.Surjective f) :
    Function.Surjective (freeLieH0Map f) := by
  intro q
  obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m₁, rfl⟩ := hf m₂
  exact ⟨Submodule.Quotient.mk m₁, rfl⟩

private lemma freeLieH1Map_injective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (FreeLieAlgebra ℂ X) M₁] [LieModule ℂ (FreeLieAlgebra ℂ X) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (FreeLieAlgebra ℂ X) M₂] [LieModule ℂ (FreeLieAlgebra ℂ X) M₂]
    (f : M₁ →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ M₂) (hf : Function.Injective f) :
    Function.Injective (freeLieH1Map f) := by
  intro a b hab
  apply Subtype.ext; ext x
  exact hf (congrFun (congrArg Subtype.val hab) x)

/-- Six-term snake exact sequence data for a short exact sequence `0 → A → B → C → 0` of `L(V)`-modules. -/
private structure FreeLieSnake {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [LieRingModule (FreeLieAlgebra ℂ X) A] [LieModule ℂ (FreeLieAlgebra ℂ X) A]
    [AddCommGroup B] [Module ℂ B] [LieRingModule (FreeLieAlgebra ℂ X) B] [LieModule ℂ (FreeLieAlgebra ℂ X) B]
    [AddCommGroup C] [Module ℂ C] [LieRingModule (FreeLieAlgebra ℂ X) C] [LieModule ℂ (FreeLieAlgebra ℂ X) C]
    (i : A →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ B) (p : B →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ C) where
  delta : LinearMap.ker (freeLieActionMap X C) →ₗ[ℂ] (A ⧸ LinearMap.range (freeLieActionMap X A))
  h1_inj : Function.Injective (freeLieH1Map i)
  h1_exact : LinearMap.range (freeLieH1Map i) = LinearMap.ker (freeLieH1Map p)
  hdelta_ker : LinearMap.ker delta = LinearMap.range (freeLieH1Map p)
  hdelta_range : LinearMap.range delta = LinearMap.ker (freeLieH0Map i)
  h0_exact : LinearMap.range (freeLieH0Map i) = LinearMap.ker (freeLieH0Map p)
  h0_surj : Function.Surjective (freeLieH0Map p)
  hdelta_spec : ∀ (g : LinearMap.ker (freeLieActionMap X C)) (b : X → B) (a : A),
    (∀ x, p (b x) = g.1 x) → i a = freeLieActionMap X B b → delta g = Submodule.Quotient.mk a

private noncomputable def buildFreeLieSnake {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [LieRingModule (FreeLieAlgebra ℂ X) A] [LieModule ℂ (FreeLieAlgebra ℂ X) A]
    [AddCommGroup B] [Module ℂ B] [LieRingModule (FreeLieAlgebra ℂ X) B] [LieModule ℂ (FreeLieAlgebra ℂ X) B]
    [AddCommGroup C] [Module ℂ C] [LieRingModule (FreeLieAlgebra ℂ X) C] [LieModule ℂ (FreeLieAlgebra ℂ X) C]
    (i : A →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ B) (p : B →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) :
    FreeLieSnake i p := by
  have hs_ex : ∃ s : C →ₗ[ℂ] B, p.toLinearMap.comp s = LinearMap.id :=
    p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let s : C →ₗ[ℂ] B := Classical.choose hs_ex
  have hs : ∀ c : C, p (s c) = c := fun c => LinearMap.congr_fun (Classical.choose_spec hs_ex) c
  have hlift_mem : ∀ g : LinearMap.ker (freeLieActionMap X C),
      freeLieActionMap X B (fun x => s (g.1 x)) ∈ LinearMap.range i.toLinearMap := by
    intro g
    rw [hex, LinearMap.mem_ker]
    change p (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x)⁆) = 0
    rw [map_sum]
    have hsum : ∑ x : X, p ⁅FreeLieAlgebra.of ℂ x, s (g.1 x)⁆ = freeLieActionMap X C g.1 := by
      change _ = ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, g.1 x⁆
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [p.map_lie, hs]
    rw [hsum, LinearMap.mem_ker.mp g.2]
  let liftA : LinearMap.ker (freeLieActionMap X C) →ₗ[ℂ] A :=
    { toFun := fun g => Classical.choose (hlift_mem g)
      map_add' := fun g₁ g₂ => by
        apply hi
        have h1 : i (Classical.choose (hlift_mem (g₁ + g₂))) =
            freeLieActionMap X B (fun x => s ((g₁ + g₂).1 x)) := Classical.choose_spec (hlift_mem (g₁ + g₂))
        have h2 : i (Classical.choose (hlift_mem g₁)) =
            freeLieActionMap X B (fun x => s (g₁.1 x)) := Classical.choose_spec (hlift_mem g₁)
        have h3 : i (Classical.choose (hlift_mem g₂)) =
            freeLieActionMap X B (fun x => s (g₂.1 x)) := Classical.choose_spec (hlift_mem g₂)
        rw [map_add, h1, h2, h3, ← map_add]
        congr 1; ext x; exact map_add s (g₁.1 x) (g₂.1 x)
      map_smul' := fun c g => by
        apply hi
        have h1 : i (Classical.choose (hlift_mem (c • g))) =
            freeLieActionMap X B (fun x => s ((c • g).1 x)) := Classical.choose_spec (hlift_mem (c • g))
        have h2 : i (Classical.choose (hlift_mem g)) =
            freeLieActionMap X B (fun x => s (g.1 x)) := Classical.choose_spec (hlift_mem g)
        rw [map_smul, h1, h2, ← map_smul]
        congr 1; ext x; exact map_smul s c (g.1 x) }
  have hliftA_spec : ∀ g : LinearMap.ker (freeLieActionMap X C),
      i (liftA g) = freeLieActionMap X B (fun x => s (g.1 x)) :=
    fun g => Classical.choose_spec (hlift_mem g)
  let delta : LinearMap.ker (freeLieActionMap X C) →ₗ[ℂ] (A ⧸ LinearMap.range (freeLieActionMap X A)) :=
    (Submodule.mkQ _).comp liftA
  have hdelta_spec : ∀ (g : LinearMap.ker (freeLieActionMap X C)) (b : X → B) (a : A),
      (∀ x, p (b x) = g.1 x) → i a = freeLieActionMap X B b → delta g = Submodule.Quotient.mk a := by
    intro g b a hb ha
    change Submodule.Quotient.mk (liftA g) = Submodule.Quotient.mk a
    rw [Submodule.Quotient.eq]
    have hdiff : ∀ x : X, ∃ a' : A, i a' = s (g.1 x) - b x := by
      intro x
      have hmem : s (g.1 x) - b x ∈ LinearMap.range i.toLinearMap := by
        rw [hex, LinearMap.mem_ker]; change p (s (g.1 x) - b x) = 0
        rw [map_sub, hs, hb, sub_self]
      exact hmem
    choose a' ha' using hdiff
    refine ⟨a', ?_⟩
    apply hi
    rw [map_sub, hliftA_spec, ha, ← map_sub]
    change i (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, a' x⁆) =
      ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x) - b x⁆
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [i.map_lie, ha' x]
  refine {
    delta := delta
    h1_inj := freeLieH1Map_injective i hi
    h1_exact := ?_
    hdelta_ker := ?_
    hdelta_range := ?_
    h0_exact := ?_
    h0_surj := freeLieH0Map_surjective p hp
    hdelta_spec := hdelta_spec }
  · -- `range (H1 i) = ker (H1 p)`
    ext ⟨b, hb⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, ha⟩
      apply Subtype.ext; ext x
      have hx : i (a.1 x) = b x := congrFun (congrArg Subtype.val ha) x
      change p (b x) = 0
      rw [← hx]
      have hmem : i (a.1 x) ∈ LinearMap.ker p.toLinearMap := by rw [← hex]; exact ⟨a.1 x, rfl⟩
      exact hmem
    · intro hpb
      have hmem : ∀ x : X, ∃ a : A, i a = b x := fun x => by
        have : b x ∈ LinearMap.range i.toLinearMap := by
          rw [hex, LinearMap.mem_ker]; exact congrFun (congrArg Subtype.val hpb) x
        exact this
      choose a ha using hmem
      have ha_ker : a ∈ LinearMap.ker (freeLieActionMap X A) := by
        rw [LinearMap.mem_ker]; apply hi; rw [map_zero]
        change i (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, a x⁆) = 0
        rw [map_sum]
        have hsum : ∑ x : X, i ⁅FreeLieAlgebra.of ℂ x, a x⁆ = freeLieActionMap X B b := by
          change _ = ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, b x⁆
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [i.map_lie, ha x]
        rw [hsum, LinearMap.mem_ker.mp hb]
      refine ⟨⟨a, ha_ker⟩, ?_⟩
      apply Subtype.ext; ext x; exact ha x
  · -- `ker delta = range (H1 p)`
    ext g
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      change (Submodule.Quotient.mk (liftA g) : A ⧸ _) = 0 at hg
      rw [Submodule.Quotient.mk_eq_zero] at hg
      rcases hg with ⟨a', ha'⟩
      let b : X → B := fun x => s (g.1 x) - i (a' x)
      have hb_ker : b ∈ LinearMap.ker (freeLieActionMap X B) := by
        rw [LinearMap.mem_ker]
        change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x) - i (a' x)⁆ = 0
        have hsplit : ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x) - i (a' x)⁆ =
            freeLieActionMap X B (fun x => s (g.1 x)) - i (freeLieActionMap X A a') := by
          change _ = (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x)⁆) -
              i (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, a' x⁆)
          rw [map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lie_sub, i.map_lie]
        rw [hsplit, ha', hliftA_spec, sub_self]
      refine ⟨⟨b, hb_ker⟩, ?_⟩
      apply Subtype.ext; ext x
      change p (s (g.1 x) - i (a' x)) = g.1 x
      have hpi : p (i (a' x)) = 0 := by
        have : i (a' x) ∈ LinearMap.ker p.toLinearMap := by rw [← hex]; exact ⟨a' x, rfl⟩
        exact this
      rw [map_sub, hs, hpi, sub_zero]
    · rintro ⟨b, rfl⟩
      have h := hdelta_spec (freeLieH1Map p b) b.1 0 (fun _ => rfl) (by rw [map_zero, LinearMap.mem_ker.mp b.2])
      rw [h]; rfl
  · -- `range delta = ker (H0 i)`
    ext q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨g, hg⟩
      change Submodule.Quotient.mk (liftA g) = Submodule.Quotient.mk a at hg
      rw [Submodule.Quotient.eq] at hg
      rcases hg with ⟨a', ha'⟩
      change (Submodule.Quotient.mk (i a) : B ⧸ _) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hia : i a = i (liftA g) - i (freeLieActionMap X A a') := by
        have : a = liftA g - freeLieActionMap X A a' := by rw [ha']; abel
        rw [this, map_sub]
      rw [hia, hliftA_spec]
      refine ⟨fun x => s (g.1 x) - i (a' x), ?_⟩
      change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x) - i (a' x)⁆ =
        (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g.1 x)⁆) - i (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, a' x⁆)
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [lie_sub, i.map_lie]
    · intro hia
      change (Submodule.Quotient.mk (i a) : B ⧸ _) = 0 at hia
      rw [Submodule.Quotient.mk_eq_zero] at hia
      rcases hia with ⟨b, hb⟩
      have hg_ker : (fun x => p (b x)) ∈ LinearMap.ker (freeLieActionMap X C) := by
        rw [LinearMap.mem_ker]
        change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, p (b x)⁆ = 0
        have hsum : ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, p (b x)⁆ = p (freeLieActionMap X B b) := by
          change _ = p (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, b x⁆)
          rw [map_sum]
          exact Finset.sum_congr rfl fun x _ => (p.map_lie _ _).symm
        rw [hsum, hb]
        have : i a ∈ LinearMap.ker p.toLinearMap := by rw [← hex]; exact ⟨a, rfl⟩
        exact this
      exact ⟨⟨fun x => p (b x), hg_ker⟩, hdelta_spec ⟨fun x => p (b x), hg_ker⟩ b a (fun _ => rfl) hb.symm⟩
  · -- `range (H0 i) = ker (H0 p)`
    ext q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨qa, hqa⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qa
      change Submodule.Quotient.mk (i a) = Submodule.Quotient.mk b at hqa
      rw [Submodule.Quotient.eq] at hqa
      rcases hqa with ⟨g, hg⟩
      change (Submodule.Quotient.mk (p b) : C ⧸ _) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hpb : p b = -(p (freeLieActionMap X B g)) := by
        have hpi : p (i a) = 0 := by
          have : i a ∈ LinearMap.ker p.toLinearMap := by rw [← hex]; exact ⟨a, rfl⟩
          exact this
        have hsub : p (i a - b) = p (freeLieActionMap X B g) := congrArg p hg.symm
        rw [map_sub, hpi, zero_sub] at hsub
        exact neg_eq_iff_eq_neg.mp hsub
      rw [hpb]
      refine ⟨fun x => -(p (g x)), ?_⟩
      change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, -(p (g x))⁆ = -(p (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, g x⁆))
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [lie_neg, p.map_lie]
    · intro hpb
      change (Submodule.Quotient.mk (p b) : C ⧸ _) = 0 at hpb
      rw [Submodule.Quotient.mk_eq_zero] at hpb
      rcases hpb with ⟨g, hg⟩
      have hmem : b - freeLieActionMap X B (fun x => s (g x)) ∈ LinearMap.range i.toLinearMap := by
        rw [hex, LinearMap.mem_ker]
        change p (b - ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g x)⁆) = 0
        rw [map_sub, map_sum]
        have hsum : ∑ x : X, p ⁅FreeLieAlgebra.of ℂ x, s (g x)⁆ = freeLieActionMap X C g := by
          change _ = ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, g x⁆
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [p.map_lie, hs]
        rw [hsum, hg, sub_self]
      rcases hmem with ⟨a, ha⟩
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      change Submodule.Quotient.mk (i a) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq]
      refine ⟨fun x => -(s (g x)), ?_⟩
      have hneg : freeLieActionMap X B (fun x => -(s (g x))) =
          -(freeLieActionMap X B (fun x => s (g x))) := by
        change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, -(s (g x))⁆ =
          -(∑ x : X, ⁅FreeLieAlgebra.of ℂ x, s (g x)⁆)
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => lie_neg _ _
      rw [hneg]
      change -(freeLieActionMap X B (fun x => s (g x))) = i.toLinearMap a - b
      rw [ha]; abel

end SnakeFreeLie

/-- `extAd L x` on `ω.val.1` equals `⁅x, ω⁆.val.1` for `ω : ExtPow L q`. -/
private lemma extAd_eq_lie_extPow {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (x : L) (q : ℕ) (ω : ExtPow L q) :
    extAd L x ω.val.1 = ⁅x, ω⁆.val.1 := by
  have hsub : ∀ a : ExteriorAlgebra ℂ L, ∀ ha : a ∈ ⋀[ℂ]^q L,
      extAd L x a = ⁅x, ExtPow.mk ⟨a, ha⟩⁆.val.1 := by
    intro a ha
    have hspan : a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := L) q)) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ha
    induction hspan using Submodule.span_induction with
    | zero =>
      change extAd L x 0 = ⁅x, (0 : ExtPow L q)⁆.val.1
      rw [map_zero, lie_zero]; rfl
    | add u v hu hv ihu ihv =>
      have hu' : u ∈ ⋀[ℂ]^q L := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hv' : v ∈ ⋀[ℂ]^q L := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hsum : ExtPow.mk ⟨u + v, ha⟩ = ExtPow.mk ⟨u, hu'⟩ + ExtPow.mk ⟨v, hv'⟩ := rfl
      rw [hsum, lie_add]
      change extAd L x (u + v) = ⁅x, ExtPow.mk ⟨u, hu'⟩⁆.val.1 + ⁅x, ExtPow.mk ⟨v, hv'⟩⁆.val.1
      rw [map_add, ihu hu', ihv hv']
    | smul c u hu ihu =>
      have hu' : u ∈ ⋀[ℂ]^q L := by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree]
      have hsm : ExtPow.mk ⟨c • u, ha⟩ = c • ExtPow.mk ⟨u, hu'⟩ := rfl
      rw [hsm, lie_smul]
      change extAd L x (c • u) = c • ⁅x, ExtPow.mk ⟨u, hu'⟩⁆.val.1
      rw [map_smul, ihu hu']
    | mem u hu =>
      rcases hu with ⟨v, rfl⟩
      rw [extAd_ιMulti]
      change _ = (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L L q x)
          (exteriorPower.ιMulti ℂ q v)).1
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      simp only [extPowerLieActionAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        AddSubmonoidClass.coe_finsetSum]
      rfl
  exact hsub ω.val.1 ω.val.2

/-- The Chevalley-Eilenberg differential `dCE q : ExtPow L (q + 1) →ₗ⁅ℂ, L⁆ ExtPow L q` as an
`L`-equivariant map. -/
private noncomputable def dCE (L : Type*) [LieRing L] [LieAlgebra ℂ L] (q : ℕ) :
    ExtPow L (q + 1) →ₗ⁅ℂ, L⁆ ExtPow L q :=
  let dLin : ExtPow L (q + 1) →ₗ[ℂ] ExtPow L q :=
    (TensorProduct.rid ℂ (ExtPow L q)).toLinearMap.comp <|
      (ceDiff L ℂ (q + 1)).comp (TensorProduct.rid ℂ (ExtPow L (q + 1))).symm.toLinearMap
  { dLin with
    map_lie' := fun {x ω} => by
      have h1 : ceChainIncl L ℂ q (dLin ⁅x, ω⁆ ⊗ₜ[ℂ] (1 : ℂ)) =
          ceChainIncl L ℂ q (⁅x, dLin ω⁆ ⊗ₜ[ℂ] (1 : ℂ)) := by
        have hrid : ∀ (k : ℕ) (η : ExtPow L k),
            (TensorProduct.rid ℂ (ExtPow L k)).symm η = η ⊗ₜ[ℂ] (1 : ℂ) := fun _ _ => rfl
        have hrid_inv : ∀ (k : ℕ) (z : ExtPow L k ⊗[ℂ] ℂ),
            (TensorProduct.rid ℂ (ExtPow L k) z) ⊗ₜ[ℂ] (1 : ℂ) = z := fun k z =>
          (TensorProduct.rid ℂ (ExtPow L k)).symm_apply_apply z
        have hL : ceChainIncl L ℂ q (dLin ⁅x, ω⁆ ⊗ₜ[ℂ] (1 : ℂ)) =
            ceDiffTotal L ℂ (⁅x, ω⁆.val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
          change ceChainIncl L ℂ q ((TensorProduct.rid ℂ (ExtPow L q)
              (ceDiff L ℂ (q + 1) (⁅x, ω⁆ ⊗ₜ[ℂ] (1 : ℂ)))) ⊗ₜ[ℂ] (1 : ℂ)) = _
          rw [hrid_inv, ceChainIncl_ceDiff]; rfl
        have hR : ceChainIncl L ℂ q (⁅x, dLin ω⁆ ⊗ₜ[ℂ] (1 : ℂ)) =
            ceAdAction (L := L) (M := ℂ) x (ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ))) := by
          have hincl : ceChainIncl L ℂ q (dLin ω ⊗ₜ[ℂ] (1 : ℂ)) =
              ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
            change ceChainIncl L ℂ q ((TensorProduct.rid ℂ (ExtPow L q)
                (ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)))) ⊗ₜ[ℂ] (1 : ℂ)) = _
            rw [hrid_inv, ceChainIncl_ceDiff]; rfl
          rw [← hincl]
          change ⁅x, dLin ω⁆.val.1 ⊗ₜ[ℂ] (1 : ℂ) =
            extAd L x (dLin ω).val.1 ⊗ₜ[ℂ] (1 : ℂ) + (dLin ω).val.1 ⊗ₜ[ℂ] ⁅x, (1 : ℂ)⁆
          have h0 : ⁅x, (1 : ℂ)⁆ = 0 := rfl
          rw [h0, TensorProduct.tmul_zero, add_zero, extAd_eq_lie_extPow]
        rw [hL, hR, ← ceDiffTotal_ceAdAction]
        congr 1
        change ⁅x, ω⁆.val.1 ⊗ₜ[ℂ] (1 : ℂ) =
          extAd L x ω.val.1 ⊗ₜ[ℂ] (1 : ℂ) + ω.val.1 ⊗ₜ[ℂ] ⁅x, (1 : ℂ)⁆
        have h0 : ⁅x, (1 : ℂ)⁆ = 0 := rfl
        rw [h0, TensorProduct.tmul_zero, add_zero, extAd_eq_lie_extPow]
      have h2 := ceChainIncl_injective q h1
      have h3 := congrArg (TensorProduct.rid ℂ (ExtPow L q)) h2
      simpa using h3 }

private lemma dCE_zero_eq_zero (L : Type*) [LieRing L] [LieAlgebra ℂ L] (ω : ExtPow L 1) :
    dCE L 0 ω = 0 := by
  apply (TensorProduct.rid ℂ (ExtPow L 0)).symm.injective
  apply ceChainIncl_injective 0
  rw [map_zero, map_zero]
  have h1 : ceChainIncl L ℂ 0 ((TensorProduct.rid ℂ (ExtPow L 0)).symm (dCE L 0 ω)) =
      ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
    change ceChainIncl L ℂ 0 ((TensorProduct.rid ℂ (ExtPow L 0)).symm
        (TensorProduct.rid ℂ (ExtPow L 0) (ceDiff L ℂ 1 (ω ⊗ₜ[ℂ] (1 : ℂ))))) = _
    rw [LinearEquiv.symm_apply_apply, ceChainIncl_ceDiff]; rfl
  rw [h1]
  have hω : ω = (ext1Equiv L).symm (ext1Equiv L ω) := ((ext1Equiv L).symm_apply_apply ω).symm
  rw [hω]
  change ceDiffTotal L ℂ (ExteriorAlgebra.ι ℂ (ext1Equiv L ω) ⊗ₜ[ℂ] (1 : ℂ)) = 0
  rw [ceDiffTotal_ι_tmul]
  have h0 : ⁅ext1Equiv L ω, (1 : ℂ)⁆ = 0 := rfl
  rw [h0, TensorProduct.tmul_zero]

private lemma dCE_one_ext2Pair {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a b : L) :
    ext1Equiv L (dCE L 1 (ext2Pair a b)) = ⁅a, b⁆ := by
  have h1 : ceChainIncl L ℂ 1 ((TensorProduct.rid ℂ (ExtPow L 1)).symm (dCE L 1 (ext2Pair a b))) =
      ExteriorAlgebra.ι ℂ ⁅a, b⁆ ⊗ₜ[ℂ] (1 : ℂ) := by
    have hL : ceChainIncl L ℂ 1 ((TensorProduct.rid ℂ (ExtPow L 1)).symm (dCE L 1 (ext2Pair a b))) =
        ceDiffTotal L ℂ ((ext2Pair a b).val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
      change ceChainIncl L ℂ 1 ((TensorProduct.rid ℂ (ExtPow L 1)).symm
          (TensorProduct.rid ℂ (ExtPow L 1) (ceDiff L ℂ 2 (ext2Pair a b ⊗ₜ[ℂ] (1 : ℂ))))) = _
      rw [LinearEquiv.symm_apply_apply, ceChainIncl_ceDiff]; rfl
    rw [hL, ext2Pair_val, ceDiffTotal_ι_mul_tmul, ceDiffTotal_ι_tmul]
    have h0a : ⁅a, (1 : ℂ)⁆ = 0 := rfl
    have h0b : ⁅b, (1 : ℂ)⁆ = 0 := rfl
    rw [h0a, h0b, TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, sub_zero, zero_add,
      extAd_ι]
  have h2 : ceChainIncl L ℂ 1 ((ext1Equiv L).symm ⁅a, b⁆ ⊗ₜ[ℂ] (1 : ℂ)) =
      ExteriorAlgebra.ι ℂ ⁅a, b⁆ ⊗ₜ[ℂ] (1 : ℂ) := rfl
  have h3 := congrArg (TensorProduct.rid ℂ (ExtPow L 1)) (ceChainIncl_injective 1 (h1.trans h2.symm))
  simp only [LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] at h3
  rw [h3, LinearEquiv.apply_symm_apply]

/-- For `L = FreeLieAlgebra ℂ X` and `q ≥ 1`, `range (dCE L (q + 1)) = ker (dCE L q)`. -/
private lemma dCE_exact (X : Type*) [Fintype X] (q : ℕ) (hq : 1 ≤ q) :
    LinearMap.range (dCE (FreeLieAlgebra ℂ X) (q + 1)).toLinearMap =
      LinearMap.ker (dCE (FreeLieAlgebra ℂ X) q).toLinearMap := by
  let L := FreeLieAlgebra ℂ X
  have hsub : Subsingleton (LieHomology L ℂ (q + 1)) := freeLieH_subsingleton X ℂ (q + 1) (by omega)
  ext ω
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨η, rfl⟩
    apply (TensorProduct.rid ℂ (ExtPow L q)).symm.injective
    apply ceChainIncl_injective q
    rw [map_zero, map_zero]
    have hstep : ∀ (k : ℕ) (ζ : ExtPow L (k + 1)),
        ceChainIncl L ℂ k ((TensorProduct.rid ℂ (ExtPow L k)).symm (dCE L k ζ)) =
          ceDiffTotal L ℂ (ζ.val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
      intro k ζ
      change ceChainIncl L ℂ k ((TensorProduct.rid ℂ (ExtPow L k)).symm
          (TensorProduct.rid ℂ (ExtPow L k) (ceDiff L ℂ (k + 1) (ζ ⊗ₜ[ℂ] (1 : ℂ))))) = _
      rw [LinearEquiv.symm_apply_apply, ceChainIncl_ceDiff]; rfl
    change ceChainIncl L ℂ q ((TensorProduct.rid ℂ (ExtPow L q)).symm (dCE L q (dCE L (q + 1) η))) = 0
    have h2 : (dCE L (q + 1) η).val.1 ⊗ₜ[ℂ] (1 : ℂ) = ceDiffTotal L ℂ (η.val.1 ⊗ₜ[ℂ] (1 : ℂ)) :=
      hstep (q + 1) η
    rw [hstep q, h2, ceDiffTotal_comp_self]
  · intro hω
    have hker : ω ⊗ₜ[ℂ] (1 : ℂ) ∈ LinearMap.ker (ceDiff L ℂ (q + 1)) := by
      rw [LinearMap.mem_ker]
      apply (TensorProduct.rid ℂ (ExtPow L q)).injective
      rw [map_zero]; exact hω
    have hq0 : (Submodule.Quotient.mk ⟨ω ⊗ₜ[ℂ] (1 : ℂ), hker⟩ : LieHomology L ℂ (q + 1)) = 0 :=
      hsub.elim _ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range] at hq0
    rcases hq0 with ⟨w, hw⟩
    refine ⟨TensorProduct.rid ℂ (ExtPow L (q + 2)) w, ?_⟩
    change TensorProduct.rid ℂ (ExtPow L (q + 1))
        (ceDiff L ℂ (q + 2) ((TensorProduct.rid ℂ (ExtPow L (q + 2))).symm
          (TensorProduct.rid ℂ (ExtPow L (q + 2)) w))) = ω
    rw [LinearEquiv.symm_apply_apply, hw, TensorProduct.rid_tmul, one_smul]

/-- Explicit homotopy `H : ExteriorAlgebra ℂ L →ₗ[ℂ] (L ⊗[ℂ] ExteriorAlgebra ℂ L)` satisfying
`H (ι x * ω) = x ⊗ₜ ω - (id ⊗ L_x)(H ω)` and `act (H ω) = 2 • d ω`. -/
private noncomputable def extSplitHStep (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    L →ₗ[ℂ]
      (ExteriorAlgebra ℂ L × (L ⊗[ℂ] ExteriorAlgebra ℂ L)) →ₗ[ℂ]
        (ExteriorAlgebra ℂ L × (L ⊗[ℂ] ExteriorAlgebra ℂ L)) where
  toFun x :=
    { toFun := fun p =>
        (ExteriorAlgebra.ι ℂ x * p.1,
          x ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2)
      map_add' := fun a b => by
        apply Prod.ext
        · exact mul_add _ _ _
        · change x ⊗ₜ[ℂ] (a.1 + b.1) - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (a.2 + b.2) =
            (x ⊗ₜ[ℂ] a.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) a.2) +
            (x ⊗ₜ[ℂ] b.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) b.2)
          rw [TensorProduct.tmul_add, map_add]; abel
      map_smul' := fun c a => by
        apply Prod.ext
        · exact mul_smul_comm _ _ _
        · change x ⊗ₜ[ℂ] (c • a.1) - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (c • a.2) =
            c • (x ⊗ₜ[ℂ] a.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) a.2)
          rw [TensorProduct.tmul_smul, map_smul, smul_sub] }
  map_add' x y := by
    apply LinearMap.ext; intro p
    apply Prod.ext
    · change ExteriorAlgebra.ι ℂ (x + y) * p.1 = ExteriorAlgebra.ι ℂ x * p.1 + ExteriorAlgebra.ι ℂ y * p.1
      rw [map_add, add_mul]
    · change (x + y) ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (x + y))) p.2 =
        (x ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2) +
        (y ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ y)) p.2)
      have hL : LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (x + y))) p.2 =
          LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2 +
          LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ y)) p.2 := by
        induction p.2 using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          rw [map_add (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (x + y)))),
            map_add (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))),
            map_add (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ y))), ha, hb]
          abel
        | tmul z η =>
          simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, map_add, add_mul,
            TensorProduct.tmul_add]
      rw [TensorProduct.add_tmul, hL]; abel
  map_smul' c x := by
    apply LinearMap.ext; intro p
    apply Prod.ext
    · change ExteriorAlgebra.ι ℂ (c • x) * p.1 = c • (ExteriorAlgebra.ι ℂ x * p.1)
      rw [map_smul, smul_mul_assoc]
    · change (c • x) ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (c • x))) p.2 =
        c • (x ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2)
      have hL : LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (c • x))) p.2 =
          c • LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2 := by
        induction p.2 using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb, smul_add]
        | tmul z η =>
          simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, map_smul, smul_mul_assoc,
            TensorProduct.tmul_smul]
      rw [← TensorProduct.smul_tmul', hL, smul_sub]

private noncomputable def extSplitHPair (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    ExteriorAlgebra ℂ L →ₗ[ℂ] (ExteriorAlgebra ℂ L × (L ⊗[ℂ] ExteriorAlgebra ℂ L)) :=
  CliffordAlgebra.foldr (0 : QuadraticForm ℂ L) (extSplitHStep L)
    (fun x p => by
      apply Prod.ext
      · change ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ x * p.1) = (0 : ℂ) • p.1
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_smul]
      · change x ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ x * p.1) -
            LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
              (x ⊗ₜ[ℂ] p.1 - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2) =
          (0 : ℂ) • p.2
        have hsq : LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
            (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) p.2) = 0 := by
          induction p.2 using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb, add_zero]
          | tmul z η =>
            simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, ← mul_assoc,
              ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.tmul_zero]
        rw [map_sub, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hsq, sub_zero, sub_self, zero_smul])
    (1, 0)

private lemma extSplitHPair_fst (L : Type*) [LieRing L] [LieAlgebra ℂ L] (ω : ExteriorAlgebra ℂ L) :
    (extSplitHPair L ω).1 = ω := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [extSplitHPair, CliffordAlgebra.foldr_algebraMap, Algebra.algebraMap_eq_smul_one]; rfl
  | add a b ha hb =>
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  | ι_mul a x ha =>
    change (extSplitHPair L (ExteriorAlgebra.ι ℂ x * a)).1 = _
    rw [extSplitHPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
    change ExteriorAlgebra.ι ℂ x * (extSplitHPair L a).1 = _
    rw [ha]

private noncomputable def extSplitH (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    ExteriorAlgebra ℂ L →ₗ[ℂ] (L ⊗[ℂ] ExteriorAlgebra ℂ L) :=
  (LinearMap.snd ℂ (ExteriorAlgebra ℂ L) (L ⊗[ℂ] ExteriorAlgebra ℂ L)).comp (extSplitHPair L)

private lemma extSplitH_algebraMap (L : Type*) [LieRing L] [LieAlgebra ℂ L] (r : ℂ) :
    extSplitH L (algebraMap ℂ (ExteriorAlgebra ℂ L) r) = 0 := by
  change (extSplitHPair L (algebraMap ℂ (ExteriorAlgebra ℂ L) r)).2 = 0
  rw [extSplitHPair, CliffordAlgebra.foldr_algebraMap]
  change r • (0 : L ⊗[ℂ] ExteriorAlgebra ℂ L) = 0
  simp

private lemma extSplitH_ι_mul (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (x : L) (ω : ExteriorAlgebra ℂ L) :
    extSplitH L (ExteriorAlgebra.ι ℂ x * ω) =
      x ⊗ₜ[ℂ] ω - LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (extSplitH L ω) := by
  change (extSplitHPair L (ExteriorAlgebra.ι ℂ x * ω)).2 = _
  rw [extSplitHPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
  change x ⊗ₜ[ℂ] (extSplitHPair L ω).1 -
      LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (extSplitHPair L ω).2 = _
  rw [extSplitHPair_fst]; rfl

/-- Total action map `z ⊗ₜ η ↦ extAd L z η` on `L ⊗ ExteriorAlgebra ℂ L`. -/
private noncomputable def extActTot (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    (L ⊗[ℂ] ExteriorAlgebra ℂ L) →ₗ[ℂ] ExteriorAlgebra ℂ L :=
  TensorProduct.lift
    { toFun := fun z => extAd L z
      map_add' := fun a b => by apply LinearMap.ext; intro ω; exact extAd_add_left a b ω
      map_smul' := fun c a => by apply LinearMap.ext; intro ω; exact extAd_smul_left c a ω }

/-- Total adjoint action `ad_y (z ⊗ₜ η) = ⁅y, z⁆ ⊗ₜ η + z ⊗ₜ extAd L y η` on `L ⊗ ExteriorAlgebra ℂ L`. -/
private noncomputable def extTensorAd (L : Type*) [LieRing L] [LieAlgebra ℂ L] (y : L) :
    (L ⊗[ℂ] ExteriorAlgebra ℂ L) →ₗ[ℂ] (L ⊗[ℂ] ExteriorAlgebra ℂ L) :=
  LinearMap.rTensor (ExteriorAlgebra ℂ L) (LieModule.toEnd ℂ L L y) +
    LinearMap.lTensor L (extAd L y)

private lemma extSplitH_equivariant (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (y : L) (ω : ExteriorAlgebra ℂ L) :
    extSplitH L (extAd L y ω) = extTensorAd L y (extSplitH L ω) := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [extAd_algebraMap, map_zero, extSplitH_algebraMap, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | ι_mul a x ha =>
    change extSplitH L (extAd L y (ExteriorAlgebra.ι ℂ x * a)) = _
    rw [extAd_ι_mul, map_add, extSplitH_ι_mul, extSplitH_ι_mul, extSplitH_ι_mul, ha, map_sub]
    have hcomm : ∀ t : L ⊗[ℂ] ExteriorAlgebra ℂ L,
        extTensorAd L y (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) =
          LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ ⁅y, x⁆)) t +
            LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (extTensorAd L y t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      | tmul z η =>
        change (⁅y, z⁆ ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ x * η) +
            z ⊗ₜ[ℂ] extAd L y (ExteriorAlgebra.ι ℂ x * η)) =
          z ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ ⁅y, x⁆ * η) +
          (⁅y, z⁆ ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ x * η) +
            z ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ x * extAd L y η))
        rw [extAd_ι_mul, TensorProduct.tmul_add]; abel
    rw [hcomm]
    change (⁅y, x⁆ ⊗ₜ[ℂ] a - _) + (x ⊗ₜ[ℂ] extAd L y a - _) =
      (⁅y, x⁆ ⊗ₜ[ℂ] a + x ⊗ₜ[ℂ] extAd L y a) - _
    abel

/-- Key identity: `extActTot L (extSplitH L ω) = (2 : ℂ) • dTot ω`. -/
private lemma extActTot_extSplitH (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (ω : ExteriorAlgebra ℂ L) :
    extActTot L (extSplitH L ω) =
      (2 : ℂ) • TensorProduct.rid ℂ (ExteriorAlgebra ℂ L) (ceDiffTotal L ℂ (ω ⊗ₜ[ℂ] (1 : ℂ))) := by
  let wedgeAd (x : L) : (L ⊗[ℂ] ExteriorAlgebra ℂ L) →ₗ[ℂ] ExteriorAlgebra ℂ L :=
    TensorProduct.lift
      { toFun := fun z => LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ ⁅x, z⁆)
        map_add' := fun a b => by apply LinearMap.ext; intro η; simp [lie_add, map_add, add_mul]
        map_smul' := fun c a => by apply LinearMap.ext; intro η; simp [lie_smul, map_smul] }
  have hwedge : ∀ (x : L) (a : ExteriorAlgebra ℂ L), wedgeAd x (extSplitH L a) = extAd L x a := by
    intro x a
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r => rw [extSplitH_algebraMap, map_zero, extAd_algebraMap]
    | add u v hu hv => simp only [map_add, hu, hv]
    | ι_mul u y hu =>
      change wedgeAd x (extSplitH L (ExteriorAlgebra.ι ℂ y * u)) = _
      rw [extSplitH_ι_mul, map_sub, extAd_ι_mul]
      have hcomm : ∀ t : L ⊗[ℂ] ExteriorAlgebra ℂ L,
          wedgeAd x (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ y)) t) =
            -(ExteriorAlgebra.ι ℂ y * wedgeAd x t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add, neg_add]
        | tmul z η =>
          change ExteriorAlgebra.ι ℂ ⁅x, z⁆ * (ExteriorAlgebra.ι ℂ y * η) =
            -(ExteriorAlgebra.ι ℂ y * (ExteriorAlgebra.ι ℂ ⁅x, z⁆ * η))
          have hanti := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) ⁅x, z⁆ y
          have hsw : ExteriorAlgebra.ι ℂ ⁅x, z⁆ * ExteriorAlgebra.ι ℂ y =
              -(ExteriorAlgebra.ι ℂ y * ExteriorAlgebra.ι ℂ ⁅x, z⁆) :=
            eq_neg_of_add_eq_zero_left hanti
          rw [← mul_assoc, hsw, neg_mul, mul_assoc]
      rw [hcomm, hu, sub_neg_eq_add]; rfl
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [extSplitH_algebraMap, map_zero, ceDiffTotal_algebraMap_tmul, map_zero, smul_zero]
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, map_add, smul_add, ha, hb]
  | ι_mul a x ha =>
    change extActTot L (extSplitH L (ExteriorAlgebra.ι ℂ x * a)) =
      (2 : ℂ) • TensorProduct.rid ℂ (ExteriorAlgebra ℂ L)
        (ceDiffTotal L ℂ ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] (1 : ℂ)))
    rw [extSplitH_ι_mul, map_sub, ceDiffTotal_ι_mul_tmul]
    have h0 : ⁅x, (1 : ℂ)⁆ = 0 := rfl
    rw [h0, TensorProduct.tmul_zero, zero_sub, map_add, map_neg, TensorProduct.rid_tmul, one_smul]
    have hmul_rid : ∀ u : ExteriorAlgebra ℂ L ⊗[ℂ] ℂ,
        TensorProduct.rid ℂ (ExteriorAlgebra ℂ L)
          (LinearMap.rTensor ℂ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) u) =
        ExteriorAlgebra.ι ℂ x * TensorProduct.rid ℂ (ExteriorAlgebra ℂ L) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
      | tmul η r =>
        simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, TensorProduct.rid_tmul,
          mul_smul_comm]
    rw [hmul_rid]
    have hact_mul : ∀ t : L ⊗[ℂ] ExteriorAlgebra ℂ L,
        extActTot L (LinearMap.lTensor L (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) =
          -(wedgeAd x t) + ExteriorAlgebra.ι ℂ x * extActTot L t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]; abel
      | tmul z η =>
        change extAd L z (ExteriorAlgebra.ι ℂ x * η) =
          -(ExteriorAlgebra.ι ℂ ⁅x, z⁆ * η) + ExteriorAlgebra.ι ℂ x * extAd L z η
        rw [extAd_ι_mul, ← lie_skew z x, map_neg, neg_mul]
    rw [hact_mul, hwedge, ha]
    change extAd L x a - (-(extAd L x a) + ExteriorAlgebra.ι ℂ x * ((2 : ℂ) • _)) =
      (2 : ℂ) • (-(ExteriorAlgebra.ι ℂ x * _) + extAd L x a)
    rw [mul_smul_comm, smul_add, smul_neg, two_smul, two_smul]
    abel

/-- Graded degree-`q` projection `extSplitHPow L q : ExtPow L (q + 1) →ₗ[ℂ] (L ⊗[ℂ] ExtPow L q)`. -/
private noncomputable def extSplitHPow (L : Type*) [LieRing L] [LieAlgebra ℂ L] (q : ℕ) :
    ExtPow L (q + 1) →ₗ[ℂ] (L ⊗[ℂ] ExtPow L q) :=
  (LinearMap.lTensor L (extProj L q)).comp <|
    (extSplitH L).comp ((⋀[ℂ]^(q + 1) L).subtype.comp (ExtPow.linearEquiv L (q + 1)).toLinearMap)

private lemma extSplitHPow_incl (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (q : ℕ) (ω : ExtPow L (q + 1)) :
    LinearMap.lTensor L ((⋀[ℂ]^q L).subtype.comp (ExtPow.linearEquiv L q).toLinearMap)
        (extSplitHPow L q ω) =
      extSplitH L ω.val.1 := by
  have hmem : ∀ (k : ℕ) (a : ExteriorAlgebra ℂ L), a ∈ ⋀[ℂ]^(k + 1) L →
      LinearMap.lTensor L ((⋀[ℂ]^k L).subtype.comp (ExtPow.linearEquiv L k).toLinearMap)
        (LinearMap.lTensor L (extProj L k) (extSplitH L a)) = extSplitH L a := by
    intro k a ha
    have hspan : a ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := L) (k + 1))) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ha
    clear ha
    induction hspan using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, hu, hv]
    | smul c u _ hu => simp only [map_smul, hu]
    | mem u hu =>
      rcases hu with ⟨v, rfl⟩
      clear ω a
      induction k with
      | zero =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, extSplitH_ι_mul]
        have h1 : extSplitH L (1 : ExteriorAlgebra ℂ L) = 0 := by
          simpa using extSplitH_algebraMap L 1
        rw [h1, map_zero, sub_zero, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        congr 1
        change (extProj L 0 (1 : ExteriorAlgebra ℂ L)).val.1 = 1
        rw [extProj_comp_subtype 0 (ExtPow.mk ⟨1, one_mem_exteriorPower_zero⟩)]
      | succ k ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, extSplitH_ι_mul, map_sub, map_sub]
        congr 1
        · simp only [LinearMap.lTensor_tmul]
          congr 1
          have hmem_tail : ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v) ∈ ⋀[ℂ]^(k + 1) L :=
            ExteriorAlgebra.ιMulti_range ℂ (k + 1) ⟨_, rfl⟩
          change (extProj L (k + 1) (ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v))).val.1 = _
          rw [extProj_comp_subtype (k + 1) (ExtPow.mk ⟨_, hmem_tail⟩)]
        · have hprev := ih (Matrix.vecTail v)
          set t := LinearMap.lTensor L (extProj L k) (extSplitH L (ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail v)))
          rw [← hprev]
          clear hprev ih
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul z η =>
            simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              Submodule.coe_subtype, LinearMap.mulLeft_apply]
            congr 1
            have hmem2 : ExteriorAlgebra.ι ℂ (v 0) * η.val.1 ∈ ⋀[ℂ]^(k + 1) L := by
              have hι : ExteriorAlgebra.ι ℂ (v 0) ∈ ⋀[ℂ]^1 L := by
                rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
              have := SetLike.mul_mem_graded hι η.val.2
              rwa [add_comm] at this
            change (extProj L (k + 1) (ExteriorAlgebra.ι ℂ (v 0) * η.val.1)).val.1 = _
            rw [extProj_comp_subtype (k + 1) (ExtPow.mk ⟨_, hmem2⟩)]; rfl
  exact hmem q ω.val.1 ω.val.2

/-- **Key vanishing theorem**: For `L = FreeLieAlgebra ℂ X` and EVERY `q ≥ 1`,
`dCE L q` induces the ZERO map on BOTH `H_0` and `H_1`! -/
private lemma freeLieH0Map_dCE_eq_zero (X : Type*) [Fintype X] (q : ℕ) :
    freeLieH0Map (dCE (FreeLieAlgebra ℂ X) q) = 0 := by
  let L := FreeLieAlgebra ℂ X
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro ω
  change (Submodule.Quotient.mk (dCE L q ω) : ExtPow L q ⧸ _) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  let actPow : (L ⊗[ℂ] ExtPow L q) →ₗ[ℂ] ExtPow L q :=
    TensorProduct.lift
      { toFun := fun z => LieModule.toEnd ℂ L (ExtPow L q) z
        map_add' := fun a b => by apply LinearMap.ext; intro η; exact add_lie a b η
        map_smul' := fun c a => by apply LinearMap.ext; intro η; exact smul_lie c a η }
  have hact_eq : (2 : ℂ) • dCE L q ω = actPow (extSplitHPow L q ω) := by
    apply (ExtPow.linearEquiv L q).injective; apply Subtype.ext
    have hL : ((2 : ℂ) • dCE L q ω).val.1 =
        (2 : ℂ) • TensorProduct.rid ℂ (ExteriorAlgebra ℂ L) (ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ))) := by
      have hincl : ceChainIncl L ℂ q ((dCE L q ω) ⊗ₜ[ℂ] (1 : ℂ)) =
          ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
        change ceChainIncl L ℂ q ((TensorProduct.rid ℂ (ExtPow L q)
            (ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)))) ⊗ₜ[ℂ] (1 : ℂ)) = _
        have hinv : (TensorProduct.rid ℂ (ExtPow L q)
            (ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)))) ⊗ₜ[ℂ] (1 : ℂ) =
            ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)) :=
          (TensorProduct.rid ℂ (ExtPow L q)).symm_apply_apply _
        rw [hinv, ceChainIncl_ceDiff]; rfl
      have hrid := congrArg (TensorProduct.rid ℂ (ExteriorAlgebra ℂ L)) hincl
      simp only [ceChainIncl, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, TensorProduct.rid_tmul, one_smul] at hrid
      change (2 : ℂ) • ((ExtPow.linearEquiv L q (dCE L q ω)) : ExteriorAlgebra ℂ L) = _
      rw [hrid]
    have hR : (actPow (extSplitHPow L q ω)).val.1 = extActTot L (extSplitH L ω.val.1) := by
      rw [← extSplitHPow_incl L q ω]
      set t := extSplitHPow L q ω
      induction t using TensorProduct.induction_on with
      | zero => simp; rfl
      | add a b ha hb =>
        rw [map_add, map_add, map_add]
        change (actPow a).val.1 + (actPow b).val.1 = _
        rw [ha, hb]
      | tmul z η =>
        simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Submodule.coe_subtype]
        change ⁅z, η⁆.val.1 = extAd L z η.val.1
        exact (extAd_eq_lie_extPow z q η).symm
    change ((2 : ℂ) • dCE L q ω).val.1 = (actPow (extSplitHPow L q ω)).val.1
    rw [hL, hR, extActTot_extSplitH]
  have hact_mem : ∀ t : L ⊗[ℂ] ExtPow L q,
      actPow t ∈ LinearMap.range (freeLieActionMap X (ExtPow L q)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul z η => exact lie_mem_range_freeLieActionMap z η
  have h2mem : (2 : ℂ) • dCE L q ω ∈ LinearMap.range (freeLieActionMap X (ExtPow L q)) := by
    rw [hact_eq]; exact hact_mem _
  have hinv := Submodule.smul_mem _ (2 : ℂ)⁻¹ h2mem
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hinv

private lemma freeLieH1Map_dCE_eq_zero (X : Type*) [Fintype X] (q : ℕ) :
    freeLieH1Map (dCE (FreeLieAlgebra ℂ X) q) = 0 := by
  classical
  let L := FreeLieAlgebra ℂ X
  let R := buildFreeLieResData X
  apply LinearMap.ext; intro f
  apply Subtype.ext
  change (fun x : X => dCE L q (f.1 x)) = 0
  -- Build the 2-chain `w = ∑ x, h2 (of x) (extSplitHPow L q (f.1 x))` whose `ceDiff 2` is `-2 • ∑ x, ι(of x) ⊗ dCE q (f.1 x)`!
  let h2Map (y : L) : (L ⊗[ℂ] ExtPow L q) →ₗ[ℂ] (ExtPow L 2 ⊗[ℂ] ExtPow L q) :=
    LinearMap.rTensor (ExtPow L q)
      { toFun := fun z => ext2Pair y z
        map_add' := fun a b => ext2Pair_add_right y a b
        map_smul' := fun c a => by
          apply (ExtPow.linearEquiv L 2).injective; apply Subtype.ext
          change (ext2Pair y (c • a)).val.1 = c • (ext2Pair y a).val.1
          rw [ext2Pair_val, ext2Pair_val, map_smul, mul_smul_comm] }
  let w : ExtPow L 2 ⊗[ℂ] ExtPow L q :=
    ∑ x : X, h2Map (FreeLieAlgebra.of ℂ x) (extSplitHPow L q (f.1 x))
  have hce2 : ceDiff L (ExtPow L q) 2 w =
      -((2 : ℂ) • ∑ x : X, (ext1Equiv L).symm (FreeLieAlgebra.of ℂ x) ⊗ₜ[ℂ] dCE L q (f.1 x)) := by
    apply ceChainIncl_injective 1
    rw [ceChainIncl_ceDiff, map_sum, map_sum]
    have hterm : ∀ (y : L) (ω : ExtPow L (q + 1)),
        ceDiffTotal L (ExtPow L q) (ceChainIncl L (ExtPow L q) 2 (h2Map y (extSplitHPow L q ω))) =
          LinearMap.rTensor (ExtPow L q) (ExteriorAlgebra.ι ℂ) (extSplitHPow L q ⁅y, ω⁆) -
            (2 : ℂ) • (ExteriorAlgebra.ι ℂ y ⊗ₜ[ℂ] dCE L q ω) := by
      intro y ω
      let actPow : (L ⊗[ℂ] ExtPow L q) →ₗ[ℂ] ExtPow L q :=
        TensorProduct.lift
          { toFun := fun z => LieModule.toEnd ℂ L (ExtPow L q) z
            map_add' := fun a b => by apply LinearMap.ext; intro η; exact add_lie a b η
            map_smul' := fun c a => by apply LinearMap.ext; intro η; exact smul_lie c a η }
      let adPow : (L ⊗[ℂ] ExtPow L q) →ₗ[ℂ] (L ⊗[ℂ] ExtPow L q) :=
        LinearMap.rTensor (ExtPow L q) (LieModule.toEnd ℂ L L y) +
          LinearMap.lTensor L (LieModule.toEnd ℂ L (ExtPow L q) y)
      have hdiff_t : ∀ t : L ⊗[ℂ] ExtPow L q,
          ceDiffTotal L (ExtPow L q) (ceChainIncl L (ExtPow L q) 2 (h2Map y t)) =
            LinearMap.rTensor (ExtPow L q) (ExteriorAlgebra.ι ℂ) (adPow t) -
              ExteriorAlgebra.ι ℂ y ⊗ₜ[ℂ] actPow t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, ha, hb, TensorProduct.tmul_add]; abel
        | tmul z η =>
          change ceDiffTotal L (ExtPow L q) ((ext2Pair y z).val.1 ⊗ₜ[ℂ] η) =
            (ExteriorAlgebra.ι ℂ ⁅y, z⁆ ⊗ₜ[ℂ] η + ExteriorAlgebra.ι ℂ z ⊗ₜ[ℂ] ⁅y, η⁆) -
              ExteriorAlgebra.ι ℂ y ⊗ₜ[ℂ] ⁅z, η⁆
          rw [ext2Pair_val, ceDiffTotal_ι_mul_tmul, ceDiffTotal_ι_tmul, extAd_ι]
          change ExteriorAlgebra.ι ℂ z ⊗ₜ[ℂ] ⁅y, η⁆ -
              (ExteriorAlgebra.ι ℂ y * 1) ⊗ₜ[ℂ] ⁅z, η⁆ + ExteriorAlgebra.ι ℂ ⁅y, z⁆ ⊗ₜ[ℂ] η = _
          rw [mul_one]; abel
      rw [hdiff_t]
      have had_eq : adPow (extSplitHPow L q ω) = extSplitHPow L q ⁅y, ω⁆ := by
        have hinj : Function.Injective (LinearMap.lTensor L
            ((⋀[ℂ]^q L).subtype.comp (ExtPow.linearEquiv L q).toLinearMap)) := by
          intro a b hab
          have := congrArg (LinearMap.lTensor L (extProj L q)) hab
          have hleft : ∀ u : L ⊗[ℂ] ExtPow L q,
              LinearMap.lTensor L (extProj L q)
                (LinearMap.lTensor L ((⋀[ℂ]^q L).subtype.comp (ExtPow.linearEquiv L q).toLinearMap) u) = u := by
            intro u
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
            | tmul z η =>
              change z ⊗ₜ[ℂ] extProj L q η.val.1 = z ⊗ₜ[ℂ] η
              rw [extProj_comp_subtype]
          rwa [hleft, hleft] at this
        apply hinj
        rw [extSplitHPow_incl, ← extAd_eq_lie_extPow, extSplitH_equivariant, ← extSplitHPow_incl]
        set t := extSplitHPow L q ω
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul z η =>
          change ⁅y, z⁆ ⊗ₜ[ℂ] η.val.1 + z ⊗ₜ[ℂ] ⁅y, η⁆.val.1 =
            ⁅y, z⁆ ⊗ₜ[ℂ] η.val.1 + z ⊗ₜ[ℂ] extAd L y η.val.1
          rw [extAd_eq_lie_extPow]
      have hact_eq : actPow (extSplitHPow L q ω) = (2 : ℂ) • dCE L q ω := by
        apply (ExtPow.linearEquiv L q).injective; apply Subtype.ext
        have hL : (actPow (extSplitHPow L q ω)).val.1 = extActTot L (extSplitH L ω.val.1) := by
          rw [← extSplitHPow_incl L q ω]
          set t := extSplitHPow L q ω
          induction t using TensorProduct.induction_on with
          | zero => simp; rfl
          | add a b ha hb =>
            rw [map_add, map_add, map_add]
            change (actPow a).val.1 + (actPow b).val.1 = _
            rw [ha, hb]
          | tmul z η =>
            simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              Submodule.coe_subtype]
            change ⁅z, η⁆.val.1 = extAd L z η.val.1
            exact (extAd_eq_lie_extPow z q η).symm
        have hR : ((2 : ℂ) • dCE L q ω).val.1 =
            (2 : ℂ) • TensorProduct.rid ℂ (ExteriorAlgebra ℂ L) (ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ))) := by
          have hincl : ceChainIncl L ℂ q ((dCE L q ω) ⊗ₜ[ℂ] (1 : ℂ)) =
              ceDiffTotal L ℂ (ω.val.1 ⊗ₜ[ℂ] (1 : ℂ)) := by
            change ceChainIncl L ℂ q ((TensorProduct.rid ℂ (ExtPow L q)
                (ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)))) ⊗ₜ[ℂ] (1 : ℂ)) = _
            have hinv : (TensorProduct.rid ℂ (ExtPow L q)
                (ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)))) ⊗ₜ[ℂ] (1 : ℂ) =
                ceDiff L ℂ (q + 1) (ω ⊗ₜ[ℂ] (1 : ℂ)) :=
              (TensorProduct.rid ℂ (ExtPow L q)).symm_apply_apply _
            rw [hinv, ceChainIncl_ceDiff]; rfl
          have hrid := congrArg (TensorProduct.rid ℂ (ExteriorAlgebra ℂ L)) hincl
          simp only [ceChainIncl, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, TensorProduct.rid_tmul, one_smul] at hrid
          change (2 : ℂ) • ((ExtPow.linearEquiv L q (dCE L q ω)) : ExteriorAlgebra ℂ L) = _
          rw [hrid]
        change (actPow (extSplitHPow L q ω)).val.1 = ((2 : ℂ) • dCE L q ω).val.1
        rw [hL, hR, extActTot_extSplitH]
      rw [had_eq, hact_eq, TensorProduct.tmul_smul]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum]
    have hsum0 : ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f.1 x⁆ = 0 := LinearMap.mem_ker.mp f.2
    rw [hsum0, map_zero, map_zero, zero_sub, ← Finset.smul_sum, map_neg, map_smul, map_sum]
    rfl
  have hf1_eq : specializeM (ExtPow L q) R.f1Gen
      ((piTensorEquiv X (ExtPow L q)).symm (fun x => dCE L q (f.1 x))) =
      ∑ x : X, (ext1Equiv L).symm (FreeLieAlgebra.of ℂ x) ⊗ₜ[ℂ] dCE L q (f.1 x) := by
    rw [piTensorEquiv_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [specializeM_tmul, R.hf1_apply]
    simp only [LinearMap.lTensor_tmul, evalUea, LinearMap.coe_mk, AddHom.coe_mk, map_one,
      Module.End.one_apply]
    rw [Finset.sum_eq_single x]
    · simp; rfl
    · intro z _ hzx; simp [Pi.single_eq_of_ne hzx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hg1_zero : specializeM (ExtPow L q) R.g1Gen (ceDiff L (ExtPow L q) 2 w) = 0 := by
    rw [← specializeM_ceDiffGen (M := ExtPow L q) 1, ← LinearMap.comp_apply, ← specializeM_comp,
      R.hg1_d2, specializeM_zero, LinearMap.zero_apply]
  have hres : (piTensorEquiv X (ExtPow L q)).symm (fun x => dCE L q (f.1 x)) = 0 := by
    have h1 : specializeM (ExtPow L q) R.g1Gen
        (specializeM (ExtPow L q) R.f1Gen
          ((piTensorEquiv X (ExtPow L q)).symm (fun x => dCE L q (f.1 x)))) =
        (piTensorEquiv X (ExtPow L q)).symm (fun x => dCE L q (f.1 x)) := by
      rw [← LinearMap.comp_apply, ← specializeM_comp, R.hg1_f1, specializeM_idGen, LinearMap.id_apply]
    rw [← h1, hf1_eq]
    have h2 : ∑ x : X, (ext1Equiv L).symm (FreeLieAlgebra.of ℂ x) ⊗ₜ[ℂ] dCE L q (f.1 x) =
        -((2 : ℂ)⁻¹ • ceDiff L (ExtPow L q) 2 w) := by
      rw [hce2, smul_neg, neg_neg, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    rw [h2, map_neg, map_smul, hg1_zero, smul_zero, neg_zero]
  exact (piTensorEquiv X (ExtPow L q)).symm.injective (hres.trans (map_zero _).symm)

/-- The image `Z_im X q = range (dCE L q) ≤ ExtPow L q` as a `LieSubmodule`. -/
private noncomputable def ceImageSub (X : Type*) (q : ℕ) :
    LieSubmodule ℂ (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) q) :=
  (dCE (FreeLieAlgebra ℂ X) q).range

/-- Corestriction `ExtPow L (q + 1) →ₗ⁅ℂ, L⁆ ceImageSub X q` of `dCE L q`. -/
private noncomputable def dCERestrict (X : Type*) (q : ℕ) :
    ExtPow (FreeLieAlgebra ℂ X) (q + 1) →ₗ⁅ℂ, FreeLieAlgebra ℂ X⁆ ceImageSub X q where
  toFun ω := ⟨dCE (FreeLieAlgebra ℂ X) q ω, ⟨ω, rfl⟩⟩
  map_add' a b := by apply Subtype.ext; exact map_add _ a b
  map_smul' c a := by apply Subtype.ext; exact map_smul _ c a
  map_lie' {x a} := by apply Subtype.ext; exact (dCE (FreeLieAlgebra ℂ X) q).map_lie x a

/-- Snake isomorphism bundle for `0 → ceImageSub X (q + 1) → ExtPow L (q + 1) → ceImageSub X q → 0` (`q ≥ 1`). -/
private noncomputable def ceImageShiftEquivs (X : Type*) [Fintype X] (q : ℕ) (hq : 1 ≤ q) :
    (LinearMap.ker (freeLieActionMap X (ceImageSub X (q + 1))) ≃ₗ[ℂ]
      LinearMap.ker (freeLieActionMap X (ExtPow (FreeLieAlgebra ℂ X) (q + 1)))) ×
    (LinearMap.ker (freeLieActionMap X (ceImageSub X q)) ≃ₗ[ℂ]
      (ceImageSub X (q + 1) ⧸ LinearMap.range (freeLieActionMap X (ceImageSub X (q + 1))))) ×
    ((ExtPow (FreeLieAlgebra ℂ X) (q + 1) ⧸
        LinearMap.range (freeLieActionMap X (ExtPow (FreeLieAlgebra ℂ X) (q + 1)))) ≃ₗ[ℂ]
      (ceImageSub X q ⧸ LinearMap.range (freeLieActionMap X (ceImageSub X q)))) := by
  let L := FreeLieAlgebra ℂ X
  let i := (ceImageSub X (q + 1)).incl
  let p := dCERestrict X q
  have hi : Function.Injective i := Subtype.val_injective
  have hp : Function.Surjective p := fun ⟨_, ω, hω⟩ => ⟨ω, Subtype.ext hω⟩
  have hex : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap := by
    ext ω
    constructor
    · rintro ⟨⟨_, η, rfl⟩, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change dCE L q (dCE L (q + 1) η) = 0
      have hmem : dCE L (q + 1) η ∈ LinearMap.ker (dCE L q).toLinearMap := by
        rw [← dCE_exact X q hq]; exact ⟨η, rfl⟩
      exact hmem
    · intro hω
      have hker : ω ∈ LinearMap.ker (dCE L q).toLinearMap := congrArg Subtype.val hω
      rw [← dCE_exact X q hq] at hker
      rcases hker with ⟨η, rfl⟩
      exact ⟨⟨dCE L (q + 1) η, ⟨η, rfl⟩⟩, rfl⟩
  let S := buildFreeLieSnake i p hi hp hex
  -- 1. `H0Map i = 0` because `H0Map (dCERestrict (q+1))` is surjective and `i ∘ dCERestrict (q+1) = dCE (q+1)`!
  have hH0_i_zero : freeLieH0Map i = 0 := by
    apply LinearMap.ext; intro u
    obtain ⟨v, rfl⟩ := freeLieH0Map_surjective (dCERestrict X (q + 1)) (fun ⟨_, η, hη⟩ => ⟨η, Subtype.ext hη⟩) u
    have hcomp : i.comp (dCERestrict X (q + 1)) = dCE L (q + 1) := by
      apply LieModuleHom.ext; intro η; rfl
    change ((freeLieH0Map i).comp (freeLieH0Map (dCERestrict X (q + 1)))) v = 0
    rw [freeLieH0Map_comp, hcomp, freeLieH0Map_dCE_eq_zero]; rfl
  -- 2. `H1Map p = 0` because `H1Map (ceImageSub q).incl` is injective and `incl ∘ p = dCE q`!
  have hH1_p_zero : freeLieH1Map p = 0 := by
    apply LinearMap.ext; intro u
    apply freeLieH1Map_injective (ceImageSub X q).incl Subtype.val_injective
    have hcomp : (ceImageSub X q).incl.comp p = dCE L q := by
      apply LieModuleHom.ext; intro η; rfl
    change ((freeLieH1Map (ceImageSub X q).incl).comp (freeLieH1Map p)) u =
      freeLieH1Map (ceImageSub X q).incl 0
    rw [map_zero, freeLieH1Map_comp, hcomp, freeLieH1Map_dCE_eq_zero]; rfl
  -- Build the 3 isomorphisms from `S`!
  have h1_surj : Function.Surjective (freeLieH1Map i) := by
    rw [← LinearMap.range_eq_top, S.h1_exact, hH1_p_zero, LinearMap.ker_zero]
  let e1 := LinearEquiv.ofBijective (freeLieH1Map i) ⟨S.h1_inj, h1_surj⟩
  have hdelta_inj : Function.Injective S.delta := by
    rw [← LinearMap.ker_eq_bot, S.hdelta_ker, hH1_p_zero, LinearMap.range_zero]
  have hdelta_surj : Function.Surjective S.delta := by
    rw [← LinearMap.range_eq_top, S.hdelta_range, hH0_i_zero, LinearMap.ker_zero]
  let e2 := LinearEquiv.ofBijective S.delta ⟨hdelta_inj, hdelta_surj⟩
  have h0_inj : Function.Injective (freeLieH0Map p) := by
    rw [← LinearMap.ker_eq_bot, ← S.h0_exact, hH0_i_zero, LinearMap.range_zero]
  let e3 := LinearEquiv.ofBijective (freeLieH0Map p) ⟨h0_inj, S.h0_surj⟩
  exact (e1, e2, e3)

/-- **Part 4a**: For all `q ≥ 2`, `H_0(L(V), ⋀^{q+2} L(V)) ≃ₗ[ℂ] H_1(L(V), ⋀^q L(V))`. -/
private noncomputable def freeLiePeriod2Equiv (X : Type*) [Fintype X] (q : ℕ) (hq : 2 ≤ q) :
    LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) (q + 2)) 0 ≃ₗ[ℂ]
      LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) q) 1 := by
  let L := FreeLieAlgebra ℂ X
  generalize hk : q - 2 = k
  have hqk : q = k + 2 := by omega
  clear hk hq
  subst hqk
  let eA := (ceImageShiftEquivs X (k + 3) (by omega)).2.2
  let eB := (ceImageShiftEquivs X (k + 2) (by omega)).2.1.symm
  let eC := (ceImageShiftEquivs X (k + 1) (by omega)).1
  exact ((freeLieH0Equiv X (ExtPow L (k + 4))).trans ((eA.trans eB).trans eC)).trans
    (freeLieH1Equiv X (ExtPow L (k + 2))).symm

set_option maxHeartbeats 600000 in
/-- **Part 4b**: `H_1(L(V), L(V)) ≃ₗ[ℂ] H_0(L(V), ⋀³ L(V)) × symBilin X`. -/
private noncomputable def freeLieAdH1Equiv (X : Type*) [Fintype X] :
    LieHomology (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) 1 ≃ₗ[ℂ]
      LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) 3) 0 × symBilin X := by
  classical
  let L := FreeLieAlgebra ℂ X
  let K : LieSubmodule ℂ L L := (freeLieAbModHom X).ker
  -- Short exact sequence `0 → K → L → AbelianPi X → 0`
  have hi : Function.Injective K.incl := Subtype.val_injective
  have hp : Function.Surjective (freeLieAbModHom X) := fun ⟨c⟩ => by
    refine ⟨freeLieAbSec X c, ?_⟩
    apply (abelianPiEquiv X).injective
    exact freeLieAb_comp_sec X c
  have hex : LinearMap.range K.incl.toLinearMap = LinearMap.ker (freeLieAbModHom X).toLinearMap := by
    ext y
    change y ∈ LinearMap.range K.toSubmodule.subtype ↔ freeLieAbModHom X y = 0
    rw [Submodule.range_subtype]; rfl
  let S := buildFreeLieSnake K.incl (freeLieAbModHom X) hi hp hex
  -- 1. Identify `K ≃ₗ⁅ℂ, L⁆ ceImageSub X 1` via `ext1Equiv L`:
  have hK_range : ∀ y : L, y ∈ K ↔ (ext1Equiv L).symm y ∈ ceImageSub X 1 := by
    intro y
    constructor
    · intro hy
      have hy_ker : y ∈ LinearMap.ker (freeLieAb X) := by
        have h : freeLieAbModHom X y = 0 := hy
        exact congrArg AbelianPi.val h
      rw [ker_freeLieAb X] at hy_ker
      rcases hy_ker with ⟨f, rfl⟩
      refine ⟨∑ x : X, ext2Pair (FreeLieAlgebra.of ℂ x) (f x), ?_⟩
      apply (ext1Equiv L).injective
      rw [map_sum, LinearEquiv.apply_symm_apply, map_sum]
      change ∑ x : X, ext1Equiv L (dCE L 1 (ext2Pair (FreeLieAlgebra.of ℂ x) (f x))) =
        ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆
      exact Finset.sum_congr rfl fun x _ => dCE_one_ext2Pair _ _
    · rintro ⟨ω, hω⟩
      change freeLieAbModHom X y = 0
      apply (abelianPiEquiv X).injective
      have hy : y = ext1Equiv L (dCE L 1 ω) := by
        rw [hω, LinearEquiv.apply_symm_apply]
      rw [hy]
      let Q : Submodule ℂ (ExtPow L 2) :=
        LinearMap.ker ((freeLieAb X).comp ((ext1Equiv L).toLinearMap.comp (dCE L 1).toLinearMap))
      have hQ : ∀ η : ExtPow L 2, η ∈ Q := extPow2_induction fun a b => by
        change freeLieAb X (ext1Equiv L (dCE L 1 (ext2Pair a b))) = 0
        rw [dCE_one_ext2Pair, freeLieAb_lie]
      exact hQ ω
  let eK : K ≃ₗ⁅ℂ, L⁆ ceImageSub X 1 :=
    { toFun := fun y => ⟨(ext1Equiv L).symm y.1, (hK_range y.1).mp y.2⟩
      map_add' := fun a b => by apply Subtype.ext; exact map_add (ext1Equiv L).symm a.1 b.1
      map_smul' := fun c a => by apply Subtype.ext; exact map_smul (ext1Equiv L).symm c a.1
      map_lie' := fun {x a} => by
        apply Subtype.ext
        change (ext1Equiv L).symm ⁅x, a.1⁆ = ⁅x, (ext1Equiv L).symm a.1⁆
        apply (ext1Equiv L).injective
        rw [ext1Equiv_lie, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      invFun := fun z => ⟨ext1Equiv L z.1, (hK_range (ext1Equiv L z.1)).mpr (by rw [LinearEquiv.symm_apply_apply]; exact z.2)⟩
      left_inv := fun y => by apply Subtype.ext; exact (ext1Equiv L).apply_symm_apply y.1
      right_inv := fun z => by apply Subtype.ext; exact (ext1Equiv L).symm_apply_apply z.1 }
  -- 2. Therefore `H_1(K) ≃ H_1(ceImageSub 1) ≃ H_0(ceImageSub 2) ≃ H_0(ExtPow L 3)`!
  let eH1K_Z1 : LinearMap.ker (freeLieActionMap X K) ≃ₗ[ℂ]
      LinearMap.ker (freeLieActionMap X (ceImageSub X 1)) :=
    { toFun := freeLieH1Map eK.toLieModuleHom
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := freeLieH1Map eK.symm.toLieModuleHom
      left_inv := fun g => by apply Subtype.ext; ext x; exact congrArg Subtype.val (eK.symm_apply_apply (g.1 x))
      right_inv := fun g => by apply Subtype.ext; ext x; exact congrArg Subtype.val (eK.apply_symm_apply (g.1 x)) }
  let eH1K_H03 : LinearMap.ker (freeLieActionMap X K) ≃ₗ[ℂ] LieHomology L (ExtPow L 3) 0 :=
    ((eH1K_Z1.trans (ceImageShiftEquivs X 1 le_rfl).2.1).trans
      (ceImageShiftEquivs X 2 (by omega)).2.2.symm).trans (freeLieH0Equiv X (ExtPow L 3)).symm
  -- 3. Identify `ker S.delta ≃ₗ[ℂ] symBilin X`!
  -- Notice `H_0(K) ≃ H_0(ceImageSub 1) ≃ H_0(ExtPow L 2) ≃ ExtPow (X → ℂ) 2`!
  let eH0K_Z1 : (K ⧸ LinearMap.range (freeLieActionMap X K)) ≃ₗ[ℂ]
      (ceImageSub X 1 ⧸ LinearMap.range (freeLieActionMap X (ceImageSub X 1))) :=
    { toFun := freeLieH0Map eK.toLieModuleHom
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := freeLieH0Map eK.symm.toLieModuleHom
      left_inv := fun q => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (eK.symm (eK y)) = Submodule.Quotient.mk y
        rw [eK.symm_apply_apply]
      right_inv := fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (eK (eK.symm z)) = Submodule.Quotient.mk z
        rw [eK.apply_symm_apply] }
  let eH0K_W2 : (K ⧸ LinearMap.range (freeLieActionMap X K)) ≃ₗ[ℂ] ExtPow (X → ℂ) 2 :=
    ((eH0K_Z1.trans (ceImageShiftEquivs X 1 le_rfl).2.2.symm).trans
      (freeLieH0Equiv X (ExtPow L 2)).symm).trans (freeLieWedge2H0Equiv X)
  -- Identify `ker (freeLieActionMap X (AbelianPi X)) ≃ₗ[ℂ] (X → X → ℂ)`
  have htrivAb : freeLieActionMap X (AbelianPi X) = 0 := by
    apply LinearMap.ext; intro f
    change ∑ x : X, (0 : AbelianPi X) = 0
    simp
  let eAb1 : LinearMap.ker (freeLieActionMap X (AbelianPi X)) ≃ₗ[ℂ] (X → X → ℂ) :=
    { toFun := fun g x y => (g.1 x).val y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun x => ⟨f x⟩, by rw [LinearMap.mem_ker, htrivAb]; rfl⟩
      left_inv := fun g => by apply Subtype.ext; ext x; rfl
      right_inv := fun _ => rfl }
  -- Compute `eH0K_W2 (S.delta (eAb1.symm f)) = ∑ x, ∑ y, f x y • ext2Pair (Pi.single x 1) (Pi.single y 1)`!
  have hdelta_eval : ∀ f : X → X → ℂ,
      eH0K_W2 (S.delta (eAb1.symm f)) =
        ∑ x : X, ∑ y : X, f x y • ext2Pair (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ)) := by
    intro f
    let b : X → L := fun x => freeLieAbSec X (f x)
    let ω : ExtPow L 2 := ∑ x : X, ∑ y : X, f x y • ext2Pair (FreeLieAlgebra.of ℂ x) (FreeLieAlgebra.of ℂ y)
    have hpb : ∀ x : X, freeLieAbModHom X (b x) = (eAb1.symm f).1 x := by
      intro x; apply (abelianPiEquiv X).injective; exact freeLieAb_comp_sec X (f x)
    have hact_b : freeLieActionMap X L b = ext1Equiv L (dCE L 1 ω) := by
      change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, ∑ y : X, f x y • FreeLieAlgebra.of ℂ y⁆ = _
      simp only [ω, map_sum, map_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [lie_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [lie_smul, dCE_one_ext2Pair]
    have ha_mem : freeLieActionMap X L b ∈ K := by
      rw [hK_range, hact_b, LinearEquiv.symm_apply_apply]; exact ⟨ω, rfl⟩
    let a : K := ⟨freeLieActionMap X L b, ha_mem⟩
    have hdel := S.hdelta_spec (eAb1.symm f) b a hpb rfl
    rw [hdel]
    -- Track `Submodule.Quotient.mk a` through `eH0K_Z1`, `ceImageShiftEquivs.symm`, `freeLieH0Equiv.symm`, `freeLieWedge2H0Equiv`!
    have heK_a : eK a = dCERestrict X 1 ω := by
      apply Subtype.ext
      change (ext1Equiv L).symm (freeLieActionMap X L b) = dCE L 1 ω
      rw [hact_b, LinearEquiv.symm_apply_apply]
    have hstep1 : eH0K_Z1 (Submodule.Quotient.mk a) =
        freeLieH0Map (dCERestrict X 1) (Submodule.Quotient.mk ω) := by
      change Submodule.Quotient.mk (eK a) = Submodule.Quotient.mk (dCERestrict X 1 ω)
      rw [heK_a]
    have hstep2 : (ceImageShiftEquivs X 1 le_rfl).2.2.symm (eH0K_Z1 (Submodule.Quotient.mk a)) =
        Submodule.Quotient.mk ω := by
      rw [hstep1]
      exact (ceImageShiftEquivs X 1 le_rfl).2.2.symm_apply_apply (Submodule.Quotient.mk ω)
    change freeLieWedge2H0Equiv X ((freeLieH0Equiv X (ExtPow L 2)).symm
        ((ceImageShiftEquivs X 1 le_rfl).2.2.symm (eH0K_Z1 (Submodule.Quotient.mk a)))) = _
    rw [hstep2]
    -- Evaluate `freeLieWedge2H0Equiv X ((freeLieH0Equiv X (ExtPow L 2)).symm (mk ω))` = `extPowMap (freeLieAb X) 2 ω`!
    have hval : freeLieWedge2H0Equiv X ((freeLieH0Equiv X (ExtPow L 2)).symm (Submodule.Quotient.mk ω)) =
        extPowMap (freeLieAb X) 2 ω := by
      simp only [freeLieWedge2H0Equiv, LinearEquiv.trans_apply]
      have hcancel : (freeLieH0Equiv X (ExtPow (FreeLieAlgebra ℂ X) 2))
          ((freeLieH0Equiv X (ExtPow L 2)).symm (Submodule.Quotient.mk ω)) =
          Submodule.Quotient.mk ω := (freeLieH0Equiv X (ExtPow L 2)).apply_symm_apply _
      rw [hcancel]; rfl
    rw [hval]
    simp only [ω, map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [extPowMap_ext2Pair, freeLieAb_of, freeLieAb_of]
  -- Show `eH0K_W2 (S.delta (eAb1.symm f)) = 0 ↔ f ∈ symBilin X`!
  have hker_sym : ∀ f : X → X → ℂ, eAb1.symm f ∈ LinearMap.ker S.delta ↔ f ∈ symBilin X := by
    intro f
    rw [LinearMap.mem_ker, ← eH0K_W2.map_eq_zero_iff, hdelta_eval]
    constructor
    · intro h0 a b
      let altAB : (X → ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
        AlternatingMap.mk
          { toFun := fun v => v 0 a * v 1 b - v 0 b * v 1 a
            map_update_add' := fun v i u₁ u₂ => by fin_cases i <;> (simp; ring)
            map_update_smul' := fun v i c u => by fin_cases i <;> (simp; ring) }
          (fun v i j hv hij => by
            have h01 : v 0 = v 1 := by
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact hv
              · exact hv.symm
              · exact absurd rfl hij
            change v 0 a * v 1 b - v 0 b * v 1 a = 0
            rw [h01]; ring)
      let φAB : ExtPow (X → ℂ) 2 →ₗ[ℂ] ℂ :=
        (exteriorPower.alternatingMapLinearEquiv altAB).comp (ExtPow.linearEquiv (X → ℂ) 2).toLinearMap
      have hφ_pair : ∀ u v : X → ℂ, φAB (ext2Pair u v) = u a * v b - u b * v a := fun u v => by
        change exteriorPower.alternatingMapLinearEquiv altAB (exteriorPower.ιMulti ℂ 2 ![u, v]) = _
        rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl
      have hev := congrArg φAB h0
      rw [map_zero, map_sum] at hev
      have hcalc : ∑ x : X, φAB (∑ y : X, f x y • ext2Pair (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ))) =
          f a b - f b a := by
        have h1 : ∀ x : X, φAB (∑ y : X, f x y • ext2Pair (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ))) =
            ∑ y : X, f x y * ((Pi.single (M := fun _ => ℂ) x (1 : ℂ) a) * (Pi.single (M := fun _ => ℂ) y (1 : ℂ) b) -
              (Pi.single (M := fun _ => ℂ) x (1 : ℂ) b) * (Pi.single (M := fun _ => ℂ) y (1 : ℂ) a)) := fun x => by
          rw [map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_smul, hφ_pair, smul_eq_mul]
        simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro y _ hyb; simp [Pi.single_eq_of_ne (Ne.symm hyb)]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro x _ hxa
            refine Finset.sum_eq_zero fun y _ => ?_
            simp [Pi.single_eq_of_ne (Ne.symm hxa)]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro y _ hya; simp [Pi.single_eq_of_ne (Ne.symm hya)]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro x _ hxb
            refine Finset.sum_eq_zero fun y _ => ?_
            simp [Pi.single_eq_of_ne (Ne.symm hxb)]
          · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hcalc] at hev
      exact sub_eq_zero.mp hev
    · intro hsym
      set Ssum := ∑ x : X, ∑ y : X, f x y • ext2Pair (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ))
      have hneg : Ssum = -Ssum := by
        calc Ssum
            = ∑ y : X, ∑ x : X, f x y • ext2Pair (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ)) :=
              Finset.sum_comm
          _ = ∑ y : X, ∑ x : X, -(f y x • ext2Pair (Pi.single y (1 : ℂ)) (Pi.single x (1 : ℂ))) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
              rw [hsym x y, ext2Pair_swap, smul_neg]
          _ = -Ssum := by simp [Finset.sum_neg_distrib, Ssum]
      have h2 : (2 : ℂ) • Ssum = 0 := by
        rw [two_smul]; conv_lhs => rhs; rw [hneg]
        exact add_neg_cancel _
      have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2
      rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0), smul_zero] at hinv
  -- 4. Short exact sequence of `ℂ`-vector spaces: `0 → H_1(K) → H_1(L) → symBilin X → 0`!
  let qMap : LinearMap.ker (freeLieActionMap X L) →ₗ[ℂ] symBilin X :=
    { toFun := fun u => ⟨eAb1 (freeLieH1Map (freeLieAbModHom X) u), by
        rw [← hker_sym, LinearEquiv.symm_apply_apply, S.hdelta_ker]; exact ⟨u, rfl⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change eAb1 (freeLieH1Map (freeLieAbModHom X) (a + b)) =
          eAb1 (freeLieH1Map (freeLieAbModHom X) a) + eAb1 (freeLieH1Map (freeLieAbModHom X) b)
        rw [map_add, map_add]
      map_smul' := fun c a => by
        apply Subtype.ext
        change eAb1 (freeLieH1Map (freeLieAbModHom X) (c • a)) =
          c • eAb1 (freeLieH1Map (freeLieAbModHom X) a)
        rw [map_smul, map_smul] }
  have hq_surj : Function.Surjective qMap := by
    intro ⟨f, hf⟩
    have hmem : eAb1.symm f ∈ LinearMap.range (freeLieH1Map (freeLieAbModHom X)) := by
      rw [← S.hdelta_ker]; exact (hker_sym f).mpr hf
    rcases hmem with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    change eAb1 (freeLieH1Map (freeLieAbModHom X) u) = f
    rw [hu, LinearEquiv.apply_symm_apply]
  have hq_ker : LinearMap.ker qMap = LinearMap.range (freeLieH1Map K.incl) := by
    ext u
    rw [S.h1_exact, LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hu
      apply eAb1.injective
      rw [map_zero]; exact congrArg Subtype.val hu
    · intro hu
      apply Subtype.ext
      change eAb1 (freeLieH1Map (freeLieAbModHom X) u) = 0
      rw [hu, map_zero]
  -- Split `0 → H_1(K) → H_1(L) → symBilin X → 0` using a `ℂ`-linear section of `qMap`!
  have hsec_ex : ∃ sec : symBilin X →ₗ[ℂ] LinearMap.ker (freeLieActionMap X L),
      qMap.comp sec = LinearMap.id :=
    qMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq_surj)
  let sec := Classical.choose hsec_ex
  have hsec : qMap.comp sec = LinearMap.id := Classical.choose_spec hsec_ex
  have hsec_apply : ∀ b : symBilin X, qMap (sec b) = b := fun b => LinearMap.congr_fun hsec b
  have hdiff_ker : ∀ u : LinearMap.ker (freeLieActionMap X L),
      u - sec (qMap u) ∈ LinearMap.range (freeLieH1Map K.incl) := fun u => by
    rw [← hq_ker, LinearMap.mem_ker, map_sub, hsec_apply, sub_self]
  let eSplit : LinearMap.ker (freeLieActionMap X L) ≃ₗ[ℂ]
      LinearMap.ker (freeLieActionMap X K) × symBilin X :=
    { toFun := fun u => (Classical.choose (hdiff_ker u), qMap u)
      map_add' := fun u₁ u₂ => by
        apply Prod.ext
        · apply S.h1_inj
          have h12 := Classical.choose_spec (hdiff_ker (u₁ + u₂))
          have h1 := Classical.choose_spec (hdiff_ker u₁)
          have h2 := Classical.choose_spec (hdiff_ker u₂)
          change freeLieH1Map K.incl (Classical.choose (hdiff_ker (u₁ + u₂))) =
            freeLieH1Map K.incl (Classical.choose (hdiff_ker u₁) + Classical.choose (hdiff_ker u₂))
          rw [map_add (freeLieH1Map K.incl), h12, h1, h2, map_add qMap, map_add sec]
          abel
        · exact map_add qMap u₁ u₂
      map_smul' := fun c u => by
        apply Prod.ext
        · apply S.h1_inj
          have hc := Classical.choose_spec (hdiff_ker (c • u))
          have hu := Classical.choose_spec (hdiff_ker u)
          change freeLieH1Map K.incl (Classical.choose (hdiff_ker (c • u))) =
            freeLieH1Map K.incl (c • Classical.choose (hdiff_ker u))
          rw [map_smul (freeLieH1Map K.incl), hc, hu, map_smul qMap, map_smul sec, smul_sub]
        · exact map_smul qMap c u
      invFun := fun p => freeLieH1Map K.incl p.1 + sec p.2
      left_inv := fun u => by
        change freeLieH1Map K.incl (Classical.choose (hdiff_ker u)) + sec (qMap u) = u
        rw [Classical.choose_spec (hdiff_ker u), sub_add_cancel]
      right_inv := fun p => by
        have hq_i : qMap (freeLieH1Map K.incl p.1) = 0 := by
          rw [← LinearMap.mem_ker, hq_ker]; exact ⟨p.1, rfl⟩
        have hqp : qMap (freeLieH1Map K.incl p.1 + sec p.2) = p.2 := by
          rw [map_add, hq_i, zero_add, hsec_apply]
        apply Prod.ext
        · apply S.h1_inj
          change freeLieH1Map K.incl (Classical.choose (hdiff_ker _)) = freeLieH1Map K.incl p.1
          rw [Classical.choose_spec (hdiff_ker _), hqp, add_sub_cancel_right]
        · exact hqp }
  exact ((freeLieH1Equiv X L).trans eSplit).trans (LinearEquiv.prodCongr eH1K_H03 (LinearEquiv.refl ℂ _))

end Section6

/-! ### Section 7: Part 5 — PBW / Hochschild Shift on `pbwSymSubmodule X q` -/

section Section7

open scoped DirectSum

/-- Word basis element of `FreeAlgebra ℂ X` corresponding to `w : FreeMonoid X`. -/
private noncomputable def wordToFreeAlg (X : Type*) (w : FreeMonoid X) : FreeAlgebra ℂ X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)).symm (MonoidAlgebra.single w 1)

private noncomputable def freeAlgLinear {X N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : FreeMonoid X → N) : FreeAlgebra ℂ X →ₗ[ℂ] N :=
  (monoidAlgLinear f).comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)).toLinearMap

private lemma freeAlgLinear_word {X N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : FreeMonoid X → N) (w : FreeMonoid X) :
    freeAlgLinear f (wordToFreeAlg X w) = f w := by
  simp only [freeAlgLinear, wordToFreeAlg, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, monoidAlgLinear_single, one_smul]

private lemma freeAlgLinear_ext {X N : Type*} [AddCommGroup N] [Module ℂ N]
    {φ₁ φ₂ : FreeAlgebra ℂ X →ₗ[ℂ] N}
    (h : ∀ w : FreeMonoid X, φ₁ (wordToFreeAlg X w) = φ₂ (wordToFreeAlg X w)) : φ₁ = φ₂ := by
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)
  have hM : φ₁.comp e.symm.toLinearMap = φ₂.comp e.symm.toLinearMap :=
    monoidAlgLinear_ext fun w => h w
  apply LinearMap.ext; intro a
  have := LinearMap.congr_fun hM (e a)
  simpa [e] using this

private lemma freeAlgLinear_ext_list {X N : Type*} [AddCommGroup N] [Module ℂ N]
    {φ₁ φ₂ : FreeAlgebra ℂ X →ₗ[ℂ] N}
    (h : ∀ l : List X, φ₁ (wordToFreeAlg X (FreeMonoid.ofList l)) =
      φ₂ (wordToFreeAlg X (FreeMonoid.ofList l))) : φ₁ = φ₂ :=
  freeAlgLinear_ext fun w => h (FreeMonoid.toList w)

private lemma freeAlg_eq_sum_words {X : Type*} (a : FreeAlgebra ℂ X) :
    ∃ s : Finset (FreeMonoid X), ∃ c : FreeMonoid X → ℂ,
      a = ∑ w ∈ s, c w • wordToFreeAlg X w := by
  classical
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)
  let cf := MonoidAlgebra.coeffLinearEquiv ℂ (e a)
  refine ⟨cf.support, fun w => cf w, ?_⟩
  apply e.injective
  rw [map_sum]
  have hrepr : e a = ∑ w ∈ cf.support, MonoidAlgebra.single w (cf w) := by
    apply (MonoidAlgebra.coeffLinearEquiv ℂ).injective
    rw [map_sum]
    change cf = _
    conv_lhs => rw [← Finsupp.sum_single cf]
    rfl
  rw [hrepr]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul]
  simp only [wordToFreeAlg, e, AlgEquiv.apply_symm_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma freeLieToFreeAlgebra_of (X : Type*) (x : X) :
    freeLieToFreeAlgebra X (FreeLieAlgebra.of ℂ x) = FreeAlgebra.ι ℂ x := by
  let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
  exact FreeLieAlgebra.lift_of_apply (FreeAlgebra.ι ℂ) x

private lemma freeLieActionMap_freeAlgebra (X : Type*) [Fintype X] (f : X → FreeAlgebra ℂ X) :
    freeLieActionMap X (FreeAlgebra ℂ X) f =
      ∑ x : X, (FreeAlgebra.ι ℂ x * f x - f x * FreeAlgebra.ι ℂ x) := by
  change ∑ x : X, (freeLieToFreeAlgebra X (FreeLieAlgebra.of ℂ x) * f x -
    f x * freeLieToFreeAlgebra X (FreeLieAlgebra.of ℂ x)) = _
  simp_rw [freeLieToFreeAlgebra_of]

private lemma wordToFreeAlg_one (X : Type*) : wordToFreeAlg X 1 = 1 := by
  have h1 : (MonoidAlgebra.single (1 : FreeMonoid X) (1 : ℂ)) = 1 := rfl
  simp only [wordToFreeAlg, h1, map_one]

private lemma wordToFreeAlg_mul (X : Type*) (u v : FreeMonoid X) :
    wordToFreeAlg X (u * v) = wordToFreeAlg X u * wordToFreeAlg X v := by
  rw [wordToFreeAlg, wordToFreeAlg, wordToFreeAlg, ← map_mul]
  congr 1
  rw [MonoidAlgebra.single_mul_single, one_mul]

private lemma wordToFreeAlg_of (X : Type*) (x : X) :
    wordToFreeAlg X (FreeMonoid.of x) = FreeAlgebra.ι ℂ x := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  simp only [wordToFreeAlg, AlgEquiv.apply_symm_apply]
  change MonoidAlgebra.single (FreeMonoid.of x) 1 =
    FreeAlgebra.lift ℂ (fun y => MonoidAlgebra.of ℂ (FreeMonoid X) (FreeMonoid.of y)) (FreeAlgebra.ι ℂ x)
  rw [FreeAlgebra.lift_ι_apply]; rfl

private lemma wordToFreeAlg_ofList_append (X : Type*) (l₁ l₂ : List X) :
    wordToFreeAlg X (FreeMonoid.ofList (l₁ ++ l₂)) =
      wordToFreeAlg X (FreeMonoid.ofList l₁) * wordToFreeAlg X (FreeMonoid.ofList l₂) :=
  wordToFreeAlg_mul X (FreeMonoid.ofList l₁) (FreeMonoid.ofList l₂)

private lemma wordToFreeAlg_ofList_cons (X : Type*) (x : X) (l : List X) :
    wordToFreeAlg X (FreeMonoid.ofList (x :: l)) =
      FreeAlgebra.ι ℂ x * wordToFreeAlg X (FreeMonoid.ofList l) := by
  have h : FreeMonoid.ofList (x :: l) = FreeMonoid.of x * FreeMonoid.ofList l := rfl
  rw [h, wordToFreeAlg_mul, wordToFreeAlg_of]

/-- Augmentation `wordEps X : FreeAlgebra ℂ X →ₐ[ℂ] ℂ`. -/
private noncomputable def wordEps (X : Type*) : FreeAlgebra ℂ X →ₐ[ℂ] ℂ :=
  FreeAlgebra.lift ℂ (0 : X → ℂ)

private lemma wordEps_ofList (X : Type*) (l : List X) :
    wordEps X (wordToFreeAlg X (FreeMonoid.ofList l)) = if l = [] then 1 else 0 := by
  cases l with
  | nil =>
    have h1 : FreeMonoid.ofList ([] : List X) = 1 := rfl
    rw [h1, wordToFreeAlg_one, map_one, if_pos rfl]
  | cons x t =>
    rw [wordToFreeAlg_ofList_cons, map_mul]
    have h0 : wordEps X (FreeAlgebra.ι ℂ x) = 0 := FreeAlgebra.lift_ι_apply _ x
    rw [h0, zero_mul, if_neg (List.cons_ne_nil x t)]

/-- Cyclic left shift `rot` on words in `FreeAlgebra ℂ X`. -/
private noncomputable def wordRot (X : Type*) : FreeAlgebra ℂ X →ₗ[ℂ] FreeAlgebra ℂ X :=
  freeAlgLinear fun w =>
    match FreeMonoid.toList w with
    | [] => 1
    | x :: t => wordToFreeAlg X (FreeMonoid.ofList (t ++ [x]))

private lemma wordRot_ι_mul (X : Type*) (x : X) (a : FreeAlgebra ℂ X) :
    wordRot X (FreeAlgebra.ι ℂ x * a) = a * FreeAlgebra.ι ℂ x := by
  have heq : (wordRot X).comp (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ x)) =
      LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ x) := by
    apply freeAlgLinear_ext_list; intro l
    change wordRot X (FreeAlgebra.ι ℂ x * wordToFreeAlg X (FreeMonoid.ofList l)) =
      wordToFreeAlg X (FreeMonoid.ofList l) * FreeAlgebra.ι ℂ x
    rw [← wordToFreeAlg_ofList_cons, wordRot, freeAlgLinear_word]
    change wordToFreeAlg X (FreeMonoid.ofList (l ++ [x])) = _
    rw [wordToFreeAlg_ofList_append, wordToFreeAlg_ofList_cons]
    have h1 : wordToFreeAlg X (FreeMonoid.ofList ([] : List X)) = 1 := wordToFreeAlg_one X
    rw [h1, mul_one]
  exact LinearMap.congr_fun heq a

private lemma wordRot_iterate_ofList (X : Type*) (l : List X) (k : ℕ) (hk : k ≤ l.length) :
    (wordRot X)^[k] (wordToFreeAlg X (FreeMonoid.ofList l)) =
      wordToFreeAlg X (FreeMonoid.ofList (l.drop k ++ l.take k)) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons x t =>
      rw [Function.iterate_succ_apply]
      have hrot1 : wordRot X (wordToFreeAlg X (FreeMonoid.ofList (x :: t))) =
          wordToFreeAlg X (FreeMonoid.ofList (t ++ [x])) := by
        rw [wordRot, freeAlgLinear_word]; rfl
      rw [hrot1, ih (t ++ [x]) (by simp at hk ⊢; omega)]
      congr 2
      have hkt : k ≤ t.length := by simp at hk; omega
      have hdrop : (t ++ [x]).drop k = t.drop k ++ [x] := List.drop_append_of_le_length hkt
      have htake : (t ++ [x]).take k = t.take k := List.take_append_of_le_length hkt
      rw [hdrop, htake, List.drop_succ_cons, List.take_succ_cons, List.append_assoc,
        List.singleton_append]

/-- Left word-tail extraction `wordTail X : FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X)`. -/
private noncomputable def wordTail (X : Type*) :
    FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) := by
  classical
  exact freeAlgLinear fun w =>
    match FreeMonoid.toList w with
    | [] => 0
    | x :: t => Pi.single x (wordToFreeAlg X (FreeMonoid.ofList t))

private lemma wordTail_ι_mul (X : Type*) [DecidableEq X] (x : X) (a : FreeAlgebra ℂ X) :
    wordTail X (FreeAlgebra.ι ℂ x * a) = Pi.single x a := by
  have heq : (wordTail X).comp (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ x)) =
      LinearMap.single ℂ (fun _ : X => FreeAlgebra ℂ X) x := by
    apply freeAlgLinear_ext_list; intro l
    change wordTail X (FreeAlgebra.ι ℂ x * wordToFreeAlg X (FreeMonoid.ofList l)) =
      Pi.single x (wordToFreeAlg X (FreeMonoid.ofList l))
    rw [← wordToFreeAlg_ofList_cons]
    unfold wordTail
    rw [freeAlgLinear_word]
    ext y; simp [Pi.single_apply]
  exact LinearMap.congr_fun heq a

/-- Homogeneous degree-`m` word projection on `FreeAlgebra ℂ X`. -/
private noncomputable def wordDegProj (X : Type*) (m : ℕ) :
    FreeAlgebra ℂ X →ₗ[ℂ] FreeAlgebra ℂ X :=
  freeAlgLinear fun w => if (FreeMonoid.toList w).length = m then wordToFreeAlg X w else 0

/-- Scaling each word of length `m ≥ 1` by `(m : ℂ)⁻¹` (and `1` to `0`). -/
private noncomputable def wordScale (X : Type*) : FreeAlgebra ℂ X →ₗ[ℂ] FreeAlgebra ℂ X :=
  freeAlgLinear fun w =>
    if (FreeMonoid.toList w).length = 0 then 0
    else ((FreeMonoid.toList w).length : ℂ)⁻¹ • wordToFreeAlg X w

/-- Partial cyclic derivative `cycBLeft X u v` applying Connes' derivative to the factor `u`. -/
private noncomputable def cycBLeft (X : Type*) :
    FreeAlgebra ℂ X →ₗ[ℂ] FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) := by
  classical
  exact freeAlgLinear fun u =>
    freeAlgLinear fun v =>
      ∑ i : Fin (FreeMonoid.toList u).length,
        Pi.single ((FreeMonoid.toList u).get i)
          (wordToFreeAlg X (FreeMonoid.ofList
            ((FreeMonoid.toList u).drop (i.1 + 1) ++ FreeMonoid.toList v ++
              (FreeMonoid.toList u).take i.1)))

/-- Connes' cyclic derivative `cycB X a = cycBLeft X a 1`. -/
private noncomputable def cycB (X : Type*) :
    FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) where
  toFun a := cycBLeft X a 1
  map_add' a b := by simp only [map_add, LinearMap.add_apply]
  map_smul' c a := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

private lemma cycBLeft_ι (X : Type*) [DecidableEq X] (x : X) (v : FreeAlgebra ℂ X) :
    cycBLeft X (FreeAlgebra.ι ℂ x) v = Pi.single x v := by
  have heq : cycBLeft X (FreeAlgebra.ι ℂ x) =
      LinearMap.single ℂ (fun _ : X => FreeAlgebra ℂ X) x := by
    apply freeAlgLinear_ext; intro w
    rw [← wordToFreeAlg_of]
    unfold cycBLeft
    rw [freeAlgLinear_word, freeAlgLinear_word]
    ext y
    simp only [Finset.sum_apply]
    have h2 : (FreeMonoid.toList (FreeMonoid.of x)).drop 1 ++ FreeMonoid.toList w ++
        (FreeMonoid.toList (FreeMonoid.of x)).take 0 = FreeMonoid.toList w := by
      simp [FreeMonoid.toList_of]
    have hlen : (FreeMonoid.toList (FreeMonoid.of x)).length = 1 := rfl
    rw [← Fintype.sum_equiv (finCongr hlen).symm _
      (fun c : Fin (FreeMonoid.toList (FreeMonoid.of x)).length =>
        @Pi.single X (fun _ => FreeAlgebra ℂ X) _ (Classical.decEq X)
          ((FreeMonoid.toList (FreeMonoid.of x)).get c)
          (wordToFreeAlg X (FreeMonoid.ofList
            ((FreeMonoid.toList (FreeMonoid.of x)).drop (c.1 + 1) ++ FreeMonoid.toList w ++
              (FreeMonoid.toList (FreeMonoid.of x)).take c.1))) y)
      (fun _ => rfl), Fin.sum_univ_one]
    have hget : (FreeMonoid.toList (FreeMonoid.of x)).get ((finCongr hlen).symm 0) = x := rfl
    have hval0 : ((finCongr hlen).symm 0).1 = 0 := rfl
    rw [hget, hval0, h2]
    simp only [LinearMap.single_apply, Pi.single_apply]
    split_ifs <;> rfl
  exact LinearMap.congr_fun heq v

private lemma cycBLeft_mul (X : Type*) (a b c : FreeAlgebra ℂ X) :
    cycBLeft X (a * b) c = cycBLeft X a (b * c) + cycBLeft X b (c * a) := by
  classical
  have hwords : ∀ l₁ l₂ l₃ : List X,
      cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁) * wordToFreeAlg X (FreeMonoid.ofList l₂))
          (wordToFreeAlg X (FreeMonoid.ofList l₃)) =
        cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁))
          (wordToFreeAlg X (FreeMonoid.ofList l₂) * wordToFreeAlg X (FreeMonoid.ofList l₃)) +
        cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₂))
          (wordToFreeAlg X (FreeMonoid.ofList l₃) * wordToFreeAlg X (FreeMonoid.ofList l₁)) := by
    intro l₁ l₂ l₃
    rw [← wordToFreeAlg_ofList_append, ← wordToFreeAlg_ofList_append, ← wordToFreeAlg_ofList_append]
    unfold cycBLeft
    simp only [freeAlgLinear_word]
    change ∑ i : Fin (l₁ ++ l₂).length,
        Pi.single (M := fun _ => FreeAlgebra ℂ X) ((l₁ ++ l₂).get i)
          (wordToFreeAlg X (FreeMonoid.ofList ((l₁ ++ l₂).drop (i.1 + 1) ++ l₃ ++ (l₁ ++ l₂).take i.1))) =
      (∑ i : Fin l₁.length,
        Pi.single (M := fun _ => FreeAlgebra ℂ X) (l₁.get i)
          (wordToFreeAlg X (FreeMonoid.ofList (l₁.drop (i.1 + 1) ++ (l₂ ++ l₃) ++ l₁.take i.1)))) +
      (∑ j : Fin l₂.length,
        Pi.single (M := fun _ => FreeAlgebra ℂ X) (l₂.get j)
          (wordToFreeAlg X (FreeMonoid.ofList (l₂.drop (j.1 + 1) ++ (l₃ ++ l₁) ++ l₂.take j.1))))
    let eFin : Fin l₁.length ⊕ Fin l₂.length ≃ Fin (l₁ ++ l₂).length :=
      (finSumFinEquiv (m := l₁.length) (n := l₂.length)).trans
        (finCongr (List.length_append (as := l₁) (bs := l₂)).symm)
    rw [← Fintype.sum_equiv eFin
      (fun s => Pi.single (M := fun _ => FreeAlgebra ℂ X) ((l₁ ++ l₂).get (eFin s))
        (wordToFreeAlg X (FreeMonoid.ofList ((l₁ ++ l₂).drop ((eFin s).1 + 1) ++ l₃ ++ (l₁ ++ l₂).take (eFin s).1))))
      (fun i => Pi.single (M := fun _ => FreeAlgebra ℂ X) ((l₁ ++ l₂).get i)
        (wordToFreeAlg X (FreeMonoid.ofList ((l₁ ++ l₂).drop (i.1 + 1) ++ l₃ ++ (l₁ ++ l₂).take i.1))))
      (fun _ => rfl), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : (eFin (Sum.inl i)).1 = i.1 := rfl
      have hget : (l₁ ++ l₂).get (eFin (Sum.inl i)) = l₁.get i := by
        simp [List.get_eq_getElem, hidx, List.getElem_append_left i.2]
      have hdrop : (l₁ ++ l₂).drop (i.1 + 1) = l₁.drop (i.1 + 1) ++ l₂ :=
        List.drop_append_of_le_length (Nat.succ_le_of_lt i.2)
      have htake : (l₁ ++ l₂).take i.1 = l₁.take i.1 :=
        List.take_append_of_le_length (le_of_lt i.2)
      simp only [hget, hidx, hdrop, htake, List.append_assoc]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : (eFin (Sum.inr j)).1 = l₁.length + j.1 := rfl
      have hget : (l₁ ++ l₂).get (eFin (Sum.inr j)) = l₂.get j := by
        simp [List.get_eq_getElem, hidx]
      have hdrop : (l₁ ++ l₂).drop (l₁.length + j.1 + 1) = l₂.drop (j.1 + 1) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        congr 1; omega
      have htake : (l₁ ++ l₂).take (l₁.length + j.1) = l₁ ++ l₂.take j.1 := by
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      simp only [hget, hidx, hdrop, htake, List.append_assoc]
  have liftC : ∀ (l₁ l₂ : List X) (c : FreeAlgebra ℂ X),
      cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁) * wordToFreeAlg X (FreeMonoid.ofList l₂)) c =
        cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁)) (wordToFreeAlg X (FreeMonoid.ofList l₂) * c) +
        cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₂)) (c * wordToFreeAlg X (FreeMonoid.ofList l₁)) := by
    intro l₁ l₂
    exact LinearMap.congr_fun (freeAlgLinear_ext_list
      (φ₁ := cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁) * wordToFreeAlg X (FreeMonoid.ofList l₂)))
      (φ₂ := (cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁))).comp (LinearMap.mulLeft ℂ (wordToFreeAlg X (FreeMonoid.ofList l₂))) +
        (cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₂))).comp (LinearMap.mulRight ℂ (wordToFreeAlg X (FreeMonoid.ofList l₁))))
      fun l₃ => hwords l₁ l₂ l₃)
  have liftB : ∀ (l₁ : List X) (b c : FreeAlgebra ℂ X),
      cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁) * b) c =
        cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁)) (b * c) +
          cycBLeft X b (c * wordToFreeAlg X (FreeMonoid.ofList l₁)) := by
    intro l₁ b c
    let φ₁ : FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) :=
      { toFun := fun b => cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁) * b) c
        map_add' := fun b₁ b₂ => by rw [mul_add, map_add, LinearMap.add_apply]
        map_smul' := fun r b => by rw [mul_smul_comm, map_smul, LinearMap.smul_apply]; rfl }
    let φ₂ : FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) :=
      { toFun := fun b => cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l₁)) (b * c) +
          cycBLeft X b (c * wordToFreeAlg X (FreeMonoid.ofList l₁))
        map_add' := fun b₁ b₂ => by rw [add_mul, map_add, map_add, LinearMap.add_apply]; abel
        map_smul' := fun r b => by rw [smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, smul_add]; rfl }
    exact LinearMap.congr_fun (freeAlgLinear_ext_list (φ₁ := φ₁) (φ₂ := φ₂) fun l₂ => liftC l₁ l₂ c) b
  let ψ₁ : FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) :=
    { toFun := fun a => cycBLeft X (a * b) c
      map_add' := fun a₁ a₂ => by rw [add_mul, map_add, LinearMap.add_apply]
      map_smul' := fun r a => by rw [smul_mul_assoc, map_smul, LinearMap.smul_apply]; rfl }
  let ψ₂ : FreeAlgebra ℂ X →ₗ[ℂ] (X → FreeAlgebra ℂ X) :=
    { toFun := fun a => cycBLeft X a (b * c) + cycBLeft X b (c * a)
      map_add' := fun a₁ a₂ => by rw [mul_add, map_add, map_add, LinearMap.add_apply]; abel
      map_smul' := fun r a => by rw [mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, smul_add]; rfl }
  exact LinearMap.congr_fun (freeAlgLinear_ext_list (φ₁ := ψ₁) (φ₂ := ψ₂) fun l₁ => liftB l₁ b c) a

private lemma cycB_ofList_eq_sum_rot (X : Type*) (l : List X) :
    cycB X (wordToFreeAlg X (FreeMonoid.ofList l)) =
      ∑ i : Fin l.length, wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) := by
  classical
  have h1 : (1 : FreeAlgebra ℂ X) = wordToFreeAlg X (FreeMonoid.ofList ([] : List X)) :=
    (wordToFreeAlg_one X).symm
  change cycBLeft X (wordToFreeAlg X (FreeMonoid.ofList l)) 1 = _
  rw [h1]
  unfold cycBLeft
  rw [freeAlgLinear_word, freeAlgLinear_word]
  change ∑ i : Fin l.length,
      Pi.single (M := fun _ => FreeAlgebra ℂ X) (l.get i)
        (wordToFreeAlg X (FreeMonoid.ofList (l.drop (i.1 + 1) ++ [] ++ l.take i.1))) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordRot_iterate_ofList X l i.1 (le_of_lt i.2)]
  have hcons : l.drop i.1 ++ l.take i.1 = l.get i :: (l.drop (i.1 + 1) ++ l.take i.1) := by
    rw [List.drop_eq_getElem_cons i.2, List.cons_append]; rfl
  rw [hcons]
  unfold wordTail
  rw [freeAlgLinear_word]
  change Pi.single (M := fun _ => FreeAlgebra ℂ X) (l.get i)
      (wordToFreeAlg X (FreeMonoid.ofList (l.drop (i.1 + 1) ++ [] ++ l.take i.1))) =
    Pi.single (M := fun _ => FreeAlgebra ℂ X) (l.get i)
      (wordToFreeAlg X (FreeMonoid.ofList (l.drop (i.1 + 1) ++ l.take i.1)))
  rw [List.append_nil]

private lemma cycB_rot (X : Type*) (a : FreeAlgebra ℂ X) :
    cycB X (wordRot X a) = cycB X a := by
  have heq : (cycB X).comp (wordRot X) = cycB X := by
    apply freeAlgLinear_ext_list; intro l
    cases l with
    | nil =>
      change cycB X (wordRot X (wordToFreeAlg X (FreeMonoid.ofList []))) = _
      have h0 : wordRot X (wordToFreeAlg X (FreeMonoid.ofList [])) =
          wordToFreeAlg X (FreeMonoid.ofList []) := by
        rw [wordRot, freeAlgLinear_word]; exact (wordToFreeAlg_one X).symm
      rw [h0]
    | cons x t =>
      change cycB X (wordRot X (wordToFreeAlg X (FreeMonoid.ofList (x :: t)))) =
        cycB X (wordToFreeAlg X (FreeMonoid.ofList (x :: t)))
      have hrot : wordRot X (wordToFreeAlg X (FreeMonoid.ofList (x :: t))) =
          wordToFreeAlg X (FreeMonoid.ofList (t ++ [x])) := by
        rw [wordRot, freeAlgLinear_word]; rfl
      rw [hrot, cycB_ofList_eq_sum_rot, cycB_ofList_eq_sum_rot]
      have hlen_eq : (t ++ [x]).length = t.length + 1 := by simp
      have hR : ∑ i : Fin (t ++ [x]).length,
            wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList (t ++ [x])))) =
          ∑ i : Fin (t.length + 1),
            wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList (t ++ [x])))) :=
        Fintype.sum_equiv (finCongr hlen_eq) _ _ fun _ => rfl
      rw [hR]
      change _ = ∑ i : Fin (t.length + 1),
          wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList (x :: t))))
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, add_comm]
      congr 1
      · have hlast : (wordRot X)^[t.length] (wordToFreeAlg X (FreeMonoid.ofList (t ++ [x]))) =
            wordToFreeAlg X (FreeMonoid.ofList (x :: t)) := by
          rw [wordRot_iterate_ofList X (t ++ [x]) t.length (by simp),
            List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
            List.take_append_of_le_length le_rfl, List.take_length, List.singleton_append]
        simp only [Fin.val_last, Fin.val_zero]
        rw [hlast]; rfl
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [← hrot, ← Function.iterate_succ_apply (wordRot X) i.1]
  exact LinearMap.congr_fun heq a

private lemma cycB_freeLieActionMap (X : Type*) [Fintype X] (f : X → FreeAlgebra ℂ X) :
    cycB X (freeLieActionMap X (FreeAlgebra ℂ X) f) = 0 := by
  rw [freeLieActionMap_freeAlgebra, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [map_sub, ← wordRot_ι_mul, cycB_rot, sub_self]

private lemma freeLieActionMap_cycB (X : Type*) [Fintype X] (a : FreeAlgebra ℂ X) :
    freeLieActionMap X (FreeAlgebra ℂ X) (cycB X a) = 0 := by
  classical
  have heq : (freeLieActionMap X (FreeAlgebra ℂ X)).comp (cycB X) = 0 := by
    apply freeAlgLinear_ext_list; intro l
    change freeLieActionMap X (FreeAlgebra ℂ X) (cycB X (wordToFreeAlg X (FreeMonoid.ofList l))) = 0
    rw [freeLieActionMap_freeAlgebra, cycB_ofList_eq_sum_rot]
    have hswap : ∀ i : Fin l.length,
        ∑ x : X, (FreeAlgebra.ι ℂ x *
            wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) x -
          wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) x * FreeAlgebra.ι ℂ x) =
        (wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l)) -
          (wordRot X)^[i.1 + 1] (wordToFreeAlg X (FreeMonoid.ofList l)) := by
      intro i
      rw [wordRot_iterate_ofList X l i.1 (le_of_lt i.2)]
      have hcons : l.drop i.1 ++ l.take i.1 = l.get i :: (l.drop (i.1 + 1) ++ l.take i.1) := by
        rw [List.drop_eq_getElem_cons i.2, List.cons_append]; rfl
      rw [Function.iterate_succ_apply', wordRot_iterate_ofList X l i.1 (le_of_lt i.2), hcons]
      have htail : wordTail X (wordToFreeAlg X (FreeMonoid.ofList (l.get i :: (l.drop (i.1 + 1) ++ l.take i.1)))) =
          Pi.single (l.get i) (wordToFreeAlg X (FreeMonoid.ofList (l.drop (i.1 + 1) ++ l.take i.1))) := by
        unfold wordTail; rw [freeAlgLinear_word]; rfl
      rw [htail, Finset.sum_eq_single (l.get i)]
      · rw [Pi.single_eq_same, ← wordRot_ι_mul, ← wordToFreeAlg_ofList_cons]
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero, zero_mul, sub_zero]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hdist :
        ∑ x : X, (FreeAlgebra.ι ℂ x *
            (∑ i : Fin l.length, wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) x) -
          (∑ i : Fin l.length, wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) x) *
            FreeAlgebra.ι ℂ x) =
        ∑ i : Fin l.length, ∑ x : X,
          (FreeAlgebra.ι ℂ x * wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) x -
           wordTail X ((wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) x * FreeAlgebra.ι ℂ x) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    simp_rw [Finset.sum_apply]
    rw [hdist]
    simp_rw [hswap]
    -- Telescoping sum `∑ i : Fin m, (g i - g (i + 1)) = g 0 - g m`!
    have hteles : ∀ (m : ℕ) (g : ℕ → FreeAlgebra ℂ X),
        ∑ i : Fin m, (g i.1 - g (i.1 + 1)) = g 0 - g m := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; abel
    rw [hteles l.length (fun k => (wordRot X)^[k] (wordToFreeAlg X (FreeMonoid.ofList l)))]
    have hfull : (wordRot X)^[l.length] (wordToFreeAlg X (FreeMonoid.ofList l)) =
        wordToFreeAlg X (FreeMonoid.ofList l) := by
      rw [wordRot_iterate_ofList X l l.length le_rfl, List.drop_length, List.nil_append, List.take_length]
    rw [hfull, Function.iterate_zero_apply, sub_self]
  exact LinearMap.congr_fun heq a

/-- Inverse map `cycBInv X f = wordScale X (∑ x, ι x * f x)`. -/
private noncomputable def cycBInv (X : Type*) [Fintype X] :
    (X → FreeAlgebra ℂ X) →ₗ[ℂ] FreeAlgebra ℂ X where
  toFun f := wordScale X (∑ x : X, FreeAlgebra.ι ℂ x * f x)
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, map_smul, RingHom.id_apply]

private lemma cycB_cycBInv_of_ker (X : Type*) [Fintype X]
    (f : X → FreeAlgebra ℂ X) (hf : freeLieActionMap X (FreeAlgebra ℂ X) f = 0) :
    cycB X (cycBInv X f) = f := by
  classical
  let A : FreeAlgebra ℂ X := ∑ x : X, FreeAlgebra.ι ℂ x * f x
  have hrotA : wordRot X A = A := by
    have hsub : A - wordRot X A = freeLieActionMap X (FreeAlgebra ℂ X) f := by
      rw [freeLieActionMap_freeAlgebra]
      change (∑ x : X, FreeAlgebra.ι ℂ x * f x) - wordRot X (∑ x : X, FreeAlgebra.ι ℂ x * f x) =
        ∑ x : X, (FreeAlgebra.ι ℂ x * f x - f x * FreeAlgebra.ι ℂ x)
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [wordRot_ι_mul]
    rw [hf] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have htailA : wordTail X A = f := by
    change wordTail X (∑ x : X, FreeAlgebra.ι ℂ x * f x) = f
    rw [map_sum]
    ext y
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · rw [wordTail_ι_mul, Pi.single_eq_same]
    · intro x _ hxy; rw [wordTail_ι_mul, Pi.single_eq_of_ne (Ne.symm hxy)]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hdeg0A : wordDegProj X 0 A = 0 := by
    change wordDegProj X 0 (∑ x : X, FreeAlgebra.ι ℂ x * f x) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have heq : (wordDegProj X 0).comp (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ x)) = 0 := by
      apply freeAlgLinear_ext_list; intro l
      change wordDegProj X 0 (FreeAlgebra.ι ℂ x * wordToFreeAlg X (FreeMonoid.ofList l)) = 0
      rw [← wordToFreeAlg_ofList_cons, wordDegProj, freeAlgLinear_word]
      simp
    exact LinearMap.congr_fun heq (f x)
  have hsum_deg : ∃ s : Finset ℕ, A = ∑ m ∈ s, wordDegProj X m A := by
    obtain ⟨supp, cf, hA_words⟩ := freeAlg_eq_sum_words A
    refine ⟨supp.image (fun w => (FreeMonoid.toList w).length), ?_⟩
    conv_lhs => rw [hA_words]
    conv_rhs =>
      arg 2; ext m
      rw [hA_words, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_eq_single (FreeMonoid.toList w).length]
    · rw [map_smul, wordDegProj, freeAlgLinear_word, if_pos rfl]
    · intro m _ hm
      rw [map_smul, wordDegProj, freeAlgLinear_word, if_neg (Ne.symm hm), smul_zero]
    · intro hmem; exact absurd (Finset.mem_image_of_mem _ hw) hmem
  rcases hsum_deg with ⟨s, hs⟩
  have hrot_deg : ∀ (m : ℕ) (b : FreeAlgebra ℂ X),
      wordRot X (wordDegProj X m b) = wordDegProj X m (wordRot X b) := by
    intro m
    exact LinearMap.congr_fun (freeAlgLinear_ext_list (φ₁ := (wordRot X).comp (wordDegProj X m))
      (φ₂ := (wordDegProj X m).comp (wordRot X)) fun l => by
      change wordRot X (wordDegProj X m (wordToFreeAlg X (FreeMonoid.ofList l))) =
        wordDegProj X m (wordRot X (wordToFreeAlg X (FreeMonoid.ofList l)))
      rw [wordDegProj, freeAlgLinear_word]
      cases l with
      | nil =>
        have hrot0 : wordRot X (wordToFreeAlg X (FreeMonoid.ofList [])) =
            wordToFreeAlg X (FreeMonoid.ofList []) := by
          rw [wordRot, freeAlgLinear_word]; exact (wordToFreeAlg_one X).symm
        rw [hrot0, freeAlgLinear_word]
        split_ifs
        · exact hrot0
        · exact map_zero _
      | cons x t =>
        have hrot1 : wordRot X (wordToFreeAlg X (FreeMonoid.ofList (x :: t))) =
            wordToFreeAlg X (FreeMonoid.ofList (t ++ [x])) := by
          rw [wordRot, freeAlgLinear_word]; rfl
        rw [hrot1, freeAlgLinear_word]
        have hlen : (FreeMonoid.toList (FreeMonoid.ofList (t ++ [x]))).length =
            (FreeMonoid.toList (FreeMonoid.ofList (x :: t))).length := by simp
        rw [hlen]
        split_ifs
        · exact hrot1
        · exact map_zero _)
  have hscale_deg : ∀ (m : ℕ) (b : FreeAlgebra ℂ X), 1 ≤ m →
      wordScale X (wordDegProj X m b) = (m : ℂ)⁻¹ • wordDegProj X m b := by
    intro m b hm
    have heq : (wordScale X).comp (wordDegProj X m) = (m : ℂ)⁻¹ • wordDegProj X m := by
      apply freeAlgLinear_ext; intro w
      change wordScale X (wordDegProj X m (wordToFreeAlg X w)) =
        (m : ℂ)⁻¹ • wordDegProj X m (wordToFreeAlg X w)
      rw [wordDegProj, freeAlgLinear_word]
      by_cases hlen : (FreeMonoid.toList w).length = m
      · rw [if_pos hlen, wordScale, freeAlgLinear_word, if_neg (by omega), hlen]
      · rw [if_neg hlen, map_zero, smul_zero]
    exact LinearMap.congr_fun heq b
  have hcycB_deg : ∀ (m : ℕ) (b : FreeAlgebra ℂ X),
      cycB X (wordDegProj X m b) =
        ∑ i : Fin m, wordTail X ((wordRot X)^[i.1] (wordDegProj X m b)) := by
    intro m b
    have hpow : ∀ k (x : FreeAlgebra ℂ X), ((wordRot X) ^ k) x = (wordRot X)^[k] x := fun k x => by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
    have heq : (cycB X).comp (wordDegProj X m) =
        ∑ i : Fin m, (wordTail X).comp (((wordRot X) ^ i.1).comp (wordDegProj X m)) := by
      apply freeAlgLinear_ext_list; intro l
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, hpow]
      rw [wordDegProj, freeAlgLinear_word]
      by_cases hlen : l.length = m
      · change cycB X (if l.length = m then wordToFreeAlg X (FreeMonoid.ofList l) else 0) =
          ∑ i : Fin m, wordTail X ((wordRot X)^[i.1] (if l.length = m then wordToFreeAlg X (FreeMonoid.ofList l) else 0))
        rw [if_pos hlen, cycB_ofList_eq_sum_rot]
        exact Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
      · change cycB X (if l.length = m then wordToFreeAlg X (FreeMonoid.ofList l) else 0) =
          ∑ i : Fin m, wordTail X ((wordRot X)^[i.1] (if l.length = m then wordToFreeAlg X (FreeMonoid.ofList l) else 0))
        rw [if_neg hlen, map_zero]
        symm; refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : ∀ k, (wordRot X)^[k] 0 = 0 := fun k => by
          induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
        rw [h0, map_zero]
    have := LinearMap.congr_fun heq b
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, hpow] at this
    exact this
  -- Now finish `cycB X (wordScale X A) = wordTail X A = f`!
  change cycB X (wordScale X A) = f
  rw [← htailA]
  conv_lhs => rw [hs, map_sum, map_sum]
  conv_rhs => rw [hs, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst hm; rw [hdeg0A, map_zero, map_zero, map_zero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [hscale_deg m A hm1, map_smul, hcycB_deg m A]
    have hrot_m : wordRot X (wordDegProj X m A) = wordDegProj X m A := by
      rw [hrot_deg, hrotA]
    have hiter : ∀ k : ℕ, (wordRot X)^[k] (wordDegProj X m A) = wordDegProj X m A := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hrot_m]
    simp_rw [hiter]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm)]

private lemma sub_cycBInv_cycB_mem_range (X : Type*) [Fintype X]
    (a : FreeAlgebra ℂ X) (heps : wordEps X a = 0) :
    a - cycBInv X (cycB X a) ∈ LinearMap.range (freeLieActionMap X (FreeAlgebra ℂ X)) := by
  classical
  -- Show for any `b : FreeAlgebra ℂ X`, `b - wordEps X b • 1 - cycBInv X (cycB X b) ∈ range α`!
  suffices hall : ∀ b : FreeAlgebra ℂ X,
      b - wordEps X b • (1 : FreeAlgebra ℂ X) - cycBInv X (cycB X b) ∈
        LinearMap.range (freeLieActionMap X (FreeAlgebra ℂ X)) by
    have h := hall a
    rwa [heps, zero_smul, sub_zero] at h
  -- First note for EVERY `l : List X` and EVERY `k ≤ l.length`, `w - rot^k w ∈ range α`!
  have hrot_sub : ∀ (l : List X),
      wordToFreeAlg X (FreeMonoid.ofList l) - wordRot X (wordToFreeAlg X (FreeMonoid.ofList l)) ∈
        LinearMap.range (freeLieActionMap X (FreeAlgebra ℂ X)) := by
    intro l
    cases l with
    | nil =>
      have h0 : wordRot X (wordToFreeAlg X (FreeMonoid.ofList [])) =
          wordToFreeAlg X (FreeMonoid.ofList []) := by
        rw [wordRot, freeAlgLinear_word]; exact (wordToFreeAlg_one X).symm
      rw [h0, sub_self]; exact Submodule.zero_mem _
    | cons x t =>
      rw [wordToFreeAlg_ofList_cons, wordRot_ι_mul]
      refine ⟨Pi.single (M := fun _ => FreeAlgebra ℂ X) x (wordToFreeAlg X (FreeMonoid.ofList t)), ?_⟩
      rw [freeLieActionMap_freeAlgebra, Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Pi.single_eq_of_ne hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
  have hrot_iter_sub : ∀ (l : List X) (k : ℕ) (hk : k ≤ l.length),
      wordToFreeAlg X (FreeMonoid.ofList l) -
        (wordRot X)^[k] (wordToFreeAlg X (FreeMonoid.ofList l)) ∈
          LinearMap.range (freeLieActionMap X (FreeAlgebra ℂ X)) := by
    intro l k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : wordToFreeAlg X (FreeMonoid.ofList l) -
          (wordRot X)^[k + 1] (wordToFreeAlg X (FreeMonoid.ofList l)) =
        (wordToFreeAlg X (FreeMonoid.ofList l) - (wordRot X)^[k] (wordToFreeAlg X (FreeMonoid.ofList l))) +
        ((wordRot X)^[k] (wordToFreeAlg X (FreeMonoid.ofList l)) -
          wordRot X ((wordRot X)^[k] (wordToFreeAlg X (FreeMonoid.ofList l)))) := by
        rw [Function.iterate_succ_apply']; abel
      rw [h1]
      refine Submodule.add_mem _ (ih (Nat.le_of_succ_le hk)) ?_
      rw [wordRot_iterate_ofList X l k (Nat.le_of_succ_le hk)]
      exact hrot_sub _
  -- Now prove `b - wordEps b • 1 - cycBInv (cycB b) ∈ range α` on words via `Submodule.comap`!
  let Φ : FreeAlgebra ℂ X →ₗ[ℂ] FreeAlgebra ℂ X :=
    LinearMap.id - (LinearMap.smulRight (wordEps X).toLinearMap (1 : FreeAlgebra ℂ X)) -
      (cycBInv X).comp (cycB X)
  have hmem : ∀ l : List X,
      Φ (wordToFreeAlg X (FreeMonoid.ofList l)) ∈ LinearMap.range (freeLieActionMap X (FreeAlgebra ℂ X)) := by
    intro l
    change wordToFreeAlg X (FreeMonoid.ofList l) -
        wordEps X (wordToFreeAlg X (FreeMonoid.ofList l)) • 1 -
        cycBInv X (cycB X (wordToFreeAlg X (FreeMonoid.ofList l))) ∈ _
    rw [wordEps_ofList]
    cases l with
    | nil =>
      rw [if_pos rfl, one_smul]
      have h1 : wordToFreeAlg X (FreeMonoid.ofList ([] : List X)) = 1 := wordToFreeAlg_one X
      rw [h1, sub_self, zero_sub]
      have hB0 : cycB X (1 : FreeAlgebra ℂ X) = 0 := by
        rw [← h1, cycB_ofList_eq_sum_rot]; simp
      rw [hB0, map_zero, neg_zero]; exact Submodule.zero_mem _
    | cons x t =>
      set l := x :: t
      have hne : l ≠ [] := List.cons_ne_nil x t
      rw [if_neg hne, zero_smul, sub_zero]
      -- Compute `∑ y, ι y * cycB (word l) y = ∑ i : Fin l.length, rot^i (word l)`!
      have hsum_rot : ∑ y : X, FreeAlgebra.ι ℂ y * cycB X (wordToFreeAlg X (FreeMonoid.ofList l)) y =
          ∑ i : Fin l.length, (wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l)) := by
        rw [cycB_ofList_eq_sum_rot]
        simp_rw [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wordRot_iterate_ofList X l i.1 (le_of_lt i.2)]
        have hcons : l.drop i.1 ++ l.take i.1 = l.get i :: (l.drop (i.1 + 1) ++ l.take i.1) := by
          rw [List.drop_eq_getElem_cons i.2, List.cons_append]; rfl
        rw [hcons]
        have htail : wordTail X (wordToFreeAlg X (FreeMonoid.ofList (l.get i :: (l.drop (i.1 + 1) ++ l.take i.1)))) =
            Pi.single (l.get i) (wordToFreeAlg X (FreeMonoid.ofList (l.drop (i.1 + 1) ++ l.take i.1))) := by
          unfold wordTail; rw [freeAlgLinear_word]; rfl
        rw [htail, Finset.sum_eq_single (l.get i)]
        · rw [Pi.single_eq_same, ← wordToFreeAlg_ofList_cons]
        · intro y _ hy; rw [Pi.single_eq_of_ne hy, mul_zero]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      have hscale : cycBInv X (cycB X (wordToFreeAlg X (FreeMonoid.ofList l))) =
          (l.length : ℂ)⁻¹ • ∑ i : Fin l.length, (wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l)) := by
        change wordScale X (∑ y : X, FreeAlgebra.ι ℂ y * cycB X (wordToFreeAlg X (FreeMonoid.ofList l)) y) = _
        rw [hsum_rot, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wordRot_iterate_ofList X l i.1 (le_of_lt i.2), wordScale, freeAlgLinear_word]
        have hlen : (l.drop i.1 ++ l.take i.1).length = l.length := by
          rw [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left (le_of_lt i.2)]
          omega
        change (if (l.drop i.1 ++ l.take i.1).length = 0 then 0 else
            ((l.drop i.1 ++ l.take i.1).length : ℂ)⁻¹ • wordToFreeAlg X (FreeMonoid.ofList (l.drop i.1 ++ l.take i.1))) = _
        rw [hlen, if_neg (List.length_pos_of_ne_nil hne).ne']
      rw [hscale]
      have hlpos : (l.length : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hne).ne'
      have hrewrite : wordToFreeAlg X (FreeMonoid.ofList l) -
            (l.length : ℂ)⁻¹ • ∑ i : Fin l.length, (wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l)) =
          (l.length : ℂ)⁻¹ • ∑ i : Fin l.length,
            (wordToFreeAlg X (FreeMonoid.ofList l) - (wordRot X)^[i.1] (wordToFreeAlg X (FreeMonoid.ofList l))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, inv_smul_smul₀ hlpos]
      rw [hrewrite]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => hrot_iter_sub l i.1 (le_of_lt i.2))
  -- Lift from words to all `b : FreeAlgebra ℂ X`!
  intro b
  obtain ⟨supp, cf, hb_words⟩ := freeAlg_eq_sum_words b
  change Φ b ∈ _
  rw [hb_words, map_sum]
  exact Submodule.sum_mem _ fun w _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hmem (FreeMonoid.toList w))

/-- **Step 7.2**: `cycBLeft (freeLieToFreeAlgebra X y)` preserves `pbwSymSubmodule X q`! -/
private lemma cycBLeft_freeLie_mem_pbwSym {X : Type*} (y : FreeLieAlgebra ℂ X) (q : ℕ)
    (w : FreeAlgebra ℂ X) (hw : w ∈ pbwSymSubmodule X q) (x : X) :
    cycBLeft X (freeLieToFreeAlgebra X y) w x ∈ pbwSymSubmodule X q := by
  classical
  let S : LieSubalgebra ℂ (FreeLieAlgebra ℂ X) :=
    { carrier := {z | ∀ (k : ℕ) (a : FreeAlgebra ℂ X), a ∈ pbwSymSubmodule X k → ∀ t : X,
        cycBLeft X (freeLieToFreeAlgebra X z) a t ∈ pbwSymSubmodule X k}
      add_mem' := fun {a b} ha hb k u hu t => by
        show cycBLeft X (freeLieToFreeAlgebra X (a + b)) u t ∈ pbwSymSubmodule X k
        rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply]
        exact Submodule.add_mem _ (ha k u hu t) (hb k u hu t)
      zero_mem' := fun k u _ t => by
        show cycBLeft X (freeLieToFreeAlgebra X 0) u t ∈ pbwSymSubmodule X k
        simp
      smul_mem' := fun c {a} ha k u hu t => by
        show cycBLeft X (freeLieToFreeAlgebra X (c • a)) u t ∈ pbwSymSubmodule X k
        rw [map_smul, map_smul, LinearMap.smul_apply, Pi.smul_apply]
        exact Submodule.smul_mem _ c (ha k u hu t)
      lie_mem' := fun {a b} ha hb k u hu t => by
        show cycBLeft X (freeLieToFreeAlgebra X ⁅a, b⁆) u t ∈ pbwSymSubmodule X k
        have hbr : freeLieToFreeAlgebra X ⁅a, b⁆ =
            freeLieToFreeAlgebra X a * freeLieToFreeAlgebra X b -
              freeLieToFreeAlgebra X b * freeLieToFreeAlgebra X a := by
          let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
          let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
          exact (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ)).map_lie a b
        have hstep : cycBLeft X (freeLieToFreeAlgebra X ⁅a, b⁆) u =
            cycBLeft X (freeLieToFreeAlgebra X a) ⁅b, u⁆ -
              cycBLeft X (freeLieToFreeAlgebra X b) ⁅a, u⁆ := by
          rw [hbr, map_sub, LinearMap.sub_apply, cycBLeft_mul, cycBLeft_mul]
          change _ = cycBLeft X (freeLieToFreeAlgebra X a)
              (freeLieToFreeAlgebra X b * u - u * freeLieToFreeAlgebra X b) -
            cycBLeft X (freeLieToFreeAlgebra X b)
              (freeLieToFreeAlgebra X a * u - u * freeLieToFreeAlgebra X a)
          rw [map_sub, map_sub]; abel
        rw [hstep, Pi.sub_apply]
        exact Submodule.sub_mem _
          (ha k ⁅b, u⁆ ((pbwSymSubmodule X k).lie_mem hu) t)
          (hb k ⁅a, u⁆ ((pbwSymSubmodule X k).lie_mem hu) t) }
  have hS : S = ⊤ := freeLie_lieSubalgebra_eq_top S fun z k u hu t => by
    show cycBLeft X (freeLieToFreeAlgebra X (FreeLieAlgebra.of ℂ z)) u t ∈ pbwSymSubmodule X k
    have hof : freeLieToFreeAlgebra X (FreeLieAlgebra.of ℂ z) = FreeAlgebra.ι ℂ z := by
      let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
      let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
      exact FreeLieAlgebra.lift_of_apply (FreeAlgebra.ι ℂ) z
    rw [hof, cycBLeft_ι]
    by_cases htz : t = z
    · subst htz; simpa using hu
    · simp [Pi.single_eq_of_ne htz]
  have hy : y ∈ S := by rw [hS]; trivial
  exact hy q w hw x

/-- `cycB X` maps `pbwSymSubmodule X (q + 1)` into `X → pbwSymSubmodule X q`! -/
private lemma cycB_mem_pbwSym {X : Type*} (q : ℕ) (a : FreeAlgebra ℂ X)
    (ha : a ∈ pbwSymSubmodule X (q + 1)) (x : X) :
    cycB X a x ∈ pbwSymSubmodule X q := by
  classical
  have ha' : a ∈ Submodule.span ℂ (Set.range (pbwSymElem X (q := q + 1))) := ha
  clear ha
  induction ha' using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [map_smul, Pi.smul_apply]; exact Submodule.smul_mem _ c hu
  | mem u hu =>
    rcases hu with ⟨v, rfl⟩
    -- Helper: `cycBLeft (prod l) c = ∑ k : Fin l.length, cycBLeft (l.get k) (prod (l.drop (k+1)) * c * prod (l.take k))`
    have hprod : ∀ (n : ℕ) (f : Fin n → FreeAlgebra ℂ X) (c : FreeAlgebra ℂ X),
        cycBLeft X (List.ofFn f).prod c =
          ∑ k : Fin n, cycBLeft X (f k)
            (((List.ofFn f).drop (k.1 + 1)).prod * c * ((List.ofFn f).take k.1).prod) := by
      intro n
      induction n with
      | zero =>
        intro f c
        change cycBLeft X 1 c = 0
        rw [← wordToFreeAlg_one]
        have hstep : ∀ w : FreeMonoid X, cycBLeft X (wordToFreeAlg X 1) (wordToFreeAlg X w) = 0 := by
          intro w; unfold cycBLeft; rw [freeAlgLinear_word, freeAlgLinear_word]
          exact Fin.sum_univ_zero _
        exact LinearMap.congr_fun (freeAlgLinear_ext (φ₁ := cycBLeft X (wordToFreeAlg X 1)) (φ₂ := 0) hstep) c
      | succ n ih =>
        intro f c
        rw [List.ofFn_succ, List.prod_cons, cycBLeft_mul, Fin.sum_univ_succ]
        congr 1
        · simp
        · rw [ih (fun i => f i.succ) (c * f 0)]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp only [List.drop_succ_cons, mul_assoc]
          rfl
    have hcyc_sym2 : cycB X (pbwSymElem X v) =
        ∑ k : Fin (q + 1), ∑ σ : Equiv.Perm (Fin (q + 1)),
          cycBLeft X (freeLieToFreeAlgebra X (v (σ k)))
            (((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).drop (k.1 + 1)).prod *
              ((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).take k.1).prod) := by
      change cycBLeft X (pbwSymElem X v) 1 = _
      unfold pbwSymElem
      rw [map_sum, LinearMap.sum_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin (q + 1)),
          cycBLeft X (List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).prod 1 =
          ∑ k : Fin (q + 1), cycBLeft X (freeLieToFreeAlgebra X (v (σ k)))
            (((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).drop (k.1 + 1)).prod *
              ((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).take k.1).prod) := by
        intro σ
        rw [hprod (q + 1) (fun i => freeLieToFreeAlgebra X (v (σ i))) 1]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_one]
      simp_rw [hterm]
      exact Finset.sum_comm
    rw [hcyc_sym2, Finset.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    -- Reindex `σ` by the cyclic shift `rotFin k : Perm (Fin (q + 1))` mapping `0 ↦ k`, `i.succ ↦ (k + 1 + i) mod (q + 1)`!
    let rotFin : Equiv.Perm (Fin (q + 1)) :=
      { toFun := fun i => ⟨(k.1 + i.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
        invFun := fun i => ⟨(i.1 + (q + 1 - k.1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
        left_inv := fun i => Fin.ext (by
          dsimp only
          have hk := k.2; have hi := i.2
          rw [Nat.mod_add_mod]
          have h1 : k.1 + i.1 + (q + 1 - k.1) = i.1 + (q + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
        right_inv := fun i => Fin.ext (by
          dsimp only
          have hk := k.2; have hi := i.2
          rw [Nat.add_mod_mod]
          have h1 : k.1 + (i.1 + (q + 1 - k.1)) = i.1 + (q + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
    -- Reindex `σ ↦ σ * rotFin` (i.e. `i ↦ σ (rotFin i)`)!
    have hreindex :
        (∑ σ : Equiv.Perm (Fin (q + 1)),
          cycBLeft X (freeLieToFreeAlgebra X (v (σ k)))
            (((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).drop (k.1 + 1)).prod *
              ((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).take k.1).prod)) =
        ∑ τ : Equiv.Perm (Fin (q + 1)),
          cycBLeft X (freeLieToFreeAlgebra X (v (τ 0)))
            (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (τ i.succ))).prod := by
      refine Fintype.sum_equiv (Equiv.mulRight rotFin) _ _ fun σ => ?_
      change cycBLeft X (freeLieToFreeAlgebra X (v (σ k)))
          (((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).drop (k.1 + 1)).prod *
            ((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).take k.1).prod) =
        cycBLeft X (freeLieToFreeAlgebra X (v ((σ * rotFin) 0)))
          (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v ((σ * rotFin) i.succ))).prod
      have h0 : (σ * rotFin) 0 = σ k := by
        change σ (rotFin 0) = σ k
        congr 1; apply Fin.ext; simp [rotFin, Nat.mod_eq_of_lt k.2]
      rw [h0]
      congr 1
      -- Show `(ofFn g).drop (k+1) ++ (ofFn g).take k = ofFn (fun i : Fin q => g (rotFin i.succ))`!
      rw [← List.prod_append]
      congr 1
      apply List.ext_getElem
      · simp; omega
      · intro n hn1 hn2
        simp only [List.length_ofFn] at hn2
        rw [List.getElem_ofFn]
        have hlen_drop : ((List.ofFn fun i : Fin (q + 1) => freeLieToFreeAlgebra X (v (σ i))).drop (k.1 + 1)).length =
            q - k.1 := by simp
        by_cases hlt : n < q - k.1
        · rw [List.getElem_append_left (by omega), List.getElem_drop, List.getElem_ofFn]
          change freeLieToFreeAlgebra X (v (σ ⟨k.1 + 1 + n, _⟩)) =
            freeLieToFreeAlgebra X (v (σ (rotFin ⟨n + 1, _⟩)))
          congr 3; apply Fin.ext
          change k.1 + 1 + n = (k.1 + (n + 1)) % (q + 1)
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_ofFn]
          simp only [hlen_drop]
          change freeLieToFreeAlgebra X (v (σ ⟨n - (q - k.1), _⟩)) =
            freeLieToFreeAlgebra X (v (σ (rotFin ⟨n + 1, _⟩)))
          congr 3; apply Fin.ext
          change n - (q - k.1) = (k.1 + (n + 1)) % (q + 1)
          have h1 : k.1 + (n + 1) = (n - (q - k.1)) + (q + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hreindex]
    -- Group `τ : Perm (Fin (q + 1))` by `j = τ 0`!
    -- For each `j : Fin (q + 1)`, the fibers `{τ // τ 0 = j}` biject with `Perm (Fin q)` via `ρ ↦ Equiv.Perm.decomposeFin.symm (j, ρ)`!
    have hgroup :
        (∑ τ : Equiv.Perm (Fin (q + 1)),
          cycBLeft X (freeLieToFreeAlgebra X (v (τ 0)))
            (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (τ i.succ))).prod) =
        ∑ j : Fin (q + 1), cycBLeft X (freeLieToFreeAlgebra X (v j))
          (pbwSymElem X (fun i : Fin q => v (Equiv.swap 0 j i.succ))) := by
      rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
        (fun p : Fin (q + 1) × Equiv.Perm (Fin q) =>
          cycBLeft X (freeLieToFreeAlgebra X (v ((Equiv.Perm.decomposeFin.symm p) 0)))
            (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v ((Equiv.Perm.decomposeFin.symm p) i.succ))).prod)
        (fun τ : Equiv.Perm (Fin (q + 1)) =>
          cycBLeft X (freeLieToFreeAlgebra X (v (τ 0)))
            (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (τ i.succ))).prod)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pbwSymElem, map_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have h0 : (Equiv.Perm.decomposeFin.symm (j, ρ)) 0 = j := by
        simp [Equiv.Perm.decomposeFin_symm_apply_zero]
      rw [h0]
      congr 2
      apply congrArg List.ofFn
      ext i
      simp [Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [hgroup, Finset.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    exact cycBLeft_freeLie_mem_pbwSym (v j) q (pbwSymElem X (fun i : Fin q => v (Equiv.swap 0 j i.succ)))
      (Submodule.subset_span ⟨fun i : Fin q => v (Equiv.swap 0 j i.succ), rfl⟩) x

/-- `wordEps X` vanishes on `pbwSymSubmodule X (q + 1)`. -/
private lemma wordEps_eq_zero_of_mem_pbwSym {X : Type*} (q : ℕ) (a : FreeAlgebra ℂ X)
    (ha : a ∈ pbwSymSubmodule X (q + 1)) : wordEps X a = 0 := by
  have ha' : a ∈ Submodule.span ℂ (Set.range (pbwSymElem X (q := q + 1))) := ha
  clear ha
  induction ha' using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]
  | mem u hu =>
    rcases hu with ⟨v, rfl⟩
    rw [pbwSymElem, map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [List.ofFn_succ, List.prod_cons, map_mul]
    have h0 : wordEps X (freeLieToFreeAlgebra X (v (σ 0))) = 0 := by
      let eU := FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℂ X
      have heq : freeLieToFreeAlgebra X (v (σ 0)) = eU (UniversalEnvelopingAlgebra.ι ℂ (v (σ 0))) := by
        let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
        let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
        change FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ) (v (σ 0)) =
          UniversalEnvelopingAlgebra.lift ℂ (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ))
            (UniversalEnvelopingAlgebra.ι ℂ (v (σ 0)))
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      rw [heq]
      exact freeLieEps_ι X (v (σ 0))
    rw [h0, zero_mul]

set_option maxHeartbeats 1200000 in
/-- **Step 7.3**: PBW direct sum decomposition `FreeAlgebra ℂ X = ⨁ q, pbwSymSubmodule X q`
as `L(V)`-modules, yielding `L(V)`-equivariant projections `pbwProj X q`. -/
private noncomputable def pbwDecomp (X : Type*) :
    (⨁ q : ℕ, pbwSymSubmodule X q) ≃ₗ[ℂ] FreeAlgebra ℂ X := by
  classical
  let L := FreeLieAlgebra ℂ X
  let eU : UniversalEnvelopingAlgebra ℂ L ≃ₐ[ℂ] FreeAlgebra ℂ X :=
    FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℂ X
  have heU_ι : ∀ y : L, eU (UniversalEnvelopingAlgebra.ι ℂ y) = freeLieToFreeAlgebra X y := by
    intro y
    let : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
    let : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
    change UniversalEnvelopingAlgebra.lift ℂ (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ))
        (UniversalEnvelopingAlgebra.ι ℂ y) = FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ) y
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  let ι := Module.Basis.ofVectorSpaceIndex ℂ L
  let b := Module.Basis.ofVectorSpace ℂ L
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  -- Permutation invariance of `ueaListProd b l` modulo `ueaFilt L (l.length - 1)`:
  have hperm_diff : ∀ {l₁ l₂ : List ι}, l₁.Perm l₂ →
      ueaListProd b l₁ - ueaListProd b l₂ ∈ ueaFilt L (l₁.length - 1) := by
    intro l₁ l₂ hp
    induction hp with
    | nil => simp
    | @cons a t₁ t₂ hpt ih =>
      simp only [ueaListProd, List.map_cons, List.prod_cons, List.length_cons]
      have hsub : UniversalEnvelopingAlgebra.ι ℂ (b a) * (t₁.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod -
          UniversalEnvelopingAlgebra.ι ℂ (b a) * (t₂.map fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)).prod =
        UniversalEnvelopingAlgebra.ι ℂ (b a) * (ueaListProd b t₁ - ueaListProd b t₂) := by
        rw [mul_sub]; rfl
      rw [hsub]
      cases ht : t₁.length with
      | zero =>
        have ht1 : t₁ = [] := List.eq_nil_of_length_eq_zero ht
        have ht2 : t₂ = [] := by
          have := hpt.length_eq; rw [ht] at this; exact List.eq_nil_of_length_eq_zero this.symm
        subst ht1; subst ht2; simp
      | succ k =>
        rw [ht] at ih
        have h1 : UniversalEnvelopingAlgebra.ι ℂ (b a) ∈ ueaFilt L 1 := by
          have h : UniversalEnvelopingAlgebra.ι ℂ (b a) * (1 : UniversalEnvelopingAlgebra ℂ L) ∈ ueaFilt L 1 :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨b a, (1 : UniversalEnvelopingAlgebra ℂ L),
              Submodule.subset_span rfl, rfl⟩)
          simpa using h
        have hprod := ueaFilt_mul h1 ih
        have hle : 1 + (k + 1 - 1) ≤ k + 1 := by omega
        exact ueaFilt_mono L hle hprod
    | @swap x y l =>
      simp only [ueaListProd, List.map_cons, List.prod_cons, List.length_cons]
      have hbr : UniversalEnvelopingAlgebra.ι ℂ (b y) * UniversalEnvelopingAlgebra.ι ℂ (b x) -
          UniversalEnvelopingAlgebra.ι ℂ (b x) * UniversalEnvelopingAlgebra.ι ℂ (b y) =
          UniversalEnvelopingAlgebra.ι ℂ ⁅b y, b x⁆ := by
        let : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
        let : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L) := LieAlgebra.ofAssociativeAlgebra
        exact ((UniversalEnvelopingAlgebra.ι ℂ (L := L)).map_lie (b y) (b x)).symm
      have hfac : UniversalEnvelopingAlgebra.ι ℂ (b y) *
            (UniversalEnvelopingAlgebra.ι ℂ (b x) * ueaListProd b l) -
          UniversalEnvelopingAlgebra.ι ℂ (b x) *
            (UniversalEnvelopingAlgebra.ι ℂ (b y) * ueaListProd b l) =
          UniversalEnvelopingAlgebra.ι ℂ ⁅b y, b x⁆ * ueaListProd b l := by
        rw [← mul_assoc, ← mul_assoc, ← sub_mul, hbr]
      change UniversalEnvelopingAlgebra.ι ℂ (b y) *
            (UniversalEnvelopingAlgebra.ι ℂ (b x) * ueaListProd b l) -
          UniversalEnvelopingAlgebra.ι ℂ (b x) *
            (UniversalEnvelopingAlgebra.ι ℂ (b y) * ueaListProd b l) ∈ ueaFilt L (l.length + 1)
      rw [hfac]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⁅b y, b x⁆, ueaListProd b l,
        ueaListProd_mem_filt b l, rfl⟩)
    | @trans l₁ l₂ l₃ hp1 hp2 ih1 ih2 =>
      rw [← hp1.length_eq] at ih2
      have hsplit : ueaListProd b l₁ - ueaListProd b l₃ =
          (ueaListProd b l₁ - ueaListProd b l₂) + (ueaListProd b l₂ - ueaListProd b l₃) := by abel
      rw [hsplit]; exact Submodule.add_mem _ ih1 ih2
  -- Canonical symmetrized basis monomial for exponent `s : ι →₀ ℕ`:
  let symMon (s : ι →₀ ℕ) : FreeAlgebra ℂ X :=
    pbwSymElem X (fun i : Fin (expToSortedList s).length => b ((expToSortedList s).get i))
  have hsymMon_mem : ∀ s : ι →₀ ℕ, symMon s ∈ pbwSymSubmodule X (mdeg s) := by
    intro s
    have hlen : (expToSortedList s).length = mdeg s := expToSortedList_length s
    refine Submodule.subset_span ⟨fun i : Fin (mdeg s) => b ((expToSortedList s).get (finCongr hlen.symm i)), ?_⟩
    unfold symMon pbwSymElem
    refine Fintype.sum_equiv (Equiv.permCongr (finCongr hlen)).symm _ _ fun σ => ?_
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, Equiv.permCongr_symm, Equiv.permCongr_apply, finCongr_symm,
        finCongr_apply, Fin.cast_mk]
  -- Key leading term of `symMon s`:
  -- `pbwEval b (eU.symm (symMon s)) - (mdeg s).factorial • monomial s 1 ∈ polyFilt (mdeg s - 1)` when `mdeg s ≥ 1`!
  have hsymMon_lead : ∀ s : ι →₀ ℕ,
      eU.symm (symMon s) - ((mdeg s).factorial : ℂ) • ueaListProd b (expToSortedList s) ∈
        if mdeg s = 0 then (⊥ : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L)) else ueaFilt L (mdeg s - 1) := by
    intro s
    have hlen : (expToSortedList s).length = mdeg s := expToSortedList_length s
    have heU_sym : eU.symm (symMon s) =
        ∑ σ : Equiv.Perm (Fin (expToSortedList s).length),
          ueaListProd b (List.ofFn fun i => (expToSortedList s).get (σ i)) := by
      apply eU.injective
      rw [AlgEquiv.apply_symm_apply, map_sum]
      unfold symMon pbwSymElem
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod : ∀ l : List ι, eU (ueaListProd b l) = (l.map fun i => freeLieToFreeAlgebra X (b i)).prod := by
        intro l; induction l with
        | nil => simp [ueaListProd]
        | cons a t iht =>
          change eU (UniversalEnvelopingAlgebra.ι ℂ (b a) * ueaListProd b t) =
            freeLieToFreeAlgebra X (b a) * (t.map fun i => freeLieToFreeAlgebra X (b i)).prod
          rw [map_mul, heU_ι, iht]
      rw [hprod, List.map_ofFn]; rfl
    rw [heU_sym]
    have hcard : ((mdeg s).factorial : ℂ) • ueaListProd b (expToSortedList s) =
        ∑ _σ : Equiv.Perm (Fin (expToSortedList s).length), ueaListProd b (expToSortedList s) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hlen,
        ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hcard, ← Finset.sum_sub_distrib]
    by_cases hs0 : mdeg s = 0
    · rw [if_pos hs0, Submodule.mem_bot]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hnil : expToSortedList s = [] := List.eq_nil_of_length_eq_zero (hlen.trans hs0)
      have hnil2 : (List.ofFn fun i : Fin (expToSortedList s).length => (expToSortedList s).get (σ i)) = [] :=
        List.eq_nil_of_length_eq_zero (by simp [hlen, hs0])
      rw [hnil2, hnil, sub_self]
    · rw [if_neg hs0]
      refine Submodule.sum_mem _ fun σ _ => ?_
      have hcount_ofFn : ∀ {n : ℕ} (f : Fin n → ι) (j : ι),
          (List.ofFn f).count j = (Finset.univ.filter fun i : Fin n => f i = j).card := by
        intro n; induction n with
        | zero => intro f j; simp
        | succ n ih =>
          intro f j
          rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
          have hcard_f : (Finset.univ.filter fun i : Fin (n + 1) => f i = j).card =
              (Finset.univ.filter fun i : Fin n => f i.succ = j).card + (if f 0 = j then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, add_comm]
          rw [hcard_f]
          simp only [beq_iff_eq]
      have hperm : (List.ofFn fun i : Fin (expToSortedList s).length => (expToSortedList s).get (σ i)).Perm
          (expToSortedList s) := by
        rw [List.perm_iff_count]
        intro j
        have h1 : (List.ofFn fun i : Fin (expToSortedList s).length => (expToSortedList s).get (σ i)).count j =
            (Finset.univ.filter fun i : Fin (expToSortedList s).length => (expToSortedList s).get (σ i) = j).card :=
          hcount_ofFn _ j
        have h2 : (expToSortedList s).count j =
            (Finset.univ.filter fun i : Fin (expToSortedList s).length => (expToSortedList s).get i = j).card := by
          conv_lhs => rw [← List.ofFn_get (expToSortedList s)]
          exact hcount_ofFn _ j
        rw [h1, h2]
        exact Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi)
          (fun _ _ _ _ h => σ.injective h)
          (fun i hi => ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩)
      have hdiff := hperm_diff hperm
      simpa [List.length_ofFn, hlen] using hdiff
  -- Every `pbwSymSubmodule X q` is contained in `Submodule.span ℂ {symMon s | mdeg s = q}`!
  have hpbw_span_symMon : ∀ q : ℕ,
      (pbwSymSubmodule X q).toSubmodule ≤
        Submodule.span ℂ {a | ∃ s : ι →₀ ℕ, mdeg s = q ∧ a = symMon s} := by
    intro q
    change Submodule.span ℂ (Set.range (pbwSymElem X (q := q))) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    -- Prove by induction on `r : ℕ` (number of coordinates `i ≥ r` already in basis `b`) that `pbwSymElem X v` lies in the span of `pbwSymElem X (b ∘ w)`!
    have hbasis_span : ∀ (r : ℕ) (hr : r ≤ q) (v : Fin q → L),
        (∀ i : Fin q, r ≤ i.1 → ∃ idx : ι, v i = b idx) →
        pbwSymElem X v ∈ Submodule.span ℂ {a | ∃ w : Fin q → ι, a = pbwSymElem X (fun i => b (w i))} := by
      intro r
      induction r with
      | zero =>
        intro _ v hv
        choose w hw using fun i : Fin q => hv i (Nat.zero_le _)
        exact Submodule.subset_span ⟨w, by congr 1; ext i; exact hw i⟩
      | succ r ih =>
        intro hr v hv
        let idx0 : Fin q := ⟨r, hr⟩
        have hexp : v idx0 = ∑ j ∈ (b.repr (v idx0)).support, b.repr (v idx0) j • b j := by
          conv_lhs => rw [← b.linearCombination_repr (v idx0)]
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
        have hlin : pbwSymElem X v =
            ∑ j ∈ (b.repr (v idx0)).support, b.repr (v idx0) j • pbwSymElem X (Function.update v idx0 (b j)) := by
          unfold pbwSymElem
          have h1 : ∀ σ : Equiv.Perm (Fin q),
              (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (σ i))).prod =
              ∑ j ∈ (b.repr (v idx0)).support, b.repr (v idx0) j •
                (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (Function.update v idx0 (b j) (σ i))).prod := by
            intro σ
            let k0 : Fin q := σ.symm idx0
            have hk0 : σ k0 = idx0 := σ.apply_symm_apply idx0
            -- Factor list product around position `k0`!
            have hfac : ∀ (f : Fin q → FreeAlgebra ℂ X) (k : Fin q),
                (List.ofFn f).prod =
                  ((List.ofFn f).take k.1).prod * f k * ((List.ofFn f).drop (k.1 + 1)).prod := by
              intro f k
              have hsplit : List.ofFn f = (List.ofFn f).take k.1 ++ f k :: (List.ofFn f).drop (k.1 + 1) := by
                have h1 := List.take_append_drop k.1 (List.ofFn f)
                rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn] at h1
                exact h1.symm
              conv_lhs => rw [hsplit, List.prod_append, List.prod_cons, ← mul_assoc]
            conv_lhs => rw [hfac _ k0, hk0, hexp, map_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, mul_smul_comm, smul_mul_assoc, hfac _ k0]
            congr 1; congr 1
            · congr 1
              · apply congrArg List.prod
                apply List.ext_getElem (by simp)
                intro n hn1 hn2
                simp only [List.getElem_take, List.getElem_ofFn]
                have hne : σ ⟨n, by simp at hn1; omega⟩ ≠ idx0 := fun h => by
                  have hval : n = k0.1 := congrArg Fin.val (σ.injective (h.trans hk0.symm))
                  simp only [List.length_take, List.length_ofFn] at hn1
                  omega
                simp [Function.update_of_ne hne]
              · simp [hk0]
            · apply congrArg List.prod
              apply List.ext_getElem (by simp)
              intro n hn1 hn2
              simp only [List.getElem_drop, List.getElem_ofFn]
              have hne : σ ⟨k0.1 + 1 + n, by simp at hn1; omega⟩ ≠ idx0 := fun h => by
                have hval : k0.1 + 1 + n = k0.1 := congrArg Fin.val (σ.injective (h.trans hk0.symm))
                omega
              simp [Function.update_of_ne hne]
          simp_rw [h1, Finset.smul_sum]
          exact Finset.sum_comm
        rw [hlin]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        refine ih (Nat.le_of_succ_le hr) (Function.update v idx0 (b j)) fun i hi => ?_
        by_cases hri : i = idx0
        · subst hri; exact ⟨j, by simp⟩
        · simp only [Function.update_of_ne hri]
          exact hv i (by have : i.1 ≠ r := fun h => hri (Fin.ext h); omega)
    have hmem1 := hbasis_span q le_rfl v (fun i hi => by omega)
    refine Submodule.span_le.mpr ?_ hmem1
    rintro _ ⟨w, rfl⟩
    let s : ι →₀ ℕ := ((List.ofFn w).map fun i => Finsupp.single i 1).sum
    have hs_deg : mdeg s = q := by
      have hperm : (List.ofFn w).Perm (expToSortedList s) := by
        rw [List.perm_iff_count]; intro j
        have hcnt : ∀ (L : List ι), L.count j = ((L.map fun i => Finsupp.single i 1).sum) j := by
          intro L; induction L with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ← iht, List.count_cons,
              Finsupp.single_apply, beq_iff_eq]
            split_ifs with h <;> [subst h; skip] <;> simp [add_comm]
        rw [hcnt, hcnt, expToSortedList_sum]
      rw [← expToSortedList_length, ← hperm.length_eq, List.length_ofFn]
    -- Show `pbwSymElem X (b ∘ w) = symMon s`!
    have hperm_w : (List.ofFn w).Perm (expToSortedList s) := by
      rw [List.perm_iff_count]; intro j
      have hcnt : ∀ (L : List ι), L.count j = ((L.map fun i => Finsupp.single i 1).sum) j := by
        intro L; induction L with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ← iht, List.count_cons,
            Finsupp.single_apply, beq_iff_eq]
          split_ifs with h <;> [subst h; skip] <;> simp [add_comm]
      rw [hcnt, hcnt, expToSortedList_sum]
    have hlen : (expToSortedList s).length = q := (expToSortedList_length s).trans hs_deg
    -- Since `(List.ofFn w).Perm (expToSortedList s)`, there is a bijection `τ : Fin (expToSortedList s).length ≃ Fin q` with `w (τ i) = (expToSortedList s).get i`!
    have hbij_ex : ∃ τ : Fin (expToSortedList s).length ≃ Fin q,
        ∀ i, w (τ i) = (expToSortedList s).get i := by
      have hpe : ∀ {l₁ l₂ : List ι}, l₁.Perm l₂ →
          ∃ τ : Fin l₂.length ≃ Fin l₁.length, ∀ i, l₁.get (τ i) = l₂.get i := by
        intro l₁ l₂ hp
        induction hp with
        | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
        | @cons a t₁ t₂ _ ih =>
          rcases ih with ⟨τ, hτ⟩
          refine ⟨{
            toFun := Fin.cases 0 (fun i => (τ i).succ)
            invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
            left_inv := fun i => by cases i using Fin.cases <;> simp
            right_inv := fun i => by cases i using Fin.cases <;> simp }, fun i => ?_⟩
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact hτ j
        | @swap x y l =>
          refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i => ?_⟩
          cases i using Fin.cases with
          | zero => simp [Equiv.swap_apply_left]
          | succ j =>
            cases j using Fin.cases with
            | zero => simp [Equiv.swap_apply_right]
            | succ k =>
              have hne0 : k.succ.succ ≠ (⟨0, by simp⟩ : Fin (l.length + 2)) := by intro h; exact Fin.succ_ne_zero _ h
              have hne1 : k.succ.succ ≠ (⟨1, by simp⟩ : Fin (l.length + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl
        | trans _ _ ih1 ih2 =>
          rcases ih1 with ⟨τ₁, hτ₁⟩; rcases ih2 with ⟨τ₂, hτ₂⟩
          exact ⟨τ₂.trans τ₁, fun i => (hτ₁ (τ₂ i)).trans (hτ₂ i)⟩
      obtain ⟨τ, hτ⟩ := hpe hperm_w
      refine ⟨τ.trans (finCongr (List.length_ofFn (f := w))), fun i => ?_⟩
      have h1 := hτ i
      have h2 : (List.ofFn w).get (τ i) = w (finCongr (List.length_ofFn (f := w)) (τ i)) := by
        simp only [List.get_eq_getElem, List.getElem_ofFn, finCongr_apply]
        congr 1
      exact h2.symm.trans h1
    rcases hbij_ex with ⟨τ, hτ⟩
    refine Submodule.subset_span ⟨s, hs_deg, ?_⟩
    unfold symMon pbwSymElem
    let eQ : Fin (expToSortedList s).length ≃ Fin q := finCongr hlen
    let Φ : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin (expToSortedList s).length) :=
      { toFun := fun σ => eQ.trans (σ.trans τ.symm)
        invFun := fun ρ => eQ.symm.trans (ρ.trans τ)
        left_inv := fun σ => by ext i; simp [Equiv.trans_apply]
        right_inv := fun ρ => by ext i; simp [Equiv.trans_apply] }
    refine Fintype.sum_equiv Φ _ _ fun σ => ?_
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro n hn1 hn2
    simp only [List.getElem_ofFn]
    have hval : (expToSortedList s).get (Φ σ ⟨n, by simp at hn2; exact hn2⟩) =
        w (σ ⟨n, by simp at hn1; exact hn1⟩) := by
      change (expToSortedList s).get (τ.symm (σ (eQ ⟨n, _⟩))) = _
      rw [← hτ, Equiv.apply_symm_apply]
      rfl
    rw [hval]
  have hmem_filt : ∀ (q : ℕ) (a : FreeAlgebra ℂ X), a ∈ pbwSymSubmodule X q →
      eU.symm a ∈ ueaFilt L q := by
    intro q a ha
    have ha' : a ∈ Submodule.span ℂ {u | ∃ s : ι →₀ ℕ, mdeg s = q ∧ u = symMon s} :=
      hpbw_span_symMon q ha
    clear ha
    induction ha' using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
    | mem u hu =>
      rcases hu with ⟨s, hs, rfl⟩
      have hlead := hsymMon_lead s
      have hbase : ((mdeg s).factorial : ℂ) • ueaListProd b (expToSortedList s) ∈ ueaFilt L q :=
        Submodule.smul_mem _ _ (ueaFilt_mono L (by rw [expToSortedList_length, hs]) (ueaListProd_mem_filt b _))
      have heq : eU.symm (symMon s) =
          (eU.symm (symMon s) - ((mdeg s).factorial : ℂ) • ueaListProd b (expToSortedList s)) +
            ((mdeg s).factorial : ℂ) • ueaListProd b (expToSortedList s) := by abel
      rw [heq]
      refine Submodule.add_mem _ ?_ hbase
      split_ifs at hlead with hs0
      · rw [Submodule.mem_bot] at hlead; rw [hlead]; exact Submodule.zero_mem _
      · exact ueaFilt_mono L (by omega) hlead
  -- Vanishing of leading degree implies `a = 0` for `a ∈ pbwSymSubmodule X q`!
  have htop_zero : ∀ (q : ℕ) (a : FreeAlgebra ℂ X), a ∈ pbwSymSubmodule X q →
      (q = 0 → eU.symm a = 0) ∧ (1 ≤ q → eU.symm a ∈ ueaFilt L (q - 1)) → a = 0 := by
    intro q a ha ⟨h0, h1⟩
    by_cases hq0 : q = 0
    · exact eU.symm.injective ((h0 hq0).trans (map_zero _).symm)
    · have ha' : a ∈ Submodule.span ℂ {u | ∃ s : ι →₀ ℕ, mdeg s = q ∧ u = symMon s} :=
        hpbw_span_symMon q ha
      have hcomb : ∃ (t : Finset (ι →₀ ℕ)) (cf : (ι →₀ ℕ) → ℂ),
          (∀ s ∈ t, mdeg s = q) ∧ a = ∑ s ∈ t, cf s • symMon s := by
        clear ha h0 h1
        induction ha' using Submodule.span_induction with
        | zero => exact ⟨∅, 0, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
        | add u v _ _ hu hv =>
          rcases hu with ⟨t₁, f₁, h1, rfl⟩; rcases hv with ⟨t₂, f₂, h2, rfl⟩
          refine ⟨t₁ ∪ t₂, fun s => (if s ∈ t₁ then f₁ s else 0) + (if s ∈ t₂ then f₂ s else 0),
            fun s hs => by rcases Finset.mem_union.mp hs with h | h; exact h1 s h; exact h2 s h, ?_⟩
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
          congr 1
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
        | smul c u _ hu =>
          rcases hu with ⟨t, f, h, rfl⟩
          exact ⟨t, fun s => c * f s, h, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => (mul_smul _ _ _).symm⟩
        | mem u hu =>
          rcases hu with ⟨s, hs, rfl⟩
          exact ⟨{s}, fun _ => 1, fun s' hs' => by rw [Finset.mem_singleton.mp hs']; exact hs, by simp⟩
      rcases hcomb with ⟨t, cf, ht, rfl⟩
      have hpoly : pbwEval b (eU.symm (∑ s ∈ t, cf s • symMon s)) ∈ polyFilt (q - 1) :=
        pbwEval_mem_polyFilt b (h1 (Nat.one_le_iff_ne_zero.mpr hq0))
      refine Finset.sum_eq_zero fun s hs => ?_
      have hcs : cf s = 0 := by
        have hmdeg : mdeg s = q := ht s hs
        have hcoeff0 : MvPolynomial.coeff s (pbwEval b (eU.symm (∑ s' ∈ t, cf s' • symMon s'))) = 0 := by
          by_contra hne
          have hle := mem_polyFilt_iff.mp hpoly s (MvPolynomial.mem_support_iff.mpr hne)
          omega
        rw [map_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
        have hterm : ∀ s' ∈ t, MvPolynomial.coeff s (pbwEval b (eU.symm (cf s' • symMon s'))) =
            if s' = s then cf s' * (q.factorial : ℂ) else 0 := by
          intro s' hs'
          rw [map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
          have hlead := hsymMon_lead s'
          rw [if_neg (by rw [ht s' hs']; exact hq0), ht s' hs'] at hlead
          have hsub0 : MvPolynomial.coeff s (pbwEval b (eU.symm (symMon s') -
              (q.factorial : ℂ) • ueaListProd b (expToSortedList s'))) = 0 := by
            have hp := pbwEval_mem_polyFilt b hlead
            by_contra hne
            have hle := mem_polyFilt_iff.mp hp s (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [map_sub, map_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul,
            pbwEval_ueaListProd_sorted b _ (expToSortedList_pairwise s'), expToSortedList_sum,
            MvPolynomial.coeff_monomial, sub_eq_zero] at hsub0
          rw [hsub0]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hs] at hcoeff0
        have hfac_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        exact (mul_eq_zero.mp hcoeff0).resolve_right hfac_ne
      rw [hcs, zero_smul]
  -- Now prove `DirectSum.coeLinearMap` is bijective!
  let Φ : (⨁ q : ℕ, pbwSymSubmodule X q) →ₗ[ℂ] FreeAlgebra ℂ X :=
    DirectSum.coeLinearMap (fun q : ℕ => (pbwSymSubmodule X q).toSubmodule)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    -- Strong induction on `N : ℕ` for `∀ x, (∀ q ∈ x.support, q ≤ N) → Φ x = 0 → x = 0`!
    have hind : ∀ N : ℕ, ∀ x : ⨁ q : ℕ, pbwSymSubmodule X q,
        (∀ q ∈ DFinsupp.support x, q ≤ N) → Φ x = 0 → x = 0 := by
      intro N
      induction N with
      | zero =>
        intro x hx h0
        have hx0 : Φ x = (x 0).1 := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
          by_cases hmem : 0 ∈ DFinsupp.support x
          · rw [Finset.sum_eq_single 0]
            · intro q hq hq0; exact absurd (Nat.le_zero.mp (hx q hq)) hq0
            · intro h; exact absurd hmem h
          · rw [Finset.sum_eq_zero fun q hq => absurd (Nat.le_zero.mp (hx q hq))
                (fun h => hmem (h ▸ hq))]
            have h := DFinsupp.notMem_support_iff.mp hmem
            rw [h]; rfl
        have hz : (x 0).1 = 0 := hx0.symm.trans h0
        apply DFinsupp.ext; intro q
        by_cases hq : q ∈ DFinsupp.support x
        · have hq0 : q = 0 := Nat.le_zero.mp (hx q hq)
          subst hq0; exact Subtype.ext hz
        · exact DFinsupp.notMem_support_iff.mp hq
      | succ N ih =>
        intro x hx h0
        -- Show `x (N + 1) = 0` using `htop_zero`!
        have hsum_split : (x (N + 1)).1 = -(∑ q ∈ (DFinsupp.support x).erase (N + 1), (x q).1) := by
          have htot : ∑ q ∈ DFinsupp.support x, (x q).1 = 0 := by
            have h0' := h0
            rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at h0'
            exact h0'
          by_cases hmem : N + 1 ∈ DFinsupp.support x
          · rw [← Finset.add_sum_erase _ _ hmem] at htot
            exact eq_neg_of_add_eq_zero_left htot
          · have hxz : x (N + 1) = 0 := DFinsupp.notMem_support_iff.mp hmem
            rw [hxz, Finset.erase_eq_of_notMem hmem, htot, neg_zero]; rfl
        have htop_filt : eU.symm (x (N + 1)).1 ∈ ueaFilt L N := by
          rw [hsum_split, map_neg, map_sum]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq => ?_)
          have hq_le : q ≤ N := by
            have h1 := hx q (Finset.mem_of_mem_erase hq)
            have h2 := (Finset.mem_erase.mp hq).1
            omega
          exact ueaFilt_mono L hq_le (hmem_filt q (x q).1 (x q).2)
        have htop_eq0 : (x (N + 1)).1 = 0 :=
          htop_zero (N + 1) (x (N + 1)).1 (x (N + 1)).2 ⟨fun h => absurd h (Nat.succ_ne_zero N), fun _ => htop_filt⟩
        -- Apply IH to `x`!
        refine ih x (fun q hq => ?_) h0
        have hq_le := hx q hq
        have hq_ne : q ≠ N + 1 := fun h => by
          subst h; exact DFinsupp.mem_support_iff.mp hq (Subtype.ext htop_eq0)
        omega
    intro x h0
    by_cases hempty : (DFinsupp.support x).Nonempty
    · exact hind ((DFinsupp.support x).max' hempty) x (fun q hq => Finset.le_max' _ q hq) h0
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply DFinsupp.ext; intro q
      exact DFinsupp.notMem_support_iff.mp (by rw [hempty]; exact Finset.notMem_empty q)
  have hΦ_surj : Function.Surjective Φ := by
    -- Strong induction on `N` for `∀ u ∈ ueaFilt L N, eU u ∈ LinearMap.range Φ`!
    have hspan : ∀ N : ℕ, ∀ u : UniversalEnvelopingAlgebra ℂ L, u ∈ ueaFilt L N →
        eU u ∈ LinearMap.range Φ := by
      intro N
      induction N with
      | zero =>
        intro u hu
        rw [ueaFilt_eq_span_sorted b 0] at hu
        induction hu using Submodule.span_induction with
        | zero => simp
        | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
        | mem a ha =>
          rcases ha with ⟨s, hs, rfl⟩
          have hs0 : s = 0 := by
            ext i; by_contra hne
            have hpos : 0 < mdeg s := by
              unfold mdeg; rw [Finsupp.sum]
              exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.mpr hne, Nat.pos_of_ne_zero hne⟩
            omega
          subst hs0
          have h1 : eU (ueaListProd b (expToSortedList (0 : ι →₀ ℕ))) = symMon 0 := by
            have hlead := hsymMon_lead 0
            rw [if_pos (by simp [mdeg]), Submodule.mem_bot, sub_eq_zero] at hlead
            apply eU.symm.injective
            rw [AlgEquiv.symm_apply_apply, hlead]; simp [mdeg]
          rw [h1]
          exact ⟨DirectSum.of (fun q => pbwSymSubmodule X q) 0 ⟨symMon 0, by simpa [mdeg] using hsymMon_mem 0⟩,
            DirectSum.coeLinearMap_of (fun q => (pbwSymSubmodule X q).toSubmodule) 0 _⟩
      | succ N ih =>
        intro u hu
        rw [ueaFilt_eq_span_sorted b (N + 1)] at hu
        induction hu using Submodule.span_induction with
        | zero => simp
        | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
        | mem a ha =>
          rcases ha with ⟨s, hs, rfl⟩
          by_cases hlt : mdeg s ≤ N
          · exact ih _ (ueaFilt_mono L (by rw [expToSortedList_length]; exact hlt) (ueaListProd_mem_filt b _))
          · have hmeq : mdeg s = N + 1 := by omega
            have hlead := hsymMon_lead s
            rw [if_neg (by omega), hmeq, Nat.add_sub_cancel] at hlead
            have hfac_ne : ((N + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have heq : eU (ueaListProd b (expToSortedList s)) =
                ((N + 1).factorial : ℂ)⁻¹ • symMon s -
                ((N + 1).factorial : ℂ)⁻¹ • eU (eU.symm (symMon s) - ((N + 1).factorial : ℂ) • ueaListProd b (expToSortedList s)) := by
              rw [map_sub, AlgEquiv.apply_symm_apply, map_smul, smul_sub, sub_sub_cancel,
                inv_smul_smul₀ hfac_ne]
            rw [heq]
            refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (ih _ hlead))
            exact ⟨DirectSum.of (fun q => pbwSymSubmodule X q) (N + 1) ⟨symMon s, hmeq ▸ hsymMon_mem s⟩,
              DirectSum.coeLinearMap_of (fun q => (pbwSymSubmodule X q).toSubmodule) (N + 1) _⟩
    intro a
    obtain ⟨N, hN⟩ := mem_ueaFilt_exists (eU.symm a)
    have h := hspan N (eU.symm a) hN
    rwa [AlgEquiv.apply_symm_apply] at h
  exact LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

/-- `q`-th `L(V)`-equivariant PBW projection `FreeAlgebra ℂ X →ₗ[ℂ] pbwSymSubmodule X q`. -/
private noncomputable def pbwProj (X : Type*) (q : ℕ) :
    FreeAlgebra ℂ X →ₗ[ℂ] pbwSymSubmodule X q :=
  (DirectSum.component ℂ ℕ (fun k => pbwSymSubmodule X k) q).comp (pbwDecomp X).symm.toLinearMap

private lemma pbwProj_of_mem {X : Type*} {q k : ℕ} (a : pbwSymSubmodule X k) :
    pbwProj X q a.1 = if h : q = k then h ▸ a else 0 := by
  have ha : (pbwDecomp X).symm a.1 = DirectSum.of (fun j => pbwSymSubmodule X j) k a := by
    apply (pbwDecomp X).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    exact DirectSum.coeLinearMap_of (fun j => (pbwSymSubmodule X j).toSubmodule) k a
  change DirectSum.component ℂ ℕ (fun j => pbwSymSubmodule X j) q ((pbwDecomp X).symm a.1) = _
  rw [ha]
  by_cases h : q = k
  · subst h
    rw [dif_pos rfl]
    exact DirectSum.of_eq_same (β := fun j => pbwSymSubmodule X j) q a
  · rw [dif_neg h]
    exact DirectSum.of_eq_of_ne (β := fun j => pbwSymSubmodule X j) k q a h

private lemma pbwProj_lie {X : Type*} (q : ℕ) (y : FreeLieAlgebra ℂ X) (a : FreeAlgebra ℂ X) :
    pbwProj X q ⁅y, a⁆ = ⁅y, pbwProj X q a⁆ := by
  have h1 : ∀ d : ⨁ k : ℕ, pbwSymSubmodule X k,
      pbwProj X q ⁅y, pbwDecomp X d⁆ = ⁅y, pbwProj X q (pbwDecomp X d)⁆ := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | add d₁ d₂ h₁ h₂ => simp only [map_add, lie_add, h₁, h₂]
    | of k v =>
      have hv : pbwDecomp X (DirectSum.of (fun j => pbwSymSubmodule X j) k v) = v.1 :=
        DirectSum.coeLinearMap_of (fun j => (pbwSymSubmodule X j).toSubmodule) k v
      rw [hv]
      have hbr : (⁅y, v⁆ : pbwSymSubmodule X k).1 = ⁅y, v.1⁆ := rfl
      rw [← hbr, pbwProj_of_mem ⁅y, v⁆, pbwProj_of_mem v]
      by_cases h : q = k
      · subst h; simp
      · simp [h]
  have := h1 ((pbwDecomp X).symm a)
  rwa [LinearEquiv.apply_symm_apply] at this

/-- **Part 5**: PBW / Hochschild shift isomorphism
`H_0(L(V), pbwSymSubmodule X (q + 1)) ≃ₗ[ℂ] H_1(L(V), pbwSymSubmodule X q)`. -/
private noncomputable def pbwShiftHomologyEquiv (X : Type*) [Fintype X] (q : ℕ) :
    LieHomology (FreeLieAlgebra ℂ X) (pbwSymSubmodule X (q + 1)) 0 ≃ₗ[ℂ]
      LieHomology (FreeLieAlgebra ℂ X) (pbwSymSubmodule X q) 1 := by
  classical
  let L := FreeLieAlgebra ℂ X
  have hcoe_alpha : ∀ (k : ℕ) (g : X → pbwSymSubmodule X k),
      (freeLieActionMap X (pbwSymSubmodule X k) g).1 =
        freeLieActionMap X (FreeAlgebra ℂ X) (fun x => (g x).1) := fun k g =>
    AddSubmonoidClass.coe_finsetSum (fun x => ⁅FreeLieAlgebra.of ℂ x, g x⁆) Finset.univ
  let Bq : pbwSymSubmodule X (q + 1) →ₗ[ℂ] LinearMap.ker (freeLieActionMap X (pbwSymSubmodule X q)) :=
    { toFun := fun a =>
        ⟨fun x => ⟨cycB X a.1 x, cycB_mem_pbwSym q a.1 a.2 x⟩, by
          rw [LinearMap.mem_ker]; apply Subtype.ext
          rw [hcoe_alpha]; exact freeLieActionMap_cycB X a.1⟩
      map_add' := fun a b => by apply Subtype.ext; ext x; exact congrFun (map_add (cycB X) a.1 b.1) x
      map_smul' := fun c a => by apply Subtype.ext; ext x; exact congrFun (map_smul (cycB X) c a.1) x }
  let BqQ : (pbwSymSubmodule X (q + 1) ⧸ LinearMap.range (freeLieActionMap X (pbwSymSubmodule X (q + 1)))) →ₗ[ℂ]
      LinearMap.ker (freeLieActionMap X (pbwSymSubmodule X q)) :=
    Submodule.liftQ _ Bq <| by
      rintro a ⟨f, rfl⟩
      rw [LinearMap.mem_ker]; apply Subtype.ext; ext x
      change cycB X (freeLieActionMap X (pbwSymSubmodule X (q + 1)) f).1 x = 0
      rw [hcoe_alpha]
      exact congrFun (cycB_freeLieActionMap X (fun z => (f z).1)) x
  have hBij : Function.Bijective BqQ := by
    constructor
    · -- Injective
      rw [injective_iff_map_eq_zero]
      intro u hu
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      rw [Submodule.Quotient.mk_eq_zero]
      have hB0 : cycB X a.1 = 0 := by
        ext x; exact congrArg Subtype.val (congrFun (congrArg Subtype.val hu) x)
      have hmem : a.1 ∈ LinearMap.range (freeLieActionMap X (FreeAlgebra ℂ X)) := by
        have h := sub_cycBInv_cycB_mem_range X a.1 (wordEps_eq_zero_of_mem_pbwSym q a.1 a.2)
        rwa [hB0, map_zero, sub_zero] at h
      rcases hmem with ⟨g, hg⟩
      refine ⟨fun x => pbwProj X (q + 1) (g x), ?_⟩
      have hproj : pbwProj X (q + 1) a.1 = a := by
        rw [pbwProj_of_mem a, dif_pos rfl]
      rw [← hproj, ← hg]
      change ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, pbwProj X (q + 1) (g x)⁆ =
        pbwProj X (q + 1) (∑ x : X, ⁅FreeLieAlgebra.of ℂ x, g x⁆)
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => (pbwProj_lie (q + 1) _ _).symm
    · -- Surjective
      intro f
      let fVal : X → FreeAlgebra ℂ X := fun x => (f.1 x).1
      have hfVal : freeLieActionMap X (FreeAlgebra ℂ X) fVal = 0 := by
        rw [← hcoe_alpha q f.1, LinearMap.mem_ker.mp f.2]; rfl
      let a : FreeAlgebra ℂ X := cycBInv X fVal
      have hBa : cycB X a = fVal := cycB_cycBInv_of_ker X fVal hfVal
      refine ⟨Submodule.Quotient.mk (pbwProj X (q + 1) a), ?_⟩
      apply Subtype.ext; ext x
      change cycB X (pbwProj X (q + 1) a).1 x = fVal x
      -- Decompose `a = ∑ k ∈ s, (pbwProj X k a).1` and apply `pbwProj X q` to `cycB X a x = fVal x`!
      have ha_decomp : a = ∑ k ∈ DFinsupp.support ((pbwDecomp X).symm a), (pbwProj X k a).1 := by
        have h := (pbwDecomp X).apply_symm_apply a
        conv_lhs => rw [← h]
        change DirectSum.coeLinearMap (fun k => (pbwSymSubmodule X k).toSubmodule) ((pbwDecomp X).symm a) = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
        rfl
      have hproj_f : pbwProj X q (fVal x) = f.1 x := by
        rw [pbwProj_of_mem (f.1 x), dif_pos rfl]
      have hB0_deg : ∀ u : FreeAlgebra ℂ X, u ∈ pbwSymSubmodule X 0 → cycB X u = 0 := by
        intro u hu
        have hu' : u ∈ Submodule.span ℂ (Set.range (pbwSymElem X (q := 0))) := hu
        clear hu
        induction hu' using Submodule.span_induction with
        | zero => simp
        | add u₁ u₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | smul c u₁ _ h₁ => rw [map_smul, h₁, smul_zero]
        | mem u₁ hu₁ =>
          rcases hu₁ with ⟨v, rfl⟩
          have h1 : pbwSymElem X v = 1 := by simp [pbwSymElem]
          rw [h1, ← wordToFreeAlg_one]
          have hnil : (1 : FreeMonoid X) = FreeMonoid.ofList [] := rfl
          rw [hnil, cycB_ofList_eq_sum_rot]; simp
      have hproj_B : pbwProj X q (cycB X a x) = ⟨cycB X (pbwProj X (q + 1) a).1 x, cycB_mem_pbwSym q _ (pbwProj X (q + 1) a).2 x⟩ := by
        conv_lhs => rw [ha_decomp, map_sum, Finset.sum_apply, map_sum]
        by_cases hmem : q + 1 ∈ DFinsupp.support ((pbwDecomp X).symm a)
        · rw [Finset.sum_eq_single (q + 1)]
          · exact (pbwProj_of_mem (⟨cycB X (pbwProj X (q + 1) a).1 x, cycB_mem_pbwSym q _ (pbwProj X (q + 1) a).2 x⟩ :
              pbwSymSubmodule X q)).trans (dif_pos rfl)
          · intro k _ hk
            cases k with
            | zero =>
              rw [hB0_deg _ (pbwProj X 0 a).2, Pi.zero_apply, map_zero]
            | succ k =>
              have hne : q ≠ k := fun h => hk (by omega)
              exact (pbwProj_of_mem (⟨cycB X (pbwProj X (k + 1) a).1 x, cycB_mem_pbwSym k _ (pbwProj X (k + 1) a).2 x⟩ :
                pbwSymSubmodule X k)).trans (dif_neg hne)
          · intro h; exact absurd hmem h
        · have hzero : pbwProj X (q + 1) a = 0 := DFinsupp.notMem_support_iff.mp hmem
          rw [hzero]
          have h0 : cycB X (0 : FreeAlgebra ℂ X) x = 0 := by simp
          rw [Finset.sum_eq_zero]
          · apply Subtype.ext; exact h0.symm
          · intro k hk
            cases k with
            | zero =>
              rw [hB0_deg _ (pbwProj X 0 a).2, Pi.zero_apply, map_zero]
            | succ k =>
              have hne : q ≠ k := fun h => hmem (h ▸ hk)
              exact (pbwProj_of_mem (⟨cycB X (pbwProj X (k + 1) a).1 x, cycB_mem_pbwSym k _ (pbwProj X (k + 1) a).2 x⟩ :
                pbwSymSubmodule X k)).trans (dif_neg hne)
      have heq := congrArg Subtype.val (hproj_B.symm.trans ((congrArg (pbwProj X q) (congrFun hBa x)).trans hproj_f))
      exact heq
  exact ((freeLieH0Equiv X (pbwSymSubmodule X (q + 1))).trans (LinearEquiv.ofBijective BqQ hBij)).trans
    (freeLieH1Equiv X (pbwSymSubmodule X q)).symm

end Section7

/-! ### Section 8: Part 6 — Abelian Case (`Unique X`) & Graded Euler Characteristic -/

section Section8

/-- Abelian `LieRing` / `LieAlgebra ℂ` wrapper on any `ℂ`-vector space `W` (zero bracket). -/
private structure AbelianVec (W : Type*) where
  val : W

section AbelianVecInst

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private instance instAddCommGroupAbelianVec : AddCommGroup (AbelianVec W) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := by show AbelianVec.mk ((a.val + b.val) + c.val) = AbelianVec.mk (a.val + (b.val + c.val)); rw [add_assoc]
  zero_add a := by cases a; show AbelianVec.mk (0 + _) = _; simp
  add_zero a := by cases a; show AbelianVec.mk (_ + 0) = _; simp
  nsmul_zero a := by show AbelianVec.mk ((0 : ℕ) • a.val) = AbelianVec.mk 0; simp
  nsmul_succ n a := by show AbelianVec.mk ((n + 1) • a.val) = AbelianVec.mk (n • a.val + a.val); rw [succ_nsmul]
  add_comm a b := by show AbelianVec.mk (a.val + b.val) = AbelianVec.mk (b.val + a.val); rw [add_comm]
  sub_eq_add_neg a b := by show AbelianVec.mk (a.val - b.val) = AbelianVec.mk (a.val + -b.val); rw [sub_eq_add_neg]
  zsmul_zero' a := by show AbelianVec.mk ((0 : ℤ) • a.val) = AbelianVec.mk 0; simp
  zsmul_succ' n a := by show AbelianVec.mk (((n.succ : ℕ) : ℤ) • a.val) = AbelianVec.mk (((n : ℕ) : ℤ) • a.val + a.val); simp [add_smul]
  zsmul_neg' n a := by show AbelianVec.mk (Int.negSucc n • a.val) = AbelianVec.mk (-(((n.succ : ℕ) : ℤ) • a.val)); rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by show AbelianVec.mk (-a.val + a.val) = AbelianVec.mk 0; simp

private instance instModuleAbelianVec : Module ℂ (AbelianVec W) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by cases a; show AbelianVec.mk ((1 : ℂ) • _) = _; simp
  mul_smul c d a := by show AbelianVec.mk ((c * d) • a.val) = AbelianVec.mk (c • (d • a.val)); rw [mul_smul]
  smul_zero c := by show AbelianVec.mk (c • (0 : W)) = AbelianVec.mk 0; simp
  smul_add c a b := by show AbelianVec.mk (c • (a.val + b.val)) = AbelianVec.mk (c • a.val + c • b.val); rw [smul_add]
  add_smul c d a := by show AbelianVec.mk ((c + d) • a.val) = AbelianVec.mk (c • a.val + d • a.val); rw [add_smul]
  zero_smul a := by show AbelianVec.mk ((0 : ℂ) • a.val) = AbelianVec.mk 0; simp

private instance instLieRingAbelianVec : LieRing (AbelianVec W) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

private instance instLieAlgebraAbelianVec : LieAlgebra ℂ (AbelianVec W) where
  lie_smul c _ _ := by show AbelianVec.mk 0 = AbelianVec.mk (c • 0); simp

private def abelianVecEquiv (W : Type*) [AddCommGroup W] [Module ℂ W] : AbelianVec W ≃ₗ[ℂ] W where
  toFun a := a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl

end AbelianVecInst

/-- **Part 6a**: When `Unique X` (`dim V = 1`), `SqZeroFreeLie U X` is abelian and
`LieHomology (SqZeroFreeLie U X) ℂ n ≃ₗ[ℂ] ExtPow (TrivSqZeroExt ℂ U) n`. -/
private noncomputable def sqZeroUniqueEquiv (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U] (X : Type*) [Unique X] (n : ℕ) :
    LieHomology (SqZeroFreeLie U X) ℂ n ≃ₗ[ℂ] ExtPow (TrivSqZeroExt ℂ U) n := by
  classical
  let L := FreeLieAlgebra ℂ X
  -- Every `y : FreeLieAlgebra ℂ X` equals `freeLieAb X y default • FreeLieAlgebra.of ℂ default`!
  have h1d : ∀ y : L, y = freeLieAb X y default • FreeLieAlgebra.of ℂ default := by
    let S : LieSubalgebra ℂ L :=
      { carrier := {y | y = freeLieAb X y default • FreeLieAlgebra.of ℂ default}
        add_mem' := fun {a b} ha hb => by
          show a + b = freeLieAb X (a + b) default • FreeLieAlgebra.of ℂ default
          rw [map_add, Pi.add_apply, add_smul, ← ha, ← hb]
        zero_mem' := by
          show (0 : L) = freeLieAb X 0 default • FreeLieAlgebra.of ℂ default
          simp
        smul_mem' := fun c {a} ha => by
          show c • a = freeLieAb X (c • a) default • FreeLieAlgebra.of ℂ default
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← ha]
        lie_mem' := fun {a b} ha hb => by
          show ⁅a, b⁆ = freeLieAb X ⁅a, b⁆ default • FreeLieAlgebra.of ℂ default
          rw [freeLieAb_lie, Pi.zero_apply, zero_smul]
          conv_lhs => rw [ha, hb]
          rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero] }
    have hS : S = ⊤ := freeLie_lieSubalgebra_eq_top S fun x => by
      have hx : x = default := Subsingleton.elim x default
      subst hx
      show FreeLieAlgebra.of ℂ default = freeLieAb X (FreeLieAlgebra.of ℂ default) default • FreeLieAlgebra.of ℂ default
      rw [freeLieAb_of, Pi.single_eq_same, one_smul]
    intro y; have hy : y ∈ S := by rw [hS]; trivial
    exact hy
  have hL_ab : ∀ y₁ y₂ : L, ⁅y₁, y₂⁆ = 0 := fun y₁ y₂ => by
    rw [h1d y₁, h1d y₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  -- Lie algebra isomorphism `SqZeroFreeLie U X ≃ₗ⁅ℂ⁆ AbelianVec (TrivSqZeroExt ℂ U)`!
  let toAb : SqZeroFreeLie U X →ₗ[ℂ] AbelianVec (TrivSqZeroExt ℂ U) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun y => ⟨freeLieAb X y default • z⟩
            map_add' := fun y₁ y₂ => by
              show AbelianVec.mk (freeLieAb X (y₁ + y₂) default • z) =
                AbelianVec.mk (freeLieAb X y₁ default • z + freeLieAb X y₂ default • z)
              rw [map_add, Pi.add_apply, add_smul]
            map_smul' := fun c y => by
              show AbelianVec.mk (freeLieAb X (c • y) default • z) =
                AbelianVec.mk (c • (freeLieAb X y default • z))
              rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
        map_add' := fun z₁ z₂ => by
          apply LinearMap.ext; intro y
          show AbelianVec.mk (freeLieAb X y default • (z₁ + z₂)) =
            AbelianVec.mk (freeLieAb X y default • z₁ + freeLieAb X y default • z₂)
          rw [smul_add]
        map_smul' := fun c z => by
          apply LinearMap.ext; intro y
          show AbelianVec.mk (freeLieAb X y default • (c • z)) =
            AbelianVec.mk (c • (freeLieAb X y default • z))
          rw [smul_comm] }
  let fromAb : AbelianVec (TrivSqZeroExt ℂ U) →ₗ[ℂ] SqZeroFreeLie U X :=
    { toFun := fun a => a.val ⊗ₜ[ℂ] FreeLieAlgebra.of ℂ default
      map_add' := fun a b => TensorProduct.add_tmul a.val b.val _
      map_smul' := fun c a => TensorProduct.smul_tmul' c a.val _ }
  let eLie : SqZeroFreeLie U X ≃ₗ⁅ℂ⁆ AbelianVec (TrivSqZeroExt ℂ U) :=
    { toFun := toAb
      map_add' := map_add toAb
      map_smul' := map_smul toAb
      invFun := fromAb
      left_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul z y =>
          change (freeLieAb X y default • z) ⊗ₜ[ℂ] FreeLieAlgebra.of ℂ default = z ⊗ₜ[ℂ] y
          rw [TensorProduct.smul_tmul, ← h1d y]
      right_inv := fun a => by
        cases a with | mk z =>
        change AbelianVec.mk (freeLieAb X (FreeLieAlgebra.of ℂ default) default • z) = AbelianVec.mk z
        rw [freeLieAb_of, Pi.single_eq_same, one_smul]
      map_lie' := fun {a b} => by
        have hab : ⁅a, b⁆ = 0 := by
          induction a using TensorProduct.induction_on with
          | zero => exact zero_lie b
          | add a₁ a₂ h₁ h₂ => exact (add_lie a₁ a₂ b).trans (by rw [h₁, h₂, add_zero])
          | tmul z₁ y₁ =>
            induction b using TensorProduct.induction_on with
            | zero => exact lie_zero (z₁ ⊗ₜ[ℂ] y₁)
            | add b₁ b₂ h₁ h₂ => exact (lie_add (z₁ ⊗ₜ[ℂ] y₁) b₁ b₂).trans (by rw [h₁, h₂, add_zero])
            | tmul z₂ y₂ =>
              rw [LieAlgebra.ExtendScalars.bracket_tmul, hL_ab, TensorProduct.tmul_zero]
        rw [hab, map_zero]; rfl }
  -- For `A := AbelianVec (TrivSqZeroExt ℂ U)`, `ceDiff A ℂ k = 0` for all `k`!
  let A := AbelianVec (TrivSqZeroExt ℂ U)
  have hdiff0 : ∀ k : ℕ, ceDiff A ℂ k = 0 := by
    intro k
    cases k with
    | zero => rfl
    | succ m =>
      apply LinearMap.ext; intro t
      apply ceChainIncl_injective m
      change ceChainIncl A ℂ m (ceDiff A ℂ (m + 1) t) = ceChainIncl A ℂ m 0
      rw [ceChainIncl_ceDiff, map_zero]
      have htot0 : ∀ u : ExteriorAlgebra ℂ A ⊗[ℂ] ℂ, ceDiffTotal A ℂ u = 0 := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | tmul ω r =>
          induction ω using CliffordAlgebra.left_induction with
          | algebraMap c => exact ceDiffTotal_algebraMap_tmul c r
          | add a b ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, add_zero]
          | ι_mul a x ha =>
            change ceDiffTotal A ℂ ((ExteriorAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] r) = 0
            rw [ceDiffTotal_ι_mul_tmul, ha, map_zero, sub_zero]
            have hbr : ⁅x, r⁆ = (0 : ℂ) := rfl
            have had0 : ∀ η : ExteriorAlgebra ℂ A, extAd A x η = 0 := fun η => by
              induction η using CliffordAlgebra.left_induction with
              | algebraMap c => exact extAd_algebraMap x c
              | add u v hu hv => rw [map_add, hu, hv, add_zero]
              | ι_mul u y hu =>
                change extAd A x (ExteriorAlgebra.ι ℂ y * u) = 0
                rw [extAd_ι_mul, hu, mul_zero, add_zero]
                have h0 : ⁅x, y⁆ = (0 : A) := rfl
                rw [h0, map_zero, zero_mul]
            rw [hbr, had0, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
      exact htot0 _
  have hker : LinearMap.ker (ceDiff A ℂ n) = ⊤ := by rw [hdiff0 n, LinearMap.ker_zero]
  have hrange : (LinearMap.range (ceDiff A ℂ (n + 1))).comap (LinearMap.ker (ceDiff A ℂ n)).subtype = ⊥ := by
    rw [hdiff0 (n + 1), LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  let eH : LieHomology A ℂ n ≃ₗ[ℂ] ExtPow A n :=
    ((Submodule.quotEquivOfEqBot _ hrange).trans
      ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)).trans (TensorProduct.rid ℂ (ExtPow A n))
  let eW : ExtPow A n ≃ₗ[ℂ] ExtPow (TrivSqZeroExt ℂ U) n :=
    { toFun := extPowMap (abelianVecEquiv (TrivSqZeroExt ℂ U)).toLinearMap n
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := extPowMap (abelianVecEquiv (TrivSqZeroExt ℂ U)).symm.toLinearMap n
      left_inv := fun ω => by
        apply (ExtPow.linearEquiv A n).injective; apply Subtype.ext
        change extAlgMap _ (extAlgMap _ ω.val.1) = ω.val.1
        rw [← AlgHom.comp_apply, ← extAlgMap_comp]
        have hid : (abelianVecEquiv (TrivSqZeroExt ℂ U)).symm.toLinearMap.comp
            (abelianVecEquiv (TrivSqZeroExt ℂ U)).toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro _; rfl
        rw [hid, extAlgMap_id]; rfl
      right_inv := fun ω => by
        apply (ExtPow.linearEquiv (TrivSqZeroExt ℂ U) n).injective; apply Subtype.ext
        change extAlgMap _ (extAlgMap _ ω.val.1) = ω.val.1
        rw [← AlgHom.comp_apply, ← extAlgMap_comp]
        have hid : (abelianVecEquiv (TrivSqZeroExt ℂ U)).toLinearMap.comp
            (abelianVecEquiv (TrivSqZeroExt ℂ U)).symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro _; rfl
        rw [hid, extAlgMap_id]; rfl }
  exact ((lieHomologyEquivOfLieEquiv eLie n).trans eH).trans eW

/-- **Part 6b(i)**: Every `V`-degree component `freeLieDeg X m` is finite-dimensional. -/
private lemma freeLieDeg_finiteDimensional (X : Type*) [Fintype X] (m : ℕ) :
    FiniteDimensional ℂ (freeLieDeg X m) := by
  induction m with
  | zero =>
    change FiniteDimensional ℂ (⊥ : Submodule ℂ (FreeLieAlgebra ℂ X))
    infer_instance
  | succ m ih =>
    cases m with
    | zero =>
      change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (FreeLieAlgebra.of ℂ (X := X))))
      exact Module.Finite.span_of_finite ℂ (Set.finite_range _)
    | succ m =>
      have hle : freeLieDeg X (m + 2) ≤
          ⨆ x : X, Submodule.map (LieModule.toEnd ℂ (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) (FreeLieAlgebra.of ℂ x))
            (freeLieDeg X (m + 1)) := by
        rw [freeLieDeg, Submodule.span_le]
        rintro z ⟨x, y, hy, rfl⟩
        exact Submodule.mem_iSup_of_mem x ⟨y, hy, rfl⟩
      have _ : ∀ x : X, FiniteDimensional ℂ (Submodule.map
          (LieModule.toEnd ℂ (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) (FreeLieAlgebra.of ℂ x))
          (freeLieDeg X (m + 1))) := fun x => Module.Finite.map (freeLieDeg X (m + 1)) _
      have _ : FiniteDimensional ℂ (↥(⨆ x : X, Submodule.map
          (LieModule.toEnd ℂ (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) (FreeLieAlgebra.of ℂ x))
          (freeLieDeg X (m + 1)))) := Submodule.finite_iSup _
      exact Submodule.finiteDimensional_of_le hle

/-- **Part 6b(ii)**: Every `V`-degree component `wedgeDeg U X q m` is finite-dimensional when `U` is. -/
private lemma wedgeDeg_finiteDimensional (U : Type*) [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (X : Type*) [Fintype X] (q m : ℕ) :
    FiniteDimensional ℂ (wedgeDeg U X q m) := by
  classical
  let L := FreeLieAlgebra ℂ X
  let N : Submodule ℂ L := ⨆ k : Fin (m + 1), freeLieDeg X k.1
  have _ : ∀ k : Fin (m + 1), FiniteDimensional ℂ (freeLieDeg X k.1) :=
    fun k => freeLieDeg_finiteDimensional X k.1
  have _ : FiniteDimensional ℂ N := Submodule.finite_iSup _
  let bU := Module.finBasis ℂ U
  let bN := Module.finBasis ℂ N
  let gen : ((Fin q → Fin (Module.finrank ℂ U)) × (Fin q → Fin (Module.finrank ℂ N))) →
      ExtPow (U ⊗[ℂ] L) q :=
    fun p => ExtPow.mk (exteriorPower.ιMulti ℂ q (fun i => bU (p.1 i) ⊗ₜ[ℂ] (bN (p.2 i)).1))
  let W : Submodule ℂ (ExtPow (U ⊗[ℂ] L) q) := Submodule.span ℂ (Set.range gen)
  have _ : FiniteDimensional ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range gen)
  have hle : wedgeDeg U X q m ≤ W := by
    rw [wedgeDeg, Submodule.span_le]
    rintro _ ⟨u, y, d, hd, hsum, rfl⟩
    have hyN : ∀ i : Fin q, y i ∈ N := fun i => by
      have hdi : d i ≤ m := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Submodule.mem_iSup_of_mem ⟨d i, Nat.lt_succ_of_le hdi⟩ (hd i)
    -- Show by induction on `r ≤ q` that `ExtPow.mk (ιMulti q (fun i => u i ⊗ₜ y i)) ∈ W`!
    have hind : ∀ (r : ℕ) (hr : r ≤ q) (u : Fin q → U) (y : Fin q → N),
        (∀ i : Fin q, r ≤ i.1 → ∃ (iu : Fin (Module.finrank ℂ U)) (iy : Fin (Module.finrank ℂ N)),
          u i = bU iu ∧ y i = bN iy) →
        ExtPow.mk (exteriorPower.ιMulti ℂ q (fun i => u i ⊗ₜ[ℂ] (y i).1)) ∈ W := by
      intro r
      induction r with
      | zero =>
        intro _ u y huv
        choose iu iy hiu hiy using fun i : Fin q => huv i (Nat.zero_le _)
        refine Submodule.subset_span ⟨(iu, iy), ?_⟩
        exact congrArg (fun f => ExtPow.mk (exteriorPower.ιMulti ℂ q f))
          (funext fun i => by rw [hiu i, hiy i])
      | succ r ih =>
        intro hr u y huv
        let idx : Fin q := ⟨r, hr⟩
        have hu_exp : u idx = ∑ j : Fin (Module.finrank ℂ U), bU.repr (u idx) j • bU j :=
          (bU.sum_repr (u idx)).symm
        have hy_exp : (y idx).1 = ∑ k : Fin (Module.finrank ℂ N), bN.repr (y idx) k • (bN k).1 := by
          conv_lhs => rw [show (y idx).1 = N.subtype (y idx) from rfl, ← bN.sum_repr (y idx), map_sum]
          simp
        have htmul : u idx ⊗ₜ[ℂ] (y idx).1 =
            ∑ j : Fin (Module.finrank ℂ U), ∑ k : Fin (Module.finrank ℂ N),
              (bU.repr (u idx) j * bN.repr (y idx) k) • (bU j ⊗ₜ[ℂ] (bN k).1) := by
          conv_lhs => rw [hu_exp, hy_exp]
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
        have hupd : (fun i : Fin q => u i ⊗ₜ[ℂ] (y i).1) =
            Function.update (fun i : Fin q => u i ⊗ₜ[ℂ] (y i).1) idx (u idx ⊗ₜ[ℂ] (y idx).1) := by
          simp
        rw [hupd, htmul]
        have hsum_alt : ∀ (s : Finset (Fin (Module.finrank ℂ U))) (f : Fin (Module.finrank ℂ U) → U ⊗[ℂ] L),
            ExtPow.mk (exteriorPower.ιMulti ℂ q (Function.update (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (∑ j ∈ s, f j))) =
              ∑ j ∈ s, ExtPow.mk (exteriorPower.ιMulti ℂ q (Function.update (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (f j))) := by
          intro s f
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            apply (ExtPow.linearEquiv (U ⊗[ℂ] L) q).injective
            exact (exteriorPower.ιMulti ℂ q).map_update_zero (fun i => u i ⊗ₜ[ℂ] (y i).1) idx
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs]
            apply (ExtPow.linearEquiv (U ⊗[ℂ] L) q).injective
            exact (exteriorPower.ιMulti ℂ q).map_update_add (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (f a) (∑ j ∈ s, f j)
        have hsum_alt2 : ∀ (s : Finset (Fin (Module.finrank ℂ N))) (f : Fin (Module.finrank ℂ N) → U ⊗[ℂ] L),
            ExtPow.mk (exteriorPower.ιMulti ℂ q (Function.update (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (∑ k ∈ s, f k))) =
              ∑ k ∈ s, ExtPow.mk (exteriorPower.ιMulti ℂ q (Function.update (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (f k))) := by
          intro s f
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            apply (ExtPow.linearEquiv (U ⊗[ℂ] L) q).injective
            exact (exteriorPower.ιMulti ℂ q).map_update_zero (fun i => u i ⊗ₜ[ℂ] (y i).1) idx
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs]
            apply (ExtPow.linearEquiv (U ⊗[ℂ] L) q).injective
            exact (exteriorPower.ιMulti ℂ q).map_update_add (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (f a) (∑ k ∈ s, f k)
        rw [hsum_alt]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [hsum_alt2]
        refine Submodule.sum_mem _ fun k _ => ?_
        have hsm : ExtPow.mk (exteriorPower.ιMulti ℂ q
            (Function.update (fun i => u i ⊗ₜ[ℂ] (y i).1) idx
              ((bU.repr (u idx) j * bN.repr (y idx) k) • (bU j ⊗ₜ[ℂ] (bN k).1)))) =
            (bU.repr (u idx) j * bN.repr (y idx) k) •
              ExtPow.mk (exteriorPower.ιMulti ℂ q
                (fun i => Function.update u idx (bU j) i ⊗ₜ[ℂ] (Function.update y idx (bN k) i).1)) := by
          apply (ExtPow.linearEquiv (U ⊗[ℂ] L) q).injective
          have hfeq : Function.update (fun i => u i ⊗ₜ[ℂ] (y i).1) idx (bU j ⊗ₜ[ℂ] (bN k).1) =
              fun i => Function.update u idx (bU j) i ⊗ₜ[ℂ] (Function.update y idx (bN k) i).1 := by
            ext i
            by_cases hi : i = idx
            · subst hi; simp
            · simp [Function.update_of_ne hi]
          rw [← hfeq]
          exact (exteriorPower.ιMulti ℂ q).map_update_smul (fun i => u i ⊗ₜ[ℂ] (y i).1) idx
            (bU.repr (u idx) j * bN.repr (y idx) k) (bU j ⊗ₜ[ℂ] (bN k).1)
        rw [hsm]
        refine Submodule.smul_mem _ _ (ih (Nat.le_of_succ_le hr) _ _ fun i hi => ?_)
        by_cases hri : i = idx
        · subst hri; exact ⟨j, k, by simp, by simp⟩
        · simp only [Function.update_of_ne hri]
          exact huv i (by have : i.1 ≠ r := fun h => hri (Fin.ext h); omega)
    exact hind q le_rfl u (fun i => ⟨y i, hyN i⟩) (fun i hi => by omega)
  exact Submodule.finiteDimensional_of_le hle

/-- **Part 6b(iii)**: Exact finite-dimensional graded Euler characteristic identity. -/
private lemma euler_char_eq (U : Type*) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (X : Type*) [Fintype X] (q m : ℕ) :
    (Module.finrank ℂ (H0Deg U X q m) : ℤ) - (Module.finrank ℂ (H1Deg U X q m) : ℤ) =
      (Module.finrank ℂ (wedgeDeg U X q (m + 1)) : ℤ) -
        (Fintype.card X : ℤ) * (Module.finrank ℂ (wedgeDeg U X q m) : ℤ) := by
  have _ : FiniteDimensional ℂ (wedgeDeg U X q m) := wedgeDeg_finiteDimensional U X q m
  have _ : FiniteDimensional ℂ (wedgeDeg U X q (m + 1)) := wedgeDeg_finiteDimensional U X q (m + 1)
  let α := alphaDeg U X q m
  have h1 : Module.finrank ℂ (LinearMap.range α) + Module.finrank ℂ (LinearMap.ker α) =
      Module.finrank ℂ (X → wedgeDeg U X q m) := LinearMap.finrank_range_add_finrank_ker α
  have h2 : Module.finrank ℂ (wedgeDeg U X q (m + 1) ⧸ LinearMap.range α) +
      Module.finrank ℂ (LinearMap.range α) =
      Module.finrank ℂ (wedgeDeg U X q (m + 1)) := Submodule.finrank_quotient_add_finrank _
  have hpi : Module.finrank ℂ (X → wedgeDeg U X q m) =
      Fintype.card X * Module.finrank ℂ (wedgeDeg U X q m) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hpi] at h1
  have h1z : (Module.finrank ℂ (LinearMap.range α) : ℤ) + (Module.finrank ℂ (H1Deg U X q m) : ℤ) =
      (Fintype.card X : ℤ) * (Module.finrank ℂ (wedgeDeg U X q m) : ℤ) := by
    exact_mod_cast h1
  have h2z : (Module.finrank ℂ (H0Deg U X q m) : ℤ) + (Module.finrank ℂ (LinearMap.range α) : ℤ) =
      (Module.finrank ℂ (wedgeDeg U X q (m + 1)) : ℤ) := by
    exact_mod_cast h2
  omega

end Section8

end OMA.P_mo_273196

theorem OMA.solution : type_of% @OMA.S_mo_273196.main :=
  ⟨fun X _ M _ _ _ _ =>
    ⟨⟨OMA.P_mo_273196.freeLieH0Equiv X M⟩,
     ⟨OMA.P_mo_273196.freeLieH1Equiv X M⟩,
     fun p hp => OMA.P_mo_273196.freeLieH_subsingleton X M p hp⟩,
   fun U _ _ _ _ X _ =>
    ⟨⟨OMA.P_mo_273196.sqZeroH0Equiv U X⟩,
     fun n => ⟨OMA.P_mo_273196.sqZeroHSuccEquiv U X n⟩⟩,
   fun U _ _ _ _ X _ =>
    ⟨⟨OMA.P_mo_273196.sqZeroH1Equiv U X⟩,
     ⟨OMA.P_mo_273196.freeLieAdH0Equiv X⟩,
     ⟨OMA.P_mo_273196.freeLieWedge2H0Equiv X⟩⟩,
   fun X _ =>
    ⟨fun q hq => ⟨OMA.P_mo_273196.freeLiePeriod2Equiv X q hq⟩,
     ⟨OMA.P_mo_273196.freeLieAdH1Equiv X⟩⟩,
   fun X _ q => ⟨OMA.P_mo_273196.pbwShiftHomologyEquiv X q⟩,
   fun U _ _ _ _ X _ =>
    ⟨fun n => ⟨OMA.P_mo_273196.sqZeroUniqueEquiv U X n⟩,
     fun q m => ⟨OMA.P_mo_273196.wedgeDeg_finiteDimensional U X q m,
       OMA.P_mo_273196.euler_char_eq U X q m⟩⟩⟩

