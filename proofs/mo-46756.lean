import OMAStatements.S_mo_46756
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Mo46756Proof

open OMA.S_mo_46756

noncomputable section

section Counterexample

private abbrev G2 : Type := Multiplicative (ZMod 2)

private local instance instTopG2 : TopologicalSpace G2 := ⊥
private local instance instDiscG2 : DiscreteTopology G2 := ⟨rfl⟩
private local instance instTopGrpG2 : IsTopologicalGroup G2 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private local instance instDMA_G2_Z2 : DistribMulAction G2 (PadicInt 2) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

private local instance instSMulComm_G2_Z2 : SMulCommClass G2 (PadicInt 2) (PadicInt 2) where
  smul_comm _ _ _ := rfl

private local instance instContSMul_G2_Z2 : ContinuousSMul G2 (PadicInt 2) where
  continuous_smul := continuous_snd

private local instance zmod2Module : Module (PadicInt 2) (ZMod 2) :=
  RingHom.toModule (PadicInt.toZMod (p := 2))

private lemma g2_triv_smul_tensor (g : G2) (x : TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2)) :
    @HSMul.hSMul G2 (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2))
      (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2))
      (@instHSMul G2 (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2))
        (instTensorDistribMulAction G2 (PadicInt 2) (PadicInt 2) (ZMod 2)).toSMul)
      g x = x := by
  let _ := instTensorDistribMulAction G2 (PadicInt 2) (PadicInt 2) (ZMod 2)
  change LinearMap.rTensor (ZMod 2) (DistribSMul.toLinearMap (PadicInt 2) (PadicInt 2) g) x = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (g • a) ⊗ₜ[PadicInt 2] b = a ⊗ₜ[PadicInt 2] b
    rfl
  | add x y hx hy =>
    rw [map_add, hx, hy]

private lemma g2_h1_subsingleton :
    Subsingleton (contCohomology G2 (PadicInt 2) (PadicInt 2) 1) := by
  have hker : Subsingleton ↥(LinearMap.ker (contCoboundary G2 (PadicInt 2) (PadicInt 2) 1)) := by
    refine ⟨fun f₁ f₂ => ?_⟩
    have hzero : ∀ f : ↥(LinearMap.ker (contCoboundary G2 (PadicInt 2) (PadicInt 2) 1)), f = 0 := by
      intro f
      have hcocycle : ∀ g : Fin 2 → G2, (contCoboundary G2 (PadicInt 2) (PadicInt 2) 1 f.1).1 g = 0 := by
        intro g
        have hf : contCoboundary G2 (PadicInt 2) (PadicInt 2) 1 f.1 = 0 := f.2
        rw [hf]
        rfl
      have hmul : ∀ x y : G2,
          f.1.1 (fun _ => x * y) = f.1.1 (fun _ => x) + f.1.1 (fun _ => y) := by
        intro x y
        have h := hcocycle ![x, y]
        dsimp [contCoboundary, faceMap] at h
        rw [Fin.sum_univ_one] at h
        have hsmul : ∀ (g : G2) (a : PadicInt 2), g • a = a := fun _ _ => rfl
        have h0 : (fun j : Fin 1 => ![x, y] j.succ) = fun _ => y := by
          ext j; fin_cases j; rfl
        have h1 : faceMap 0 ![x, y] = fun _ => x * y := by
          ext j; fin_cases j; rfl
        have h2 : (fun j : Fin 1 => ![x, y] j.castSucc) = fun _ => x := by
          ext j; fin_cases j; rfl
        rw [h0, h1, h2, hsmul] at h
        simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul] at h
        exact sub_eq_zero.mp (by linear_combination h) |>.symm
      have hone : f.1.1 (fun _ => (1 : G2)) = 0 := by
        have h := hmul 1 1
        rw [mul_one] at h
        linear_combination -h
      have hval : ∀ g : G2, f.1.1 (fun _ => g) = 0 := by
        intro g
        have hsq : g * g = 1 := by
          change Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd g) = 1
          have hadd : Multiplicative.toAdd g + Multiplicative.toAdd g = (0 : ZMod 2) := by
            fin_cases g <;> decide
          rw [hadd]
          rfl
        have h := hmul g g
        rw [hsq, hone] at h
        have h2 : (2 : PadicInt 2) * f.1.1 (fun _ => g) = 0 := by
          linear_combination -h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      ext g
      have hg : g = fun _ => g 0 := by
        ext j; fin_cases j; rfl
      rw [hg]
      exact hval (g 0)
    rw [hzero f₁, hzero f₂]
  let _ : AddCommGroup ↥(LinearMap.ker (contCoboundary G2 (PadicInt 2) (PadicInt 2) 1)) :=
    Submodule.addCommGroup _
  let _ : Module (PadicInt 2) ↥(LinearMap.ker (contCoboundary G2 (PadicInt 2) (PadicInt 2) 1)) :=
    Submodule.module _
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [Subsingleton.elim x y]

private lemma cohom1_nontrivial_of_d0_zero (G R M : Type) [CommRing R] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [ContinuousSMul G M]
    (hd0 : ∀ h : contCochains G R M 0, contCoboundary G R M 0 h = 0)
    (x : ↥(LinearMap.ker (contCoboundary G R M 1))) (hx : x.1 ≠ 0) :
    Nontrivial (contCohomology G R M 1) := by
  let _ := Submodule.addCommGroup (LinearMap.ker (contCoboundary G R M 1))
  let _ := Submodule.module (LinearMap.ker (contCoboundary G R M 1))
  refine ⟨⟨Submodule.Quotient.mk x, 0, fun hzero => ?_⟩⟩
  change @Submodule.Quotient.mk R _ _ _ _ ((LinearMap.range (contCoboundary G R M 0)).comap (LinearMap.ker (contCoboundary G R M 1)).subtype) x = 0 at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  obtain ⟨h, hh⟩ := hzero
  rw [hd0 h] at hh
  exact hx hh.symm

private local instance fact_prime_2 : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma g2_h1_tensor_subsingleton :
    Subsingleton (TensorProduct (PadicInt 2)
      (contCohomology G2 (PadicInt 2) (PadicInt 2) 1) (ZMod 2)) := by
  have := g2_h1_subsingleton
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x₁ x₂ h₁ h₂ => rw [h₁, h₂, add_zero]
  have hy : y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add y₁ y₂ h₁ h₂ => rw [h₁, h₂, add_zero]
  rw [hx, hy]

private lemma g2_tensor_h1_nontrivial :
    Nontrivial (contCohomologyTensor G2 2 (PadicInt 2) (ZMod 2) 1) := by
  let f0 : contCochains G2 (PadicInt 2) (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2)) 1 :=
    ⟨fun g => (1 : PadicInt 2) ⊗ₜ[PadicInt 2] (Multiplicative.toAdd (g 0)),
      continuous_of_discreteTopology⟩
  have hf0_ker : f0 ∈ LinearMap.ker (contCoboundary G2 (PadicInt 2)
      (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2)) 1) := by
    rw [LinearMap.mem_ker]
    ext g
    dsimp [contCoboundary]
    rw [Fin.sum_univ_one]
    have h0 : (fun j : Fin 1 => g j.succ) = fun _ => g 1 := by
      ext j; fin_cases j; rfl
    have h1 : faceMap 0 g = fun _ => g 0 * g 1 := by
      ext j; fin_cases j; rfl
    have h2 : (fun j : Fin 1 => g j.castSucc) = fun _ => g 0 := by
      ext j; fin_cases j; rfl
    rw [h0, h1, h2, g2_triv_smul_tensor]
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul]
    change (1 : PadicInt 2) ⊗ₜ[PadicInt 2] Multiplicative.toAdd (g 1) +
        -((1 : PadicInt 2) ⊗ₜ[PadicInt 2] (Multiplicative.toAdd (g 0) + Multiplicative.toAdd (g 1))) +
        (1 : PadicInt 2) ⊗ₜ[PadicInt 2] Multiplicative.toAdd (g 0) = 0
    rw [TensorProduct.tmul_add, neg_add]
    abel
  have hcobound_zero : ∀ h : contCochains G2 (PadicInt 2)
      (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2)) 0,
      contCoboundary G2 (PadicInt 2)
        (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2)) 0 h = 0 := by
    intro h
    ext g
    dsimp [contCoboundary]
    rw [Fin.sum_univ_zero, add_zero, g2_triv_smul_tensor]
    have h0 : (fun j : Fin 0 => g j.succ) = fun j : Fin 0 => g j.castSucc := by
      ext j; exact Fin.elim0 j
    rw [h0]
    simp only [neg_smul, one_smul, add_neg_cancel]
  have hf0_ne : f0 ≠ 0 := by
    intro hzero
    have hval := congr_arg (fun c => c.1 (fun _ => Multiplicative.ofAdd (1 : ZMod 2))) hzero
    change (1 : PadicInt 2) ⊗ₜ[PadicInt 2] (1 : ZMod 2) = 0 at hval
    have hlid := congr_arg (TensorProduct.lid (PadicInt 2) (ZMod 2)) hval
    rw [map_zero, TensorProduct.lid_tmul] at hlid
    have hone : (1 : PadicInt 2) • (1 : ZMod 2) = (1 : ZMod 2) := one_smul _ _
    rw [hone] at hlid
    exact one_ne_zero hlid
  exact cohom1_nontrivial_of_d0_zero G2 (PadicInt 2) (TensorProduct (PadicInt 2) (PadicInt 2) (ZMod 2))
    hcobound_zero ⟨f0, hf0_ker⟩ hf0_ne

private lemma counterexample_part :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (G : Type) (_ : TopologicalSpace G) (_ : CompactSpace G)
      (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Group G) (_ : IsTopologicalGroup G)
      (A : Type) (_ : AddCommGroup A) (_ : Module (PadicInt p) A) (_ : Module.Free (PadicInt p) A)
      (_ : Module.Finite (PadicInt p) A) (_ : DistribMulAction G A) (_ : SMulCommClass G (PadicInt p) A)
      (_ : TopologicalSpace A) (_ : IsTopologicalAddGroup A) (_ : ContinuousConstSMul (PadicInt p) A)
      (_ : ContinuousSMul G A) (B : Type) (_ : AddCommGroup B) (_ : Module (PadicInt p) B) (i : ℕ),
      IsEmpty (contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
        TensorProduct (PadicInt p) (contCohomology G (PadicInt p) A i) B) :=
  ⟨2, fact_prime_2, G2, instTopG2, inferInstance, inferInstance, inferInstance,
    inferInstance, instTopGrpG2, PadicInt 2, inferInstance, inferInstance, inferInstance,
    inferInstance, instDMA_G2_Z2, instSMulComm_G2_Z2, inferInstance, inferInstance,
    inferInstance, instContSMul_G2_Z2, ZMod 2, inferInstance, zmod2Module, 1,
    ⟨fun e =>
      let ⟨x, y, hxy⟩ := g2_tensor_h1_nontrivial.exists_pair_ne
      hxy (e.injective (@Subsingleton.elim _ g2_h1_tensor_subsingleton (e x) (e y)))⟩⟩

end Counterexample

section PositivePart

private def eAB_equiv {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R)) :
    TensorProduct R A B ≃ₗ[R] (Fin r → A) :=
  (LinearEquiv.lTensor A eB).trans (TensorProduct.piScalarRight R R A (Fin r))

private lemma eAB_apply {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R))
    (x : TensorProduct R A B) (k : Fin r) :
    eAB_equiv eB x k =
      (TensorProduct.rid R A) (LinearMap.lTensor A ((LinearMap.proj k).comp eB.toLinearMap) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [map_zero]
  | tmul a b =>
    simp [eAB_equiv, TensorProduct.piScalarRight_apply]
  | add x y hx hy =>
    simp [map_add, hx, hy]

private lemma eAB_symm_eq {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R))
    (v : Fin r → A) :
    (eAB_equiv eB).symm v = ∑ k : Fin r, (v k) ⊗ₜ[R] eB.symm (Pi.single k 1) := by
  have hv : v = ∑ k : Fin r, Pi.single k (v k) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply (eAB_equiv eB).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  rw [eAB_apply]
  simp only [LinearMap.lTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearMap.proj_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.rid_tmul, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

private lemma eAB_continuous {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R)) :
    @Continuous (TensorProduct R A B) (Fin r → A) (instTensorTop R A B) inferInstance
      (eAB_equiv eB) := by
  let _ := instTensorTop R A B
  refine continuous_pi fun k => ?_
  have hfn : (fun x : TensorProduct R A B => eAB_equiv eB x k) =
      fun x => (TensorProduct.rid R A)
        (LinearMap.lTensor A ((LinearMap.proj k).comp eB.toLinearMap) x) := by
    ext x; exact eAB_apply eB x k
  rw [hfn]
  exact continuous_iInf_dom (i := (LinearMap.proj k).comp eB.toLinearMap) continuous_induced_dom

private lemma eAB_symm_continuous {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R)) :
    @Continuous (Fin r → A) (TensorProduct R A B) inferInstance (instTensorTop R A B)
      (eAB_equiv eB).symm := by
  let _ := instTensorTop R A B
  rw [continuous_iInf_rng]
  intro φ
  rw [continuous_induced_rng]
  have hfn : (fun v : Fin r → A => (TensorProduct.rid R A) (LinearMap.lTensor A φ ((eAB_equiv eB).symm v))) =
      fun v : Fin r → A => ∑ k : Fin r, φ (eB.symm (Pi.single k 1)) • v k := by
    ext v
    rw [eAB_symm_eq eB v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [TensorProduct.rid_tmul]
  change Continuous (fun v : Fin r → A =>
    (TensorProduct.rid R A) (LinearMap.lTensor A φ ((eAB_equiv eB).symm v)))
  rw [hfn]
  refine continuous_finsetSum Finset.univ fun k _ => ?_
  exact (continuous_apply k).const_smul _

private lemma eAB_smul {G R A B : Type} [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] [DistribMulAction G A] [SMulCommClass G R A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R))
    (g : G) (x : TensorProduct R A B) (k : Fin r) :
    eAB_equiv eB (@HSMul.hSMul G (TensorProduct R A B) (TensorProduct R A B)
      (@instHSMul G (TensorProduct R A B) (instTensorDistribMulAction G R A B).toSMul) g x) k =
      g • (eAB_equiv eB x k) := by
  let _ := instTensorDistribMulAction G R A B
  induction x using TensorProduct.induction_on with
  | zero =>
    change eAB_equiv eB (g • (0 : TensorProduct R A B)) k = g • eAB_equiv eB 0 k
    rw [smul_zero, map_zero, Pi.zero_apply, smul_zero]
  | tmul a b =>
    change eAB_equiv eB ((g • a) ⊗ₜ[R] b) k = g • eAB_equiv eB (a ⊗ₜ[R] b) k
    rw [eAB_apply, eAB_apply]
    simp only [LinearMap.lTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, LinearMap.proj_apply, TensorProduct.rid_tmul]
    exact (smul_comm g _ a).symm
  | add x y hx hy =>
    change eAB_equiv eB (g • (x + y)) k = g • eAB_equiv eB (x + y) k
    rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, smul_add, hx, hy]

private def cochainEquiv {G R A B : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul R A] [AddCommGroup B] [Module R B] {r : ℕ}
    (eB : B ≃ₗ[R] (Fin r → R)) (n : ℕ) :
    @contCochains G R (TensorProduct R A B) _ _ _ _ (instTensorTop R A B)
      (instIsTopologicalAddGroupTensorTop R A B) (instContinuousConstSMulTensorTop R A B) n ≃ₗ[R]
      (Fin r → contCochains G R A n) where
  toFun f k :=
    ⟨fun g => eAB_equiv eB (f.1 g) k,
      (continuous_apply k).comp ((eAB_continuous eB).comp f.2)⟩
  invFun F :=
    ⟨fun g => (eAB_equiv eB).symm (fun k => (F k).1 g),
      (eAB_symm_continuous eB).comp (continuous_pi fun k => (F k).2)⟩
  left_inv f := by
    ext g
    exact (eAB_equiv eB).symm_apply_apply (f.1 g)
  right_inv F := by
    ext k g
    exact congr_fun ((eAB_equiv eB).apply_symm_apply (fun k => (F k).1 g)) k
  map_add' f₁ f₂ := by
    ext k g
    simp [map_add]
  map_smul' c f := by
    ext k g
    simp [map_smul]

private lemma cochainEquiv_coboundary {G R A B : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [Module R A] [DistribMulAction G A]
    [SMulCommClass G R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul R A] [ContinuousSMul G A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R)) (n : ℕ)
    (f : @contCochains G R (TensorProduct R A B) _ _ _ _ (instTensorTop R A B)
      (instIsTopologicalAddGroupTensorTop R A B) (instContinuousConstSMulTensorTop R A B) n)
    (k : Fin r) :
    cochainEquiv eB (n + 1)
      (@contCoboundary G R (TensorProduct R A B) _ _ _ _ _ _
        (instTensorDistribMulAction G R A B) (instTensorSMulCommClass G R A B)
        (instTensorTop R A B) (instIsTopologicalAddGroupTensorTop R A B)
        (instContinuousConstSMulTensorTop R A B) (instContinuousSMulTensorTop G R A B) n f) k =
      contCoboundary G R A n (cochainEquiv eB n f k) := by
  ext g
  change eAB_equiv eB ((@contCoboundary G R (TensorProduct R A B) _ _ _ _ _ _
      (instTensorDistribMulAction G R A B) (instTensorSMulCommClass G R A B)
      (instTensorTop R A B) (instIsTopologicalAddGroupTensorTop R A B)
      (instContinuousConstSMulTensorTop R A B) (instContinuousSMulTensorTop G R A B) n f).1 g) k =
    (contCoboundary G R A n (cochainEquiv eB n f k)).1 g
  dsimp [contCoboundary, cochainEquiv]
  rw [map_add, map_add, map_sum, Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  rw [eAB_smul, map_zsmul]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  rfl

private lemma cochainEquiv_symm_coboundary {G R A B : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [Module R A] [DistribMulAction G A]
    [SMulCommClass G R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul R A] [ContinuousSMul G A]
    [AddCommGroup B] [Module R B] {r : ℕ} (eB : B ≃ₗ[R] (Fin r → R)) (n : ℕ)
    (F : Fin r → contCochains G R A n) :
    (cochainEquiv eB (n + 1)).symm (fun k => contCoboundary G R A n (F k)) =
      @contCoboundary G R (TensorProduct R A B) _ _ _ _ _ _
        (instTensorDistribMulAction G R A B) (instTensorSMulCommClass G R A B)
        (instTensorTop R A B) (instIsTopologicalAddGroupTensorTop R A B)
        (instContinuousConstSMulTensorTop R A B) (instContinuousSMulTensorTop G R A B) n
        ((cochainEquiv eB n).symm F) := by
  apply (cochainEquiv eB (n + 1)).injective
  ext k g
  rw [LinearEquiv.apply_symm_apply]
  have h := congr_arg (fun c => c.1 g) (cochainEquiv_coboundary eB n ((cochainEquiv eB n).symm F) k)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private def cohomPiEquiv (G : Type) (p : ℕ) [Fact (Nat.Prime p)]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (A : Type) [AddCommGroup A] [Module (PadicInt p) A]
    [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
    [ContinuousSMul G A]
    (B : Type) [AddCommGroup B] [Module (PadicInt p) B] {r : ℕ}
    (eB : B ≃ₗ[PadicInt p] (Fin r → PadicInt p)) :
    ∀ i : ℕ, contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
      (Fin r → contCohomology G (PadicInt p) A i)
  | 0 => by
    let R := PadicInt p
    let dAB0 := @contCoboundary G R (TensorProduct R A B) _ _ _ _ _ _
      (instTensorDistribMulAction G R A B) (instTensorSMulCommClass G R A B)
      (instTensorTop R A B) (instIsTopologicalAddGroupTensorTop R A B)
      (instContinuousConstSMulTensorTop R A B) (instContinuousSMulTensorTop G R A B) 0
    let dA0 := contCoboundary G R A 0
    refine
      { toFun := fun f k => ⟨cochainEquiv eB 0 f.1 k, by
          rw [LinearMap.mem_ker, ← cochainEquiv_coboundary eB 0 f.1 k]
          have hf : dAB0 f.1 = 0 := f.2
          rw [hf, map_zero]
          rfl⟩
        invFun := fun F => ⟨(cochainEquiv eB 0).symm (fun k => (F k).1), by
          rw [LinearMap.mem_ker, ← cochainEquiv_symm_coboundary eB 0 (fun k => (F k).1)]
          have hF : (fun k => dA0 (F k).1) = 0 := by
            ext k g
            have hFk : dA0 (F k).1 = 0 := (F k).2
            rw [hFk]
            rfl
          rw [hF, map_zero]⟩
        left_inv := fun f => by
          apply Subtype.ext
          ext g
          exact congr_arg (fun c => c.1 g) ((cochainEquiv eB 0).symm_apply_apply f.1)
        right_inv := fun F => by
          ext k g
          exact congr_arg (fun c => c.1 g)
            (congr_fun ((cochainEquiv eB 0).apply_symm_apply (fun k => (F k).1)) k)
        map_add' := fun f₁ f₂ => by
          ext k g
          change ((cochainEquiv eB 0) (f₁.1 + f₂.1) k).1 g =
            ((cochainEquiv eB 0) f₁.1 k).1 g + ((cochainEquiv eB 0) f₂.1 k).1 g
          rw [map_add]
          rfl
        map_smul' := fun c f => by
          ext k g
          change ((cochainEquiv eB 0) (c • f.1) k).1 g =
            c • ((cochainEquiv eB 0) f.1 k).1 g
          rw [map_smul]
          rfl }
  | n + 1 => by
    let R := PadicInt p
    let dABn := @contCoboundary G R (TensorProduct R A B) _ _ _ _ _ _
      (instTensorDistribMulAction G R A B) (instTensorSMulCommClass G R A B)
      (instTensorTop R A B) (instIsTopologicalAddGroupTensorTop R A B)
      (instContinuousConstSMulTensorTop R A B) (instContinuousSMulTensorTop G R A B) n
    let dABn1 := @contCoboundary G R (TensorProduct R A B) _ _ _ _ _ _
      (instTensorDistribMulAction G R A B) (instTensorSMulCommClass G R A B)
      (instTensorTop R A B) (instIsTopologicalAddGroupTensorTop R A B)
      (instContinuousConstSMulTensorTop R A B) (instContinuousSMulTensorTop G R A B) (n + 1)
    let dAn := contCoboundary G R A n
    let dAn1 := contCoboundary G R A (n + 1)
    let K1 := LinearMap.ker dABn1
    let B1 : Submodule R ↥K1 := (LinearMap.range dABn).comap K1.subtype
    let K2 := LinearMap.ker dAn1
    let B2 : Submodule R ↥K2 := (LinearMap.range dAn).comap K2.subtype
    letI : AddCommGroup ↥K1 := Submodule.addCommGroup _
    letI : Module R ↥K1 := Submodule.module _
    letI : AddCommGroup ↥K2 := Submodule.addCommGroup _
    letI : Module R ↥K2 := Submodule.module _
    let pi_k : Fin r → (↥K1 →ₗ[R] ↥K2) := fun k =>
      { toFun := fun f => ⟨cochainEquiv eB (n + 1) f.1 k, by
          rw [LinearMap.mem_ker, ← cochainEquiv_coboundary eB (n + 1) f.1 k]
          have hf : dABn1 f.1 = 0 := f.2
          rw [hf, map_zero]
          rfl⟩
        map_add' := fun f₁ f₂ => by ext g; simp [map_add]
        map_smul' := fun c f => by ext g; simp [map_smul] }
    let toFun_k : Fin r → (↥K1 ⧸ B1 →ₗ[R] ↥K2 ⧸ B2) := fun k =>
      B1.liftQ (B2.mkQ.comp (pi_k k)) (fun f hf => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨g, hg⟩ := hf
        refine ⟨cochainEquiv eB n g k, ?_⟩
        ext x
        have hg' : dABn g = f.1 := hg
        rw [← cochainEquiv_coboundary eB n g k, hg']
        rfl)
    let toFun : ↥K1 ⧸ B1 →ₗ[R] (Fin r → ↥K2 ⧸ B2) := LinearMap.pi toFun_k
    let iota_k : Fin r → (↥K2 →ₗ[R] ↥K1) := fun k =>
      { toFun := fun f => ⟨(cochainEquiv eB (n + 1)).symm (Pi.single k (f.1 : ↥(contCochains G R A (n + 1)))), by
          rw [LinearMap.mem_ker, ← cochainEquiv_symm_coboundary eB (n + 1) (Pi.single k (f.1 : ↥(contCochains G R A (n + 1))))]
          have hf : (fun j => dAn1 ((Pi.single k (f.1 : ↥(contCochains G R A (n + 1))) : Fin r → ↥(contCochains G R A (n + 1))) j)) = 0 := by
            ext j g
            by_cases hjk : j = k
            · subst hjk
              have hf' : dAn1 f.1 = 0 := f.2
              simp [hf']
            · simp [hjk]
          rw [hf, map_zero]⟩
        map_add' := fun f₁ f₂ => by
          ext g
          have hsing : (Pi.single k (f₁ + f₂).1 : Fin r → ↥(contCochains G R A (n + 1))) =
              Pi.single k f₁.1 + Pi.single k f₂.1 := by
            ext j x; by_cases h : j = k <;> simp [h]
          change ((cochainEquiv eB (n + 1)).symm (Pi.single k (f₁ + f₂).1)).1 g =
            ((cochainEquiv eB (n + 1)).symm (Pi.single k f₁.1)).1 g +
            ((cochainEquiv eB (n + 1)).symm (Pi.single k f₂.1)).1 g
          rw [hsing, map_add]
          rfl
        map_smul' := fun c f => by
          ext g
          have hsing : (Pi.single k (c • f).1 : Fin r → ↥(contCochains G R A (n + 1))) =
              c • Pi.single k f.1 := by
            ext j x; by_cases h : j = k <;> simp [h]
          change ((cochainEquiv eB (n + 1)).symm (Pi.single k (c • f).1)).1 g =
            c • ((cochainEquiv eB (n + 1)).symm (Pi.single k f.1)).1 g
          rw [hsing, map_smul]
          rfl }
    let invFun_k : Fin r → (↥K2 ⧸ B2 →ₗ[R] ↥K1 ⧸ B1) := fun k =>
      B2.liftQ (B1.mkQ.comp (iota_k k)) (fun f hf => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨g, hg⟩ := hf
        refine ⟨(cochainEquiv eB n).symm (Pi.single k g), ?_⟩
        ext x
        have hg' : dAn g = f.1 := hg
        rw [← cochainEquiv_symm_coboundary eB n (Pi.single k g)]
        have hsing : (fun j => dAn ((Pi.single k g : Fin r → ↥(contCochains G R A n)) j)) =
            Pi.single k (f.1 : ↥(contCochains G R A (n + 1))) := by
          ext j y
          by_cases h : j = k
          · subst h; simp [hg']
          · simp [h]
        rw [hsing]
        rfl)
    let invFun : (Fin r → ↥K2 ⧸ B2) →ₗ[R] ↥K1 ⧸ B1 :=
      ∑ k : Fin r, (invFun_k k).comp (LinearMap.proj k)
    refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
    · apply LinearMap.ext
      intro F
      change toFun (invFun F) = F
      have hF : ∀ j : Fin r, ∃ g : ↥K2, B2.mkQ g = F j := fun j =>
        Quotient.exists_rep (F j)
      choose g hg using hF
      have hFeq : F = fun j => B2.mkQ (g j) := funext fun j => (hg j).symm
      rw [hFeq]
      ext j
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, toFun, invFun,
        LinearMap.sum_apply, LinearMap.proj_apply, invFun_k]
      change (toFun_k j) (∑ d : Fin r, B1.mkQ ((iota_k d) (g d))) = B2.mkQ (g j)
      rw [← map_sum]
      dsimp only [toFun_k]
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, map_sum, ← map_sum]
      apply congr_arg B2.mkQ
      apply Subtype.ext
      ext x
      rw [map_sum]
      have hsum : (∑ k : Fin r, (pi_k j) ((iota_k k) (g k))).1 =
          ∑ k : Fin r, cochainEquiv eB (n + 1) ((cochainEquiv eB (n + 1)).symm (Pi.single k (g k).1)) j := by
        ext y
        simp [pi_k, iota_k]
      change (∑ k : Fin r, (pi_k j) ((iota_k k) (g k))).1.1 x = (g j).1.1 x
      rw [hsum]
      simp only [LinearEquiv.apply_symm_apply, Finset.sum_apply, Submodule.coe_sum,
        Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H f =>
        change invFun (toFun (B1.mkQ f)) = B1.mkQ f
        simp only [invFun, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          toFun, LinearMap.pi_apply, toFun_k, invFun_k]
        change (∑ k : Fin r, B1.mkQ ((iota_k k) ((pi_k k) f))) = B1.mkQ f
        rw [← map_sum]
        congr 1
        ext x
        have hsum : (∑ k : Fin r, iota_k k (pi_k k f)).1 =
            ∑ k : Fin r, (cochainEquiv eB (n + 1)).symm (Pi.single k (cochainEquiv eB (n + 1) f.1 k)) := by
          ext k'
          simp [iota_k, pi_k, Finset.sum_apply]
        rw [hsum, ← map_sum]
        have hpi : (∑ k : Fin r, Pi.single k (cochainEquiv eB (n + 1) f.1 k)) =
            cochainEquiv eB (n + 1) f.1 := by
          ext k' y
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hpi, LinearEquiv.symm_apply_apply]

private lemma positive_part :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
      [TotallyDisconnectedSpace G] [Group G] [IsTopologicalGroup G]
      (A : Type) [AddCommGroup A] [Module (PadicInt p) A] [Module.Free (PadicInt p) A]
      [Module.Finite (PadicInt p) A] [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
      [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
      [ContinuousSMul G A]
      (B : Type) [AddCommGroup B] [Module (PadicInt p) B] [Module.Free (PadicInt p) B]
      [Module.Finite (PadicInt p) B] (i : ℕ),
      Nonempty (contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
        TensorProduct (PadicInt p) (contCohomology G (PadicInt p) A i) B) := by
  intro p _ G _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ B _ _ _ _ i
  let R := PadicInt p
  let b := Module.Free.chooseBasis R B
  have : Finite (Module.Free.ChooseBasisIndex R B) := Module.Finite.finite_basis b
  let _ : Fintype (Module.Free.ChooseBasisIndex R B) := Fintype.ofFinite _
  let eι : Module.Free.ChooseBasisIndex R B ≃ Fin (Fintype.card (Module.Free.ChooseBasisIndex R B)) :=
    Fintype.equivFin _
  let eB : B ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R B)) → R) :=
    b.equivFun.trans (LinearEquiv.piCongrLeft' R (fun _ => R) eι)
  let e1 := cohomPiEquiv G p A B eB i
  let e2 := (TensorProduct.piScalarRight R R (contCohomology G R A i)
    (Fin (Fintype.card (Module.Free.ChooseBasisIndex R B)))).symm
  let e3 := LinearEquiv.lTensor (contCohomology G R A i) eB.symm
  exact ⟨(e1.trans e2).trans e3⟩

end PositivePart

end

end Mo46756Proof

theorem OMA.solution : type_of% @OMA.S_mo_46756.main :=
  ⟨Mo46756Proof.counterexample_part, Mo46756Proof.positive_part⟩
