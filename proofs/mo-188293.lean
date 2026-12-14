import OMAStatements.S_mo_188293

open scoped TensorProduct
open OMA.S_mo_188293

namespace OMA.P_mo_188293

/-! ### Section 1: Universal Bicomplex Theorem (`D² ∘ D¹ = 0`) -/

section Bicomplex

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

omit [LieAlgebra ℚ V] in
private lemma jacobi_cyc (a b c : V) :
    ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ = 0 := by
  have h1 := leibniz_lie a b c
  have h2 : ⁅⁅a, b⁆, c⁆ = -⁅c, ⁅a, b⁆⁆ := by rw [← lie_skew]
  have h3 : ⁅b, ⁅a, c⁆⁆ = -⁅b, ⁅c, a⁆⁆ := by rw [← lie_skew a c, lie_neg]
  rw [h2, h3] at h1
  rw [h1]
  abel

private lemma dCE11_self (f : V →ₗ[ℚ] V) (x : V) : dCE11 f x x = 0 := by
  change ⁅f x, x⁆ + ⁅x, f x⁆ - f ⁅x, x⁆ = 0
  rw [lie_self, map_zero, sub_zero, ← lie_skew x (f x), add_neg_cancel]

private lemma tensorSwap_comp_diag (f : V →ₗ[ℚ] V) :
    tensorSwap.comp (f.rTensor V + f.lTensor V) =
      (f.rTensor V + f.lTensor V).comp tensorSwap := by
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.comp_apply, LinearMap.add_apply, tensorSwap,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  exact add_comm _ _

private lemma dCoCE11_skew (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hskew : ∀ x : V, tensorSwap (δ x) = -δ x)
    (f : V →ₗ[ℚ] V) (x : V) :
    tensorSwap (dCoCE11 δ f x) = -dCoCE11 δ f x := by
  change tensorSwap (δ (f x) - (f.rTensor V + f.lTensor V) (δ x)) =
    -(δ (f x) - (f.rTensor V + f.lTensor V) (δ x))
  rw [map_sub, hskew (f x)]
  have hcomm := LinearMap.congr_fun (tensorSwap_comp_diag f) (δ x)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hskew x, map_neg]
  abel

private lemma dCE21_dCE11 (f : V →ₗ[ℚ] V) (x y z : V) :
    dCE21 (dCE11 f) x y z = 0 := by
  unfold dCE21
  change ⁅x, ⁅f y, z⁆ + ⁅y, f z⁆ - f ⁅y, z⁆⁆ +
    ⁅y, ⁅f z, x⁆ + ⁅z, f x⁆ - f ⁅z, x⁆⁆ +
    ⁅z, ⁅f x, y⁆ + ⁅x, f y⁆ - f ⁅x, y⁆⁆ +
    (⁅f x, ⁅y, z⁆⁆ + ⁅x, f ⁅y, z⁆⁆ - f ⁅x, ⁅y, z⁆⁆) +
    (⁅f y, ⁅z, x⁆⁆ + ⁅y, f ⁅z, x⁆⁆ - f ⁅y, ⁅z, x⁆⁆) +
    (⁅f z, ⁅x, y⁆⁆ + ⁅z, f ⁅x, y⁆⁆ - f ⁅z, ⁅x, y⁆⁆) = 0
  simp only [lie_add, lie_sub]
  have hfx := jacobi_cyc (f x) y z
  have hfy := jacobi_cyc x (f y) z
  have hfz := jacobi_cyc x y (f z)
  have hfxyz : f (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) = 0 := by
    rw [jacobi_cyc x y z, map_zero]
  simp only [map_add] at hfxyz
  have htot :
      (⁅f x, ⁅y, z⁆⁆ + ⁅y, ⁅z, f x⁆⁆ + ⁅z, ⁅f x, y⁆⁆) +
      (⁅x, ⁅f y, z⁆⁆ + ⁅f y, ⁅z, x⁆⁆ + ⁅z, ⁅x, f y⁆⁆) +
      (⁅x, ⁅y, f z⁆⁆ + ⁅y, ⁅f z, x⁆⁆ + ⁅f z, ⁅x, y⁆⁆) -
      (f ⁅x, ⁅y, z⁆⁆ + f ⁅y, ⁅z, x⁆⁆ + f ⁅z, ⁅x, y⁆⁆) = 0 := by
    rw [hfx, hfy, hfz, hfxyz]
    abel
  rw [← htot]
  abel

private lemma ad2_dCE11 (f : V →ₗ[ℚ] V) (x : V) :
    ad2 (dCE11 f) x =
      ad2 (lieBracketMap V) (f x) +
        (ad2 (lieBracketMap V) x).comp (f.rTensor V + f.lTensor V) -
        (f.rTensor V + f.lTensor V).comp (ad2 (lieBracketMap V) x) := by
  apply TensorProduct.ext'
  intro u v
  simp only [ad2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add]
  change (⁅f x, u⁆ + ⁅x, f u⁆ - f ⁅x, u⁆) ⊗ₜ[ℚ] v + u ⊗ₜ[ℚ] (⁅f x, v⁆ + ⁅x, f v⁆ - f ⁅x, v⁆) =
    (⁅f x, u⁆ ⊗ₜ[ℚ] v + u ⊗ₜ[ℚ] ⁅f x, v⁆) +
      ((⁅x, f u⁆ ⊗ₜ[ℚ] v + f u ⊗ₜ[ℚ] ⁅x, v⁆) + (⁅x, u⁆ ⊗ₜ[ℚ] f v + u ⊗ₜ[ℚ] ⁅x, f v⁆)) -
      ((f ⁅x, u⁆ ⊗ₜ[ℚ] v + ⁅x, u⁆ ⊗ₜ[ℚ] f v) + (f u ⊗ₜ[ℚ] ⁅x, v⁆ + u ⊗ₜ[ℚ] f ⁅x, v⁆))
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub]
  abel

private lemma dCoCE21_dCE11_add_dCE12_dCoCE11 (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (hDrin : ∀ x y : V, δ ⁅x, y⁆ = ad2 (lieBracketMap V) x (δ y) - ad2 (lieBracketMap V) y (δ x))
    (f : V →ₗ[ℚ] V) (x y : V) :
    dCoCE21 δ (dCE11 f) x y + dCE12 (dCoCE11 δ f) x y = 0 := by
  unfold dCoCE21 dCE12
  have h1 : δ (dCE11 f x y) = δ ⁅f x, y⁆ + δ ⁅x, f y⁆ - δ (f ⁅x, y⁆) := by
    change δ (⁅f x, y⁆ + ⁅x, f y⁆ - f ⁅x, y⁆) = _
    rw [map_sub, map_add]
  rw [h1, hDrin (f x) y, hDrin x (f y)]
  have hadx := LinearMap.congr_fun (ad2_dCE11 f x) (δ y)
  have hady := LinearMap.congr_fun (ad2_dCE11 f y) (δ x)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hadx hady
  rw [hadx, hady]
  have hd1xy : dCoCE11 δ f ⁅x, y⁆ = δ (f ⁅x, y⁆) - (f.rTensor V + f.lTensor V) (δ ⁅x, y⁆) := rfl
  have hd1x : dCoCE11 δ f x = δ (f x) - (f.rTensor V + f.lTensor V) (δ x) := rfl
  have hd1y : dCoCE11 δ f y = δ (f y) - (f.rTensor V + f.lTensor V) (δ y) := rfl
  rw [hd1xy, hd1x, hd1y, hDrin x y, map_sub, map_sub, map_sub]
  simp only [LinearMap.add_apply, map_add]
  abel

private noncomputable def diag3 (f : V →ₗ[ℚ] V) :
    (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  (f.rTensor V + f.lTensor V).rTensor V + f.lTensor (V ⊗[ℚ] V)

private lemma tensorCyc_tmul (a b c : V) :
    tensorCyc ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c) = (b ⊗ₜ[ℚ] c) ⊗ₜ[ℚ] a := by
  simp only [tensorCyc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, TensorProduct.comm_tmul]

private lemma tensorCyc_comp_diag3 (f : V →ₗ[ℚ] V) :
    tensorCyc.comp (diag3 f) = (diag3 f).comp tensorCyc := by
  apply TensorProduct.ext'
  intro t c
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | tmul a b =>
    simp only [LinearMap.comp_apply, diag3, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
      TensorProduct.add_tmul, tensorCyc_tmul]
    abel

private lemma rTensor_diag2_eq (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (f : V →ₗ[ℚ] V) :
    (δ.rTensor V).comp (f.rTensor V + f.lTensor V) +
        (((f.rTensor V + f.lTensor V).comp δ).rTensor V) =
      (diag3 f).comp (δ.rTensor V) + ((δ.comp f).rTensor V) := by
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, diag3]
  abel

private lemma dCoCE12_dCoCE11 (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hcojac : coJacobiMap δ δ = 0)
    (f : V →ₗ[ℚ] V) :
    dCoCE12 δ (dCoCE11 δ f) = 0 := by
  set C : (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
    LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc
  have hCdiag : C.comp (diag3 f) = (diag3 f).comp C := by
    have h1 := tensorCyc_comp_diag3 f
    have h2 : (tensorCyc.comp tensorCyc).comp (diag3 f) =
        (diag3 f).comp (tensorCyc.comp tensorCyc) := by
      rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc]
    change (LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc).comp (diag3 f) =
      (diag3 f).comp (LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc)
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp, LinearMap.comp_id, h1, h2]
  have hmid :
      (δ.rTensor V).comp (dCoCE11 δ f) + ((dCoCE11 δ f).rTensor V).comp δ =
        ((δ.rTensor V).comp δ).comp f - (diag3 f).comp ((δ.rTensor V).comp δ) := by
    ext x
    have hstep := LinearMap.congr_fun (rTensor_diag2_eq δ f) (δ x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hstep
    have hrsub :
        ((dCoCE11 δ f).rTensor V) (δ x) =
          ((δ.comp f).rTensor V) (δ x) - (((f.rTensor V + f.lTensor V).comp δ).rTensor V) (δ x) := by
      have hlin : (dCoCE11 δ f).rTensor V =
          (δ.comp f).rTensor V - ((f.rTensor V + f.lTensor V).comp δ).rTensor V := by
        apply TensorProduct.ext'
        intro u v
        simp only [dCoCE11, LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          TensorProduct.sub_tmul]
      exact LinearMap.congr_fun hlin (δ x)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [hrsub]
    change (δ.rTensor V) (δ (f x) - (f.rTensor V + f.lTensor V) (δ x)) +
        (((δ.comp f).rTensor V) (δ x) - (((f.rTensor V + f.lTensor V).comp δ).rTensor V) (δ x)) =
      (δ.rTensor V) (δ (f x)) - (diag3 f) ((δ.rTensor V) (δ x))
    rw [map_sub]
    have hstep' :
        ((δ.comp f).rTensor V) (δ x) - (δ.rTensor V) ((f.rTensor V + f.lTensor V) (δ x)) -
          (((f.rTensor V + f.lTensor V).comp δ).rTensor V) (δ x) =
        -(diag3 f) ((δ.rTensor V) (δ x)) := by
      rw [← sub_eq_zero]
      have : ((diag3 f) ((δ.rTensor V) (δ x)) + ((δ.comp f).rTensor V) (δ x)) -
          ((δ.rTensor V) ((f.rTensor V + f.lTensor V) (δ x)) +
          (((f.rTensor V + f.lTensor V).comp δ).rTensor V) (δ x)) = 0 :=
        sub_eq_zero.mpr hstep.symm
      rw [← this]
      abel
    calc
      (δ.rTensor V) (δ (f x)) - (δ.rTensor V) ((f.rTensor V + f.lTensor V) (δ x)) +
          (((δ.comp f).rTensor V) (δ x) - (((f.rTensor V + f.lTensor V).comp δ).rTensor V) (δ x))
        = (δ.rTensor V) (δ (f x)) +
          (((δ.comp f).rTensor V) (δ x) - (δ.rTensor V) ((f.rTensor V + f.lTensor V) (δ x)) -
            (((f.rTensor V + f.lTensor V).comp δ).rTensor V) (δ x)) := by abel
      _ = (δ.rTensor V) (δ (f x)) - (diag3 f) ((δ.rTensor V) (δ x)) := by rw [hstep']; abel
  unfold dCoCE12 coJacobiMap
  change C.comp ((δ.rTensor V).comp (dCoCE11 δ f)) +
      C.comp (((dCoCE11 δ f).rTensor V).comp δ) = 0
  have h1 : C.comp (((δ.rTensor V).comp δ).comp f) = (C.comp ((δ.rTensor V).comp δ)).comp f :=
    by ext x; rfl
  have h2 : C.comp ((diag3 f).comp ((δ.rTensor V).comp δ)) =
      (diag3 f).comp (C.comp ((δ.rTensor V).comp δ)) := by
    rw [← LinearMap.comp_assoc, hCdiag, LinearMap.comp_assoc]
  rw [← LinearMap.comp_add, hmid, LinearMap.comp_sub, h1, h2]
  have hcj : C.comp ((δ.rTensor V).comp δ) = 0 := hcojac
  rw [hcj, LinearMap.zero_comp, LinearMap.comp_zero]
  ext x; simp only [LinearMap.sub_apply, LinearMap.zero_apply, sub_self]

private lemma bicomplex_thm (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hLB : IsLieBialgebra δ) (f : V →ₗ[ℚ] V) :
    (∀ x : V, dCE11 f x x = 0) ∧
    (∀ x : V, tensorSwap (dCoCE11 δ f x) = -dCoCE11 δ f x) ∧
    (∀ x y z : V, dCE21 (dCE11 f) x y z = 0) ∧
    (∀ x y : V, dCoCE21 δ (dCE11 f) x y + dCE12 (dCoCE11 δ f) x y = 0) ∧
    (dCoCE12 δ (dCoCE11 δ f) = 0) ∧
    IsDef2Cocycle δ (dCE11 f) (dCoCE11 δ f) := by
  have h1 := dCE11_self f
  have h2 := dCoCE11_skew δ hLB.1 f
  have h3 := dCE21_dCE11 f
  have h4 := dCoCE21_dCE11_add_dCE12_dCoCE11 δ hLB.2.2 f
  have h5 := dCoCE12_dCoCE11 δ hLB.2.1 f
  exact ⟨h1, h2, h3, h4, h5, ⟨h1, h2, h3, h4, h5⟩⟩

end Bicomplex

/-! ### Section 2: First-Order Deformation & Gauge Equivalence Classification -/

section FirstOrder

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

private lemma ad2_zero (μ : V →ₗ[ℚ] V →ₗ[ℚ] V) : ad2 μ 0 = 0 := by
  apply TensorProduct.ext'
  intro u v
  simp only [ad2, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

private lemma first_order_iff (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hLB : IsLieBialgebra δ)
    (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsFirstOrderDeformation δ μ₁ δ₁ ↔ IsDef2Cocycle δ μ₁ δ₁ := by
  constructor
  · rintro ⟨hself, hjac, hskew, hcoj, hdrin⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have h := congrArg Prod.snd (hself (x, 0))
      simp only [dualBracket, lie_zero, zero_lie, add_zero, zero_add, Prod.snd_zero] at h
      exact h
    · intro x
      have h := congrArg Prod.snd (hskew (x, 0))
      simp only [dualCobracket, map_zero, zero_add] at h
      exact h
    · intro x y z
      have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (z, 0))
      simp only [dualBracket, Prod.snd_add, Prod.snd_zero, lie_zero, zero_lie, add_zero,
        zero_add] at h
      unfold dCE21
      rw [← h]
      abel
    · intro x y
      have h := congrArg Prod.snd (hdrin (x, 0) (y, 0))
      simp only [dualCobracket, dualBracket, dualAd2, Prod.snd_sub, lie_zero, zero_lie,
        ad2_zero, LinearMap.zero_apply, add_zero, zero_add, map_zero] at h
      unfold dCoCE21 dCE12
      rw [← sub_eq_zero] at h
      rw [← h]
      abel
    · ext x
      have h := congrArg Prod.snd (hcoj (x, 0))
      simp only [Prod.snd_zero, map_zero, zero_add] at h
      exact h
  · rintro ⟨hself, hskew, hce21, hmix, hco12⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x₀, x₁⟩
      apply Prod.ext
      · exact lie_self x₀
      · simp only [dualBracket, hself x₀, add_zero, Prod.snd_zero]
        rw [← lie_skew x₁ x₀, add_neg_cancel]
    · rintro ⟨x₀, x₁⟩ ⟨y₀, y₁⟩ ⟨z₀, z₁⟩
      apply Prod.ext
      · exact jacobi_cyc x₀ y₀ z₀
      · simp only [dualBracket, Prod.snd_add, Prod.snd_zero, lie_add]
        have h1 := jacobi_cyc x₁ y₀ z₀
        have h2 := jacobi_cyc x₀ y₁ z₀
        have h3 := jacobi_cyc x₀ y₀ z₁
        have h4 := hce21 x₀ y₀ z₀
        unfold dCE21 at h4
        have htot :
            (⁅x₁, ⁅y₀, z₀⁆⁆ + ⁅y₀, ⁅z₀, x₁⁆⁆ + ⁅z₀, ⁅x₁, y₀⁆⁆) +
            (⁅x₀, ⁅y₁, z₀⁆⁆ + ⁅y₁, ⁅z₀, x₀⁆⁆ + ⁅z₀, ⁅x₀, y₁⁆⁆) +
            (⁅x₀, ⁅y₀, z₁⁆⁆ + ⁅y₀, ⁅z₁, x₀⁆⁆ + ⁅z₁, ⁅x₀, y₀⁆⁆) +
            (⁅x₀, μ₁ y₀ z₀⁆ + ⁅y₀, μ₁ z₀ x₀⁆ + ⁅z₀, μ₁ x₀ y₀⁆ +
              μ₁ x₀ ⁅y₀, z₀⁆ + μ₁ y₀ ⁅z₀, x₀⁆ + μ₁ z₀ ⁅x₀, y₀⁆) = 0 := by
          rw [h1, h2, h3, h4]
          abel
        rw [← htot]
        abel
    · rintro ⟨x₀, x₁⟩
      apply Prod.ext
      · exact hLB.1 x₀
      · simp only [dualCobracket, map_add, hLB.1 x₁, hskew x₀]
        abel
    · rintro ⟨x₀, x₁⟩
      apply Prod.ext
      · simp only [hLB.2.1, LinearMap.zero_apply, Prod.fst_zero]
      · have h0 := LinearMap.congr_fun hco12 x₀
        simp only [dCoCE12, LinearMap.add_apply, LinearMap.zero_apply] at h0
        simp only [hLB.2.1, LinearMap.zero_apply, zero_add, Prod.snd_zero, h0]
    · rintro ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
      apply Prod.ext
      · exact hLB.2.2 x₀ y₀
      · simp only [dualCobracket, dualBracket, dualAd2, Prod.snd_sub, map_add]
        have h1 := hLB.2.2 x₀ y₁
        have h2 := hLB.2.2 x₁ y₀
        have h3 := hmix x₀ y₀
        unfold dCoCE21 dCE12 at h3
        rw [h1, h2]
        rw [← sub_eq_zero]
        rw [← h3]
        abel

private lemma gauge_equiv_iff (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ μ₁' : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₁' : V →ₗ[ℚ] V ⊗[ℚ] V) :
    AreGaugeEquivalent δ μ₁ μ₁' δ₁ δ₁' ↔
      IsDef2Coboundary δ (μ₁' - μ₁) (δ₁' - δ₁) := by
  constructor
  · rintro ⟨f, hbr, hcb⟩
    refine ⟨-f, ?_, ?_⟩
    · ext x y
      have h := congrArg Prod.snd (hbr (x, 0) (y, 0))
      simp only [dualBracket, lie_zero, zero_lie, add_zero, zero_add] at h
      change μ₁' x y - μ₁ x y = ⁅-f x, y⁆ + ⁅x, -f y⁆ - (-f ⁅x, y⁆)
      rw [neg_lie, lie_neg]
      symm at h
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    · ext x
      have h := congrArg Prod.snd (hcb (x, 0))
      simp only [dualCobracket, map_zero, zero_add] at h
      have hneg : ((-f).rTensor V + (-f).lTensor V) (δ x) =
          -(f.rTensor V + f.lTensor V) (δ x) := by
        have hlin : (-f).rTensor V + (-f).lTensor V = -(f.rTensor V + f.lTensor V) := by
          apply TensorProduct.ext'
          intro u v
          simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.rTensor_tmul,
            LinearMap.lTensor_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
          abel
        exact LinearMap.congr_fun hlin (δ x)
      change δ₁' x - δ₁ x = δ (-f x) - ((-f).rTensor V + (-f).lTensor V) (δ x)
      rw [map_neg, hneg]
      symm at h
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
  · rintro ⟨f, hμ, hδ⟩
    refine ⟨-f, ?_, ?_⟩
    · rintro ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
      apply Prod.ext
      · rfl
      · simp only [dualBracket, LinearMap.neg_apply, lie_add, add_lie, lie_neg, neg_lie]
        have hm := LinearMap.congr_fun (LinearMap.congr_fun hμ x₀) y₀
        change μ₁' x₀ y₀ - μ₁ x₀ y₀ = ⁅f x₀, y₀⁆ + ⁅x₀, f y₀⁆ - f ⁅x₀, y₀⁆ at hm
        symm at hm
        rw [← sub_eq_zero] at hm ⊢
        rw [← hm]
        abel
    · rintro ⟨x₀, x₁⟩
      apply Prod.ext
      · rfl
      · simp only [dualCobracket, LinearMap.neg_apply, map_add, map_neg]
        have hd := LinearMap.congr_fun hδ x₀
        change δ₁' x₀ - δ₁ x₀ = δ (f x₀) - (f.rTensor V + f.lTensor V) (δ x₀) at hd
        have hneg : ((-f).rTensor V + (-f).lTensor V) (δ x₀) =
            -(f.rTensor V + f.lTensor V) (δ x₀) := by
          have hlin : (-f).rTensor V + (-f).lTensor V = -(f.rTensor V + f.lTensor V) := by
            apply TensorProduct.ext'
            intro u v
            simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.rTensor_tmul,
              LinearMap.lTensor_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
            abel
          exact LinearMap.congr_fun hlin (δ x₀)
        rw [hneg]
        symm at hd
        rw [← sub_eq_zero] at hd ⊢
        rw [← hd]
        abel

end FirstOrder

/-! ### Section 3: Second-Order Deformation & Primary Obstruction Theorem -/

section SecondOrder

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

private lemma second_order_iff (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hLB : IsLieBialgebra δ)
    (μ₁ μ₂ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₂ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsSecondOrderDeformation δ μ₁ μ₂ δ₁ δ₂ ↔
      IsDef2Cocycle δ μ₁ δ₁ ∧
      (∀ x : V, μ₂ x x = 0) ∧
      (∀ x : V, tensorSwap (δ₂ x) = -δ₂ x) ∧
      (∀ x y z : V, dCE21 μ₂ x y z = -obs31 μ₁ x y z) ∧
      (∀ x y : V, dCoCE21 δ μ₂ x y + dCE12 δ₂ x y = -obs22 μ₁ δ₁ x y) ∧
      (dCoCE12 δ δ₂ = -obs13 δ₁) := by
  constructor
  · rintro ⟨hself, hjac, hskew, hcoj, hdrin⟩
    have hμ1self : ∀ x : V, μ₁ x x = 0 := by
      intro x
      have h := congrArg (fun p : V × V × V => p.2.1) (hself (x, 0, 0))
      simp only [trunc3Bracket, lie_zero, zero_lie, Prod.snd_zero, Prod.fst_zero, add_zero, zero_add] at h
      exact h
    have hμ2self : ∀ x : V, μ₂ x x = 0 := by
      intro x
      have h := congrArg (fun p : V × V × V => p.2.2) (hself (x, 0, 0))
      simp only [trunc3Bracket, lie_zero, zero_lie, map_zero, LinearMap.zero_apply,
        Prod.snd_zero, add_zero, zero_add] at h
      exact h
    have hδ1skew : ∀ x : V, tensorSwap (δ₁ x) = -δ₁ x := by
      intro x
      have h := congrArg (fun p => p.2.1) (hskew (x, 0, 0))
      simp only [trunc3Cobracket, map_zero, zero_add] at h
      exact h
    have hδ2skew : ∀ x : V, tensorSwap (δ₂ x) = -δ₂ x := by
      intro x
      have h := congrArg (fun p => p.2.2) (hskew (x, 0, 0))
      simp only [trunc3Cobracket, map_zero, zero_add] at h
      exact h
    have hce21_1 : ∀ x y z : V, dCE21 μ₁ x y z = 0 := by
      intro x y z
      have h := congrArg (fun p : V × V × V => p.2.1) (hjac (x, 0, 0) (y, 0, 0) (z, 0, 0))
      simp only [trunc3Bracket, Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero,
        lie_zero, zero_lie, add_zero, zero_add] at h
      unfold dCE21
      rw [← h]
      abel
    have hce21_2 : ∀ x y z : V, dCE21 μ₂ x y z = -obs31 μ₁ x y z := by
      intro x y z
      have h := congrArg (fun p : V × V × V => p.2.2) (hjac (x, 0, 0) (y, 0, 0) (z, 0, 0))
      simp only [trunc3Bracket, Prod.snd_add, Prod.snd_zero, lie_zero, zero_lie,
        map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
      unfold dCE21 obs31
      rw [← add_eq_zero_iff_eq_neg]
      rw [← h]
      abel
    have hmix_1 : ∀ x y : V, dCoCE21 δ μ₁ x y + dCE12 δ₁ x y = 0 := by
      intro x y
      have h := congrArg (fun p => p.2.1) (hdrin (x, 0, 0) (y, 0, 0))
      simp only [trunc3Cobracket, trunc3Bracket, trunc3Ad2, Prod.snd_sub, Prod.fst_sub,
        lie_zero, zero_lie, ad2_zero, LinearMap.zero_apply, map_zero, add_zero, zero_add] at h
      unfold dCoCE21 dCE12
      rw [← sub_eq_zero] at h
      rw [← h]
      abel
    have hmix_2 : ∀ x y : V, dCoCE21 δ μ₂ x y + dCE12 δ₂ x y = -obs22 μ₁ δ₁ x y := by
      intro x y
      have h := congrArg (fun p => p.2.2) (hdrin (x, 0, 0) (y, 0, 0))
      simp only [trunc3Cobracket, trunc3Bracket, trunc3Ad2, Prod.snd_sub,
        lie_zero, zero_lie, ad2_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
      unfold dCoCE21 dCE12 obs22
      rw [← add_eq_zero_iff_eq_neg]
      rw [← sub_eq_zero] at h
      rw [← h]
      abel
    have hco12_1 : dCoCE12 δ δ₁ = 0 := by
      ext x
      have h := congrArg (fun p => p.2.1) (hcoj (x, 0, 0))
      simp only [map_zero, zero_add, Prod.snd_zero, Prod.fst_zero] at h
      exact h
    have hco12_2 : dCoCE12 δ δ₂ = -obs13 δ₁ := by
      ext x
      have h := congrArg (fun p => p.2.2) (hcoj (x, 0, 0))
      simp only [map_zero, zero_add, Prod.snd_zero] at h
      change coJacobiMap δ δ₂ x + coJacobiMap δ₂ δ x = -coJacobiMap δ₁ δ₁ x
      rw [← add_eq_zero_iff_eq_neg]
      rw [← h]
      abel
    exact ⟨⟨hμ1self, hδ1skew, hce21_1, hmix_1, hco12_1⟩,
      hμ2self, hδ2skew, hce21_2, hmix_2, hco12_2⟩
  · rintro ⟨⟨hμ1self, hδ1skew, hce21_1, hmix_1, hco12_1⟩,
      hμ2self, hδ2skew, hce21_2, hmix_2, hco12_2⟩
    have hμ1skew : ∀ a b : V, μ₁ a b = -μ₁ b a := by
      intro a b
      have h := hμ1self (a + b)
      simp only [map_add, LinearMap.add_apply, hμ1self a, hμ1self b, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x₀, x₁, x₂⟩
      refine Prod.ext (lie_self x₀) (Prod.ext ?_ ?_)
      · simp only [trunc3Bracket, hμ1self x₀, add_zero, Prod.snd_zero, Prod.fst_zero]
        rw [← lie_skew x₁ x₀, add_neg_cancel]
      · simp only [trunc3Bracket, lie_self x₁, hμ2self x₀, add_zero, Prod.snd_zero]
        rw [← lie_skew x₂ x₀, hμ1skew x₁ x₀]
        abel
    · rintro ⟨x₀, x₁, x₂⟩ ⟨y₀, y₁, y₂⟩ ⟨z₀, z₁, z₂⟩
      refine Prod.ext (jacobi_cyc x₀ y₀ z₀) (Prod.ext ?_ ?_)
      · simp only [trunc3Bracket, Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero,
          lie_add]
        have h1 := jacobi_cyc x₁ y₀ z₀
        have h2 := jacobi_cyc x₀ y₁ z₀
        have h3 := jacobi_cyc x₀ y₀ z₁
        have h4 := hce21_1 x₀ y₀ z₀
        unfold dCE21 at h4
        have htot :
            (⁅x₁, ⁅y₀, z₀⁆⁆ + ⁅y₀, ⁅z₀, x₁⁆⁆ + ⁅z₀, ⁅x₁, y₀⁆⁆) +
            (⁅x₀, ⁅y₁, z₀⁆⁆ + ⁅y₁, ⁅z₀, x₀⁆⁆ + ⁅z₀, ⁅x₀, y₁⁆⁆) +
            (⁅x₀, ⁅y₀, z₁⁆⁆ + ⁅y₀, ⁅z₁, x₀⁆⁆ + ⁅z₁, ⁅x₀, y₀⁆⁆) +
            (⁅x₀, μ₁ y₀ z₀⁆ + ⁅y₀, μ₁ z₀ x₀⁆ + ⁅z₀, μ₁ x₀ y₀⁆ +
              μ₁ x₀ ⁅y₀, z₀⁆ + μ₁ y₀ ⁅z₀, x₀⁆ + μ₁ z₀ ⁅x₀, y₀⁆) = 0 := by
          rw [h1, h2, h3, h4]
          abel
        rw [← htot]
        abel
      · simp only [trunc3Bracket, Prod.snd_add, Prod.snd_zero, lie_add, map_add]
        have h1 := jacobi_cyc x₂ y₀ z₀
        have h2 := jacobi_cyc x₀ y₂ z₀
        have h3 := jacobi_cyc x₀ y₀ z₂
        have h4 := jacobi_cyc x₁ y₁ z₀
        have h5 := jacobi_cyc x₁ y₀ z₁
        have h6 := jacobi_cyc x₀ y₁ z₁
        have h7 := hce21_1 x₁ y₀ z₀
        have h8 := hce21_1 x₀ y₁ z₀
        have h9 := hce21_1 x₀ y₀ z₁
        have h10 := hce21_2 x₀ y₀ z₀
        unfold dCE21 at h7 h8 h9 h10
        unfold obs31 at h10
        have h10' : (⁅x₀, μ₂ y₀ z₀⁆ + ⁅y₀, μ₂ z₀ x₀⁆ + ⁅z₀, μ₂ x₀ y₀⁆ +
            μ₂ x₀ ⁅y₀, z₀⁆ + μ₂ y₀ ⁅z₀, x₀⁆ + μ₂ z₀ ⁅x₀, y₀⁆) +
            (μ₁ x₀ (μ₁ y₀ z₀) + μ₁ y₀ (μ₁ z₀ x₀) + μ₁ z₀ (μ₁ x₀ y₀)) = 0 :=
          add_eq_zero_iff_eq_neg.mpr h10
        have htot :
            (⁅x₂, ⁅y₀, z₀⁆⁆ + ⁅y₀, ⁅z₀, x₂⁆⁆ + ⁅z₀, ⁅x₂, y₀⁆⁆) +
            (⁅x₀, ⁅y₂, z₀⁆⁆ + ⁅y₂, ⁅z₀, x₀⁆⁆ + ⁅z₀, ⁅x₀, y₂⁆⁆) +
            (⁅x₀, ⁅y₀, z₂⁆⁆ + ⁅y₀, ⁅z₂, x₀⁆⁆ + ⁅z₂, ⁅x₀, y₀⁆⁆) +
            (⁅x₁, ⁅y₁, z₀⁆⁆ + ⁅y₁, ⁅z₀, x₁⁆⁆ + ⁅z₀, ⁅x₁, y₁⁆⁆) +
            (⁅x₁, ⁅y₀, z₁⁆⁆ + ⁅y₀, ⁅z₁, x₁⁆⁆ + ⁅z₁, ⁅x₁, y₀⁆⁆) +
            (⁅x₀, ⁅y₁, z₁⁆⁆ + ⁅y₁, ⁅z₁, x₀⁆⁆ + ⁅z₁, ⁅x₀, y₁⁆⁆) +
            (⁅x₁, μ₁ y₀ z₀⁆ + ⁅y₀, μ₁ z₀ x₁⁆ + ⁅z₀, μ₁ x₁ y₀⁆ +
              μ₁ x₁ ⁅y₀, z₀⁆ + μ₁ y₀ ⁅z₀, x₁⁆ + μ₁ z₀ ⁅x₁, y₀⁆) +
            (⁅x₀, μ₁ y₁ z₀⁆ + ⁅y₁, μ₁ z₀ x₀⁆ + ⁅z₀, μ₁ x₀ y₁⁆ +
              μ₁ x₀ ⁅y₁, z₀⁆ + μ₁ y₁ ⁅z₀, x₀⁆ + μ₁ z₀ ⁅x₀, y₁⁆) +
            (⁅x₀, μ₁ y₀ z₁⁆ + ⁅y₀, μ₁ z₁ x₀⁆ + ⁅z₁, μ₁ x₀ y₀⁆ +
              μ₁ x₀ ⁅y₀, z₁⁆ + μ₁ y₀ ⁅z₁, x₀⁆ + μ₁ z₁ ⁅x₀, y₀⁆) +
            ((⁅x₀, μ₂ y₀ z₀⁆ + ⁅y₀, μ₂ z₀ x₀⁆ + ⁅z₀, μ₂ x₀ y₀⁆ +
              μ₂ x₀ ⁅y₀, z₀⁆ + μ₂ y₀ ⁅z₀, x₀⁆ + μ₂ z₀ ⁅x₀, y₀⁆) +
              (μ₁ x₀ (μ₁ y₀ z₀) + μ₁ y₀ (μ₁ z₀ x₀) + μ₁ z₀ (μ₁ x₀ y₀))) = 0 := by
          rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10']
          abel
        rw [← htot]
        abel
    · rintro ⟨x₀, x₁, x₂⟩
      refine Prod.ext (hLB.1 x₀) (Prod.ext ?_ ?_)
      · simp only [trunc3Cobracket, map_add, hLB.1 x₁, hδ1skew x₀]
        abel
      · simp only [trunc3Cobracket, map_add, hLB.1 x₂, hδ1skew x₁, hδ2skew x₀]
        abel
    · rintro ⟨x₀, x₁, x₂⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [hLB.2.1, LinearMap.zero_apply, Prod.fst_zero]
      · have h0 := LinearMap.congr_fun hco12_1 x₀
        simp only [dCoCE12, LinearMap.add_apply, LinearMap.zero_apply] at h0
        simp only [hLB.2.1, LinearMap.zero_apply, zero_add, Prod.snd_zero, Prod.fst_zero, h0]
      · have h1 := LinearMap.congr_fun hco12_1 x₁
        simp only [dCoCE12, LinearMap.add_apply, LinearMap.zero_apply] at h1
        have h2 := LinearMap.congr_fun hco12_2 x₀
        simp only [dCoCE12, obs13, LinearMap.add_apply, LinearMap.neg_apply] at h2
        have h2' : coJacobiMap δ δ₂ x₀ + coJacobiMap δ₂ δ x₀ + coJacobiMap δ₁ δ₁ x₀ = 0 :=
          add_eq_zero_iff_eq_neg.mpr h2
        simp only [hLB.2.1, LinearMap.zero_apply, zero_add, Prod.snd_zero]
        have htot :
            (coJacobiMap δ δ₁ x₁ + coJacobiMap δ₁ δ x₁) +
              (coJacobiMap δ δ₂ x₀ + coJacobiMap δ₂ δ x₀ + coJacobiMap δ₁ δ₁ x₀) = 0 := by
          rw [h1, h2', add_zero]
        rw [← htot]
        abel
    · rintro ⟨x₀, x₁, x₂⟩ ⟨y₀, y₁, y₂⟩
      refine Prod.ext (hLB.2.2 x₀ y₀) (Prod.ext ?_ ?_)
      · simp only [trunc3Cobracket, trunc3Bracket, trunc3Ad2, Prod.snd_sub, Prod.fst_sub, map_add]
        have h1 := hLB.2.2 x₀ y₁
        have h2 := hLB.2.2 x₁ y₀
        have h3 := hmix_1 x₀ y₀
        unfold dCoCE21 dCE12 at h3
        rw [h1, h2]
        rw [← sub_eq_zero]
        rw [← h3]
        abel
      · simp only [trunc3Cobracket, trunc3Bracket, trunc3Ad2, Prod.snd_sub, map_add]
        have h1 := hLB.2.2 x₀ y₂
        have h2 := hLB.2.2 x₁ y₁
        have h3 := hLB.2.2 x₂ y₀
        have h4 := hmix_1 x₀ y₁
        have h5 := hmix_1 x₁ y₀
        have h6 := hmix_2 x₀ y₀
        unfold dCoCE21 dCE12 at h4 h5 h6
        unfold obs22 at h6
        have h6' : (δ (μ₂ x₀ y₀) - ad2 μ₂ x₀ (δ y₀) + ad2 μ₂ y₀ (δ x₀) +
            (δ₂ ⁅x₀, y₀⁆ - ad2 (lieBracketMap V) x₀ (δ₂ y₀) + ad2 (lieBracketMap V) y₀ (δ₂ x₀))) +
            (δ₁ (μ₁ x₀ y₀) - ad2 μ₁ x₀ (δ₁ y₀) + ad2 μ₁ y₀ (δ₁ x₀)) = 0 :=
          add_eq_zero_iff_eq_neg.mpr h6
        rw [h1, h2, h3]
        rw [← sub_eq_zero]
        have htot :
            (δ (μ₁ x₀ y₁) - ad2 μ₁ x₀ (δ y₁) + ad2 μ₁ y₁ (δ x₀) +
              (δ₁ ⁅x₀, y₁⁆ - ad2 (lieBracketMap V) x₀ (δ₁ y₁) + ad2 (lieBracketMap V) y₁ (δ₁ x₀))) +
            (δ (μ₁ x₁ y₀) - ad2 μ₁ x₁ (δ y₀) + ad2 μ₁ y₀ (δ x₁) +
              (δ₁ ⁅x₁, y₀⁆ - ad2 (lieBracketMap V) x₁ (δ₁ y₀) + ad2 (lieBracketMap V) y₀ (δ₁ x₁))) +
            ((δ (μ₂ x₀ y₀) - ad2 μ₂ x₀ (δ y₀) + ad2 μ₂ y₀ (δ x₀) +
              (δ₂ ⁅x₀, y₀⁆ - ad2 (lieBracketMap V) x₀ (δ₂ y₀) + ad2 (lieBracketMap V) y₀ (δ₂ x₀))) +
              (δ₁ (μ₁ x₀ y₀) - ad2 μ₁ x₀ (δ₁ y₀) + ad2 μ₁ y₀ (δ₁ x₀))) = 0 := by
          rw [h4, h5, h6']
          abel
        rw [← htot]
        abel

end SecondOrder

/-! ### Section 4: Concrete Borel Lie Bialgebra `Borel2` (`dim H²_LieB(b₂) = 1`) -/

section BorelConcrete

private noncomputable def borelOmega : Borel2 ⊗[ℚ] Borel2 :=
  borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH

private lemma borel_decomp (x : Borel2) : x = x.h • borelH + x.e • borelE :=
  congrArg₂ Borel2.mk (show x.h = x.h * 1 + x.e * 0 by ring)
    (show x.e = x.h * 0 + x.e * 1 by ring)

private lemma borel_bracket_hh : ⁅borelH, borelH⁆ = 0 := lie_self borelH
private lemma borel_bracket_ee : ⁅borelE, borelE⁆ = 0 := lie_self borelE
private lemma borel_bracket_he : ⁅borelH, borelE⁆ = borelE :=
  congrArg₂ Borel2.mk rfl (show (1 : ℚ) * 1 - 0 * 0 = 1 by ring)
private lemma borel_bracket_eh : ⁅borelE, borelH⁆ = -borelE :=
  congrArg₂ Borel2.mk (show (0 : ℚ) = -0 by ring) (show (0 : ℚ) * 0 - 1 * 1 = -1 by ring)

private lemma borelDelta_h : borelDelta borelH = 0 := by
  change (0 : ℚ) • borelOmega = 0
  exact zero_smul ℚ borelOmega

private lemma borelDelta_e : borelDelta borelE = borelOmega := by
  change (1 : ℚ) • borelOmega = borelOmega
  exact one_smul ℚ borelOmega

/-- Coordinate extraction `Borel2 ⊗[ℚ] Borel2 →ₗ[ℚ] ℚ × ℚ × ℚ × ℚ`. -/
private noncomputable def borelTensorCoords :
    Borel2 ⊗[ℚ] Borel2 →ₗ[ℚ] ℚ × ℚ × ℚ × ℚ :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => (x.h * y.h, x.h * y.e, x.e * y.h, x.e * y.e)
          map_add' := fun y₁ y₂ =>
            Prod.ext (show x.h * (y₁.h + y₂.h) = x.h * y₁.h + x.h * y₂.h by ring)
              (Prod.ext (show x.h * (y₁.e + y₂.e) = x.h * y₁.e + x.h * y₂.e by ring)
                (Prod.ext (show x.e * (y₁.h + y₂.h) = x.e * y₁.h + x.e * y₂.h by ring)
                  (show x.e * (y₁.e + y₂.e) = x.e * y₁.e + x.e * y₂.e by ring)))
          map_smul' := fun c y =>
            Prod.ext (show x.h * (c * y.h) = c * (x.h * y.h) by ring)
              (Prod.ext (show x.h * (c * y.e) = c * (x.h * y.e) by ring)
                (Prod.ext (show x.e * (c * y.h) = c * (x.e * y.h) by ring)
                  (show x.e * (c * y.e) = c * (x.e * y.e) by ring))) }
      map_add' := fun x₁ x₂ => by
        ext y
        · exact show (x₁.h + x₂.h) * y.h = x₁.h * y.h + x₂.h * y.h by ring
        · exact show (x₁.h + x₂.h) * y.e = x₁.h * y.e + x₂.h * y.e by ring
        · exact show (x₁.e + x₂.e) * y.h = x₁.e * y.h + x₂.e * y.h by ring
        · exact show (x₁.e + x₂.e) * y.e = x₁.e * y.e + x₂.e * y.e by ring
      map_smul' := fun c x => by
        ext y
        · exact show (c * x.h) * y.h = c * (x.h * y.h) by ring
        · exact show (c * x.h) * y.e = c * (x.h * y.e) by ring
        · exact show (c * x.e) * y.h = c * (x.e * y.h) by ring
        · exact show (c * x.e) * y.e = c * (x.e * y.e) by ring }

private lemma borelTensorCoords_tmul (x y : Borel2) :
    borelTensorCoords (x ⊗ₜ[ℚ] y) = (x.h * y.h, x.h * y.e, x.e * y.h, x.e * y.e) := rfl

private lemma borelTensor_decomp (t : Borel2 ⊗[ℚ] Borel2) :
    t = (borelTensorCoords t).1 • (borelH ⊗ₜ[ℚ] borelH) +
        (borelTensorCoords t).2.1 • (borelH ⊗ₜ[ℚ] borelE) +
        (borelTensorCoords t).2.2.1 • (borelE ⊗ₜ[ℚ] borelH) +
        (borelTensorCoords t).2.2.2 • (borelE ⊗ₜ[ℚ] borelE) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]
    conv_lhs => rw [ih₁, ih₂]
    abel
  | tmul x y =>
    rw [borelTensorCoords_tmul]
    conv_lhs => rw [borel_decomp x, borel_decomp y]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
    rw [mul_comm y.h x.h, mul_comm y.h x.e, mul_comm y.e x.h, mul_comm y.e x.e]
    abel

private lemma borelTensorCoords_swap (t : Borel2 ⊗[ℚ] Borel2) :
    borelTensorCoords (tensorSwap t) =
      ((borelTensorCoords t).1, (borelTensorCoords t).2.2.1,
        (borelTensorCoords t).2.1, (borelTensorCoords t).2.2.2) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero]; rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, Prod.fst_add, Prod.snd_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    rfl
  | tmul x y =>
    simp only [tensorSwap, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      borelTensorCoords_tmul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma borelTensor_skew_eq_smul (t : Borel2 ⊗[ℚ] Borel2) (hskew : tensorSwap t = -t) :
    t = (borelTensorCoords t).2.1 • borelOmega := by
  have hdec := borelTensor_decomp t
  have hsw := borelTensorCoords_swap t
  have hneg := congrArg borelTensorCoords hskew
  rw [hsw, map_neg] at hneg
  have h1 : (borelTensorCoords t).1 = 0 := by
    have := congrArg Prod.fst hneg
    simp only [Prod.fst_neg] at this
    have h2 : (2 : ℚ) * (borelTensorCoords t).1 = 0 := by
      calc (2 : ℚ) * (borelTensorCoords t).1
          = (borelTensorCoords t).1 + (borelTensorCoords t).1 := by ring
        _ = (borelTensorCoords t).1 + (-(borelTensorCoords t).1) := by nth_rw 2 [this]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h4 : (borelTensorCoords t).2.2.2 = 0 := by
    have := congrArg (fun p : ℚ × ℚ × ℚ × ℚ => p.2.2.2) hneg
    simp only [Prod.snd_neg] at this
    have h2 : (2 : ℚ) * (borelTensorCoords t).2.2.2 = 0 := by
      calc (2 : ℚ) * (borelTensorCoords t).2.2.2
          = (borelTensorCoords t).2.2.2 + (borelTensorCoords t).2.2.2 := by ring
        _ = (borelTensorCoords t).2.2.2 + (-(borelTensorCoords t).2.2.2) := by nth_rw 2 [this]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h3 : (borelTensorCoords t).2.2.1 = -(borelTensorCoords t).2.1 := by
    have := congrArg (fun p : ℚ × ℚ × ℚ × ℚ => p.2.1) hneg
    simp only [Prod.snd_neg, Prod.fst_neg] at this
    exact this
  conv_lhs => rw [hdec]
  rw [h1, h4, h3]
  simp only [borelOmega, zero_smul, zero_add, add_zero, neg_smul, smul_sub]
  abel

private lemma borelTensorCoords_omega :
    borelTensorCoords borelOmega = (0, 1, -1, 0) := by
  simp only [borelOmega, map_sub, borelTensorCoords_tmul, borelH, borelE]
  refine Prod.ext (by simp only [Prod.fst_sub]; ring)
    (Prod.ext (by simp only [Prod.snd_sub, Prod.fst_sub]; ring)
      (Prod.ext (by simp only [Prod.snd_sub, Prod.fst_sub]; ring)
        (by simp only [Prod.snd_sub]; ring)))

private lemma borel_ad2_omega (x : Borel2) :
    ad2 (lieBracketMap Borel2) x borelOmega = x.h • borelOmega := by
  conv_lhs => rw [borel_decomp x]
  simp only [ad2, borelOmega, LinearMap.add_apply, map_sub,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, lieBracketMap,
    LinearMap.coe_mk, AddHom.coe_mk, add_lie, smul_lie,
    borel_bracket_hh, borel_bracket_he, borel_bracket_eh, borel_bracket_ee,
    smul_zero, zero_add, add_zero,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, smul_neg, smul_sub]
  abel

private lemma borel_coJacobi_zero (t₁ t₂ : ℚ) :
    coJacobiMap (t₁ • borelDelta) (t₂ • borelDelta) = 0 := by
  ext x
  simp only [coJacobiMap, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.zero_apply, LinearMap.smul_apply]
  set C : (Borel2 ⊗[ℚ] Borel2) ⊗[ℚ] Borel2 →ₗ[ℚ] (Borel2 ⊗[ℚ] Borel2) ⊗[ℚ] Borel2 :=
    LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc
  change C (((t₁ • borelDelta).rTensor Borel2) (t₂ • (x.e • borelOmega))) = 0
  have hr : ((t₁ • borelDelta).rTensor Borel2) borelOmega =
      (-t₁) • ((borelH ⊗ₜ[ℚ] borelE) ⊗ₜ[ℚ] borelH - (borelE ⊗ₜ[ℚ] borelH) ⊗ₜ[ℚ] borelH) := by
    simp only [borelOmega, map_sub, LinearMap.rTensor_tmul, LinearMap.smul_apply,
      borelDelta_h, borelDelta_e, smul_zero, TensorProduct.zero_tmul, zero_sub,
      TensorProduct.smul_tmul', TensorProduct.sub_tmul, neg_smul, smul_sub]
    abel
  have hcyc0 : C
      ((borelH ⊗ₜ[ℚ] borelE) ⊗ₜ[ℚ] borelH - (borelE ⊗ₜ[ℚ] borelH) ⊗ₜ[ℚ] borelH) = 0 := by
    simp only [C, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      tensorCyc_tmul]
    abel
  rw [map_smul, map_smul, map_smul, map_smul, hr, map_smul, hcyc0, smul_zero, smul_zero, smul_zero]

private lemma borel_isLieBialgebra (t : ℚ) : IsLieBialgebra (t • borelDelta) := by
  refine ⟨?_, borel_coJacobi_zero t t, ?_⟩
  · intro x
    simp only [LinearMap.smul_apply, map_smul]
    change t • tensorSwap (x.e • borelOmega) = -(t • (x.e • borelOmega))
    rw [map_smul]
    have hsw : tensorSwap borelOmega = -borelOmega := by
      simp only [borelOmega, tensorSwap, LinearEquiv.coe_toLinearMap, map_sub,
        TensorProduct.comm_tmul]
      abel
    rw [hsw, smul_neg, smul_neg]
  · intro x y
    simp only [LinearMap.smul_apply]
    change t • ((x.h * y.e - y.h * x.e) • borelOmega) =
      ad2 (lieBracketMap Borel2) x (t • (y.e • borelOmega)) -
        ad2 (lieBracketMap Borel2) y (t • (x.e • borelOmega))
    rw [map_smul, map_smul, map_smul, map_smul, borel_ad2_omega x, borel_ad2_omega y]
    simp only [smul_smul, sub_smul, smul_sub]
    rw [show t * (x.h * y.e) = t * (y.e * x.h) by ring,
      show t * (y.h * x.e) = t * (x.e * y.h) by ring]

private lemma borel_delta_cocycle : IsDef2Cocycle borelDelta 0 borelDelta := by
  have hLB := borel_isLieBialgebra 1
  rw [one_smul] at hLB
  refine ⟨fun _ => rfl, hLB.1, ?_, ?_, ?_⟩
  · intro x y z
    simp only [dCE21, LinearMap.zero_apply, lie_zero, add_zero]
  · intro x y
    simp only [dCoCE21, dCE12, LinearMap.zero_apply, map_zero]
    have had0 : ∀ a : Borel2, ad2 (0 : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) a = 0 := by
      intro a
      apply TensorProduct.ext'
      intro u v
      simp only [ad2, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    rw [had0 x, had0 y, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, add_zero, zero_add, hLB.2.2 x y]
    abel
  · unfold dCoCE12
    have h0 := borel_coJacobi_zero 1 1
    rw [one_smul] at h0
    rw [h0, add_zero]

private lemma borel_delta_not_coboundary : ¬IsDef2Coboundary borelDelta 0 borelDelta := by
  rintro ⟨f, hfμ, hfδ⟩
  have hμhe := LinearMap.congr_fun (LinearMap.congr_fun hfμ borelH) borelE
  change (0 : Borel2) = ⁅f borelH, borelE⁆ + ⁅borelH, f borelE⁆ - f ⁅borelH, borelE⁆ at hμhe
  rw [borel_bracket_he] at hμhe
  have hfh_h : (f borelH).h = 0 := by
    have h := congrArg Borel2.e hμhe
    change (0 : ℚ) = ((f borelH).h * 1 - 0 * (f borelH).e) +
      (1 * (f borelE).e - (f borelE).h * 0) - (f borelE).e at h
    have : (f borelH).h = 0 := by
      calc (f borelH).h
          = ((f borelH).h * 1 - 0 * (f borelH).e) +
              (1 * (f borelE).e - (f borelE).h * 0) - (f borelE).e := by ring
        _ = 0 := h.symm
    exact this
  have hδe := LinearMap.congr_fun hfδ borelE
  change borelDelta borelE = borelDelta (f borelE) - (f.rTensor Borel2 + f.lTensor Borel2) (borelDelta borelE) at hδe
  rw [borelDelta_e] at hδe
  have hc := congrArg (fun t => (borelTensorCoords t).2.1) hδe
  have hfdiag : (borelTensorCoords ((f.rTensor Borel2 + f.lTensor Borel2) borelOmega)).2.1 =
      (f borelH).h + (f borelE).e := by
    simp only [borelOmega, LinearMap.add_apply, map_sub, map_add,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, borelTensorCoords_tmul,
      borelH, borelE, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub]
    ring
  have hδfe : (borelTensorCoords (borelDelta (f borelE))).2.1 = (f borelE).e := by
    change (borelTensorCoords ((f borelE).e • borelOmega)).2.1 = (f borelE).e
    rw [map_smul, borelTensorCoords_omega]
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
  rw [map_sub, Prod.snd_sub, Prod.fst_sub, borelTensorCoords_omega, hδfe, hfdiag, hfh_h] at hc
  have h10 : (1 : ℚ) = 0 := by
    calc (1 : ℚ) = (f borelE).e - (0 + (f borelE).e) := hc
      _ = 0 := by ring
  exact one_ne_zero h10

private lemma borel_h2_dim_one (μ₁ : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2)
    (δ₁ : Borel2 →ₗ[ℚ] Borel2 ⊗[ℚ] Borel2) (hcoc : IsDef2Cocycle borelDelta μ₁ δ₁) :
    ∃ (c : ℚ) (f : Borel2 →ₗ[ℚ] Borel2),
      μ₁ = dCE11 f ∧ δ₁ = c • borelDelta + dCoCE11 borelDelta f := by
  have hμself := hcoc.1
  have hμskew : ∀ x y : Borel2, μ₁ x y = -μ₁ y x := by
    intro x y
    have h := hμself (x + y)
    simp only [map_add, LinearMap.add_apply, hμself x, hμself y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  set α : ℚ := (μ₁ borelH borelE).h
  set β : ℚ := (μ₁ borelH borelE).e
  set p : ℚ := (borelTensorCoords (δ₁ borelH)).2.1
  set q : ℚ := (borelTensorCoords (δ₁ borelE)).2.1
  have hδ1h : δ₁ borelH = p • borelOmega := borelTensor_skew_eq_smul (δ₁ borelH) (hcoc.2.1 borelH)
  have hδ1e : δ₁ borelE = q • borelOmega := borelTensor_skew_eq_smul (δ₁ borelE) (hcoc.2.1 borelE)
  let f : Borel2 →ₗ[ℚ] Borel2 :=
    { toFun := fun x => ⟨β * x.h - α * x.e, p * x.h⟩
      map_add' := fun x y =>
        congrArg₂ Borel2.mk
          (show β * (x.h + y.h) - α * (x.e + y.e) = (β * x.h - α * x.e) + (β * y.h - α * y.e) by ring)
          (show p * (x.h + y.h) = p * x.h + p * y.h by ring)
      map_smul' := fun r x =>
        congrArg₂ Borel2.mk
          (show β * (r * x.h) - α * (r * x.e) = r * (β * x.h - α * x.e) by ring)
          (show p * (r * x.h) = r * (p * x.h) by ring) }
  refine ⟨q + β, f, ?_, ?_⟩
  · ext x y
    rw [borel_decomp x, borel_decomp y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hμself borelH, hμself borelE, hμskew borelE borelH,
      dCE11_self f borelH, dCE11_self f borelE]
    have hhe : μ₁ borelH borelE = dCE11 f borelH borelE := by
      change μ₁ borelH borelE = ⁅f borelH, borelE⁆ + ⁅borelH, f borelE⁆ - f ⁅borelH, borelE⁆
      rw [borel_bracket_he]
      exact congrArg₂ Borel2.mk (by change α = (0 : ℚ) + 0 - (β * 0 - α * 1); ring)
        (by change β = ((β * 1 - α * 0) * 1 - 0 * (p * 1)) +
          (1 * (p * 0) - (β * 0 - α * 1) * 0) - p * 0; ring)
    have heh : dCE11 f borelE borelH = -dCE11 f borelH borelE := by
      have h := dCE11_self f (borelH + borelE)
      simp only [map_add, LinearMap.add_apply, dCE11_self f borelH, dCE11_self f borelE,
        zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [hhe, heh]
  · ext x
    have hfh : f borelH = ⟨β, p⟩ := congrArg₂ Borel2.mk (by dsimp only [borelH]; ring) (by dsimp only [borelH]; ring)
    have hfe : f borelE = ⟨-α, 0⟩ := congrArg₂ Borel2.mk (by dsimp only [borelE]; ring) (by dsimp only [borelE]; ring)
    have hd_h : dCoCE11 borelDelta f borelH = p • borelOmega := by
      change borelDelta (f borelH) - (f.rTensor Borel2 + f.lTensor Borel2) (borelDelta borelH) = _
      rw [borelDelta_h, map_zero, sub_zero, hfh]
      rfl
    have hd_e : dCoCE11 borelDelta f borelE = (-β) • borelOmega := by
      change borelDelta (f borelE) - (f.rTensor Borel2 + f.lTensor Borel2) (borelDelta borelE) = _
      rw [borelDelta_e, hfe]
      have h0 : borelDelta ⟨-α, 0⟩ = 0 := zero_smul ℚ borelOmega
      rw [h0, zero_sub]
      have hdiag : (f.rTensor Borel2 + f.lTensor Borel2) borelOmega = β • borelOmega := by
        have hfh' : f borelH = β • borelH + p • borelE := by
          rw [hfh, borel_decomp ⟨β, p⟩]
        have hfe' : f borelE = (-α) • borelH := by
          rw [hfe]
          exact congrArg₂ Borel2.mk (by dsimp only [borelH]; ring) (by dsimp only [borelH]; ring)
        simp only [borelOmega, LinearMap.add_apply, map_sub,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hfh', hfe',
          TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
        abel
      rw [hdiag, neg_smul]
    rw [borel_decomp x]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hδ1h, hδ1e, borelDelta_h, borelDelta_e, hd_h, hd_e, smul_zero, zero_add]
    rw [← add_smul, show q + β + -β = q by ring]

private lemma borel_all :
    IsLieBialgebra borelDelta ∧
    IsDef2Cocycle borelDelta 0 borelDelta ∧
    ¬IsDef2Coboundary borelDelta 0 borelDelta ∧
    (∀ x y z : Borel2, obs31 (0 : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) x y z = 0) ∧
    (∀ x y : Borel2, obs22 (0 : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) borelDelta x y = 0) ∧
    (obs13 borelDelta = 0) ∧
    (∀ t : ℚ, IsLieBialgebra (t • borelDelta)) ∧
    (∀ (μ₁ : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) (δ₁ : Borel2 →ₗ[ℚ] Borel2 ⊗[ℚ] Borel2),
      IsDef2Cocycle borelDelta μ₁ δ₁ →
      ∃ (c : ℚ) (f : Borel2 →ₗ[ℚ] Borel2),
        μ₁ = dCE11 f ∧ δ₁ = c • borelDelta + dCoCE11 borelDelta f) := by
  have h1 := borel_isLieBialgebra 1
  rw [one_smul] at h1
  refine ⟨h1, borel_delta_cocycle, borel_delta_not_coboundary, ?_, ?_, ?_,
    borel_isLieBialgebra, borel_h2_dim_one⟩
  · intro x y z
    simp only [obs31, LinearMap.zero_apply, add_zero]
  · intro x y
    simp only [obs22, LinearMap.zero_apply, map_zero]
    have had0 : ∀ a : Borel2, ad2 (0 : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) a = 0 := by
      intro a
      apply TensorProduct.ext'
      intro u v
      simp only [ad2, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    rw [had0 x, had0 y, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, add_zero]
  · unfold obs13
    have h0 := borel_coJacobi_zero 1 1
    rw [one_smul] at h0
    exact h0

end BorelConcrete

end OMA.P_mo_188293

theorem OMA.solution : type_of% @OMA.S_mo_188293.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_188293.borel_all⟩
  · intro V _ _ δ hLB f
    exact OMA.P_mo_188293.bicomplex_thm δ hLB f
  · intro V _ _ δ hLB
    exact ⟨OMA.P_mo_188293.first_order_iff δ hLB, OMA.P_mo_188293.gauge_equiv_iff δ⟩
  · intro V _ _ δ hLB μ₁ μ₂ δ₁ δ₂
    exact OMA.P_mo_188293.second_order_iff δ hLB μ₁ μ₂ δ₁ δ₂
