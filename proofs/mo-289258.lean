import OMAStatements.S_mo_289258

namespace OMA.S_mo_289258.Proof

open OMA.S_mo_289258
open scoped TensorProduct

/-! ## Section 1: Basic Lemmas on `castObj`, `DirectSum.lof`, `tensorLof`, and `fractalPhase` -/

private lemma castObj_refl (V : FractalData) (φ : ℝ) (x : V.obj φ) :
    castObj V (rfl : φ = φ) x = x := rfl

private lemma castObj_trans (V : FractalData) {φ ψ χ : ℝ} (h1 : φ = ψ) (h2 : ψ = χ)
    (x : V.obj φ) :
    castObj V h2 (castObj V h1 x) = castObj V (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma castObj_symm_apply (V : FractalData) {φ ψ : ℝ} (h : φ = ψ) (x : V.obj φ) :
    castObj V h.symm (castObj V h x) = x := by
  subst h; rfl

private lemma castObj_d_eq (V : FractalData) {φ ψ χ : ℝ}
    (h1 : φ = ψ) (h2 : φ + 1 = χ) (h3 : ψ + 1 = χ) (x : V.obj φ) :
    castObj V h3 (V.d ψ (castObj V h1 x)) = castObj V h2 (V.d φ x) := by
  subst h1; subst h2; rfl

private lemma castObj_d_d (V : FractalData) (hV : IsFractalComplex V)
    {φ ψ : ℝ} (h : φ + 1 = ψ) (x : V.obj φ) :
    V.d ψ (castObj V h (V.d φ x)) = 0 := by
  subst h
  have hsq := LinearMap.congr_fun (hV φ) x
  simpa [castObj_refl] using hsq

private lemma lof_tmul_cast (A B : FractalData) (ψ : ℝ) {a b : ℝ} (hab : a = b)
    (x : A.obj a) (y : B.obj (ψ - a)) :
    DirectSum.lof ℂ ℝ (fun β => A.obj β ⊗[ℂ] B.obj (ψ - β)) a (x ⊗ₜ[ℂ] y) =
      DirectSum.lof ℂ ℝ (fun β => A.obj β ⊗[ℂ] B.obj (ψ - β)) b
        (castObj A hab x ⊗ₜ[ℂ] castObj B (by rw [hab]) y) := by
  subst hab; rfl

private noncomputable def tensorLof (V W : FractalData) (φ α : ℝ)
    (v : V.obj α) (w : W.obj (φ - α)) : (tensorData V W).obj φ :=
  DirectSum.lof ℂ ℝ (fun β => V.obj β ⊗[ℂ] W.obj (φ - β)) α (v ⊗ₜ[ℂ] w)

private lemma tensorLof_cast (A B : FractalData) (ψ : ℝ) {a b : ℝ} (hab : a = b)
    (x : A.obj a) (y : B.obj (ψ - a)) :
    tensorLof A B ψ a x y =
      tensorLof A B ψ b (castObj A hab x) (castObj B (by rw [hab]) y) := by
  subst hab; rfl

private lemma castObj_tensorLof (V W : FractalData) {φ ψ : ℝ} (h : φ = ψ)
    (α : ℝ) (v : V.obj α) (w : W.obj (φ - α)) :
    castObj (tensorData V W) h (tensorLof V W φ α v w) =
      tensorLof V W ψ α v (castObj W (congrArg (· - α) h) w) := by
  subst h; rfl

private lemma fractalPhase_zero : fractalPhase 0 = 1 := by
  simp [fractalPhase]

private lemma fractalPhase_add (α β : ℝ) :
    fractalPhase (α + β) = fractalPhase α * fractalPhase β := by
  unfold fractalPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fractalPhase_one : fractalPhase 1 = -1 := by
  unfold fractalPhase
  simp [Complex.exp_pi_mul_I]

private lemma fractalPhase_add_one (α : ℝ) :
    fractalPhase (α + 1) = -fractalPhase α := by
  rw [fractalPhase_add, fractalPhase_one]
  ring

private lemma fractalPhase_int (n : ℤ) : fractalPhase (n : ℝ) = (-1 : ℂ) ^ n := by
  induction n using Int.induction_on with
  | zero =>
    simp [fractalPhase_zero]
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, fractalPhase_add_one, ih,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  | pred k ih =>
    have h1 : ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have h2 : fractalPhase (((-(k : ℤ) : ℤ) : ℝ)) = -fractalPhase ((-(k : ℤ) - 1 : ℤ) : ℝ) := by
      rw [← h1, fractalPhase_add_one]
    have h3 : fractalPhase ((-(k : ℤ) - 1 : ℤ) : ℝ) = -fractalPhase (((-(k : ℤ) : ℤ) : ℝ)) := by
      rw [h2, neg_neg]
    rw [h3, ih, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-! ## Section 2: Fractal Tensor Product `d² = 0` -/

private lemma tensorDiff_lof_tmul (V W : FractalData) (φ α : ℝ)
    (v : V.obj α) (w : W.obj (φ - α)) :
    tensorDiff V W φ (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj (φ - β)) α (v ⊗ₜ[ℂ] w)) =
      DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj ((φ + 1) - β)) (α + 1)
        (V.d α v ⊗ₜ[ℂ] castObj W (add_sub_add_right_eq_sub φ α 1).symm w) +
      fractalPhase α •
        DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj ((φ + 1) - β)) α
          (v ⊗ₜ[ℂ] castObj W (sub_add_eq_add_sub φ α 1) (W.d (φ - α) w)) := by
  simp [tensorDiff, DirectSum.toModule_lof]

private lemma tensorData_d_tensorLof (V W : FractalData) (φ α : ℝ)
    (v : V.obj α) (w : W.obj (φ - α)) :
    (tensorData V W).d φ (tensorLof V W φ α v w) =
      tensorLof V W (φ + 1) (α + 1) (V.d α v)
        (castObj W (add_sub_add_right_eq_sub φ α 1).symm w) +
      fractalPhase α •
        tensorLof V W (φ + 1) α v
          (castObj W (sub_add_eq_add_sub φ α 1) (W.d (φ - α) w)) :=
  tensorDiff_lof_tmul V W φ α v w

private lemma tensorLof_add_left (V W : FractalData) (φ α : ℝ)
    (v₁ v₂ : V.obj α) (w : W.obj (φ - α)) :
    tensorLof V W φ α (v₁ + v₂) w = tensorLof V W φ α v₁ w + tensorLof V W φ α v₂ w := by
  unfold tensorLof
  rw [TensorProduct.add_tmul, map_add]
  rfl

private lemma tensorLof_smul_left (V W : FractalData) (φ α : ℝ)
    (c : ℂ) (v : V.obj α) (w : W.obj (φ - α)) :
    tensorLof V W φ α (c • v) w = c • tensorLof V W φ α v w := by
  unfold tensorLof
  rw [← TensorProduct.smul_tmul', map_smul]
  rfl

private lemma tensorLof_add_right (V W : FractalData) (φ α : ℝ)
    (v : V.obj α) (w₁ w₂ : W.obj (φ - α)) :
    tensorLof V W φ α v (w₁ + w₂) = tensorLof V W φ α v w₁ + tensorLof V W φ α v w₂ := by
  unfold tensorLof
  rw [TensorProduct.tmul_add, map_add]
  rfl

private lemma tensorLof_smul_right (V W : FractalData) (φ α : ℝ)
    (c : ℂ) (v : V.obj α) (w : W.obj (φ - α)) :
    tensorLof V W φ α v (c • w) = c • tensorLof V W φ α v w := by
  unfold tensorLof
  rw [TensorProduct.tmul_smul, map_smul]
  rfl

private lemma tensorData_isFractalComplex (V W : FractalData)
    (hV : IsFractalComplex V) (hW : IsFractalComplex W) :
    IsFractalComplex (tensorData V W) := by
  intro φ
  apply DirectSum.linearMap_ext
  intro α
  apply TensorProduct.ext'
  intro v w
  change tensorDiff V W (φ + 1)
      (tensorDiff V W φ
        (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj (φ - β)) α (v ⊗ₜ[ℂ] w))) = 0
  rw [tensorDiff_lof_tmul, map_add, map_smul, tensorDiff_lof_tmul, tensorDiff_lof_tmul]
  have hv0 : V.d (α + 1) (V.d α v) = 0 := LinearMap.congr_fun (hV α) v
  have hw0 : W.d ((φ + 1) - α) (castObj W (sub_add_eq_add_sub φ α 1) (W.d (φ - α) w)) = 0 :=
    castObj_d_d W hW (sub_add_eq_add_sub φ α 1) w
  have hmid :
      castObj W (sub_add_eq_add_sub (φ + 1) (α + 1) 1)
        (W.d ((φ + 1) - (α + 1)) (castObj W (add_sub_add_right_eq_sub φ α 1).symm w)) =
      castObj W (add_sub_add_right_eq_sub (φ + 1) α 1).symm
        (castObj W (sub_add_eq_add_sub φ α 1) (W.d (φ - α) w)) := by
    rw [castObj_trans]
    exact castObj_d_eq W (add_sub_add_right_eq_sub φ α 1).symm
      ((sub_add_eq_add_sub φ α 1).trans (add_sub_add_right_eq_sub (φ + 1) α 1).symm)
      (sub_add_eq_add_sub (φ + 1) (α + 1) 1) w
  rw [hv0, hw0, TensorProduct.zero_tmul, map_zero, map_zero, TensorProduct.tmul_zero, map_zero,
    smul_zero, zero_add, smul_add, smul_zero, add_zero, hmid, fractalPhase_add_one,
    ← add_smul, neg_add_cancel, zero_smul]

/-! ## Section 3: Associator Chain Isomorphism -/

private lemma fractalMap_inv_comm {V W : FractalData}
    (f : FractalMap V W) (gFun : ∀ φ : ℝ, W.obj φ →ₗ[ℂ] V.obj φ)
    (hgf : ∀ φ, (gFun φ).comp (f.toFun φ) = LinearMap.id)
    (hfg : ∀ φ, (f.toFun φ).comp (gFun φ) = LinearMap.id) :
    ∀ φ : ℝ, (V.d φ).comp (gFun φ) = (gFun (φ + 1)).comp (W.d φ) := by
  intro φ
  calc (V.d φ).comp (gFun φ)
      = (LinearMap.id.comp (V.d φ)).comp (gFun φ) := by rw [LinearMap.id_comp]
    _ = (((gFun (φ + 1)).comp (f.toFun (φ + 1))).comp (V.d φ)).comp (gFun φ) := by rw [hgf]
    _ = (gFun (φ + 1)).comp (((f.toFun (φ + 1)).comp (V.d φ)).comp (gFun φ)) := by
          simp only [LinearMap.comp_assoc]
    _ = (gFun (φ + 1)).comp (((W.d φ).comp (f.toFun φ)).comp (gFun φ)) := by rw [← f.comm φ]
    _ = (gFun (φ + 1)).comp ((W.d φ).comp ((f.toFun φ).comp (gFun φ))) := by
          simp only [LinearMap.comp_assoc]
    _ = (gFun (φ + 1)).comp (W.d φ) := by rw [hfg, LinearMap.comp_id]

private lemma fractalMap_ext {V W : FractalData} {f g : FractalMap V W}
    (h : ∀ φ, f.toFun φ = g.toFun φ) : f = g := by
  cases f; cases g
  congr
  funext φ
  exact h φ

private noncomputable def assocToFunInner (U V W : FractalData) (φ γ α : ℝ)
    (w : W.obj (φ - γ)) :
    U.obj α ⊗[ℂ] V.obj (γ - α) →ₗ[ℂ] tensorSpace U (tensorData V W) φ :=
  (DirectSum.lof ℂ ℝ (fun δ => U.obj δ ⊗[ℂ] (tensorData V W).obj (φ - δ)) α).comp
    (TensorProduct.map LinearMap.id
      ((DirectSum.lof ℂ ℝ (fun β => V.obj β ⊗[ℂ] W.obj ((φ - α) - β)) (γ - α)).comp
        ((TensorProduct.mk ℂ (V.obj (γ - α)) (W.obj ((φ - α) - (γ - α)))).flip
          (castObj W (by ring : φ - γ = (φ - α) - (γ - α)) w))))

private lemma assocToFunInner_tmul (U V W : FractalData) (φ γ α : ℝ)
    (w : W.obj (φ - γ)) (u : U.obj α) (v : V.obj (γ - α)) :
    assocToFunInner U V W φ γ α w (u ⊗ₜ[ℂ] v) =
      tensorLof U (tensorData V W) φ α u
        (tensorLof V W (φ - α) (γ - α) v
          (castObj W (by ring : φ - γ = (φ - α) - (γ - α)) w)) := rfl

private noncomputable def assocToFunMid (U V W : FractalData) (φ γ : ℝ) :
    (tensorData U V).obj γ ⊗[ℂ] W.obj (φ - γ) →ₗ[ℂ] tensorSpace U (tensorData V W) φ :=
  TensorProduct.lift
    (LinearMap.flip
      { toFun := fun w =>
          DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α =>
            assocToFunInner U V W φ γ α w
        map_add' := fun w₁ w₂ => by
          apply DirectSum.linearMap_ext
          intro α
          apply TensorProduct.ext'
          intro u v
          change (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α' =>
              assocToFunInner U V W φ γ α' (w₁ + w₂))
              (DirectSum.lof ℂ ℝ (fun i => U.obj i ⊗[ℂ] V.obj (γ - i)) α (u ⊗ₜ[ℂ] v)) =
            (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α' =>
              assocToFunInner U V W φ γ α' w₁)
              (DirectSum.lof ℂ ℝ (fun i => U.obj i ⊗[ℂ] V.obj (γ - i)) α (u ⊗ₜ[ℂ] v)) +
            (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α' =>
              assocToFunInner U V W φ γ α' w₂)
              (DirectSum.lof ℂ ℝ (fun i => U.obj i ⊗[ℂ] V.obj (γ - i)) α (u ⊗ₜ[ℂ] v))
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
          rw [assocToFunInner_tmul, assocToFunInner_tmul, assocToFunInner_tmul, map_add,
            tensorLof_add_right, tensorLof_add_right]
          rfl
        map_smul' := fun c w => by
          apply DirectSum.linearMap_ext
          intro α
          apply TensorProduct.ext'
          intro u v
          change (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α' =>
              assocToFunInner U V W φ γ α' (c • w))
              (DirectSum.lof ℂ ℝ (fun i => U.obj i ⊗[ℂ] V.obj (γ - i)) α (u ⊗ₜ[ℂ] v)) =
            c • (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α' =>
              assocToFunInner U V W φ γ α' w)
              (DirectSum.lof ℂ ℝ (fun i => U.obj i ⊗[ℂ] V.obj (γ - i)) α (u ⊗ₜ[ℂ] v))
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
          rw [assocToFunInner_tmul, assocToFunInner_tmul, map_smul, tensorLof_smul_right,
            tensorLof_smul_right]
          rfl })

private noncomputable def assocToFun (U V W : FractalData) (φ : ℝ) :
    (tensorData (tensorData U V) W).obj φ →ₗ[ℂ] (tensorData U (tensorData V W)).obj φ :=
  DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) (assocToFunMid U V W φ)

private lemma assocToFun_eval (U V W : FractalData) (φ γ α : ℝ)
    (u : U.obj α) (v : V.obj (γ - α)) (w : W.obj (φ - γ)) :
    assocToFun U V W φ (tensorLof (tensorData U V) W φ γ (tensorLof U V γ α u v) w) =
      tensorLof U (tensorData V W) φ α u
        (tensorLof V W (φ - α) (γ - α) v
          (castObj W (by ring : φ - γ = (φ - α) - (γ - α)) w)) := by
  change (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) (assocToFunMid U V W φ))
      (DirectSum.lof ℂ ℝ (fun β => (tensorData U V).obj β ⊗[ℂ] W.obj (φ - β)) γ
        (tensorLof U V γ α u v ⊗ₜ[ℂ] w)) = _
  rw [DirectSum.toModule_lof]
  change (DirectSum.toModule ℂ ℝ (tensorSpace U (tensorData V W) φ) fun α' =>
    assocToFunInner U V W φ γ α' w)
      (DirectSum.lof ℂ ℝ (fun β => U.obj β ⊗[ℂ] V.obj (γ - β)) α (u ⊗ₜ[ℂ] v)) = _
  rw [DirectSum.toModule_lof]
  rfl

private noncomputable def assocInvFunInner (U V W : FractalData) (φ α β : ℝ)
    (u : U.obj α) :
    V.obj β ⊗[ℂ] W.obj ((φ - α) - β) →ₗ[ℂ] tensorSpace (tensorData U V) W φ :=
  (DirectSum.lof ℂ ℝ (fun δ => (tensorData U V).obj δ ⊗[ℂ] W.obj (φ - δ)) (α + β)).comp
    (TensorProduct.map
      ((DirectSum.lof ℂ ℝ (fun δ => U.obj δ ⊗[ℂ] V.obj ((α + β) - δ)) α).comp
        ((TensorProduct.mk ℂ (U.obj α) (V.obj ((α + β) - α)) u).comp
          (castObj V (by ring : β = (α + β) - α)).toLinearMap))
      (castObj W (by ring : (φ - α) - β = φ - (α + β))).toLinearMap)

private lemma assocInvFunInner_tmul (U V W : FractalData) (φ α β : ℝ)
    (u : U.obj α) (v : V.obj β) (w : W.obj ((φ - α) - β)) :
    assocInvFunInner U V W φ α β u (v ⊗ₜ[ℂ] w) =
      tensorLof (tensorData U V) W φ (α + β)
        (tensorLof U V (α + β) α u (castObj V (by ring : β = (α + β) - α) v))
        (castObj W (by ring : (φ - α) - β = φ - (α + β)) w) := rfl

private noncomputable def assocInvFunMid (U V W : FractalData) (φ α : ℝ) :
    U.obj α ⊗[ℂ] (tensorData V W).obj (φ - α) →ₗ[ℂ] tensorSpace (tensorData U V) W φ :=
  TensorProduct.lift
    { toFun := fun u =>
        DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β =>
          assocInvFunInner U V W φ α β u
      map_add' := fun u₁ u₂ => by
        apply DirectSum.linearMap_ext
        intro β
        apply TensorProduct.ext'
        intro v w
        change (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β' =>
            assocInvFunInner U V W φ α β' (u₁ + u₂))
            (DirectSum.lof ℂ ℝ (fun i => V.obj i ⊗[ℂ] W.obj ((φ - α) - i)) β (v ⊗ₜ[ℂ] w)) =
          (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β' =>
            assocInvFunInner U V W φ α β' u₁)
            (DirectSum.lof ℂ ℝ (fun i => V.obj i ⊗[ℂ] W.obj ((φ - α) - i)) β (v ⊗ₜ[ℂ] w)) +
          (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β' =>
            assocInvFunInner U V W φ α β' u₂)
            (DirectSum.lof ℂ ℝ (fun i => V.obj i ⊗[ℂ] W.obj ((φ - α) - i)) β (v ⊗ₜ[ℂ] w))
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
        rw [assocInvFunInner_tmul, assocInvFunInner_tmul, assocInvFunInner_tmul,
          tensorLof_add_left, tensorLof_add_left]
        rfl
      map_smul' := fun c u => by
        apply DirectSum.linearMap_ext
        intro β
        apply TensorProduct.ext'
        intro v w
        change (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β' =>
            assocInvFunInner U V W φ α β' (c • u))
            (DirectSum.lof ℂ ℝ (fun i => V.obj i ⊗[ℂ] W.obj ((φ - α) - i)) β (v ⊗ₜ[ℂ] w)) =
          c • (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β' =>
            assocInvFunInner U V W φ α β' u)
            (DirectSum.lof ℂ ℝ (fun i => V.obj i ⊗[ℂ] W.obj ((φ - α) - i)) β (v ⊗ₜ[ℂ] w))
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
        rw [assocInvFunInner_tmul, assocInvFunInner_tmul, tensorLof_smul_left,
          tensorLof_smul_left]
        rfl }

private noncomputable def assocInvFun (U V W : FractalData) (φ : ℝ) :
    (tensorData U (tensorData V W)).obj φ →ₗ[ℂ] (tensorData (tensorData U V) W).obj φ :=
  DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) (assocInvFunMid U V W φ)

private lemma assocInvFun_eval (U V W : FractalData) (φ α β : ℝ)
    (u : U.obj α) (v : V.obj β) (w : W.obj ((φ - α) - β)) :
    assocInvFun U V W φ (tensorLof U (tensorData V W) φ α u (tensorLof V W (φ - α) β v w)) =
      tensorLof (tensorData U V) W φ (α + β)
        (tensorLof U V (α + β) α u (castObj V (by ring : β = (α + β) - α) v))
        (castObj W (by ring : (φ - α) - β = φ - (α + β)) w) := by
  change (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) (assocInvFunMid U V W φ))
      (DirectSum.lof ℂ ℝ (fun δ => U.obj δ ⊗[ℂ] (tensorData V W).obj (φ - δ)) α
        (u ⊗ₜ[ℂ] tensorLof V W (φ - α) β v w)) = _
  rw [DirectSum.toModule_lof]
  change (DirectSum.toModule ℂ ℝ (tensorSpace (tensorData U V) W φ) fun β' =>
    assocInvFunInner U V W φ α β' u)
      (DirectSum.lof ℂ ℝ (fun δ => V.obj δ ⊗[ℂ] W.obj ((φ - α) - δ)) β (v ⊗ₜ[ℂ] w)) = _
  rw [DirectSum.toModule_lof]
  rfl

private lemma ext_assoc_left {U V W : FractalData} {φ : ℝ} {M : Type}
    [AddCommGroup M] [Module ℂ M]
    {L₁ L₂ : (tensorData (tensorData U V) W).obj φ →ₗ[ℂ] M}
    (h : ∀ (γ α : ℝ) (u : U.obj α) (v : V.obj (γ - α)) (w : W.obj (φ - γ)),
      L₁ (tensorLof (tensorData U V) W φ γ (tensorLof U V γ α u v) w) =
      L₂ (tensorLof (tensorData U V) W φ γ (tensorLof U V γ α u v) w)) :
    L₁ = L₂ := by
  apply DirectSum.linearMap_ext
  intro γ
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext
  intro α
  apply TensorProduct.ext'
  intro u v
  apply LinearMap.ext
  intro w
  exact h γ α u v w

private lemma ext_assoc_right {U V W : FractalData} {φ : ℝ} {M : Type}
    [AddCommGroup M] [Module ℂ M]
    {L₁ L₂ : (tensorData U (tensorData V W)).obj φ →ₗ[ℂ] M}
    (h : ∀ (α β : ℝ) (u : U.obj α) (v : V.obj β) (w : W.obj ((φ - α) - β)),
      L₁ (tensorLof U (tensorData V W) φ α u (tensorLof V W (φ - α) β v w)) =
      L₂ (tensorLof U (tensorData V W) φ α u (tensorLof V W (φ - α) β v w))) :
    L₁ = L₂ := by
  apply DirectSum.linearMap_ext
  intro α
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply DirectSum.linearMap_ext
  intro β
  apply TensorProduct.ext'
  intro v w
  exact h α β u v w

private lemma assoc_inv_comp (U V W : FractalData) (φ : ℝ) :
    (assocInvFun U V W φ).comp (assocToFun U V W φ) = LinearMap.id := by
  apply ext_assoc_left
  intro γ α u v w
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [assocToFun_eval, assocInvFun_eval]
  have hγ : α + (γ - α) = γ := by ring
  rw [tensorLof_cast (tensorData U V) W φ hγ]
  rw [castObj_tensorLof, castObj_trans, castObj_trans, castObj_trans, castObj_refl, castObj_refl]

private lemma assoc_comp_inv (U V W : FractalData) (φ : ℝ) :
    (assocToFun U V W φ).comp (assocInvFun U V W φ) = LinearMap.id := by
  apply ext_assoc_right
  intro α β u v w
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [assocInvFun_eval, assocToFun_eval]
  congr 1
  have hβ : (α + β) - α = β := by ring
  rw [tensorLof_cast V W (φ - α) hβ]
  rw [castObj_trans, castObj_trans, castObj_trans, castObj_refl, castObj_refl]

private lemma assocToFun_comm (U V W : FractalData) (φ : ℝ) :
    ((tensorData U (tensorData V W)).d φ).comp (assocToFun U V W φ) =
      (assocToFun U V W (φ + 1)).comp ((tensorData (tensorData U V) W).d φ) := by
  apply ext_assoc_left
  intro γ α u v w
  simp only [LinearMap.comp_apply]
  rw [assocToFun_eval, tensorData_d_tensorLof, tensorData_d_tensorLof,
    tensorData_d_tensorLof, tensorData_d_tensorLof]
  simp only [map_add, map_smul, tensorLof_add_left, tensorLof_smul_left,
    tensorLof_add_right, tensorLof_smul_right, castObj_tensorLof, assocToFun_eval,
    smul_add, smul_smul]
  rw [← fractalPhase_add]
  have hγα : α + (γ - α) = γ := by ring
  rw [hγα, add_assoc]
  congr 1
  · congr 1
    have h1 : γ - α = (γ + 1) - (α + 1) := by ring
    rw [tensorLof_cast V W ((φ + 1) - (α + 1)) h1]
    rw [castObj_trans, castObj_trans, castObj_trans]
  · congr 1
    · congr 1; congr 1
      have h2 : (γ - α) + 1 = (γ + 1) - α := by ring
      rw [tensorLof_cast V W ((φ + 1) - α) h2]
      rw [castObj_trans, castObj_trans, castObj_trans, castObj_trans]
    · congr 1; congr 1; congr 1
      rw [castObj_trans, castObj_trans]
      exact castObj_d_eq W (by ring : φ - γ = (φ - α) - (γ - α))
        (by ring : (φ - γ) + 1 = ((φ + 1) - α) - (γ - α))
        (by ring : ((φ - α) - (γ - α)) + 1 = ((φ + 1) - α) - (γ - α)) w

private lemma assoc_exists (U V W : FractalData) :
    ∃ (f : FractalMap (tensorData (tensorData U V) W) (tensorData U (tensorData V W)))
      (g : FractalMap (tensorData U (tensorData V W)) (tensorData (tensorData U V) W)),
      g.comp f = FractalMap.id (tensorData (tensorData U V) W) ∧
      f.comp g = FractalMap.id (tensorData U (tensorData V W)) := by
  let f : FractalMap (tensorData (tensorData U V) W) (tensorData U (tensorData V W)) :=
    { toFun := assocToFun U V W, comm := assocToFun_comm U V W }
  let g : FractalMap (tensorData U (tensorData V W)) (tensorData (tensorData U V) W) :=
    { toFun := assocInvFun U V W
      comm := fractalMap_inv_comm f (assocInvFun U V W) (assoc_inv_comp U V W) (assoc_comp_inv U V W) }
  refine ⟨f, g, ?_, ?_⟩
  · exact fractalMap_ext (assoc_inv_comp U V W)
  · exact fractalMap_ext (assoc_comp_inv U V W)

/-! ## Section 4: Left and Right Unitors -/

private def unitEval {α : ℝ} (h : α = 0) : unitData.obj α →ₗ[ℂ] ℂ where
  toFun f := f ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def unitOne (α : ℝ) : unitData.obj α := fun _ => (1 : ℂ)

private lemma unitEval_unitOne {α : ℝ} (h : α = 0) : unitEval h (unitOne α) = 1 := rfl

private noncomputable def leftUnitorFun (V : FractalData) (φ : ℝ) :
    tensorSpace unitData V φ →ₗ[ℂ] V.obj φ :=
  DirectSum.toModule ℂ ℝ (V.obj φ) fun α =>
    if h : α = 0 then
      TensorProduct.lift
        { toFun := fun f => unitEval h f • (castObj V (by rw [h, sub_zero])).toLinearMap
          map_add' := fun f₁ f₂ => by ext v; simp [map_add, add_smul]
          map_smul' := fun c f => by ext v; simp [map_smul, mul_smul] }
    else 0

private noncomputable def leftUnitorInvFun (V : FractalData) (φ : ℝ) :
    V.obj φ →ₗ[ℂ] tensorSpace unitData V φ :=
  (DirectSum.lof ℂ ℝ (fun α => unitData.obj α ⊗[ℂ] V.obj (φ - α)) 0).comp
    ((TensorProduct.mk ℂ (unitData.obj 0) (V.obj (φ - 0)) (unitOne 0)).comp
      (castObj V (sub_zero φ).symm).toLinearMap)

private noncomputable def rightUnitorFun (V : FractalData) (φ : ℝ) :
    tensorSpace V unitData φ →ₗ[ℂ] V.obj φ :=
  DirectSum.toModule ℂ ℝ (V.obj φ) fun α =>
    if h : φ - α = 0 then
      TensorProduct.lift
        { toFun := fun v =>
            { toFun := fun f => unitEval h f • castObj V (sub_eq_zero.mp h).symm v
              map_add' := fun f₁ f₂ => by simp [map_add, add_smul]
              map_smul' := fun c f => by simp [map_smul, mul_smul] }
          map_add' := fun v₁ v₂ => by ext f; simp [smul_add]
          map_smul' := fun c v => by
            ext f
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              map_smul]
            exact smul_comm (unitEval h f) c (castObj V (sub_eq_zero.mp h).symm v) }
    else 0

private noncomputable def rightUnitorInvFun (V : FractalData) (φ : ℝ) :
    V.obj φ →ₗ[ℂ] tensorSpace V unitData φ :=
  (DirectSum.lof ℂ ℝ (fun α => V.obj α ⊗[ℂ] unitData.obj (φ - α)) φ).comp
    ((TensorProduct.mk ℂ (V.obj φ) (unitData.obj (φ - φ))).flip (unitOne (φ - φ)))

private lemma unit_obj_eq_zero_of_ne {α : ℝ} (h : α ≠ 0) (f : unitData.obj α) : f = 0 := by
  funext x
  exact False.elim (h x.down)

private lemma unit_obj_eq_smul_one {α : ℝ} (h : α = 0) (f : unitData.obj α) :
    f = unitEval h f • unitOne α := by
  funext x
  have hx : x = ⟨h⟩ := by cases x; rfl
  subst hx
  exact (mul_one (f ⟨h⟩)).symm

private lemma leftUnitor_inv_comp (V : FractalData) (φ : ℝ) :
    (leftUnitorInvFun V φ).comp (leftUnitorFun V φ) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro α
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.comp_apply, LinearMap.id_apply, leftUnitorFun, DirectSum.toModule_lof]
  by_cases h : α = 0
  · subst h
    simp only [↓reduceDIte, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, LinearEquiv.coe_coe, leftUnitorInvFun, LinearMap.comp_apply,
      TensorProduct.mk_apply, map_smul, castObj_symm_apply]
    conv_rhs => rw [unit_obj_eq_smul_one rfl f]
    rw [← TensorProduct.smul_tmul', map_smul]
  · simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]
    rw [unit_obj_eq_zero_of_ne h f, TensorProduct.zero_tmul, map_zero]

private lemma leftUnitor_comp_inv (V : FractalData) (φ : ℝ) :
    (leftUnitorFun V φ).comp (leftUnitorInvFun V φ) = LinearMap.id := by
  ext v
  simp [leftUnitorFun, leftUnitorInvFun, DirectSum.toModule_lof, unitEval_unitOne,
    castObj_symm_apply]

private lemma leftUnitorInv_comm (V : FractalData) (φ : ℝ) :
    ((tensorData unitData V).d φ).comp (leftUnitorInvFun V φ) =
      (leftUnitorInvFun V (φ + 1)).comp (V.d φ) := by
  ext v
  change tensorDiff unitData V φ
      (DirectSum.lof ℂ ℝ (fun α => unitData.obj α ⊗[ℂ] V.obj (φ - α)) 0
        (unitOne 0 ⊗ₜ[ℂ] castObj V (sub_zero φ).symm v)) =
    DirectSum.lof ℂ ℝ (fun α => unitData.obj α ⊗[ℂ] V.obj ((φ + 1) - α)) 0
      (unitOne 0 ⊗ₜ[ℂ] castObj V (sub_zero (φ + 1)).symm (V.d φ v))
  rw [tensorDiff_lof_tmul]
  have hd0 : unitData.d 0 (unitOne 0) = 0 := rfl
  rw [hd0, TensorProduct.zero_tmul, map_zero, zero_add, fractalPhase_zero, one_smul]
  congr 1; congr 1
  exact castObj_d_eq V (sub_zero φ).symm (sub_zero (φ + 1)).symm (sub_add_eq_add_sub φ 0 1) v

private lemma rightUnitor_inv_comp (V : FractalData) (φ : ℝ) :
    (rightUnitorInvFun V φ).comp (rightUnitorFun V φ) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro α
  apply TensorProduct.ext'
  intro v f
  simp only [LinearMap.comp_apply, LinearMap.id_apply, rightUnitorFun, DirectSum.toModule_lof]
  by_cases h : φ - α = 0
  · have hα : α = φ := (sub_eq_zero.mp h).symm
    subst hα
    simp only [h, ↓reduceDIte, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      rightUnitorInvFun, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      castObj_refl, map_smul]
    conv_rhs => rw [unit_obj_eq_smul_one h f]
    rw [TensorProduct.tmul_smul, map_smul]
  · simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]
    rw [unit_obj_eq_zero_of_ne h f, TensorProduct.tmul_zero, map_zero]

private lemma rightUnitor_comp_inv (V : FractalData) (φ : ℝ) :
    (rightUnitorFun V φ).comp (rightUnitorInvFun V φ) = LinearMap.id := by
  ext v
  simp [rightUnitorFun, rightUnitorInvFun, DirectSum.toModule_lof, unitEval_unitOne, castObj_refl]

private lemma rightUnitorInv_comm (V : FractalData) (φ : ℝ) :
    ((tensorData V unitData).d φ).comp (rightUnitorInvFun V φ) =
      (rightUnitorInvFun V (φ + 1)).comp (V.d φ) := by
  ext v
  change tensorDiff V unitData φ
      (DirectSum.lof ℂ ℝ (fun α => V.obj α ⊗[ℂ] unitData.obj (φ - α)) φ
        (v ⊗ₜ[ℂ] unitOne (φ - φ))) =
    DirectSum.lof ℂ ℝ (fun α => V.obj α ⊗[ℂ] unitData.obj ((φ + 1) - α)) (φ + 1)
      (V.d φ v ⊗ₜ[ℂ] unitOne ((φ + 1) - (φ + 1)))
  rw [tensorDiff_lof_tmul]
  have hd0 : unitData.d (φ - φ) (unitOne (φ - φ)) = 0 := rfl
  rw [hd0, map_zero, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
  congr 1; congr 1
  funext x
  have hcast : ∀ {a b : ℝ} (h : a = b), castObj unitData h (unitOne a) = unitOne b := by
    intro a b h; subst h; rfl
  rw [hcast]

private lemma unitors_exists :
    IsFractalComplex unitData ∧
    ∀ V : FractalData,
      ∃ (l : FractalMap (tensorData unitData V) V)
        (lInv : FractalMap V (tensorData unitData V))
        (r : FractalMap (tensorData V unitData) V)
        (rInv : FractalMap V (tensorData V unitData)),
        lInv.comp l = FractalMap.id (tensorData unitData V) ∧
        l.comp lInv = FractalMap.id V ∧
        rInv.comp r = FractalMap.id (tensorData V unitData) ∧
        r.comp rInv = FractalMap.id V := by
  refine ⟨fun _ => by ext x; rfl, fun V => ?_⟩
  let lInv : FractalMap V (tensorData unitData V) :=
    { toFun := leftUnitorInvFun V, comm := leftUnitorInv_comm V }
  let l : FractalMap (tensorData unitData V) V :=
    { toFun := leftUnitorFun V
      comm := fractalMap_inv_comm lInv (leftUnitorFun V) (leftUnitor_comp_inv V) (leftUnitor_inv_comp V) }
  let rInv : FractalMap V (tensorData V unitData) :=
    { toFun := rightUnitorInvFun V, comm := rightUnitorInv_comm V }
  let r : FractalMap (tensorData V unitData) V :=
    { toFun := rightUnitorFun V
      comm := fractalMap_inv_comm rInv (rightUnitorFun V) (rightUnitor_comp_inv V) (rightUnitor_inv_comp V) }
  exact ⟨l, lInv, r, rInv,
    fractalMap_ext (leftUnitor_inv_comp V), fractalMap_ext (leftUnitor_comp_inv V),
    fractalMap_ext (rightUnitor_inv_comp V), fractalMap_ext (rightUnitor_comp_inv V)⟩

/-! ## Section 5: Braiding/Symmetry Dichotomy & Coset Decomposition -/

private noncomputable def swapScalar (α β : ℝ) : ℂ :=
  (-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋) *
    fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)))

private lemma swapScalar_ne_zero (α β : ℝ) : swapScalar α β ≠ 0 := by
  unfold swapScalar fractalPhase
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

private lemma swapScalar_step_left (α β : ℝ) :
    swapScalar (α + 1) β = fractalPhase β * swapScalar α β := by
  unfold swapScalar
  have hf : ⌊α + 1⌋ = ⌊α⌋ + 1 := Int.floor_add_one α
  rw [hf]
  have h1 : (⌊α⌋ + 1) * ⌊β⌋ = ⌊α⌋ * ⌊β⌋ + ⌊β⌋ := by ring
  rw [h1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have h2 : (((⌊α⌋ + 1 : ℤ) : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α + 1 - ((⌊α⌋ + 1 : ℤ) : ℝ))) =
      (β - (⌊β⌋ : ℝ)) + ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) := by
    push_cast; ring
  rw [h2, fractalPhase_add]
  have hβ : fractalPhase β = (-1 : ℂ) ^ ⌊β⌋ * fractalPhase (β - (⌊β⌋ : ℝ)) := by
    rw [← fractalPhase_int ⌊β⌋, ← fractalPhase_add]
    congr 1; ring
  rw [hβ]
  ring

private lemma swapScalar_step_right (α β : ℝ) :
    fractalPhase α * swapScalar α (β + 1) = swapScalar α β := by
  unfold swapScalar
  have hf : ⌊β + 1⌋ = ⌊β⌋ + 1 := Int.floor_add_one β
  rw [hf]
  have h1 : ⌊α⌋ * (⌊β⌋ + 1) = ⌊α⌋ * ⌊β⌋ + ⌊α⌋ := by ring
  rw [h1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have h2 : ((⌊α⌋ : ℝ) * (β + 1 - ((⌊β⌋ + 1 : ℤ) : ℝ)) - ((⌊β⌋ + 1 : ℤ) : ℝ) * (α - (⌊α⌋ : ℝ))) =
      -(α - (⌊α⌋ : ℝ)) + ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) := by
    push_cast; ring
  rw [h2, fractalPhase_add]
  have hα : fractalPhase α = (-1 : ℂ) ^ ⌊α⌋ * fractalPhase (α - (⌊α⌋ : ℝ)) := by
    rw [← fractalPhase_int ⌊α⌋, ← fractalPhase_add]
    congr 1; ring
  rw [hα]
  have hcancel : fractalPhase (α - (⌊α⌋ : ℝ)) * fractalPhase (-(α - (⌊α⌋ : ℝ))) = 1 := by
    rw [← fractalPhase_add, add_neg_cancel, fractalPhase_zero]
  calc (-1 : ℂ) ^ ⌊α⌋ * fractalPhase (α - (⌊α⌋ : ℝ)) *
        ((-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋) * (-1 : ℂ) ^ ⌊α⌋ *
          (fractalPhase (-(α - (⌊α⌋ : ℝ))) *
            fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)))))
      = ((-1 : ℂ) ^ ⌊α⌋ * (-1 : ℂ) ^ ⌊α⌋) *
          (fractalPhase (α - (⌊α⌋ : ℝ)) * fractalPhase (-(α - (⌊α⌋ : ℝ)))) *
          ((-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋) *
            fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)))) := by ring
    _ = (-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋) *
          fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) := by
          rw [neg_one_zpow_mul_self, hcancel, one_mul, one_mul]

private lemma swapScalar_symm (α β : ℝ) : swapScalar α β * swapScalar β α = 1 := by
  unfold swapScalar
  have hphase :
      fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) *
        fractalPhase ((⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)) - (⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ))) = 1 := by
    rw [← fractalPhase_add]
    have h0 : ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) +
        ((⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)) - (⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ))) = 0 := by ring
    rw [h0, fractalPhase_zero]
  calc (-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋) *
          fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) *
        ((-1 : ℂ) ^ (⌊β⌋ * ⌊α⌋) *
          fractalPhase ((⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)) - (⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ))))
      = ((-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋) * (-1 : ℂ) ^ (⌊α⌋ * ⌊β⌋)) *
          (fractalPhase ((⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)) - (⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ))) *
            fractalPhase ((⌊β⌋ : ℝ) * (α - (⌊α⌋ : ℝ)) - (⌊α⌋ : ℝ) * (β - (⌊β⌋ : ℝ)))) := by
          rw [mul_comm ⌊β⌋ ⌊α⌋]; ring
    _ = 1 := by rw [neg_one_zpow_mul_self, hphase, mul_one]

private lemma swapScalar_int (m n : ℤ) : swapScalar (m : ℝ) (n : ℝ) = (-1 : ℂ) ^ (m * n) := by
  unfold swapScalar
  simp [Int.floor_intCast, fractalPhase_zero]

private lemma swapLinear_lof_tmul (c : ℝ → ℝ → ℂ) (V W : FractalData) (φ α : ℝ)
    (v : V.obj α) (w : W.obj (φ - α)) :
    swapLinear c V W φ (DirectSum.lof ℂ ℝ (fun β => V.obj β ⊗[ℂ] W.obj (φ - β)) α (v ⊗ₜ[ℂ] w)) =
      c α (φ - α) •
        DirectSum.lof ℂ ℝ (fun β => W.obj β ⊗[ℂ] V.obj (φ - β)) (φ - α)
          (w ⊗ₜ[ℂ] castObj V (sub_sub_cancel φ α).symm v) := by
  simp [swapLinear, DirectSum.toModule_lof]

private lemma swapLinear_comm_and_invol (c : ℝ → ℝ → ℂ)
    (hc : IsSwapChainScalar c) (hsym : ∀ α β, c α β * c β α = 1)
    (V W : FractalData) (φ : ℝ) :
    (tensorDiff W V φ).comp (swapLinear c V W φ) =
      (swapLinear c V W (φ + 1)).comp (tensorDiff V W φ) ∧
    (swapLinear c W V φ).comp (swapLinear c V W φ) = LinearMap.id := by
  constructor
  · apply DirectSum.linearMap_ext
    intro α
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.comp_apply]
    rw [swapLinear_lof_tmul, map_smul, tensorDiff_lof_tmul, tensorDiff_lof_tmul, map_add,
      map_smul, swapLinear_lof_tmul, swapLinear_lof_tmul, smul_add, smul_smul, smul_smul]
    conv_lhs => rw [add_comm]
    have hc1 : c α (φ - α) * fractalPhase (φ - α) = c (α + 1) ((φ + 1) - (α + 1)) := by
      rw [add_sub_add_right_eq_sub, (hc α (φ - α)).2.1, mul_comm]
    have hc2 : c α (φ - α) = fractalPhase α * c α ((φ + 1) - α) := by
      rw [← sub_add_eq_add_sub, (hc α (φ - α)).2.2]
    congr 1
    · rw [hc1]
      congr 1
      have hsub1 : φ - α = (φ + 1) - (α + 1) := (add_sub_add_right_eq_sub φ α 1).symm
      rw [lof_tmul_cast W V (φ + 1) hsub1]
      congr 1; congr 1
      rw [castObj_trans]
      exact castObj_d_eq V (sub_sub_cancel φ α).symm (sub_sub_cancel (φ + 1) (α + 1)).symm
        ((sub_add_eq_add_sub φ (φ - α) 1).trans (by rw [hsub1])) v
    · rw [hc2]
      congr 1
      have hsub2 : (φ - α) + 1 = (φ + 1) - α := sub_add_eq_add_sub φ α 1
      rw [lof_tmul_cast W V (φ + 1) hsub2]
      congr 1; congr 1
      rw [castObj_trans, castObj_trans]
  · apply DirectSum.linearMap_ext
    intro α
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [swapLinear_lof_tmul, map_smul, swapLinear_lof_tmul, smul_smul]
    have hsc : c α (φ - α) * c (φ - α) (φ - (φ - α)) = 1 := by
      rw [sub_sub_cancel, hsym]
    rw [hsc, one_smul]
    have hsub : φ - (φ - α) = α := sub_sub_cancel φ α
    rw [lof_tmul_cast V W φ hsub]
    rw [castObj_trans, castObj_refl, castObj_trans, castObj_refl]

private lemma no_braided_scalar :
    ¬ ∃ c : ℝ → ℝ → ℂ,
      IsSwapChainScalar c ∧
      (∀ α β γ : ℝ, c (α + β) γ = c α γ * c β γ) ∧
      (∀ α β γ : ℝ, c α (β + γ) = c α β * c α γ) := by
  rintro ⟨c, hc, hL, hR⟩
  have hc1 : ∀ β : ℝ, c 1 β = fractalPhase β := by
    intro β
    have hstep := (hc 0 β).2.1
    rw [zero_add] at hstep
    have hmul : c (0 + 1) β = c 0 β * c 1 β := hL 0 1 β
    rw [zero_add] at hmul
    have hne : c 0 β ≠ 0 := (hc 0 β).1
    apply mul_left_cancel₀ hne
    rw [← hmul, hstep, mul_comm]
  have hc2 : ∀ α : ℝ, fractalPhase α * c α 1 = 1 := by
    intro α
    have hstep := (hc α 0).2.2
    rw [zero_add] at hstep
    have hmul : c α (0 + 1) = c α 0 * c α 1 := hR α 0 1
    rw [zero_add] at hmul
    have hne : c α 0 ≠ 0 := (hc α 0).1
    apply mul_left_cancel₀ hne
    calc c α 0 * (fractalPhase α * c α 1)
        = fractalPhase α * (c α 0 * c α 1) := by ring
      _ = fractalPhase α * c α 1 := by rw [← hmul]
      _ = c α 0 := hstep
      _ = c α 0 * 1 := (mul_one _).symm
  have hsq1 : c (1 / 2) (1 / 2) * c (1 / 2) (1 / 2) = fractalPhase (1 / 2) := by
    rw [← hL (1 / 2) (1 / 2) (1 / 2)]
    norm_num [hc1]
  have hsq2 : c (1 / 2) (1 / 2) * c (1 / 2) (1 / 2) = c (1 / 2) 1 := by
    rw [← hR (1 / 2) (1 / 2) (1 / 2)]
    norm_num
  have hEq : c (1 / 2) 1 = fractalPhase (1 / 2) := hsq2.symm.trans hsq1
  have h1 := hc2 (1 / 2)
  rw [hEq, ← fractalPhase_add] at h1
  norm_num [fractalPhase_one] at h1

private lemma int_koszul_braiding :
    let cZ : ℤ → ℤ → ℂ := fun m n => (-1 : ℂ) ^ (m * n);
    (∀ m n : ℤ,
      cZ m n ≠ 0 ∧
      cZ (m + 1) n = fractalPhase (n : ℝ) * cZ m n ∧
      fractalPhase (m : ℝ) * cZ m (n + 1) = cZ m n ∧
      cZ m n * cZ n m = 1) ∧
    (∀ m k n : ℤ, cZ (m + k) n = cZ m n * cZ k n) ∧
    (∀ m n k : ℤ, cZ m (n + k) = cZ m n * cZ m k) := by
  dsimp only
  refine ⟨fun m n => ?_, fun m k n => ?_, fun m n k => ?_⟩
  · refine ⟨zpow_ne_zero _ (by norm_num), ?_, ?_, ?_⟩
    · rw [fractalPhase_int, add_mul, one_mul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_comm]
    · rw [fractalPhase_int, mul_add, mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      calc (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (m * n) * (-1 : ℂ) ^ m)
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ (m * n) := by ring
        _ = (-1 : ℂ) ^ (m * n) := by rw [neg_one_zpow_mul_self, one_mul]
    · rw [mul_comm n m, neg_one_zpow_mul_self]
  · rw [add_mul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  · rw [mul_add, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private lemma coset_decomp (φ : ℝ) :
    ∃! p : ℝ × ℤ, 0 ≤ p.1 ∧ p.1 < 1 ∧ φ = p.1 + (p.2 : ℝ) := by
  refine ⟨(φ - (⌊φ⌋ : ℝ), ⌊φ⌋), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact sub_nonneg.mpr (Int.floor_le φ)
  · linarith [Int.lt_floor_add_one φ]
  · ring
  · rintro ⟨r, n⟩ ⟨hr0, hr1, hφ⟩
    have hn : ⌊φ⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    subst hn
    dsimp only at hφ
    ext
    · dsimp only; linarith
    · rfl

end OMA.S_mo_289258.Proof

theorem OMA.solution : type_of% @OMA.S_mo_289258.main :=
  ⟨OMA.S_mo_289258.Proof.tensorData_isFractalComplex,
   OMA.S_mo_289258.Proof.assoc_exists,
   OMA.S_mo_289258.Proof.unitors_exists,
   ⟨OMA.S_mo_289258.Proof.swapScalar,
    fun α β => ⟨OMA.S_mo_289258.Proof.swapScalar_ne_zero α β,
      OMA.S_mo_289258.Proof.swapScalar_step_left α β,
      OMA.S_mo_289258.Proof.swapScalar_step_right α β⟩,
    OMA.S_mo_289258.Proof.swapScalar_symm,
    OMA.S_mo_289258.Proof.swapScalar_int,
    OMA.S_mo_289258.Proof.swapLinear_comm_and_invol OMA.S_mo_289258.Proof.swapScalar
      (fun α β => ⟨OMA.S_mo_289258.Proof.swapScalar_ne_zero α β,
        OMA.S_mo_289258.Proof.swapScalar_step_left α β,
        OMA.S_mo_289258.Proof.swapScalar_step_right α β⟩)
      OMA.S_mo_289258.Proof.swapScalar_symm⟩,
   OMA.S_mo_289258.Proof.no_braided_scalar,
   OMA.S_mo_289258.Proof.int_koszul_braiding,
   OMA.S_mo_289258.Proof.coset_decomp⟩
