import OMAStatements.S_mo_434961
import Mathlib
-- Credit: @pankajarm

namespace OMA.X434961

open OMA.S_mo_434961 TensorProduct

lemma part1 (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂] [Algebra R H₁] [Algebra R H₂]
    (φ : H₁ ≃ₐ[R] H₂)
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module H₂ M] [Module H₂ N]
    (f : M →+ N) :
    (∀ (h : H₂) (m : M), f (h • m) = h • f m) ↔
    (∀ (h : H₁) (m : M), f (φ h • m) = φ h • f m) := by
  constructor
  · intro H h m; exact H (φ h) m
  · intro H h m
    have := H (φ.symm h) m
    rwa [AlgEquiv.apply_symm_apply] at this

section P2

variable (R H : Type) [CommRing R] [Ring H] [Algebra R H]

lemma tpa_tmul (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (a b : H) (m : M) (n : N) :
    tensorPairAction R H M N (a ⊗ₜ b) (m ⊗ₜ n) = (a • m) ⊗ₜ (b • n) := by
  simp [tensorPairAction, lsmulLin]

lemma comm_tpa (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (x : H ⊗[R] H) (t : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R H M N x t) =
      tensorPairAction R H N M (TensorProduct.comm R H H x) (TensorProduct.comm R M N t) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp only [tpa_tmul, TensorProduct.comm_tmul]
    | add t1 t2 h1 h2 => simp only [map_add, h1, h2]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

lemma tpa_one (x : H ⊗[R] H) :
    tensorPairAction R H H H x ((1 : H) ⊗ₜ (1 : H)) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [tpa_tmul, smul_eq_mul, mul_one]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end P2

lemma part2 (R H : Type) [CommRing R] [Ring H] [Bialgebra R H] :
    IsCocommutative R H ↔
      ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
        [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
        (h : H) (t : TensorProduct R M N),
        TensorProduct.comm R M N (bialgTensorAction R H M N h t) =
          bialgTensorAction R H N M h (TensorProduct.comm R M N t) := by
  constructor
  · intro hc M N _ _ _ _ _ _ _ _ h t
    unfold bialgTensorAction
    rw [comm_tpa, hc h]
  · intro H' h
    have := H' H H h ((1 : H) ⊗ₜ (1 : H))
    unfold bialgTensorAction at this
    rw [tpa_one, TensorProduct.comm_tmul, tpa_one] at this
    exact this

lemma part3 (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂]
    (B₁ : Bialgebra R H₁) (B₂ : Bialgebra R H₂)
    (φ : @AlgEquiv R H₁ H₂ _ _ _ B₁.toAlgebra B₂.toAlgebra) :
    IsBialgIso B₁ B₂ φ →
    (@IsCocommutative R H₁ _ _ B₁ ↔ @IsCocommutative R H₂ _ _ B₂) := by
  letI := B₁
  letI := B₂
  intro hφ
  have hcomm : ∀ x : H₁ ⊗[R] H₁, TensorProduct.comm R H₂ H₂
      (TensorProduct.map φ.toLinearMap φ.toLinearMap x) =
      TensorProduct.map φ.toLinearMap φ.toLinearMap (TensorProduct.comm R H₁ H₁ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinv : ∀ x : H₁ ⊗[R] H₁, TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap
      (TensorProduct.map φ.toLinearMap φ.toLinearMap x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj : Function.Injective (TensorProduct.map φ.toLinearMap φ.toLinearMap) := by
    intro x y hxy
    rw [← hinv x, ← hinv y, hxy]
  constructor
  · intro hc h
    have e := hφ (φ.symm h)
    rw [AlgEquiv.apply_symm_apply] at e
    rw [← e, hcomm, hc (φ.symm h)]
  · intro hc h
    apply hinj
    rw [← hcomm, hφ h]
    exact hc (φ h)

/-! ## The bialgebra of functions on a finite monoid structure on `Fin 3` -/

noncomputable def ee (x : Fin 3) : Fin 3 → ℚ := Pi.single x 1

lemma sum_ee (c : Fin 3 → ℚ) : ∑ x, c x • ee x = c := by
  ext i
  simp [ee, Pi.single_apply, Finset.sum_apply]

lemma ee_mul (x x' : Fin 3) : ee x * ee x' = if x' = x then ee x else 0 := by
  ext i
  by_cases h : x' = x
  · subst h; simp [ee, Pi.single_apply]
  · simp only [ee, h, if_false, Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs with h1 h2 <;> simp_all

noncomputable def comulL (m : Fin 3 → Fin 3 → Fin 3) :
    (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  ∑ x : Fin 3, ∑ y : Fin 3,
    (LinearMap.proj (m x y) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).smulRight (ee x ⊗ₜ[ℚ] ee y)

lemma comulL_apply (m : Fin 3 → Fin 3 → Fin 3) (f : Fin 3 → ℚ) :
    comulL m f = ∑ x, ∑ y, f (m x y) • (ee x ⊗ₜ[ℚ] ee y) := by
  simp [comulL, LinearMap.sum_apply]

lemma comulL_apply' (m : Fin 3 → Fin 3 → Fin 3) (f : Fin 3 → ℚ) :
    comulL m f = ∑ y, (fun x => f (m x y)) ⊗ₜ[ℚ] ee y := by
  rw [comulL_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [show (fun x => f (m x y)) = ∑ x, f (m x y) • ee x from (sum_ee _).symm,
    TensorProduct.sum_tmul]
  simp only [TensorProduct.smul_tmul']

lemma comulL_apply'' (m : Fin 3 → Fin 3 → Fin 3) (f : Fin 3 → ℚ) :
    comulL m f = ∑ x, ee x ⊗ₜ[ℚ] (fun y => f (m x y)) := by
  rw [comulL_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [show (fun y => f (m x y)) = ∑ y, f (m x y) • ee y from (sum_ee _).symm,
    TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_smul]

noncomputable def cb (m : Fin 3 → Fin 3 → Fin 3) (u : Fin 3)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ y, m u y = y) (hr : ∀ x, m x u = x) : Coalgebra ℚ (Fin 3 → ℚ) where
  comul := comulL m
  counit := LinearMap.proj u
  coassoc := by
    refine LinearMap.ext (fun f => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    conv_lhs => rw [comulL_apply' m f]
    conv_rhs => rw [comulL_apply'' m f]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comulL_apply,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hassoc]
  rTensor_counit_comp_comul := by
    refine LinearMap.ext (fun f => ?_)
    simp only [LinearMap.comp_apply, comulL_apply', map_sum, LinearMap.rTensor_tmul,
      LinearMap.proj_apply, hl, TensorProduct.mk_apply]
    conv_rhs => rw [← sum_ee f, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  lTensor_counit_comp_comul := by
    refine LinearMap.ext (fun f => ?_)
    simp only [LinearMap.comp_apply, comulL_apply'', map_sum, LinearMap.lTensor_tmul,
      LinearMap.proj_apply, hr, LinearMap.flip_apply, TensorProduct.mk_apply]
    conv_rhs => rw [← sum_ee f, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]

lemma sum_ee_one : ∑ x, ee x = 1 := by
  have := sum_ee (fun _ => 1)
  simp only [one_smul] at this
  exact this

noncomputable def bial (m : Fin 3 → Fin 3 → Fin 3) (u : Fin 3)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ y, m u y = y) (hr : ∀ x, m x u = x) : Bialgebra ℚ (Fin 3 → ℚ) :=
  @Bialgebra.mk' ℚ (Fin 3 → ℚ) _ _ _ (cb m u hassoc hl hr)
    (by show (1 : Fin 3 → ℚ) u = 1; rfl)
    (by intro a b; show (a * b) u = a u * b u; rfl)
    (by
      show comulL m 1 = 1
      rw [comulL_apply]
      simp only [Pi.one_apply, one_smul]
      rw [Algebra.TensorProduct.one_def, ← sum_ee_one, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [TensorProduct.tmul_sum])
    (by
      intro a b
      show comulL m (a * b) = comulL m a * comulL m b
      rw [comulL_apply, comulL_apply, comulL_apply]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul, ee_mul, TensorProduct.ite_tmul,
        TensorProduct.tmul_ite, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_ite,
        smul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Pi.mul_apply, ite_self])

lemma bial_comul (m : Fin 3 → Fin 3 → Fin 3) (u : Fin 3)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ y, m u y = y) (hr : ∀ x, m x u = x) (f : Fin 3 → ℚ) :
    @Coalgebra.comul ℚ (Fin 3 → ℚ) _ _ _ (bial m u hassoc hl hr).toCoalgebraStruct f =
      comulL m f := rfl

lemma comm_comulL (m : Fin 3 → Fin 3 → Fin 3) (hc : ∀ a b, m a b = m b a) (f : Fin 3 → ℚ) :
    TensorProduct.comm ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (comulL m f) = comulL m f := by
  rw [comulL_apply]
  simp only [map_sum, map_smul, TensorProduct.comm_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [hc]

lemma bial_cocomm (m : Fin 3 → Fin 3 → Fin 3) (u : Fin 3)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ y, m u y = y) (hr : ∀ x, m x u = x) (hc : ∀ a b, m a b = m b a) :
    @IsCocommutative ℚ (Fin 3 → ℚ) _ _ (bial m u hassoc hl hr) := by
  intro f
  exact comm_comulL m hc f

def mA (x y : Fin 3) : Fin 3 := x + y

def mB (x y : Fin 3) : Fin 3 := if x = 0 then y else x

lemma mA_assoc : ∀ a b c, mA (mA a b) c = mA a (mA b c) := by decide
lemma mA_l : ∀ y, mA 0 y = y := by decide
lemma mA_r : ∀ x, mA x 0 = x := by decide
lemma mA_comm : ∀ a b, mA a b = mA b a := by decide
lemma mB_assoc : ∀ a b c, mB (mB a b) c = mB a (mB b c) := by decide
lemma mB_l : ∀ y, mB 0 y = y := by decide
lemma mB_r : ∀ x, mB x 0 = x := by decide

noncomputable def coef : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 2))

lemma coef_tmul (p q : Fin 3 → ℚ) : coef (p ⊗ₜ q) = p 1 * q 2 := by
  simp [coef]

lemma coef_ne :
    coef (TensorProduct.comm ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (comulL mB (ee 1))) ≠
      coef (comulL mB (ee 1)) := by
  rw [comulL_apply]
  simp [ee, mB, Pi.single_apply, Fin.sum_univ_three, coef]

lemma bialB_not :
    ¬ @IsCocommutative ℚ (Fin 3 → ℚ) _ _ (bial mB 0 mB_assoc mB_l mB_r) := by
  intro h
  exact coef_ne (congrArg coef (h (ee 1)))

lemma part4 : ∃ (B₁ B₂ : Bialgebra ℚ (Fin 3 → ℚ)),
      @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₁ ∧
      ¬ @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₂ ∧
      ∀ φ : @AlgEquiv ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) _ _ _ B₁.toAlgebra B₂.toAlgebra,
        ¬ IsBialgIso B₁ B₂ φ := by
  refine ⟨bial mA 0 mA_assoc mA_l mA_r, bial mB 0 mB_assoc mB_l mB_r,
    bial_cocomm mA 0 mA_assoc mA_l mA_r mA_comm, bialB_not, ?_⟩
  intro φ hφ
  exact bialB_not ((part3 ℚ _ _ _ _ φ hφ).mp (bial_cocomm mA 0 mA_assoc mA_l mA_r mA_comm))

end OMA.X434961

theorem OMA.solution : type_of% @OMA.S_mo_434961.main :=
  ⟨OMA.X434961.part1, OMA.X434961.part2, OMA.X434961.part3, OMA.X434961.part4⟩
