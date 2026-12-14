import OMAStatements.S_mo_158730

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace OMA.Mo158730

abbrev L1 := lp (fun _ : ℕ => ℝ) 1
abbrev LInf := lp (fun _ : ℕ => ℝ) ∞

universe u v

def X : Type u := ULift.{u} (ℝ × (Fin 2 → L1))

instance : AddCommGroup X.{u} := inferInstanceAs (AddCommGroup (ULift (ℝ × (Fin 2 → L1))))
instance : Module ℝ X.{u} := inferInstanceAs (Module ℝ (ULift (ℝ × (Fin 2 → L1))))

def scalar (x : X.{u}) : ℝ := x.down.1
def block (x : X.{u}) (i : Fin 2) : L1 := x.down.2 i

def forgetSummability : L1 →ₗ[ℝ] LInf :=
  lp.linearMapOfLE ℝ _ (by simp)

def gauge (x : X.{u}) : ℝ :=
  max (max (‖scalar x‖ + ‖block x 0‖) (‖scalar x‖ + ‖block x 1‖))
    (max (2 * ‖forgetSummability (block x 0)‖) (2 * ‖forgetSummability (block x 1)‖))

instance : Norm X.{u} := ⟨gauge⟩

theorem gauge_le (x : X.{u}) (r : ℝ) :
    gauge x ≤ r ↔
      (∀ i, ‖scalar x‖ + ‖block x i‖ ≤ r) ∧
      (∀ i j, 2 * ‖block x i j‖ ≤ r) := by
  have h (b : L1) : 2 * ‖forgetSummability b‖ ≤ r ↔ ∀ j, 2 * ‖b j‖ ≤ r := by
    constructor
    · intro hb j
      have := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (forgetSummability b) j
      change ‖b j‖ ≤ _ at this
      linarith
    · intro hb
      have hh : ‖forgetSummability b‖ ≤ r / 2 :=
        lp.norm_le_of_forall_le' _ fun j => by
          change ‖b j‖ ≤ _
          linarith [hb j]
      linarith
  simp only [gauge, max_le_iff, h, Fin.forall_fin_two]

theorem norm_le_iff (x : X.{u}) (r : ℝ) :
    ‖x‖ ≤ r ↔
      (∀ i, ‖scalar x‖ + ‖block x i‖ ≤ r) ∧
      (∀ i j, 2 * ‖block x i j‖ ≤ r) :=
  gauge_le x r

theorem scalar_add (x y : X.{u}) : scalar (x + y) = scalar x + scalar y := rfl
theorem block_add (x y : X.{u}) (i : Fin 2) : block (x + y) i = block x i + block y i := rfl
theorem scalar_smul (t : ℝ) (x : X.{u}) : scalar (t • x) = t • scalar x := rfl
theorem block_smul (t : ℝ) (x : X.{u}) (i : Fin 2) : block (t • x) i = t • block x i := rfl

theorem scalar_block_le (x : X.{u}) (i : Fin 2) : ‖scalar x‖ + ‖block x i‖ ≤ ‖x‖ :=
  ((norm_le_iff x _).mp le_rfl).1 i

theorem coord_le (x : X.{u}) (i : Fin 2) (j : ℕ) : 2 * ‖block x i j‖ ≤ ‖x‖ :=
  ((norm_le_iff x _).mp le_rfl).2 i j

theorem normCore : NormedSpace.Core ℝ X.{u} where
  norm_nonneg x := le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) (scalar_block_le x 0)
  norm_triangle x y := by
    apply (norm_le_iff _ _).mpr
    constructor
    · intro i
      rw [scalar_add, block_add]
      linarith [norm_add_le (scalar x) (scalar y), norm_add_le (block x i) (block y i),
        scalar_block_le x i, scalar_block_le y i]
    · intro i j
      rw [block_add, lp.coeFn_add, Pi.add_apply]
      linarith [norm_add_le (block x i j) (block y i j), coord_le x i j, coord_le y i j]
  norm_smul t x := by
    change gauge (t • x) = ‖t‖ * gauge x
    simp only [gauge, scalar_smul, block_smul, map_smul, norm_smul]
    rw [← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ (norm_nonneg t)]
    rw [mul_left_comm 2, mul_left_comm 2, ← mul_max_of_nonneg _ _ (norm_nonneg t),
      ← mul_max_of_nonneg _ _ (norm_nonneg t)]
  norm_eq_zero_iff x := by
    constructor
    · intro hx
      have h := (norm_le_iff x 0).mp hx.le
      have ha : scalar x = 0 := norm_le_zero_iff.mp
        (by linarith [h.1 0, norm_nonneg (block x 0)])
      have hb (i : Fin 2) : block x i = 0 := norm_le_zero_iff.mp
        (by linarith [h.1 i, norm_nonneg (scalar x)])
      exact ULift.ext _ _ (Prod.ext ha (funext hb))
    · rintro rfl
      change gauge (0 : X.{u}) = 0
      simp [gauge, show scalar (0 : X.{u}) = 0 from rfl, show ∀ i, block (0 : X.{u}) i = 0 from fun _ => rfl]

instance : NormedAddCommGroup X.{u} := NormedAddCommGroup.ofCore normCore
instance : NormedSpace ℝ X.{u} := NormedSpace.ofCore normCore


theorem scalar_sub (x y : X.{u}) : scalar (x - y) = scalar x - scalar y := rfl
theorem block_sub (x y : X.{u}) (i : Fin 2) : block (x - y) i = block x i - block y i := rfl

theorem coord_le_block (b : L1) (j : ℕ) : ‖b j‖ ≤ ‖b‖ :=
  lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) b j

def normEquiv : X.{u} ≃L[ℝ] (ℝ × (Fin 2 → L1)) :=
  LinearEquiv.toContinuousLinearEquivOfBounds (E := X.{u})
    (ULift.moduleEquiv : X.{u} ≃ₗ[ℝ] (ℝ × (Fin 2 → L1))) 1 2
    (by
      intro x
      simp only [one_mul, Prod.norm_def, max_le_iff]
      refine ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) (scalar_block_le x 0), ?_⟩
      change ‖x.down.2‖ ≤ ‖x‖
      apply (pi_norm_le_iff_of_nonempty x.down.2).mpr
      intro i
      exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) (scalar_block_le x i))
    (by
      intro y
      apply (norm_le_iff _ _).mpr
      have ha : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
      have hb (i : Fin 2) : ‖y.2 i‖ ≤ ‖y‖ :=
        le_trans (norm_le_pi_norm y.2 i) (le_max_right _ _)
      exact ⟨fun i => by have := hb i; change ‖y.1‖ + ‖y.2 i‖ ≤ _; linarith,
        fun i j => by
          have := (coord_le_block (y.2 i) j).trans (hb i)
          change 2 * ‖y.2 i j‖ ≤ _
          linarith⟩)

instance : CompleteSpace X.{u} :=
  (normEquiv.isUniformEmbedding.isUniformInducing.completeSpace_congr normEquiv.surjective).mpr
    inferInstance

def scalarVec (a : ℝ) : X.{u} := ⟨(a, 0)⟩
def blockVec (i : Fin 2) (b : L1) : X.{u} := ⟨(0, Pi.single i b)⟩
def spike (i : Fin 2) (j : ℕ) : X.{u} := blockVec i (lp.single 1 j 1)

@[simp] theorem scalar_scalarVec (a : ℝ) : scalar (scalarVec a) = a := rfl
@[simp] theorem block_scalarVec (a : ℝ) (i : Fin 2) : block (scalarVec a) i = 0 := rfl
@[simp] theorem scalar_blockVec (i : Fin 2) (b : L1) : scalar (blockVec i b) = 0 := rfl
@[simp] theorem block_blockVec_same (i : Fin 2) (b : L1) : block (blockVec i b) i = b :=
  Pi.single_eq_same (M := fun _ : Fin 2 => L1) i b
@[simp] theorem block_blockVec_other {i k : Fin 2} (hik : k ≠ i) (b : L1) :
    block (blockVec i b) k = 0 := Pi.single_eq_of_ne (M := fun _ : Fin 2 => L1) hik b
@[simp] theorem scalar_spike (i : Fin 2) (j : ℕ) : scalar (spike i j) = 0 := rfl
@[simp] theorem block_spike_same (i : Fin 2) (j : ℕ) : block (spike i j) i = lp.single 1 j 1 :=
  block_blockVec_same i _
@[simp] theorem block_spike_other {i k : Fin 2} (hik : k ≠ i) (j : ℕ) :
    block (spike i j) k = 0 := block_blockVec_other hik _

theorem norm_spike_le (i : Fin 2) (j : ℕ) : ‖spike i j‖ ≤ 2 := by
  apply (norm_le_iff _ _).mpr
  constructor
  · intro k
    by_cases h : k = i
    · subst k
      simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
    · simp [block_spike_other h]
  · intro k n
    by_cases h : k = i
    · subst k
      by_cases hn : n = j
      · subst n
        simp
      · simp [Pi.single_eq_of_ne hn]
    · simp [block_spike_other h]

def scalarTest : StrongDual ℝ X.{u} :=
  LinearMap.mkContinuous
    { toFun := scalar, map_add' := scalar_add, map_smul' := scalar_smul }
    1 fun x => by
      change ‖scalar x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using
        (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (scalar_block_le x 0))

def coordTest (i : Fin 2) (j : ℕ) : StrongDual ℝ X.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x => block x i j
      map_add' := fun x y => rfl
      map_smul' := fun a x => rfl }
    (1 / 2) fun x => by
      change ‖block x i j‖ ≤ (1 / 2) * ‖x‖
      linarith [coord_le x i j]

@[simp] theorem scalarTest_apply (x : X.{u}) : scalarTest x = scalar x := rfl
@[simp] theorem coordTest_apply (i : Fin 2) (j : ℕ) (x : X.{u}) : coordTest i j x = block x i j := rfl

theorem l1_sum (b : L1) : HasSum (fun j => ‖b j‖) ‖b‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) b

def weighted (q : ℕ → ℝ) (hq : ∀ j, ‖q j‖ ≤ 1) : L1 →L[ℝ] ℝ := by
  have summable (b : L1) : Summable (fun j => q j * b j) := by
    refine Summable.of_norm_bounded (l1_sum b).summable fun j => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq j)
  refine LinearMap.mkContinuous
    { toFun := fun b => ∑' j, q j * b j
      map_add' := fun b c => ?_
      map_smul' := fun t b => ?_ }
    1 fun b => ?_
  · simpa only [lp.coeFn_add, Pi.add_apply, mul_add] using (summable b).tsum_add (summable c)
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (q _) t]
    rw [tsum_mul_left]
  · simp only [one_mul]
    exact (norm_tsum_le_tsum_norm ((summable b).norm)).trans (by
      rw [← (l1_sum b).tsum_eq]
      exact ((summable b).norm).tsum_le_tsum
        (fun j => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hq j))
        (l1_sum b).summable)

theorem weighted_apply (q : ℕ → ℝ) (hq : ∀ j, ‖q j‖ ≤ 1) (b : L1) :
    weighted q hq b = ∑' j, q j * b j := rfl

theorem weighted_single (q : ℕ → ℝ) (hq : ∀ j, ‖q j‖ ≤ 1) (j : ℕ) (t : ℝ) :
    weighted q hq (lp.single 1 j t) = q j * t := by
  rw [weighted_apply, tsum_eq_single j]
  · simp
  · intro n hn
    simp [Pi.single_eq_of_ne hn]

def test (i : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) : StrongDual ℝ X.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x => a * scalar x + weighted q hq (block x i)
      map_add' := by intro x y; simp [scalar_add, block_add, mul_add]; ring
      map_smul' := by
        intro t x
        simp [scalar_smul, block_smul, smul_eq_mul]
        ring }
    1 fun x => by
      simp only [one_mul]
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (scalar_block_le x i))
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ha
      · rw [weighted_apply]
        have h : ∀ j, ‖q j * block x i j‖ ≤ ‖block x i j‖ := by
          intro j
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hq j)
        have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (q j * block x i j))
          h (l1_sum (block x i)).summable
        exact (norm_tsum_le_tsum_norm hs).trans
          ((hs.tsum_le_tsum h (l1_sum (block x i)).summable).trans_eq (l1_sum (block x i)).tsum_eq)

theorem test_apply (i : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (x : X.{u}) :
    test i a ha q hq x = a * scalar x + weighted q hq (block x i) := rfl

theorem norm_test_le (i : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) : ‖test i a ha q hq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

def sign (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem norm_sign (a : ℝ) : ‖sign a‖ = 1 := by
  unfold sign
  split <;> simp

theorem sign_mul (a : ℝ) : sign a * a = ‖a‖ := by
  unfold sign
  rw [Real.norm_eq_abs]
  split <;> rename_i h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

def generators : Set (StrongDual ℝ X.{u}) :=
  {scalarTest} ∪ Set.range (fun ij : Fin 2 × ℕ => coordTest ij.1 ij.2)

def finiteCoords : Submodule ℝ (StrongDual ℝ X.{u}) := Submodule.span ℝ generators
def predual : Submodule ℝ (StrongDual ℝ X.{u}) := finiteCoords.topologicalClosure
abbrev Z : Type u := ↥(predual : Submodule ℝ (StrongDual ℝ X.{u}))

instance : NormedAddCommGroup Z.{u} := inferInstanceAs (NormedAddCommGroup ↥(predual : Submodule ℝ (StrongDual ℝ X.{u})))
instance : NormedSpace ℝ Z.{u} := inferInstanceAs (NormedSpace ℝ ↥(predual : Submodule ℝ (StrongDual ℝ X.{u})))

instance : CompleteSpace Z.{u} := finiteCoords.isClosed_topologicalClosure.completeSpace_coe

theorem scalar_mem_finite : (scalarTest : StrongDual ℝ X.{u}) ∈ finiteCoords :=
  Submodule.subset_span (Or.inl rfl)

theorem coord_mem_finite (i : Fin 2) (j : ℕ) : (coordTest i j : StrongDual ℝ X.{u}) ∈ finiteCoords :=
  Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩)

def scalarZ : Z.{u} := ⟨scalarTest, Submodule.le_topologicalClosure _ scalar_mem_finite⟩
def coordZ (i : Fin 2) (j : ℕ) : Z.{u} :=
  ⟨coordTest i j, Submodule.le_topologicalClosure _ (coord_mem_finite i j)⟩

def finiteTest (i : Fin 2) (a : ℝ) (q : ℕ → ℝ) (s : Finset ℕ) : Z.{u} :=
  a • scalarZ + ∑ j ∈ s, q j • coordZ i j

theorem finiteTest_eq (i : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (s : Finset ℕ) :
    (finiteTest i a q s : StrongDual ℝ X.{u}) =
      test i a ha (fun j => if j ∈ s then q j else 0)
        (fun j => by split; exact hq j; simp) := by
  classical
  ext x
  simp only [finiteTest, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, test_apply, weighted_apply]
  change a * scalar x + ∑ j ∈ s, q j * block x i j =
    a * scalar x + ∑' j, (if j ∈ s then q j else 0) * block x i j
  congr 1
  rw [tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · intro j hj
    simp [hj]

theorem norm_finiteTest_le (i : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (s : Finset ℕ) : ‖finiteTest.{u} i a q s‖ ≤ 1 := by
  change ‖(finiteTest i a q s : StrongDual ℝ X.{u})‖ ≤ 1
  rw [finiteTest_eq i a ha q hq s]
  apply norm_test_le

theorem norm_two_coordZ (i : Fin 2) (j : ℕ) : ‖(2 : ℝ) • coordZ.{u} i j‖ ≤ 1 := by
  change ‖(2 : ℝ) • coordTest.{u} i j‖ ≤ 1
  rw [norm_smul]
  have h : ‖(coordTest i j : StrongDual ℝ X.{u})‖ ≤ 1 / 2 :=
    LinearMap.mkContinuous_norm_le _ (by norm_num) _
  norm_num at *
  linarith

def pairing : X.{u} →ₗ[ℝ] StrongDual ℝ Z.{u} where
  toFun x := (NormedSpace.inclusionInDoubleDual ℝ X.{u} x).comp predual.subtypeL
  map_add' x y := by ext z; simp
  map_smul' t x := by ext z; simp

@[simp] theorem pairing_apply (x : X.{u}) (z : Z.{u}) : pairing x z = (z : StrongDual ℝ X.{u}) x := rfl

theorem norm_pairing (x : X.{u}) : ‖pairing x‖ = ‖x‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa [mul_comm] using (z : StrongDual ℝ X.{u}).le_opNorm x
  · apply (norm_le_iff _ _).mpr
    constructor
    · intro i
      have h (s : Finset ℕ) :
          ‖scalar x‖ + ∑ j ∈ s, ‖block x i j‖ ≤ ‖pairing x‖ := by
        let z := finiteTest i (sign (scalar x)) (fun j => sign (block x i j)) s
        have hn : ‖z‖ ≤ 1 := norm_finiteTest_le _ _ (norm_sign _).le _ (fun j => (norm_sign _).le) _
        have hz : pairing x z = ‖scalar x‖ + ∑ j ∈ s, ‖block x i j‖ := by
          simp [z, finiteTest, scalarZ, coordZ, Submodule.coe_sum, ContinuousLinearMap.sum_apply,
            sign_mul]
        calc
          _ = pairing x z := hz.symm
          _ ≤ ‖pairing x z‖ := le_abs_self _
          _ ≤ ‖pairing x‖ * ‖z‖ := (pairing x).le_opNorm z
          _ ≤ ‖pairing x‖ := mul_le_of_le_one_right (norm_nonneg _) hn
      exact le_of_tendsto' (tendsto_const_nhds.add (l1_sum (block x i)).tendsto_sum_nat)
        (fun n => h (Finset.range n))
    · intro i j
      let z := (2 : ℝ) • coordZ i j
      calc
        _ = ‖pairing x z‖ := by
          simp [z, coordZ, norm_mul]
        _ ≤ ‖pairing x‖ * ‖z‖ := (pairing x).le_opNorm z
        _ ≤ ‖pairing x‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_two_coordZ _ _)

def pairingLi : X.{u} →ₗᵢ[ℝ] StrongDual ℝ Z.{u} := ⟨pairing, norm_pairing⟩

theorem pairing_surjective : Function.Surjective (pairingLi : X.{u} → StrongDual ℝ Z.{u}) := by
  intro F
  let a := F scalarZ
  let b (i : Fin 2) (j : ℕ) := F (coordZ i j)
  have hb (i : Fin 2) : Memℓp (b i) 1 := by
    refine memℓp_gen' (C := ‖F‖) fun s => ?_
    let z := finiteTest i 0 (fun j => sign (b i j)) s
    have hz : F z = ∑ j ∈ s, ‖b i j‖ := by
      simp [z, finiteTest, b, sign_mul]
    have hn : ‖z‖ ≤ 1 := norm_finiteTest_le _ _ (by simp) _ (fun j => (norm_sign _).le) _
    simp only [ENNReal.toReal_one, Real.rpow_one]
    rw [← hz]
    exact (le_abs_self _).trans ((F.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hn))
  let x : X.{u} := ⟨(a, fun i => ⟨b i, hb i⟩)⟩
  refine ⟨x, ?_⟩
  let D := (pairing x - F)
  let K := Submodule.map predual.subtype D.ker
  have Kclosed : IsClosed (K : Set (StrongDual ℝ X.{u})) := by
    exact finiteCoords.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isClosedMap _
      D.isClosed_ker
  have hgen : generators ⊆ K := by
    rintro _ (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact ⟨scalarZ, by change scalar x - F scalarZ = 0; simp [x, a, scalar], rfl⟩
    · exact ⟨coordZ i j, by change block x i j - F (coordZ i j) = 0; simp [x, block, b], rfl⟩
  have hK : predual ≤ K := Submodule.topologicalClosure_minimal finiteCoords (Submodule.span_le.mpr hgen) Kclosed
  ext z
  have hz : (z : StrongDual ℝ X.{u}) ∈ K := hK z.property
  obtain ⟨w, hw, hwz⟩ := hz
  have : w = z := Subtype.ext hwz
  subst w
  exact sub_eq_zero.mp hw

def dualEquiv : X.{u} ≃ₗᵢ[ℝ] StrongDual ℝ Z.{u} :=
  LinearIsometryEquiv.ofSurjective pairingLi pairing_surjective

theorem weakLimit {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Ultrafilter ℕ) (g : ℕ → StrongDual ℝ E) (r : ℝ)
    (hg : ∀ n, ‖g n‖ ≤ r) :
    ∃ p : StrongDual ℝ E, Tendsto (fun n => (g n).toWeakDual) (U : Filter ℕ) (𝓝 p.toWeakDual) := by
  let G := fun n => (g n).toWeakDual
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) r
  have hmem : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) ∈
      U.map G := by
    apply Ultrafilter.mem_map.mpr
    exact Filter.univ_mem' fun n => by simpa [G, Metric.mem_closedBall, dist_zero_right] using hg n
  obtain ⟨p, _, hp⟩ := hc.ultrafilter_le_nhds' (U.map G) hmem
  exact ⟨p.toStrongDual, hp⟩

theorem limitNorm {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} [l.NeBot] {g : ℕ → StrongDual ℝ E} {p : StrongDual ℝ E}
    (h : Tendsto (fun n => (g n).toWeakDual) l (𝓝 p.toWeakDual))
    (a : StrongDual ℝ E) (r : ℝ) (hr : ∀ᶠ n in l, ‖a + g n‖ ≤ r) :
    ‖a + p‖ ≤ r := by
  have ht : Tendsto (fun n => a.toWeakDual + (g n).toWeakDual) l
      (𝓝 (a.toWeakDual + p.toWeakDual)) := tendsto_const_nhds.add h
  have hm := (WeakDual.isClosed_closedBall (0 : StrongDual ℝ E) r).mem_of_tendsto ht
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hr)
  simpa [Metric.mem_closedBall, dist_zero_right] using hm

theorem norm_block_spike_le (i k : Fin 2) (j : ℕ) : ‖block (spike i j) k‖ ≤ 1 := by
  by_cases hk : k = i
  · subst k
    simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
  · simp [block_spike_other hk]

theorem spike_coordinate (i k : Fin 2) (j m : ℕ) :
    block (spike i j) k m = if k = i ∧ m = j then 1 else 0 := by
  by_cases hk : k = i
  · subst k
    by_cases hm : m = j
    · subst m
      simp
    · simp [hm, Pi.single_eq_of_ne]
  · simp [hk, block_spike_other hk]

theorem spike_anchor (i k : Fin 2) (j n : ℕ) (s : ℝ) (hs : ‖s‖ = 2) (hn : n ≠ j) :
    ‖s • spike k j + spike i n‖ ≤ 4 := by
  apply (norm_le_iff _ _).mpr
  constructor
  · intro l
    simp only [scalar_add, scalar_smul, scalar_spike, smul_zero, add_zero, norm_zero,
      zero_add, block_add, block_smul]
    have h := norm_add_le (s • block (spike k j) l) (block (spike i n) l)
    rw [norm_smul, hs] at h
    linarith [norm_block_spike_le k l j, norm_block_spike_le i l n]
  · intro l m
    rw [block_add, lp.coeFn_add, Pi.add_apply, block_smul, lp.coeFn_smul, Pi.smul_apply,
      spike_coordinate, spike_coordinate]
    split <;> rename_i hm
    · have hnot : ¬ (l = i ∧ m = n) := fun h => hn (h.2.symm.trans hm.2)
      norm_num [hnot, hs]
    · split <;> norm_num

theorem scalar_anchor (i k : Fin 2) (hk : k ≠ i) (n : ℕ) (s : ℝ) (hs : ‖s‖ = 2) :
    ‖(scalarVec s + spike k 0) + spike i n‖ ≤ 3 := by
  apply (norm_le_iff _ _).mpr
  constructor
  · intro l
    simp only [scalar_add, scalar_scalarVec, scalar_spike, add_zero, block_add, block_scalarVec,
      zero_add, hs]
    by_cases h : l = k
    · subst l
      rw [block_spike_other hk, add_zero]
      linarith [norm_block_spike_le k k 0]
    · rw [block_spike_other h, zero_add]
      linarith [norm_block_spike_le i l n]
  · intro l m
    simp only [block_add, block_scalarVec, zero_add, lp.coeFn_add, Pi.add_apply, spike_coordinate]
    split <;> rename_i hm
    · have hnot : ¬ (l = i ∧ m = n) := fun h => hk (hm.1.symm.trans h.1)
      norm_num [hnot]
    · split <;> norm_num

theorem ext_scalar_block {x y : X.{u}} (ha : scalar x = scalar y)
    (hb : ∀ i j, block x i j = block y i j) : x = y :=
  ULift.ext _ _ (Prod.ext ha (funext fun i => lp.ext (funext (hb i))))

theorem weakNull {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : X.{u} ≃ₗᵢ[ℝ] StrongDual ℝ W) (i : Fin 2) :
    Tendsto (fun n => (e (spike i n)).toWeakDual) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  obtain ⟨p, hp⟩ := weakLimit U (fun n => e (spike i n)) 2
    (fun n => by rw [e.norm_map]; exact norm_spike_le i n)
  let x := e.symm p
  have hbound (a : X.{u}) (r : ℝ) (hr : ∀ᶠ n in (U : Filter ℕ), ‖a + spike i n‖ ≤ r) :
      ‖a + x‖ ≤ r := by
    rw [← e.norm_map (a + x), map_add, show e x = p from e.apply_symm_apply p]
    exact limitNorm hp (e a) r (hr.mono fun n hn => by rw [← map_add, e.norm_map]; exact hn)
  have hc (k : Fin 2) (j : ℕ) : block x k j = 0 := by
    have H (s : ℝ) (hs : ‖s‖ = 2) : ‖s + block x k j‖ ≤ 2 := by
      have hh := hbound (s • spike k j) 4 (hU <|
        (eventually_gt_atTop j).mono fun n hn => spike_anchor i k j n s hs (ne_of_gt hn))
      have h := (coord_le (s • spike k j + x) k j).trans hh
      rw [block_add, lp.coeFn_add, Pi.add_apply, block_smul, lp.coeFn_smul, Pi.smul_apply,
        spike_coordinate, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one] at h
      linarith
    have hp₁ := le_trans (le_abs_self (2 + block x k j))
      (H 2 (by norm_num [Real.norm_eq_abs]))
    have hp₂ := le_trans (neg_le_abs ((-2) + block x k j))
      (H (-2) (by norm_num [Real.norm_eq_abs]))
    linarith
  have hb (k : Fin 2) : block x k = 0 := lp.ext (funext fun j => hc k j)
  let k := if i = 0 then (1 : Fin 2) else 0
  have hk : k ≠ i := by
    dsimp [k]
    split <;> simp_all [eq_comm]
  have H (s : ℝ) (hs : ‖s‖ = 2) : ‖s + scalar x‖ ≤ 2 := by
    have hh := hbound (scalarVec s + spike k 0) 3
      (Eventually.of_forall fun n => scalar_anchor i k hk n s hs)
    have h := (scalar_block_le (scalarVec s + spike k 0 + x) k).trans hh
    simp [scalar_add, block_add, hb k, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)] at h
    rw [Real.norm_eq_abs]
    linarith
  have ha : scalar x = 0 := by
    have hp₁ := le_trans (le_abs_self (2 + scalar x)) (H 2 (by norm_num [Real.norm_eq_abs]))
    have hp₂ := le_trans (neg_le_abs ((-2) + scalar x)) (H (-2) (by norm_num [Real.norm_eq_abs]))
    linarith
  have hx : x = 0 := ext_scalar_block ha hc
  have hp0 : p = 0 := by rw [← e.apply_symm_apply p]; change e x = 0; rw [hx, map_zero]
  simpa [hp0] using hp

def blockEmbedding (i : Fin 2) : L1 →L[ℝ] X.{u} :=
  LinearMap.mkContinuous
    { toFun := blockVec i
      map_add' := by
        intro b c
        apply ext_scalar_block <;> simp only [scalar_add, scalar_blockVec, add_zero]
        intro k j
        rw [block_add, lp.coeFn_add, Pi.add_apply]
        by_cases h : k = i
        · subst k
          simp [lp.coeFn_add]
        · simp [block_blockVec_other h]
      map_smul' := by
        intro a b
        apply ext_scalar_block <;> simp only [scalar_smul, scalar_blockVec, smul_zero, RingHom.id_apply]
        intro k j
        rw [block_smul, lp.coeFn_smul, Pi.smul_apply]
        by_cases h : k = i
        · subst k
          simp [lp.coeFn_smul]
        · simp [block_blockVec_other h] }
    2 fun b => by
      change ‖blockVec.{u} i b‖ ≤ 2 * ‖b‖
      apply (norm_le_iff _ _).mpr
      constructor
      · intro k
        by_cases h : k = i
        · subst k
          simp only [scalar_blockVec, norm_zero, zero_add, block_blockVec_same]
          linarith [norm_nonneg b]
        · simp [block_blockVec_other h, norm_nonneg b]
      · intro k j
        by_cases h : k = i
        · subst k
          simpa using coord_le_block b j
        · simp [block_blockVec_other h, norm_nonneg b]

theorem expandBlock (f : StrongDual ℝ X.{u}) (i : Fin 2) (b : L1) :
    HasSum (fun j => f (spike i j) * b j) (f (blockVec i b)) := by
  let L := f.comp (blockEmbedding i)
  have h := (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) b).map L L.continuous
  change HasSum _ (L b)
  convert h using 1
  funext j
  change _ = L (lp.single 1 j (b j))
  rw [show lp.single 1 j (b j) = b j • (lp.single 1 j 1 : L1) by
    have eq := lp.single_smul (E := fun _ : ℕ => ℝ) 1 j (b j) (1 : ℝ)
    exact (by simpa only [smul_eq_mul, mul_one] using eq)]
  rw [map_smul]
  change _ = b j * f (spike i j)
  exact mul_comm _ _

theorem scalar_decomp (f : StrongDual ℝ X.{u}) (a : ℝ) :
    f (scalarVec a) = f (scalarVec 1) * a := by
  have he : scalarVec a = a • scalarVec 1 := by
    apply ext_scalar_block <;> simp [scalar_smul, block_smul, smul_eq_mul]
  rw [he, map_smul, smul_eq_mul, mul_comm]

theorem decompose (x : X.{u}) :
    x = scalarVec (scalar x) + (blockVec 0 (block x 0) + blockVec 1 (block x 1)) := by
  apply ext_scalar_block
  · simp [scalar_add]
  · intro i j
    fin_cases i <;>
      simp [block_add, block_blockVec_other (by decide : (0 : Fin 2) ≠ 1),
        block_blockVec_other (by decide : (1 : Fin 2) ≠ 0)]

def approximation (f : StrongDual ℝ X.{u}) (n : ℕ) : StrongDual ℝ X.{u} :=
  f (scalarVec 1) • scalarTest +
    ∑ i : Fin 2, ∑ j ∈ Finset.range n, f (spike i j) • coordTest i j

theorem approximation_mem (f : StrongDual ℝ X.{u}) (n : ℕ) : approximation f n ∈ finiteCoords := by
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ scalar_mem_finite
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (coord_mem_finite i j)

theorem tailBound (f : StrongDual ℝ X.{u}) (i : Fin 2) (b : L1) (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ j, n ≤ j → ‖f (spike i j)‖ ≤ r) :
    ‖f (blockVec i b) - ∑ j ∈ Finset.range n, f (spike i j) * b j‖ ≤ r * ‖b‖ := by
  let a := fun j => f (spike i j) * b j
  have hs : HasSum a (f (blockVec i b)) := expandBlock f i b
  rw [← hs.tsum_eq]
  rw [← hs.summable.sum_add_tsum_compl (s := Finset.range n)]
  rw [add_sub_cancel_left]
  let S : Set ℕ := (↑(Finset.range n) : Set ℕ)ᶜ
  have B (j : S) : ‖a j‖ ≤ r * ‖b j‖ := by
    change ‖f (spike i j) * b j‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h j (by simpa [S] using j.property)) (norm_nonneg _)
  have hc : Summable (fun j => r * ‖b j‖) := (l1_sum b).summable.mul_left r
  have ha : Summable (fun j : S => ‖a j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) B (hc.subtype S)
  calc
    _ ≤ ∑' j : S, ‖a j‖ := norm_tsum_le_tsum_norm ha
    _ ≤ ∑' j : S, r * ‖b j‖ := ha.tsum_le_tsum B (hc.subtype S)
    _ ≤ ∑' j, r * ‖b j‖ := Summable.tsum_subtype_le _ S (fun _ => by positivity) hc
    _ = _ := ((l1_sum b).mul_left r).tsum_eq

theorem null_mem_predual (f : StrongDual ℝ X.{u})
    (hf : ∀ i, Tendsto (fun n => f (spike i n)) atTop (𝓝 0)) :
    f ∈ predual := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have H (i : Fin 2) : ∃ n : ℕ, ∀ j ≥ n, ‖f (spike i j)‖ < ε / 4 := by
    have hh := (hf i).eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 4))
    exact eventually_atTop.mp (hh.mono fun j hj => by simpa [Metric.mem_ball, dist_zero_right] using hj)
  obtain ⟨n₀, h₀⟩ := H 0
  obtain ⟨n₁, h₁⟩ := H 1
  let n := max n₀ n₁
  refine ⟨approximation f n, approximation_mem f n, ?_⟩
  rw [dist_eq_norm]
  suffices hh : ‖f - approximation f n‖ ≤ ε / 2 by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hsum : (f - approximation f n) x =
      (f (blockVec 0 (block x 0)) - ∑ j ∈ Finset.range n, f (spike 0 j) * block x 0 j) +
      (f (blockVec 1 (block x 1)) - ∑ j ∈ Finset.range n, f (spike 1 j) * block x 1 j) := by
    have he := congrArg f (decompose x)
    simp only [map_add] at he
    rw [scalar_decomp f (scalar x)] at he
    simp only [ContinuousLinearMap.sub_apply, approximation, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply, Fin.sum_univ_two,
      scalarTest_apply, coordTest_apply]
    linarith
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add (tailBound f 0 _ n (ε / 4) (by positivity) ?_)
    (tailBound f 1 _ n (ε / 4) (by positivity) ?_) |>.trans ?_)
  · intro j hj
    exact (h₀ j ((le_max_left _ _).trans hj)).le
  · intro j hj
    exact (h₁ j ((le_max_right _ _).trans hj)).le
  · have h (i : Fin 2) : ‖block x i‖ ≤ ‖x‖ :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (scalar_block_le x i)
    nlinarith [mul_le_mul_of_nonneg_left (h 0) (by positivity : 0 ≤ ε / 4),
      mul_le_mul_of_nonneg_left (h 1) (by positivity : 0 ≤ ε / 4)]

def predualImage {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : X.{u} ≃ₗᵢ[ℝ] StrongDual ℝ W) : W →ₗᵢ[ℝ] StrongDual ℝ X.{u} where
  toLinearMap :=
    { toFun := fun w => (NormedSpace.inclusionInDoubleDual ℝ W w).comp
        (e.toContinuousLinearEquiv : X.{u} →L[ℝ] StrongDual ℝ W)
      map_add' := by intro w z; ext x; simp
      map_smul' := by intro t w; ext x; simp }
  norm_map' := by
    intro w
    change ‖(NormedSpace.inclusionInDoubleDual ℝ W w).comp
        (e.toContinuousLinearEquiv : X.{u} →L[ℝ] StrongDual ℝ W)‖ = ‖w‖
    have hn : ‖NormedSpace.inclusionInDoubleDual ℝ W w‖ = ‖w‖ :=
      (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map w
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, e.norm_map, hn] using
        (NormedSpace.inclusionInDoubleDual ℝ W w).le_opNorm (e x)
    · rw [← hn]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, e.norm_map] using
        ((NormedSpace.inclusionInDoubleDual ℝ W w).comp
          (e.toContinuousLinearEquiv : X.{u} →L[ℝ] StrongDual ℝ W)).le_opNorm x

theorem predualImage_mem {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : X.{u} ≃ₗᵢ[ℝ] StrongDual ℝ W) (w : W) : predualImage e w ∈ predual := by
  apply null_mem_predual
  intro i
  exact ((WeakDual.eval_continuous (𝕜 := ℝ) w).tendsto 0).comp (weakNull e i)

def toPredual {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : X.{u} ≃ₗᵢ[ℝ] StrongDual ℝ W) : W →ₗᵢ[ℝ] Z.{u} :=
  ⟨(predualImage e).toLinearMap.codRestrict predual (predualImage_mem e), (predualImage e).norm_map⟩

theorem uniqueness {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (e : X.{u} ≃ₗᵢ[ℝ] StrongDual ℝ W) : Nonempty (W ≃ₗᵢ[ℝ] Z.{u}) := by
  refine ⟨LinearIsometryEquiv.ofSurjective (toPredual e) ?_⟩
  intro z
  let R := (toPredual e).toLinearMap.range
  by_contra hn
  have hclosed : IsClosed (R : Set Z.{u}) := (toPredual e).isometry.isClosedEmbedding.isClosed_range
  letI : IsClosed (R : Set Z.{u}) := hclosed
  let Q : Z.{u} →L[ℝ] Z.{u} ⧸ R :=
    LinearMap.mkContinuous R.mkQ 1 fun x => by
      change ‖(Submodule.Quotient.mk x : Z.{u} ⧸ R)‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le R x
  have hz : Q z ≠ 0 := by
    intro hh
    rcases (Submodule.Quotient.mk_eq_zero R).mp hh with ⟨w, hw⟩
    exact hn ⟨w, hw⟩
  obtain ⟨G, _, hG⟩ := exists_dual_vector ℝ (Q z) (norm_ne_zero_iff.mpr hz)
  let F : StrongDual ℝ Z.{u} := G.comp Q
  obtain ⟨x, hx⟩ := dualEquiv.surjective F
  have hev : ∀ w, (e x) w = 0 := by
    intro w
    have h := congrArg (fun P : StrongDual ℝ Z.{u} => P (toPredual e w)) hx
    change (e x) w = G (Q (toPredual e w)) at h
    rw [show Q (toPredual e w) = 0 from (Submodule.Quotient.mk_eq_zero R).mpr ⟨w, rfl⟩,
      map_zero] at h
    exact h
  have hzero : e x = 0 := ContinuousLinearMap.ext fun w => hev w
  have hxzero : x = 0 := e.injective (hzero.trans e.map_zero.symm)
  have hF := congrArg (fun P : StrongDual ℝ Z.{u} => P z) hx
  rw [hxzero, map_zero] at hF
  change 0 = G (Q z) at hF
  exact (norm_ne_zero_iff.mpr hz) (hG.symm.trans hF.symm)

abbrev J := NormedSpace.inclusionInDoubleDual ℝ X.{u}

theorem limitEval {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} [l.NeBot] {g : ℕ → StrongDual ℝ E} {p : StrongDual ℝ E}
    (h : Tendsto (fun n => (g n).toWeakDual) l (𝓝 p.toWeakDual)) (z : E) (r : ℝ)
    (hr : ∀ᶠ n in l, g n z = r) : p z = r := by
  apply tendsto_nhds_unique ((WeakDual.eval_continuous (𝕜 := ℝ) z).tendsto _ |>.comp h)
  exact tendsto_const_nhds.congr' (hr.mono fun _ hn => hn.symm)

def tailSign (b : L1) (n j : ℕ) : ℝ :=
  if j < n then -sign (b j) else 1

theorem norm_tailSign (b : L1) (n j : ℕ) : ‖tailSign b n j‖ ≤ 1 := by
  unfold tailSign
  split
  · rw [norm_neg, norm_sign]
  · simp

theorem summable_l1 (b : L1) : Summable (fun j => b j) :=
  (l1_sum b).summable.of_norm

theorem prefix_formula (b : L1) (n : ℕ) :
    weighted (tailSign b n) (norm_tailSign b n) b =
      -(∑ j ∈ Finset.range n, ‖b j‖) + ((∑' j, b j) - ∑ j ∈ Finset.range n, b j) := by
  rw [weighted_apply]
  have hs : Summable (fun j => tailSign b n j * b j) := by
    refine Summable.of_norm_bounded (l1_sum b).summable fun j => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_tailSign _ _ _)
  rw [← hs.sum_add_tsum_compl (s := Finset.range n)]
  have hs₁ :
      (∑ j ∈ Finset.range n, tailSign b n j * b j) = -(∑ j ∈ Finset.range n, ‖b j‖) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [tailSign, if_pos (Finset.mem_range.mp hj), neg_mul, sign_mul]
  have hs₂ :
      (∑' j : ↥((↑(Finset.range n) : Set ℕ)ᶜ), tailSign b n j * b j) =
        ∑' j : ↥((↑(Finset.range n) : Set ℕ)ᶜ), b j := by
    apply tsum_congr
    intro j
    rw [tailSign, if_neg (by simpa using j.property), one_mul]
  rw [hs₁, hs₂, ← (summable_l1 b).sum_add_tsum_compl (s := Finset.range n)]
  ring

theorem weighted_tendsto (b : L1) :
    Tendsto (fun n => weighted (tailSign b n) (norm_tailSign b n) b)
      atTop (𝓝 (-‖b‖)) := by
  simp_rw [prefix_formula]
  have h₁ := (l1_sum b).tendsto_sum_nat.neg
  have h₂ := (summable_l1 b).hasSum.tendsto_sum_nat
  have h₃ := (tendsto_const_nhds (x := ∑' j, b j) (f := atTop)).sub h₂
  simpa using h₁.add h₃

theorem dualEquiv_eval (x : X.{u}) (z : Z.{u}) : dualEquiv x z = (z : StrongDual ℝ X.{u}) x := rfl

theorem exhibit :
    ∃ φ : StrongDual ℝ (StrongDual ℝ X.{u}),
      (∀ x : X.{u}, ‖x‖ ≤ ‖φ - J x‖) ∧ φ (scalarZ : StrongDual ℝ X.{u}) ≠ 0 := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have he (i : Fin 2) : ∃ p : StrongDual ℝ (StrongDual ℝ X.{u}),
      Tendsto (fun j => (J (spike.{u} i j)).toWeakDual) (U : Filter ℕ) (𝓝 p.toWeakDual) := by
    apply weakLimit U (fun j => J (spike.{u} i j)) 2
    intro j
    exact ((NormedSpace.inclusionInDoubleDualLi ℝ).norm_map _).le.trans (norm_spike_le i j)
  choose p hp using he
  let φ := J (scalarVec.{u} 1) + (p 0 + p 1)
  have hscalar (i : Fin 2) : p i scalarTest.{u} = 0 := by
    apply limitEval (hp i) scalarTest.{u} 0
    exact Eventually.of_forall fun j => rfl
  have hcoord (i k : Fin 2) (j : ℕ) : p i (coordTest.{u} k j) = 0 := by
    apply limitEval (hp i) (coordTest.{u} k j) 0
    apply hU
    filter_upwards [eventually_gt_atTop j] with n hn
    change block (spike.{u} i n) k j = 0
    rw [spike_coordinate, if_neg (fun h => (ne_of_lt hn) h.2)]
  have htest (i k : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ 1) (b : L1) (n : ℕ) :
      p k (test i a ha (tailSign b n) (norm_tailSign b n)) = if i = k then 1 else 0 := by
    apply limitEval (hp k)
    apply hU
    filter_upwards [eventually_ge_atTop n] with j hj
    change test i a ha (tailSign b n) (norm_tailSign b n) (spike.{u} k j) = _
    rw [test_apply, scalar_spike, mul_zero, zero_add]
    by_cases h : i = k
    · subst k
      simp [weighted_single, tailSign, not_lt.mpr hj]
    · simp [h, block_spike_other h]
  refine ⟨φ, ?_, ?_⟩
  · intro x
    let ψ := φ - J x
    apply (norm_le_iff x _).mpr
    constructor
    · intro i
      let a := sign (1 - scalar x)
      have ha : ‖a‖ ≤ 1 := (norm_sign _).le
      let b := block x i
      have h (n : ℕ) : ‖1 - scalar x‖ + 1 - weighted (tailSign b n) (norm_tailSign b n) b ≤ ‖ψ‖ := by
        let z := test i a ha (tailSign b n) (norm_tailSign b n)
        have hφ : φ z = a + 1 := by
          change z (scalarVec.{u} 1) + (p 0 z + p 1 z) = a + 1
          have hp' : p 0 z + p 1 z = 1 := by
            dsimp [z]
            rw [htest, htest]
            fin_cases i <;> norm_num
          rw [hp', show z (scalarVec.{u} 1) = a by simp [z, test_apply]]
        have hz : ψ z = ‖1 - scalar x‖ + 1 - weighted (tailSign b n) (norm_tailSign b n) b := by
          change φ z - z x = _
          rw [hφ, test_apply]
          change a + 1 - (a * scalar x + _) = _
          have := sign_mul (1 - scalar x)
          change a * (1 - scalar x) = ‖1 - scalar x‖ at this
          linarith
        rw [← hz]
        exact (le_abs_self _).trans ((ψ.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_test_le _ _ _ _ _)))
      have hl := le_of_tendsto' (tendsto_const_nhds.sub (weighted_tendsto b)) h
      have hb : ‖scalar x‖ ≤ ‖1 - scalar x‖ + 1 := by
        simpa [norm_sub_rev (scalar x) (1 : ℝ)] using (norm_sub_le (scalar x - 1) (-1 : ℝ))
      change ‖1 - scalar x‖ + 1 - -‖b‖ ≤ ‖ψ‖ at hl
      change ‖scalar x‖ + ‖b‖ ≤ ‖ψ‖
      linarith
    · intro i j
      let z := (2 : ℝ) • coordTest.{u} i j
      have hz : ‖z‖ ≤ 1 := norm_two_coordZ i j
      have hφ : φ (coordTest.{u} i j) = 0 := by
        change coordTest.{u} i j (scalarVec.{u} 1) + (p 0 (coordTest.{u} i j) + p 1 (coordTest.{u} i j)) = 0
        simp [hcoord]
      have hv : ψ z = -(2 * block x i j) := by
        change ψ ((2 : ℝ) • coordTest.{u} i j) = _
        rw [map_smul]
        change 2 * (φ (coordTest.{u} i j) - coordTest.{u} i j x) = _
        simp [hφ]
      calc
        _ = ‖ψ z‖ := by rw [hv, norm_neg, norm_mul]; norm_num
        _ ≤ ‖ψ‖ * ‖z‖ := ψ.le_opNorm z
        _ ≤ ‖ψ‖ := mul_le_of_le_one_right (norm_nonneg ψ) hz
  · change scalarTest.{u} (scalarVec.{u} 1) + (p 0 scalarTest.{u} + p 1 scalarTest.{u}) ≠ 0
    simp [hscalar]

theorem sets_ne :
    {φ : StrongDual ℝ (StrongDual ℝ X.{u}) | ∀ x : X.{u}, ‖x‖ ≤ ‖φ - J x‖} ≠
      {φ : StrongDual ℝ (StrongDual ℝ X.{u}) |
        ∀ z : Z.{u}, φ ((NormedSpace.inclusionInDoubleDual ℝ Z.{u} z).comp
          (dualEquiv.toContinuousLinearEquiv : X.{u} →L[ℝ] StrongDual ℝ Z.{u})) = 0} := by
  intro hEq
  obtain ⟨φ, hφ, hne⟩ := exhibit.{u}
  have hm : φ ∈ {φ : StrongDual ℝ (StrongDual ℝ X.{u}) | ∀ x : X.{u}, ‖x‖ ≤ ‖φ - J x‖} := hφ
  rw [hEq] at hm
  specialize hm scalarZ
  exact hne hm

end OMA.Mo158730

open OMA.Mo158730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158730.main) := by
  intro h
  apply sets_ne
  exact h X Z dualEquiv (fun W _ _ _ ⟨e⟩ => uniqueness e.symm)
