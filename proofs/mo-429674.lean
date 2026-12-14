import OMAStatements.S_mo_429674
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace OMA.S_mo_429674

/-- action of a unitary on a reshaped vector -/
noncomputable def x8act {d₁ d₂ : ℕ} (U : Unitary (Index d₁ d₂))
    (V : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ) : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ :=
  fun i j => ∑ k : Index d₁ d₂, (U : Matrix _ _ ℂ) (i, j) k * V k.1 k.2

def x8e0 (d₁ d₂ : ℕ) : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ :=
  fun i j => if ((i, j) : Index d₁ d₂) = (0, 0) then 1 else 0

def x8S (d₁ d₂ : ℕ) : Set (Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ) :=
  {V | ∑ k : Index d₁ d₂, ‖V k.1 k.2‖ ^ 2 = 1}

theorem x8_act_e0 {d₁ d₂ : ℕ} (U : Unitary (Index d₁ d₂)) :
    x8act U (x8e0 d₁ d₂) = firstColumn d₁ d₂ U := by
  funext i j
  simp only [x8act, x8e0, firstColumn]
  rw [Finset.sum_eq_single ((0, 0) : Index d₁ d₂)]
  · simp
  · intro k _ hk
    have : ((k.1, k.2) : Index d₁ d₂) ≠ (0, 0) := hk
    simp [this]
  · simp

theorem x8_act_mul {d₁ d₂ : ℕ} (U W : Unitary (Index d₁ d₂)) (V) :
    x8act (U * W) V = x8act U (x8act W V) := by
  funext i j
  simp only [x8act, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem x8_meas_into {α : Type*} [MeasurableSpace α] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : α → Unitary ι) (hf : Measurable (fun a => fun i j => (f a : Matrix ι ι ℂ) i j)) :
    Measurable f := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact hf ht

theorem x8_meas_coef {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Measurable (fun U : Unitary ι => (U : Matrix ι ι ℂ) i j) := by
  have hc : Measurable (fun U : Unitary ι => fun i j => (U : Matrix ι ι ℂ) i j) :=
    comap_measurable _
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hc)

theorem x8_meas_mat {α : Type*} [MeasurableSpace α] {m n : Type}
    (f : α → Matrix m n ℂ) (hf : ∀ i j, Measurable (fun a => f a i j)) : Measurable f := by
  have : Measurable (fun a => (fun i j => f a i j : m → n → ℂ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hf i j
  exact this

theorem x8_meas_mat_apply {m n : Type} (i : m) (j : n) :
    Measurable (fun V : Matrix m n ℂ => V i j) := by
  have : Measurable (fun V : (m → n → ℂ) => V i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact this

theorem x8_meas_joint (d₁ d₂ : ℕ) :
    Measurable (fun p : Unitary (Index d₁ d₂) × Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ =>
      x8act (star p.1) p.2) := by
  apply x8_meas_mat
  intro i j
  simp only [x8act, Unitary.coe_star, Matrix.star_apply]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (continuous_star.measurable.comp ((x8_meas_coef k (i, j)).comp measurable_fst)).mul
    ((x8_meas_mat_apply k.1 k.2).comp measurable_snd)

theorem x8_meas_act {d₁ d₂ : ℕ} (g : Unitary (Index d₁ d₂)) :
    Measurable (fun V : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ => x8act g V) := by
  apply x8_meas_mat
  intro i j
  refine Finset.measurable_sum _ fun k _ => ?_
  exact measurable_const.mul (x8_meas_mat_apply k.1 k.2)

theorem x8_meas_lmul {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    Measurable (fun U : Unitary ι => g * U) := by
  apply x8_meas_into
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (x8_meas_coef k j)

theorem x8_meas_fc (d₁ d₂ : ℕ) : Measurable (firstColumn d₁ d₂) := by
  apply x8_meas_mat
  intro i j
  exact x8_meas_coef _ _

/-- transitivity: every point of the sphere is a first column -/
theorem x8_trans {d₁ d₂ : ℕ} (x : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ)
    (hx : x ∈ x8S d₁ d₂) : ∃ V : Unitary (Index d₁ d₂), x8act V (x8e0 d₁ d₂) = x := by
  set E := EuclideanSpace ℂ (Index d₁ d₂)
  let w : E := WithLp.toLp 2 (fun k : Index d₁ d₂ => x k.1 k.2)
  have hw : ‖w‖ = 1 := by
    have h2 := EuclideanSpace.norm_sq_eq w
    have h3 : ∑ i, ‖w i‖ ^ 2 = 1 := hx
    rw [h3] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2
  let v : Index d₁ d₂ → E := fun _ => w
  have hv : Orthonormal ℂ (({(0, 0)} : Set (Index d₁ d₂)).domRestrict v) := by
    refine ⟨fun i => hw, ?_⟩
    intro i j hij
    exfalso; apply hij
    exact Subtype.ext (by rw [i.2, j.2])
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [E, finrank_euclideanSpace])
  let B := EuclideanSpace.basisFun (Index d₁ d₂) ℂ
  have hmem := B.toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [x8_act_e0]
  funext i j
  simp only [firstColumn]
  rw [Module.Basis.toMatrix_apply, hb (0, 0) rfl]
  simp [B, w, v]

end OMA.S_mo_429674

namespace OMA.S_mo_429674

theorem x8_meas_S (d₁ d₂ : ℕ) : MeasurableSet (x8S d₁ d₂) := by
  apply measurableSet_eq_fun _ measurable_const
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((x8_meas_mat_apply k.1 k.2).norm).pow_const 2

theorem x8_unique {d₁ d₂ : ℕ} (μ : Measure (Unitary (Index d₁ d₂)))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure (Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ)) [IsProbabilityMeasure ν]
    (hS : ∀ᵐ x ∂ν, x ∈ x8S d₁ d₂) (hinv : ∀ g, ν.map (x8act g) = ν)
    (A : Set (Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ)) (hA : MeasurableSet A) :
    ν A = μ {U | x8act (star U) (x8e0 d₁ d₂) ∈ A} := by
  set T := {p : Unitary (Index d₁ d₂) × Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ |
    x8act (star p.1) p.2 ∈ A}
  have hT : MeasurableSet T := x8_meas_joint d₁ d₂ hA
  have h1 : ∀ U, ν (Prod.mk U ⁻¹' T) = ν A := by
    intro U
    show ν ((x8act (star U)) ⁻¹' A) = ν A
    rw [← Measure.map_apply (x8_meas_act _) hA, hinv]
  have h2 : (μ.prod ν) T = ν A := by
    rw [Measure.prod_apply hT]
    simp_rw [h1]
    simp
  have h3 : (μ.prod ν) T = ∫⁻ x, μ ((fun U => (U, x)) ⁻¹' T) ∂ν := Measure.prod_apply_symm hT
  have hB : MeasurableSet {W : Unitary (Index d₁ d₂) | x8act (star W) (x8e0 d₁ d₂) ∈ A} :=
    ((x8_meas_joint d₁ d₂).comp (measurable_id.prodMk measurable_const)) hA
  have h4 : ∀ x ∈ x8S d₁ d₂, μ ((fun U => (U, x)) ⁻¹' T) =
      μ {U | x8act (star U) (x8e0 d₁ d₂) ∈ A} := by
    intro x hx
    obtain ⟨V, rfl⟩ := x8_trans x hx
    have hset : ((fun U => (U, x8act V (x8e0 d₁ d₂))) ⁻¹' T) =
        (fun U => star V * U) ⁻¹' {W | x8act (star W) (x8e0 d₁ d₂) ∈ A} := by
      ext U
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, star_mul, star_star, x8_act_mul]
    rw [hset, ← Measure.map_apply (x8_meas_lmul _) hB, map_mul_left_eq_self]
  rw [← h2, h3, lintegral_congr_ae (hS.mono fun x hx => h4 x hx)]
  simp

theorem x8_fc_S {d₁ d₂ : ℕ} (U : Unitary (Index d₁ d₂)) :
    firstColumn d₁ d₂ U ∈ x8S d₁ d₂ := by
  have h0 : star (U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) * (U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have h := congrFun (congrFun h0 ((0, 0) : Index d₁ d₂)) ((0, 0) : Index d₁ d₂)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h' : ∀ k : Index d₁ d₂, star ((U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) k ((0, 0) : Index d₁ d₂)) * (U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) k ((0, 0) : Index d₁ d₂) =
      ((‖(U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) k ((0, 0) : Index d₁ d₂)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  simp only [h'] at h
  show ∑ k : Index d₁ d₂, ‖(U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) (k.1, k.2) ((0, 0) : Index d₁ d₂)‖ ^ 2 = 1
  exact_mod_cast h

theorem x8_nu1 {d₁ d₂ : ℕ} (μ : Measure (Unitary (Index d₁ d₂)))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    IsProbabilityMeasure (μ.map (firstColumn d₁ d₂)) ∧
    (∀ᵐ x ∂(μ.map (firstColumn d₁ d₂)), x ∈ x8S d₁ d₂) ∧
    (∀ g, (μ.map (firstColumn d₁ d₂)).map (x8act g) = μ.map (firstColumn d₁ d₂)) := by
  refine ⟨Measure.isProbabilityMeasure_map (x8_meas_fc d₁ d₂).aemeasurable, ?_, ?_⟩
  · refine (ae_map_iff (x8_meas_fc d₁ d₂).aemeasurable (x8_meas_S d₁ d₂)).mpr ?_
    exact Filter.Eventually.of_forall fun U => x8_fc_S U
  · intro g
    rw [Measure.map_map (x8_meas_act g) (x8_meas_fc d₁ d₂)]
    have : x8act g ∘ firstColumn d₁ d₂ = firstColumn d₁ d₂ ∘ (fun U => g * U) := by
      funext U
      simp only [Function.comp_apply, ← x8_act_e0, x8_act_mul]
    rw [this, ← Measure.map_map (x8_meas_fc d₁ d₂) (x8_meas_lmul g), map_mul_left_eq_self]

end OMA.S_mo_429674

namespace OMA.S_mo_429674

instance x8_haar (ι : Type) [Fintype ι] : (coordinateVolume ι).IsAddHaarMeasure := by
  have : ⇑(MeasurableEquiv.toLp 2 (ι → ℂ)) = ⇑(EuclideanSpace.equiv ι ℂ).symm := rfl
  unfold coordinateVolume
  rw [this]
  infer_instance

noncomputable def x8T {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (g : Matrix ι ι ℂ)

theorem x8T_mem {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    x8T g ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  rw [Unitary.mem_iff]
  unfold x8T
  rw [← map_star, ← map_mul, ← map_mul, Unitary.star_mul_self_of_mem g.2,
    Unitary.mul_star_self_of_mem g.2, map_one]
  exact ⟨rfl, rfl⟩

noncomputable def x8L {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv ⟨x8T g, x8T_mem g⟩

theorem x8L_apply {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι)
    (x : EuclideanSpace ℂ ι) : x8L g x = x8T g x := rfl

theorem x8_vol_inv {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    (coordinateVolume ι).map (x8L g) = coordinateVolume ι := by
  set μc := coordinateVolume ι
  have hH : (μc.map (x8L g)).IsAddHaarMeasure := by
    have : ⇑(x8L g) = ⇑(x8L g).toContinuousLinearEquiv := rfl
    rw [this]; infer_instance
  have heq := MeasureTheory.Measure.isAddLeftInvariant_eq_smul (μc.map (x8L g)) μc
  set c := MeasureTheory.Measure.addHaarScalarFactor (μc.map (x8L g)) μc
  have hball : (μc.map (x8L g)) (ball 0 1) = μc (ball 0 1) := by
    rw [Measure.map_apply (x8L g).continuous.measurable measurableSet_ball]
    congr 1
    ext x
    simp [LinearIsometryEquiv.norm_map]
  have hpos : μc (ball 0 1) ≠ 0 := (isOpen_ball.measure_pos μc (by simp)).ne'
  have htop : μc (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : c = 1 := by
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℂ ι) => ν (ball 0 1)) heq
    simp only [Measure.smul_apply, hball, ENNReal.smul_def, smul_eq_mul] at h1
    have h2 : ((c : ℝ≥0∞)) = 1 := by
      have := (ENNReal.mul_eq_right hpos htop).mp h1.symm
      exact this
    exact_mod_cast h2
  rw [heq, hc, one_smul]

end OMA.S_mo_429674

namespace OMA.S_mo_429674

noncomputable def x8Phi {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι)
    (x : sphere (0 : EuclideanSpace ℂ ι) 1) : sphere (0 : EuclideanSpace ℂ ι) 1 :=
  ⟨x8L g x.1, by simp [LinearIsometryEquiv.norm_map]⟩

theorem x8Phi_cont {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    Continuous (x8Phi g) :=
  ((x8L g).continuous.comp continuous_subtype_val).subtype_mk _

theorem x8L_rsmul {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) (r : ℝ)
    (y : EuclideanSpace ℂ ι) : x8L g (r • y) = r • x8L g y :=
  LinearMap.map_smul_of_tower (x8L g).toLinearEquiv.toLinearMap r y

theorem x8_sph_inv {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    ((coordinateVolume ι).toSphere).map (x8Phi g) = (coordinateVolume ι).toSphere := by
  set μc := coordinateVolume ι
  ext s hs
  rw [Measure.map_apply (x8Phi_cont g).measurable hs,
    Measure.toSphere_apply' _ ((x8Phi_cont g).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let e := (x8L g).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ⇑e = ⇑(x8L g) := rfl
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (x8Phi g ⁻¹' s) : Set (EuclideanSpace ℂ ι)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, he]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨x8Phi g y, hy, rfl⟩, ?_⟩
      simp only [x8Phi]
      rw [x8L_rsmul]
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hx⟩
      have hzs : ‖(x8L g).symm z.1‖ = 1 := by simp [LinearIsometryEquiv.norm_map]
      let y : sphere (0 : EuclideanSpace ℂ ι) 1 := ⟨(x8L g).symm z.1, by simpa using hzs⟩
      have hy : x8Phi g y = z := by
        apply Subtype.ext; simp [x8Phi, y]
      refine ⟨r, hr, _, ⟨y, by rw [hy]; exact hz, rfl⟩, ?_⟩
      apply (x8L g).injective
      rw [x8L_rsmul, ← hx]
      simp [y]
  rw [hset, ← MeasurableEquiv.map_apply, he, x8_vol_inv]

theorem x8_sph_univ (ι : Type) [Fintype ι] [Nonempty ι] :
    (coordinateVolume ι).toSphere univ ≠ 0 ∧ (coordinateVolume ι).toSphere univ ≠ ⊤ := by
  refine ⟨?_, measure_ne_top _ _⟩
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero ?_ (isOpen_ball.measure_pos _ (by simp)).ne'
  have : 0 < Module.finrank ℝ (EuclideanSpace ℂ ι) := Module.finrank_pos
  exact_mod_cast this.ne'

instance x8_sphP (ι : Type) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (sphereProbability ι) := by
  constructor
  obtain ⟨h0, ht⟩ := x8_sph_univ ι
  simp only [sphereProbability, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

theorem x8_sphP_inv {ι : Type} [Fintype ι] [DecidableEq ι] (g : Unitary ι) :
    (sphereProbability ι).map (x8Phi g) = sphereProbability ι := by
  simp only [sphereProbability, Measure.map_smul, x8_sph_inv]

theorem x8_meas_reshape (d₁ d₂ : ℕ) :
    Measurable (fun x : sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 => reshape x.1) := by
  apply x8_meas_mat
  intro i j
  have : Continuous (fun x : sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 => x.1 (i, j)) :=
    (EuclideanSpace.proj (𝕜 := ℂ) ((i, j) : Index d₁ d₂)).continuous.comp continuous_subtype_val
  exact this.measurable

theorem x8_nu2 (d₁ d₂ : ℕ) :
    IsProbabilityMeasure ((sphereProbability (Index d₁ d₂)).map (fun x => reshape x.1)) ∧
    (∀ᵐ x ∂((sphereProbability (Index d₁ d₂)).map (fun x => reshape x.1)), x ∈ x8S d₁ d₂) ∧
    (∀ g, ((sphereProbability (Index d₁ d₂)).map (fun x => reshape x.1)).map (x8act g) =
      (sphereProbability (Index d₁ d₂)).map (fun x => reshape x.1)) := by
  refine ⟨Measure.isProbabilityMeasure_map (x8_meas_reshape d₁ d₂).aemeasurable, ?_, ?_⟩
  · refine (ae_map_iff (x8_meas_reshape d₁ d₂).aemeasurable (x8_meas_S d₁ d₂)).mpr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have h := EuclideanSpace.norm_sq_eq x.1
    have h1 : ‖x.1‖ = 1 := by simp
    rw [h1] at h
    show ∑ k : Index d₁ d₂, ‖x.1 (k.1, k.2)‖ ^ 2 = 1
    simpa using h.symm
  · intro g
    rw [Measure.map_map (x8_meas_act g) (x8_meas_reshape d₁ d₂)]
    have : x8act g ∘ (fun x : sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 => reshape x.1) =
        (fun x => reshape x.1) ∘ x8Phi g := by
      funext x
      funext i j
      simp only [Function.comp_apply, x8act, reshape, x8Phi, x8L_apply, x8T]
      simp [Matrix.mulVec, dotProduct]
    rw [this, ← Measure.map_map (x8_meas_reshape d₁ d₂) (x8Phi_cont g).measurable, x8_sphP_inv]

theorem x8_part1 (d₁ d₂ : ℕ) (μ : Measure (Unitary (Index d₁ d₂)))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.map (firstColumn d₁ d₂) =
      (sphereProbability (Index d₁ d₂)).map (fun x => reshape x.1) := by
  obtain ⟨h1a, h1b, h1c⟩ := x8_nu1 μ
  obtain ⟨h2a, h2b, h2c⟩ := x8_nu2 d₁ d₂
  ext A hA
  rw [x8_unique μ _ h1b h1c A hA, x8_unique μ _ h2b h2c A hA]

end OMA.S_mo_429674

namespace OMA.S_mo_429674

theorem x8_J (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2) = Real.Gamma ((m + 1) / 2) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (m : ℝ)) two_pos
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x ^ (m : ℝ) * Real.exp (-x ^ (2 : ℝ)))]
  · rw [h]; ring
  · intro x hx
    simp only [Real.rpow_natCast]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem x8_vIoiPow (n : ℕ) (h : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), h r.1 ∂(Measure.volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), r ^ n * h r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ n) • h a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem x8_cgauss (k : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) = Real.pi * (k.factorial : ℝ) := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => r ^ (2 * k) * Real.exp (-r ^ 2))
  rw [h, Complex.finrank_real_complex]
  have hb : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hb]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun y : ℝ => y ^ (2 * k + 1) * Real.exp (-y ^ 2)) (fun y _ => by simp; ring)]
  rw [x8_J]
  have : ((((2 * k + 1 : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 := by push_cast; ring
  rw [this, Real.Gamma_nat_eq_factorial]
  ring

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem x8_polar (F : EuclideanSpace ℂ ι → ℝ) (g : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ)
    (h : ℝ → ℝ) (hF : ∀ ω : sphere (0 : EuclideanSpace ℂ ι) 1, ∀ r : ℝ, 0 < r →
      F (r • ω.1) = g ω * h r) :
    ∫ x, F x ∂(coordinateVolume ι) =
      (∫ ω, g ω ∂(coordinateVolume ι).toSphere) *
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℂ ι) - 1) * h r := by
  set μc := coordinateVolume ι
  rw [← x8_vIoiPow, ← integral_prod_mul]
  calc ∫ x, F x ∂μc = ∫ x : ({(0)}ᶜ : Set (EuclideanSpace ℂ ι)), F x.1 ∂(μc.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x ↦ F x,
          MeasureTheory.restrict_compl_singleton]
    _ = ∫ p, F (p.2.1 • p.1.1) ∂(μc.toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ ι) - 1))) := by
        rw [← μc.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => F (p.2.1 • p.1.1))]
        congr 1
        funext x
        simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        have hx : x.1 ≠ 0 := x.2
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    _ = _ := by
        congr 1
        funext p
        exact hF p.1 p.2.1 p.2.2

end OMA.S_mo_429674

namespace OMA.S_mo_429674

theorem x8_J' (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * n + 1) * Real.exp (-r ^ 2) = (n.factorial : ℝ) / 2 := by
  rw [x8_J]
  have : ((((2 * n + 1 : ℕ) : ℝ) + 1) / 2) = (n : ℝ) + 1 := by push_cast; ring
  rw [this, Real.Gamma_nat_eq_factorial]

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem x8_prod_side (a : ι → ℕ) :
    ∫ x, (∏ k, ‖x k‖ ^ (2 * a k)) * Real.exp (-‖x‖ ^ 2) ∂(coordinateVolume ι) =
      ∏ k, (Real.pi * ((a k).factorial : ℝ)) := by
  unfold coordinateVolume
  rw [(MeasurableEquiv.toLp 2 (ι → ℂ)).measurableEmbedding.integral_map]
  have hf : ∀ y : ι → ℂ, (∏ k, ‖(MeasurableEquiv.toLp 2 (ι → ℂ) y) k‖ ^ (2 * a k)) *
      Real.exp (-‖MeasurableEquiv.toLp 2 (ι → ℂ) y‖ ^ 2) =
      ∏ k, (‖y k‖ ^ (2 * a k) * Real.exp (-‖y k‖ ^ 2)) := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Finset.prod_mul_distrib, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    rfl
  simp_rw [hf]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun k (z : ℂ) => ‖z‖ ^ (2 * a k) *
    Real.exp (-‖z‖ ^ 2))]
  simp_rw [x8_cgauss]

omit [Nonempty ι] in
theorem x8_finrank : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [finrank_real_of_complex, finrank_euclideanSpace]

theorem x8_sph_mom (a : ι → ℕ) :
    (∫ ω, ∏ k, ‖ω.1 k‖ ^ (2 * a k) ∂(coordinateVolume ι).toSphere) *
      (((Fintype.card ι - 1 + ∑ k, a k).factorial : ℝ) / 2) =
      ∏ k, (Real.pi * ((a k).factorial : ℝ)) := by
  rw [← x8_prod_side, x8_polar (fun x => (∏ k, ‖x k‖ ^ (2 * a k)) * Real.exp (-‖x‖ ^ 2))
    (fun ω => ∏ k, ‖ω.1 k‖ ^ (2 * a k))
    (fun r => r ^ (2 * ∑ k, a k) * Real.exp (-r ^ 2))]
  · congr 1
    rw [x8_finrank, ← x8_J']
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [← mul_assoc, ← pow_add]
    congr 2
    have : 0 < Fintype.card ι := Fintype.card_pos
    omega
  · intro ω r hr
    have hω : ‖ω.1‖ = 1 := by simp
    simp only [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, hω, one_pow,
      mul_one, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    ring

end OMA.S_mo_429674

namespace OMA.S_mo_429674

theorem x8_mm_real {d₁ d₂ : ℕ} (a : Index d₁ d₂ → ℕ) (V : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ) :
    mixedMonomial a a V = ((∏ i : Index d₁ d₂, ‖V i.1 i.2‖ ^ (2 * a i) : ℝ) : ℂ) := by
  unfold mixedMonomial
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
  push_cast; ring

theorem x8_meas_mm {d₁ d₂ : ℕ} (a b : Index d₁ d₂ → ℕ) :
    Measurable (mixedMonomial a b : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ → ℂ) := by
  unfold mixedMonomial
  refine Finset.measurable_prod _ fun i _ => ?_
  exact ((x8_meas_mat_apply i.1 i.2).pow_const _).mul
    ((continuous_star.measurable.comp (x8_meas_mat_apply i.1 i.2)).pow_const _)

theorem x8_sphP_integral {d₁ d₂ : ℕ} (a : Index d₁ d₂ → ℕ) :
    ∫ x, mixedMonomial a a (reshape x.1) ∂(sphereProbability (Index d₁ d₂)) =
      ((∏ i, (a i).factorial : ℕ) : ℂ) *
        (Nat.factorial ((d₁ + 1) * (d₂ + 1) - 1) : ℂ) /
        (Nat.factorial ((d₁ + 1) * (d₂ + 1) - 1 + ∑ i, a i) : ℂ) := by
  set σ := (coordinateVolume (Index d₁ d₂)).toSphere
  simp_rw [x8_mm_real]
  simp only [reshape, Prod.mk.eta]
  rw [integral_complex_ofReal]
  have hcard : Fintype.card (Index d₁ d₂) = (d₁ + 1) * (d₂ + 1) := by simp
  have hA := x8_sph_mom a
  have h0 := x8_sph_mom (fun _ : Index d₁ d₂ => 0)
  simp only [mul_zero, pow_zero, Finset.prod_const_one, Finset.sum_const_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, integral_const, smul_eq_mul] at h0
  rw [hcard] at hA h0
  have hint : ∫ x, (∏ i : Index d₁ d₂, ‖x.1 i‖ ^ (2 * a i))
      ∂(sphereProbability (Index d₁ d₂)) =
      (σ.real univ)⁻¹ * ∫ ω, ∏ k, ‖ω.1 k‖ ^ (2 * a k) ∂σ := by
    unfold sphereProbability
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    rfl
  rw [hint]
  set Ia := ∫ ω, ∏ k, ‖ω.1 k‖ ^ (2 * a k) ∂σ
  set I0 := σ.real univ
  set N := (d₁ + 1) * (d₂ + 1)
  have hF1 : (((N - 1 + ∑ k, a k).factorial : ℝ) / 2) ≠ 0 := by positivity
  have hF0 : (((N - 1).factorial : ℝ) / 2) ≠ 0 := by positivity
  have hP : ∏ k : Index d₁ d₂, (Real.pi * ((a k).factorial : ℝ)) =
      Real.pi ^ N * ∏ k, ((a k).factorial : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
  have hP0 : ∏ k : Index d₁ d₂, (Real.pi * ((0 : ℕ).factorial : ℝ)) = Real.pi ^ N := by
    simp [Finset.prod_const, Finset.card_univ, hcard]
  rw [hP] at hA
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at hP0 h0
  rw [Finset.prod_const, Finset.card_univ, hcard] at h0
  have hIa : Ia = Real.pi ^ N * (∏ k, ((a k).factorial : ℝ)) /
      (((N - 1 + ∑ k, a k).factorial : ℝ) / 2) := eq_div_of_mul_eq hF1 hA
  have hI0 : I0 = Real.pi ^ N / (((N - 1).factorial : ℝ) / 2) := eq_div_of_mul_eq hF0 h0
  rw [hIa, hI0]
  have hpi : Real.pi ^ N ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  push_cast
  field_simp

end OMA.S_mo_429674

namespace OMA.S_mo_429674

theorem x8_phase (p q : ℕ) (hpq : p ≠ q) :
    Complex.exp (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I) ^ p *
      star (Complex.exp (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I)) ^ q = -1 := by
  have hne : ((p : ℂ) - q) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hpq
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  have : (p : ℂ) * (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I) +
      (q : ℂ) * (starRingEnd ℂ) (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I) =
      Real.pi * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_pi_mul_I]

theorem x8_diag_mem {ι : Type} [Fintype ι] [DecidableEq ι] (k0 : ι) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Matrix.diagonal (fun k => if k = k0 then ζ else 1) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  split_ifs
  · rw [Pi.star_apply, if_pos ‹_›, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hζ]; simp
  · rw [Pi.star_apply, if_neg ‹_›]; simp

theorem x8_act_diag {d₁ d₂ : ℕ} (U : Unitary (Index d₁ d₂)) (dd : Index d₁ d₂ → ℂ)
    (hU : (U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ) = Matrix.diagonal dd)
    (V : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ) (i j) :
    x8act U V i j = dd (i, j) * V i j := by
  simp only [x8act, hU, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single ((i, j) : Index d₁ d₂)]
  · simp
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]
  · simp

theorem x8_all : type_of% @OMA.S_mo_429674.main := by
  intro d₁ d₂ μ _ _
  have h1 := x8_part1 d₁ d₂ μ
  refine ⟨h1, fun a b => ?_⟩
  have hI : ∫ U, mixedMonomial a b (firstColumn d₁ d₂ U) ∂μ =
      ∫ V, mixedMonomial a b V ∂(μ.map (firstColumn d₁ d₂)) :=
    (integral_map (x8_meas_fc d₁ d₂).aemeasurable
      (x8_meas_mm a b).aestronglyMeasurable).symm
  split_ifs with hab
  · subst hab
    rw [hI, h1, integral_map (x8_meas_reshape d₁ d₂).aemeasurable
      (x8_meas_mm a a).aestronglyMeasurable]
    exact x8_sphP_integral a
  · rw [hI]
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hab
    set ζ := Complex.exp (((Real.pi / ((a k0 : ℝ) - b k0) : ℝ) : ℂ) * Complex.I)
    have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    let D : Unitary (Index d₁ d₂) := ⟨_, x8_diag_mem k0 ζ hζ⟩
    have hmm : ∀ V, mixedMonomial a b (x8act D V) = -mixedMonomial a b V := by
      intro V
      unfold mixedMonomial
      simp only [x8_act_diag D _ rfl V]
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k0),
        Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k0) (fun i =>
          V i.1 i.2 ^ a i * star (V i.1 i.2) ^ b i)]
      have hrest : ∀ i ∈ (Finset.univ \ {k0} : Finset (Index d₁ d₂)),
          ((if (i.1, i.2) = k0 then ζ else 1) * V i.1 i.2) ^ a i *
            star ((if (i.1, i.2) = k0 then ζ else 1) * V i.1 i.2) ^ b i =
          V i.1 i.2 ^ a i * star (V i.1 i.2) ^ b i := by
        intro i hi
        have : (i.1, i.2) ≠ k0 := by
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi; exact hi.2
        rw [if_neg this, one_mul]
      rw [Finset.prod_congr rfl hrest, if_pos rfl]
      have hph := x8_phase (a k0) (b k0) hk0
      rw [mul_pow, star_mul', mul_pow]
      linear_combination (V k0.1 k0.2 ^ a k0 * star (V k0.1 k0.2) ^ b k0 *
        ∏ x ∈ Finset.univ \ {k0}, V x.1 x.2 ^ a x * star (V x.1 x.2) ^ b x) * hph
    have hinv := (x8_nu1 μ).2.2 D
    have hneg : ∫ V, mixedMonomial a b V ∂(μ.map (firstColumn d₁ d₂)) =
        -∫ V, mixedMonomial a b V ∂(μ.map (firstColumn d₁ d₂)) := by
      conv_lhs => rw [← hinv]
      rw [integral_map (x8_meas_act D).aemeasurable (x8_meas_mm a b).aestronglyMeasurable]
      simp_rw [hmm]
      rw [integral_neg]
    have := hneg
    linear_combination this / 2

end OMA.S_mo_429674

theorem OMA.solution : type_of% @OMA.S_mo_429674.main := OMA.S_mo_429674.x8_all
